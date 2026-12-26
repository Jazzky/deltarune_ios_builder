//
//  arch.mm
//  Deltarune (iPadOS sideload build)
//
//  1. Documents layout
//       Documents/game/    game.ios, mus/, chapterN_mac/, lang/, ...  (all game data)
//       Documents/saves/   everything the game writes (filech*, *.ini, ...)
//     The runner asks for "<app>/games/<name>" and "Documents/<name>"; those requests are
//     mapped onto the two folders (case-insensitively: iOS storage is case-sensitive).
//     An old flat Documents/ is migrated into game/ and saves/ on first launch.
//  2. Magic Keyboard
//     Keys are captured with GCKeyboard / UIKit and injected into the runner through its own
//     keyboard_key_press / keyboard_key_release functions, so every key works in GML.
//     (Create an empty file Documents/arch_gamepad_mode to use a virtual gamepad instead.)
//  3. Chapter picker (F9, or hold three fingers on the screen)
//     game_change() does nothing in the iOS runner, so the chapter is chosen here, saved,
//     and applied on the next start.
//  4. Launcher / game_change(): the launcher does nothing on iOS because its OS switch has no iOS case;
//     a patched copy (made in the caches folder) sends iOS down the macOS path. The chapters' own
//     "chapter select" button has the same flaw and is fixed in memory after the chapter loads. game_change()
//     saves the requested chapter and asks the player to reopen the app. keyboard_check / _pressed / _released / _direct / _clear are
//     replaced by a complete keyboard backend (see "Keyboard backend" below).
//     Optional empty marker files in Documents/:
//       arch_gamepad_mode          keyboard drives a virtual gamepad instead of key injection
//       arch_keyboard_compat       never use the own keyboard backend (runner's pressed/released events)
//       arch_gamechange_off        leave game_change() alone
//       arch_gamechange_inprocess  EXPERIMENT: game_change() also tries game_restart() to see if the runner reloads
//       arch_launcher_patch_off    do not patch the launcher (see findGameChangeSwitchFixes)
//  5. Diagnostics: Documents/arch_log.txt (previous session: arch_log_prev.txt), including a call
//     tracer for launch-related GameMaker functions ([trace] lines).
//
//  This file is compiled WITHOUT ARC (see project settings): keep it MRC-safe.
//

#import <AVFoundation/AVFoundation.h>
#import <Foundation/Foundation.h>
#import <UIKit/UIKit.h>
#include <atomic>
#include <dirent.h>
#include <dispatch/dispatch.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
#include <mach-o/nlist.h>
#include <mach/mach.h>
#include <mach/vm_map.h>
#include <mutex>
#include <string>
#include <vector>
#include <climits>
#include <time.h>
#include <objc/message.h>
#include <objc/runtime.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

// ============================================================================
// Logging  (Documents/arch_log.txt)
// ============================================================================

static int gLogFd = -1;
static std::atomic<int> gLogLines{0};
static std::atomic<int> gRedirectLog{0};
static std::atomic<int> gMissLog{0};
static std::atomic<int> gOkLog{0};
static std::atomic<int> gKeyLog{0};

extern "C" {
extern void *volatile g_pWADBaseAddress;  // the loaded game data in memory (checked for "FORM" before use)
extern void *volatile g_pWADEndAddress;
}

static uint64_t nowNs(void) {
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
}

static uint64_t gLogStartNs = 0;

// Every line starts with the seconds since the first log line, to show where time goes.
static void drLog(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static void drLog(const char *fmt, ...) {
    int fd = gLogFd;
    if (fd < 0 || gLogLines.fetch_add(1) >= 1500) {
        return;
    }
    uint64_t now = nowNs();
    if (gLogStartNs == 0) {
        gLogStartNs = now;
    }
    char buf[1100];
    int p = snprintf(buf, sizeof(buf) - 2, "[%8.3f] ", (double)(now - gLogStartNs) / 1e9);
    if (p < 0 || p > 24) {
        p = 0;
    }
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(buf + p, sizeof(buf) - 2 - (size_t)p, fmt, ap);
    va_end(ap);
    if (n <= 0) {
        return;
    }
    n += p;
    if (n > (int)sizeof(buf) - 2) {
        n = (int)sizeof(buf) - 2;
    }
    buf[n++] = '\n';
    int savedErrno = errno;
    ssize_t w = write(fd, buf, (size_t)n);
    (void)w;
    errno = savedErrno;
}

// ============================================================================
// Real libc entry points.
// Constant-initialised data pointers are bound by dyld at load time and are NOT
// touched by the GOT rebinding below, so they always reach the real functions.
// ============================================================================

// They are `volatile` on purpose: otherwise the optimiser folds them into direct calls
// to open()/stat()/..., which go through the very GOT slots that are rebound below, and
// every hook would end up calling itself.
static decltype(&::open) volatile orig_open = ::open;
static decltype(&::fopen) volatile orig_fopen = ::fopen;
static decltype(&::stat) volatile orig_stat = ::stat;
static decltype(&::lstat) volatile orig_lstat = ::lstat;
static decltype(&::access) volatile orig_access = ::access;

// ============================================================================
// Sandbox path resolution (pure C/C++: no Foundation/UIKit, unit-tested)
// ============================================================================
// ---- BEGIN PURE PATH LOGIC ----

// Documents/ layout managed by this file:
//   game/    all game data: game.ios, mus/, chapterN_mac/, lang/, ...
//   saves/   everything the game writes: filech*, *.ini, ...
// The runner itself still asks for "<app>/games/<name>" or "Documents/<name>";
// redirectPath() maps those onto the two folders.
static char gDocsDir[PATH_MAX];
static char gGameDir[PATH_MAX];
static char gSavesDir[PATH_MAX];
static char gChapterDir[PATH_MAX];  // game/chapterN_mac for the selected chapter, else ""
static char gLauncherPatchPath[PATH_MAX];  // patched copy of the launcher's game.ios, or ""
static char gBundlePrefix[4][PATH_MAX];
static int gBundlePrefixCount = 0;
static std::atomic<bool> gPathsReady{false};

// Remember a bundle path (without trailing '/') once.
static void addBundlePrefix(const char *p) {
    if (p == NULL || p[0] != '/' || gBundlePrefixCount >= 4) {
        return;
    }
    size_t len = strlen(p);
    while (len > 1 && p[len - 1] == '/') {
        len--;
    }
    if (len == 0 || len >= PATH_MAX) {
        return;
    }
    char tmp[PATH_MAX];
    memcpy(tmp, p, len);
    tmp[len] = '\0';
    for (int i = 0; i < gBundlePrefixCount; ++i) {
        if (strcmp(gBundlePrefix[i], tmp) == 0) {
            return;
        }
    }
    memcpy(gBundlePrefix[gBundlePrefixCount], tmp, len + 1);
    gBundlePrefixCount++;
}

// Registers the bundle path plus its /private/var <-> /var spellings and realpath().
static void addBundlePathVariants(const char *p) {
    if (p == NULL || p[0] != '/') {
        return;
    }
    addBundlePrefix(p);
    char real[PATH_MAX];
    if (realpath(p, real) != NULL) {
        addBundlePrefix(real);
    }
    if (strncmp(p, "/private/var/", 13) == 0) {
        addBundlePrefix(p + 8);  // "/var/..."
    } else if (strncmp(p, "/var/", 5) == 0) {
        char alt[PATH_MAX];
        if (snprintf(alt, sizeof(alt), "/private%s", p) < (int)sizeof(alt)) {
            addBundlePrefix(alt);
        }
    }
}

// Resolves `rel` below `base`, matching every path component case-insensitively if
// the exact spelling does not exist. Returns true only if the final item exists.
static bool resolveUnder(const char *base, const char *rel, char *out, size_t outSize) {
    char cur[PATH_MAX];
    size_t baseLen = strlen(base);
    if (baseLen == 0 || baseLen >= sizeof(cur)) {
        return false;
    }
    memcpy(cur, base, baseLen + 1);

    const char *p = rel;
    int depth = 0;
    while (*p != '\0') {
        while (*p == '/') {
            p++;
        }
        if (*p == '\0') {
            break;
        }
        const char *end = strchr(p, '/');
        size_t clen = end ? (size_t)(end - p) : strlen(p);
        if (clen > NAME_MAX) {
            return false;
        }
        char comp[NAME_MAX + 1];
        memcpy(comp, p, clen);
        comp[clen] = '\0';
        p += clen;

        if (strcmp(comp, ".") == 0) {
            continue;
        }
        if (strcmp(comp, "..") == 0 || ++depth > 16) {
            return false;
        }

        char next[PATH_MAX];
        int n = snprintf(next, sizeof(next), "%s/%s", cur, comp);
        if (n <= 0 || (size_t)n >= sizeof(next)) {
            return false;
        }
        struct stat st;
        if (orig_stat(next, &st) != 0) {
            DIR *d = opendir(cur);
            if (d == NULL) {
                return false;
            }
            bool found = false;
            struct dirent *e;
            while ((e = readdir(d)) != NULL) {
                if (strcasecmp(e->d_name, comp) == 0) {
                    n = snprintf(next, sizeof(next), "%s/%s", cur, e->d_name);
                    found = (n > 0 && (size_t)n < sizeof(next));
                    break;
                }
            }
            closedir(d);
            if (!found) {
                return false;
            }
        }
        size_t nl = strlen(next);
        memcpy(cur, next, nl + 1);
    }

    struct stat st;
    if (depth == 0 || orig_stat(cur, &st) != 0 || strlen(cur) >= outSize) {
        return false;
    }
    memcpy(out, cur, strlen(cur) + 1);
    return true;
}

// Lexically normalises a path: collapses "//", removes ".", resolves "..".
// Fails if ".." would climb above the start.
static bool normalizePath(const char *in, char *out, size_t outSize) {
    size_t len = strlen(in);
    if (len == 0 || len >= PATH_MAX) {
        return false;
    }
    char buf[PATH_MAX];
    memcpy(buf, in, len + 1);
    bool isAbs = (buf[0] == '/');
    const char *comps[64];
    int n = 0;
    char *save = NULL;
    for (char *tok = strtok_r(buf, "/", &save); tok != NULL; tok = strtok_r(NULL, "/", &save)) {
        if (strcmp(tok, ".") == 0) {
            continue;
        }
        if (strcmp(tok, "..") == 0) {
            if (n == 0) {
                return false;
            }
            n--;
            continue;
        }
        if (n >= 64) {
            return false;
        }
        comps[n++] = tok;
    }
    size_t pos = 0;
    if (isAbs) {
        if (outSize < 2) {
            return false;
        }
        out[pos++] = '/';
    }
    for (int i = 0; i < n; ++i) {
        size_t cl = strlen(comps[i]);
        if (pos + cl + 2 > outSize) {
            return false;
        }
        if (i > 0) {
            out[pos++] = '/';
        }
        memcpy(out + pos, comps[i], cl);
        pos += cl;
    }
    out[pos] = '\0';
    return true;
}

// First path component of `rel` is "game" or "saves", or the name starts with "arch_"
// (this file's own files): such paths are already explicit and are never rewritten.
static bool isReservedTopLevel(const char *rel) {
    size_t n = strcspn(rel, "/");
    if (n == 4 && strncasecmp(rel, "game", 4) == 0) {
        return true;
    }
    if (n == 5 && strncasecmp(rel, "saves", 5) == 0) {
        return true;
    }
    return strncasecmp(rel, "arch_", 5) == 0;
}

// mkdir -p for the directory part of `path`, which must be inside gSavesDir.
static bool ensureParentDirs(const char *path) {
    char tmp[PATH_MAX];
    size_t len = strlen(path);
    size_t base = strlen(gSavesDir);
    if (len >= sizeof(tmp) || len <= base) {
        return false;
    }
    memcpy(tmp, path, len + 1);
    for (size_t i = base + 1; i < len; ++i) {
        if (tmp[i] == '/') {
            tmp[i] = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) {
                return false;
            }
            tmp[i] = '/';
        }
    }
    return true;
}

// "chapter1_mac/mus/x.ogg" -> "mus/x.ogg". NULL if `rel` does not start with a chapterN_<platform>/ folder.
// Shared files (mus/, saves) live outside the chapter folders; GameMaker may still ask for them
// below the chapter's working directory.
static const char *stripChapterPrefix(const char *rel) {
    if (strncasecmp(rel, "chapter", 7) != 0 || rel[7] < '0' || rel[7] > '9' || rel[8] != '_') {
        return NULL;
    }
    const char *slash = strchr(rel + 9, '/');
    if (slash == NULL || slash[1] == '\0' || slash - rel > 24) {
        return NULL;
    }
    return slash + 1;
}

static uint32_t rd32(const unsigned char *p) {
    uint32_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static int signed23(uint32_t raw) {
    int v = (int)(raw & 0x7FFFFFu);
    return (v & 0x400000) ? v - 0x800000 : v;
}

// GameMaker data files: a "FORM" header followed by chunks (4-char name, 32-bit length, data).
static bool findChunk(const unsigned char *data, size_t size, const char *name, size_t *off, size_t *len) {
    if (size < 16 || memcmp(data, "FORM", 4) != 0) {
        return false;
    }
    size_t pos = 8;
    while (pos + 8 <= size) {
        size_t clen = rd32(data + pos + 4);
        if (clen > size - pos - 8) {
            return false;
        }
        if (memcmp(data + pos, name, 4) == 0) {
            *off = pos + 8;
            *len = clen;
            return true;
        }
        pos += 8 + clen;
    }
    return false;
}

// File offsets of the operand word of every call to the built-in function `fname`, read from the FUNC chunk
// (each function lists where it is first referenced; every reference holds the offset of the next one).
// Returns false if the file has no readable FUNC chunk; an unreferenced function is not an error.
static bool findCallOperands(const unsigned char *data, size_t size, const char *fname, std::vector<size_t> &out) {
    size_t funcOff = 0, funcLen = 0;
    if (!findChunk(data, size, "FUNC", &funcOff, &funcLen) || funcLen < 4) {
        return false;
    }
    size_t nlen = strlen(fname);
    uint32_t count = rd32(data + funcOff);
    for (uint32_t i = 0; i < count; ++i) {
        size_t e = funcOff + 4 + 12 * (size_t)i;
        if (e + 12 > funcOff + funcLen) {
            break;
        }
        size_t nameOff = rd32(data + e);
        uint32_t occ = rd32(data + e + 4);
        size_t a = rd32(data + e + 8);
        if (nameOff + nlen + 1 > size || memcmp(data + nameOff, fname, nlen + 1) != 0) {
            continue;
        }
        for (uint32_t k = 0; k < occ && out.size() < 4096; ++k) {
            if (a + 4 > size) {
                break;
            }
            out.push_back(a);
            a += rd32(data + a) & 0x07FFFFFFu;
        }
        break;
    }
    return true;
}

// The compiled form of
//     switch (os_type) { case os_windows: ... case os_ps4: ... case os_ps5: ... case os_macosx: game_change(...); }
// is four groups (dup, pushi <os>, cmp ==, bt <case>) followed by one unconditional branch (the default).
// The launcher and every chapter use it to start another game, and it does nothing on any other OS, which is
// why those menus did nothing on iOS. For each such switch whose macOS case really calls game_change, the
// default branch is redirected to the macOS case, so iOS takes the macOS path. Only that one branch offset changes.
struct OsSwitchFix {
    size_t offset;       // file offset of the default branch word to change
    uint32_t oldWord;    // ... and its current / new value
    uint32_t newWord;
    size_t ctxOffset;    // start of the 17-word switch, and its words: used to recognise the same code in memory
    uint32_t ctx[17];
};

// Returns the number of fixes needed (>0), 0 if there is nothing to do, -1 if this is not a usable data file.
static int findGameChangeSwitchFixes(const unsigned char *data, size_t size, std::vector<OsSwitchFix> &fixes, char *why, size_t whySize) {
    static const uint32_t kDup = 0x86050000u;
    static const uint32_t kCmpEq = 0x15520300u;
    why[0] = '\0';
    fixes.clear();
    size_t codeOff = 0, codeLen = 0;
    std::vector<size_t> calls;
    if (!findChunk(data, size, "CODE", &codeOff, &codeLen) || !findCallOperands(data, size, "game_change", calls)) {
        snprintf(why, whySize, "not a readable GameMaker data file");
        return -1;
    }
    const size_t end = codeOff + codeLen;
    int matches = 0, leading = 0, already = 0;
    for (size_t i = codeOff; i + 17 * 4 <= end; i += 4) {
        if (rd32(data + i) != kDup) {
            continue;
        }
        int seen = 0;
        int macGroup = -1;
        bool ok = true;
        for (int c = 0; c < 4 && ok; ++c) {
            const unsigned char *w = data + i + 16 * (size_t)c;
            uint32_t k = rd32(w + 4);
            ok = rd32(w) == kDup && (k & 0xFFFF0000u) == 0x840F0000u && rd32(w + 8) == kCmpEq && (rd32(w + 12) >> 24) == 0xB7;
            if (!ok) {
                break;
            }
            switch (k & 0xFFFFu) {  // os_windows, os_macosx, os_ps4, os_ps5, each exactly once
                case 0: seen |= 1; break;
                case 1: seen |= 2; macGroup = c; break;
                case 14: seen |= 4; break;
                case 22: seen |= 8; break;
                default: ok = false; break;
            }
        }
        if (!ok || seen != 15 || (rd32(data + i + 64) >> 24) != 0xB6) {
            continue;
        }
        matches++;
        const size_t btAt = i + 16 * (size_t)macGroup + 12;
        const long long macTarget = (long long)btAt + 4LL * signed23(rd32(data + btAt));
        if (macTarget < (long long)codeOff || macTarget + 4 > (long long)end) {
            continue;
        }
        const size_t bAt = i + 64;
        const uint32_t bRaw = rd32(data + bAt);
        // The macOS case ends where the next case starts, or at the switch's end label (the default branch's
        // original target), whichever comes first. Only calls inside that range count.
        long long macEnd = macTarget + 4 * 60;
        for (int c = 0; c < 5; ++c) {
            long long target = c < 4 ? (long long)(i + 16 * (size_t)c + 12) + 4LL * signed23(rd32(data + i + 16 * (size_t)c + 12))
                                     : (long long)bAt + 4LL * signed23(bRaw);
            if (target > macTarget && target < macEnd) {
                macEnd = target;
            }
        }
        bool callsIt = false;  // does the macOS case contain a call to game_change?
        for (size_t a : calls) {
            if (a >= 4 && (long long)(a - 4) >= macTarget && (long long)(a - 4) < macEnd) {
                callsIt = true;
                break;
            }
        }
        if (!callsIt) {
            continue;
        }
        leading++;
        const long long newOff = (macTarget - (long long)bAt) / 4;
        if ((macTarget - (long long)bAt) % 4 != 0 || newOff <= 0 || newOff >= 0x3FFFFF) {
            continue;
        }
        if (signed23(bRaw) == newOff) {
            already++;
            continue;
        }
        OsSwitchFix f;
        f.offset = bAt;
        f.oldWord = bRaw;
        f.newWord = (bRaw & ~0x7FFFFFu) | ((uint32_t)newOff & 0x7FFFFFu);
        f.ctxOffset = i;
        for (int k = 0; k < 17; ++k) {
            f.ctx[k] = rd32(data + i + 4 * (size_t)k);
        }
        fixes.push_back(f);
    }
    snprintf(why, whySize, "%d os_type switches, %d lead to game_change, %d already fixed, %d to fix (game_change is called %zu times)",
             matches, leading, already, (int)fixes.size(), calls.size());
    if (fixes.empty() && already == 0 && !calls.empty()) {
        // Nothing recognised: record the code before the first few calls so the pattern can be adjusted.
        for (size_t n = 0; n < calls.size() && n < 6; ++n) {
            size_t callWord = calls[n] - 4;
            size_t from = callWord >= codeOff + 4 * 40 ? callWord - 4 * 40 : codeOff;
            char dump[1000];
            int pos = snprintf(dump, sizeof(dump), "[wadpatch] call site %zu at 0x%zx, words from 0x%zx:", n, callWord, from);
            for (size_t a = from; a <= callWord && a + 4 <= size && pos < (int)sizeof(dump) - 12; a += 4) {
                pos += snprintf(dump + pos, sizeof(dump) - (size_t)pos, " %08x", rd32(data + a));
            }
            drLog("%s", dump);
        }
    }
    return (int)fixes.size();
}

// Applies the fixes to a copy of the file (or any buffer that is the file). Returns how many were applied.
static int applySwitchFixes(unsigned char *buf, size_t size, const std::vector<OsSwitchFix> &fixes) {
    int applied = 0;
    for (size_t i = 0; i < fixes.size(); ++i) {
        if (fixes[i].offset + 4 <= size && rd32(buf + fixes[i].offset) == fixes[i].oldWord) {
            memcpy(buf + fixes[i].offset, &fixes[i].newWord, 4);
            applied++;
        }
    }
    return applied;
}

enum { WAD_MISMATCH = 0, WAD_NEEDS_PATCH = 1, WAD_ALREADY = 2 };

// Decides, from the 17 words found in memory where the switch should be, whether it is the same code as in the file.
static int classifyWadWords(const uint32_t *memWords, const OsSwitchFix &fix) {
    for (int k = 0; k < 16; ++k) {
        if (memWords[k] != fix.ctx[k]) {
            return WAD_MISMATCH;
        }
    }
    if (memWords[16] == fix.oldWord) {
        return WAD_NEEDS_PATCH;
    }
    return memWords[16] == fix.newWord ? WAD_ALREADY : WAD_MISMATCH;
}

enum { INTENT_READ = 0, INTENT_WRITE = 1 };

// Maps a path the runner (or a system library) asked for onto the game/ and saves/ folders.
//   write: always saves/<name>
//   read : saves/<name>, then the selected chapter folder, then game/<name>
// Returns false (use the original path) for anything else.
static bool redirectPath(const char *in, int intent, char *out, size_t outSize) {
    if (!gPathsReady.load(std::memory_order_acquire) || in == NULL || in[0] == '\0') {
        return false;
    }
    char norm[PATH_MAX];
    if (!normalizePath(in, norm, sizeof(norm))) {
        return false;
    }
    const char *rel = NULL;
    if (norm[0] == '/') {
        for (int i = 0; i < gBundlePrefixCount && rel == NULL; ++i) {
            size_t n = strlen(gBundlePrefix[i]);
            if (strncmp(norm, gBundlePrefix[i], n) == 0 && norm[n] == '/') {
                rel = norm + n + 1;
            }
        }
        if (rel == NULL) {  // the runner's save area is Documents/
            size_t dn = strlen(gDocsDir);
            if (strncmp(norm, gDocsDir, dn) == 0 && norm[dn] == '/') {
                rel = norm + dn + 1;
            } else {
                return false;
            }
        }
    } else {
        rel = norm;
    }
    if (strncasecmp(rel, "games/", 6) == 0) {  // the runner's working directory
        rel += 6;
    }
    if (rel[0] == '\0' || rel[0] == '.' || isReservedTopLevel(rel) || strlen(rel) > PATH_MAX - 64) {
        return false;
    }

    const char *shared = stripChapterPrefix(rel);  // the same name without a chapterN_mac/ folder, or NULL

    if (intent == INTENT_WRITE) {
        char cand[PATH_MAX];
        // Everything the game writes goes to saves/<name>, whichever chapter folder was the working directory.
        int n = snprintf(cand, sizeof(cand), "%s/%s", gSavesDir, shared != NULL ? shared : rel);
        if (n <= 0 || (size_t)n >= sizeof(cand) || (size_t)n >= outSize || !ensureParentDirs(cand)) {
            return false;
        }
        memcpy(out, cand, (size_t)n + 1);
        return true;
    }

    if (resolveUnder(gSavesDir, rel, out, outSize)) {
        return true;
    }
    if (gLauncherPatchPath[0] != '\0' && gChapterDir[0] == '\0' && strcasecmp(rel, "game.ios") == 0 &&
        strlen(gLauncherPatchPath) < outSize) {
        memcpy(out, gLauncherPatchPath, strlen(gLauncherPatchPath) + 1);  // the launcher, with the OS switch fixed
        return true;
    }
    if (gChapterDir[0] != '\0' && resolveUnder(gChapterDir, rel, out, outSize)) {
        return true;
    }
    if (resolveUnder(gGameDir, rel, out, outSize)) {
        return true;
    }
    if (shared != NULL) {  // chapter1_mac/mus/x.ogg etc.: shared files live outside the chapter folder
        if (resolveUnder(gSavesDir, shared, out, outSize) || resolveUnder(gGameDir, shared, out, outSize)) {
            return true;
        }
        rel = shared;
    }
    // Tolerate the two most common Files-app copy mistakes for music.
    if (strncasecmp(rel, "mus/", 4) == 0 && rel[4] != '\0') {
        char alt[PATH_MAX];
        snprintf(alt, sizeof(alt), "mus/%s", rel);  // game/mus/mus/<file>
        if (resolveUnder(gGameDir, alt, out, outSize)) {
            return true;
        }
        if (resolveUnder(gGameDir, rel + 4, out, outSize)) {  // game/<file>
            return true;
        }
    }
    return false;
}

// True for relative paths, bundle paths and Documents paths (used to decide what to log).
static bool isGamePath(const char *in) {
    if (in == NULL || in[0] == '\0') {
        return false;
    }
    if (in[0] != '/') {
        return true;
    }
    for (int i = 0; i < gBundlePrefixCount; ++i) {
        size_t n = strlen(gBundlePrefix[i]);
        if (strncmp(in, gBundlePrefix[i], n) == 0 && (in[n] == '/' || in[n] == '\0')) {
            return true;
        }
    }
    size_t dn = strlen(gDocsDir);
    return dn > 0 && strncmp(in, gDocsDir, dn) == 0 && in[dn] == '/' && strstr(in + dn, "/arch_") == NULL;
}

// Is there a playable chapterN_mac/game.ios inside game/ ?
static bool chapterAvailable(int n) {
    char rel[64];
    char out[PATH_MAX];
    snprintf(rel, sizeof(rel), "chapter%d_mac/game.ios", n);
    return resolveUnder(gGameDir, rel, out, sizeof(out));
}

// n <= 0 selects the launcher (game/game.ios itself).
static void selectChapterDir(int n) {
    gChapterDir[0] = '\0';
    if (n <= 0) {
        return;
    }
    char rel[64];
    char out[PATH_MAX];
    snprintf(rel, sizeof(rel), "chapter%d_mac", n);
    if (resolveUnder(gGameDir, rel, out, sizeof(out))) {
        memcpy(gChapterDir, out, strlen(out) + 1);
    }
}

static bool isSaveName(const char *n) {
    size_t l = strlen(n);
    bool ini = l > 4 && strcasecmp(n + l - 4, ".ini") == 0;
    return strncasecmp(n, "filech", 6) == 0 || strcasecmp(n, "true_config.ini") == 0 || strcasecmp(n, "dr.ini") == 0 ||
           (ini && (strncasecmp(n, "config", 6) == 0 || strncasecmp(n, "keyconfig", 9) == 0)) ||
           strcasecmp(n, "steam_autocloud.vdf") == 0 || strcasecmp(n, "debug_save") == 0 ||
           strcasecmp(n, "hiscore.dat") == 0;
}

// One-time move of an old flat Documents/ (game.ios, mus/, chapterN_mac/ ... next to the
// save files) into game/ and saves/. Only uses rename(): nothing is copied or deleted.
// Does nothing once Documents/game exists.
static void migrateLegacyLayout(void) {
    char p[PATH_MAX];
    struct stat st;
    snprintf(p, sizeof(p), "%s/game", gDocsDir);
    if (orig_stat(p, &st) == 0) {
        return;
    }
    static const char *const kMarkers[] = {"game.ios", "mus", "chapter1_mac"};
    bool legacy = false;
    for (size_t i = 0; i < sizeof(kMarkers) / sizeof(kMarkers[0]) && !legacy; ++i) {
        snprintf(p, sizeof(p), "%s/%s", gDocsDir, kMarkers[i]);
        legacy = (orig_stat(p, &st) == 0);
    }
    if (!legacy) {
        return;
    }
    mkdir(gGameDir, 0755);
    mkdir(gSavesDir, 0755);
    std::vector<std::string> names;
    DIR *d = opendir(gDocsDir);
    if (d == NULL) {
        return;
    }
    struct dirent *e;
    while ((e = readdir(d)) != NULL) {
        const char *n = e->d_name;
        if (n[0] == '.' || strcasecmp(n, "game") == 0 || strcasecmp(n, "saves") == 0 || strncasecmp(n, "arch_", 5) == 0) {
            continue;
        }
        names.push_back(n);
    }
    closedir(d);
    for (size_t i = 0; i < names.size(); ++i) {
        char from[PATH_MAX];
        char to[PATH_MAX];
        const char *destDir = isSaveName(names[i].c_str()) ? gSavesDir : gGameDir;
        int n1 = snprintf(from, sizeof(from), "%s/%s", gDocsDir, names[i].c_str());
        int n2 = snprintf(to, sizeof(to), "%s/%s", destDir, names[i].c_str());
        if (n1 <= 0 || n2 <= 0 || (size_t)n1 >= sizeof(from) || (size_t)n2 >= sizeof(to)) {
            drLog("[migrate] skipped %s (path too long)", names[i].c_str());
            continue;
        }
        int r = rename(from, to);
        drLog("[migrate] %s -> %s/ (%s)", names[i].c_str(), destDir == gSavesDir ? "saves" : "game", r == 0 ? "ok" : "FAILED");
    }
}

// Moves save-like files that ended up in game/ (e.g. from an earlier migration) into saves/.
// Never overwrites: a file that already exists in saves/ stays where it is.
static void tidySaveFiles(void) {
    std::vector<std::string> names;
    DIR *d = opendir(gGameDir);
    if (d == NULL) {
        return;
    }
    struct dirent *e;
    while ((e = readdir(d)) != NULL) {
        if (e->d_name[0] != '.' && isSaveName(e->d_name)) {
            names.push_back(e->d_name);
        }
    }
    closedir(d);
    for (size_t i = 0; i < names.size(); ++i) {
        char from[PATH_MAX];
        char to[PATH_MAX];
        struct stat st;
        int n1 = snprintf(from, sizeof(from), "%s/%s", gGameDir, names[i].c_str());
        int n2 = snprintf(to, sizeof(to), "%s/%s", gSavesDir, names[i].c_str());
        if (n1 <= 0 || n2 <= 0 || (size_t)n1 >= sizeof(from) || (size_t)n2 >= sizeof(to) || orig_stat(to, &st) == 0) {
            continue;
        }
        int r = rename(from, to);
        drLog("[tidy] game/%s -> saves/ (%s)", names[i].c_str(), r == 0 ? "ok" : "FAILED");
    }
}

// game_change("<dir>", "<exe>"): the chapter number if either argument names a chapterN folder
// (single digit), otherwise 0, which means the launcher.
static int chapterFromGameChangeArgs(const char *a0, const char *a1) {
    const char *args[2] = {a0, a1};
    for (int k = 0; k < 2; ++k) {
        const char *p = args[k];
        while (p != NULL && (p = strcasestr(p, "chapter")) != NULL) {
            p += 7;
            if (p[0] >= '1' && p[0] <= '9' && (p[1] < '0' || p[1] > '9')) {
                return p[0] - '0';
            }
        }
    }
    return 0;
}

// ---- END PURE PATH LOGIC ----

static bool audioRelated(const char *p) {
    return p != NULL && (strcasestr(p, "/mus/") != NULL || strncasecmp(p, "mus/", 4) == 0 ||
                         strcasestr(p, ".ogg") != NULL || strcasestr(p, "audiogroup") != NULL);
}

static bool dataRelated(const char *p) {
    return p != NULL && (strcasestr(p, ".ios") != NULL || strcasestr(p, ".dat") != NULL ||
                         strcasestr(p, ".droid") != NULL || strcasestr(p, ".win") != NULL ||
                         strcasestr(p, "chapter") != NULL);
}

static std::atomic<bool> gAwaitingReload{false};  // set while waiting for the runner to reload game.ios

static bool endsWithNoCase(const char *s, const char *suffix) {
    size_t ls = strlen(s), lx = strlen(suffix);
    return ls >= lx && strcasecmp(s + ls - lx, suffix) == 0;
}

static std::atomic<int> gMissAnyLog{0};
static std::atomic<int> gDataLog{0};

// Called after the real call. `err` is errno captured right after it.
static void traceFileOp(const char *op, const char *in, const char *redirected, bool failed, int err) {
    if (in != NULL && gAwaitingReload.load() && endsWithNoCase(in, ".ios")) {
        gAwaitingReload.store(false);
        drLog("[gamechange] the runner is loading game data again: %s", in);
    }
    if (redirected != NULL) {
        if (gRedirectLog.fetch_add(1) < 250) {
            drLog("[redirect] %s %s -> %s (%s errno=%d)", op, in, redirected, failed ? "FAILED" : "ok", failed ? err : 0);
        }
    } else if (failed) {
        if (audioRelated(in)) {
            if (gMissLog.fetch_add(1) < 200) {
                drLog("[MISS] %s %s (errno=%d)", op, in, err);
            }
        } else if (isGamePath(in) && gMissAnyLog.fetch_add(1) < 300) {
            drLog("[MISS-any] %s %s (errno=%d)", op, in, err);
        }
    } else if (audioRelated(in)) {
        if (gOkLog.fetch_add(1) < 60) {
            drLog("[ok] %s %s", op, in);
        }
    } else if (dataRelated(in) && gDataLog.fetch_add(1) < 150) {
        drLog("[data] %s %s", op, in);
    }
}

static std::atomic<uint64_t> gHookCalls{0};
static std::atomic<uint64_t> gHookNs{0};
static std::atomic<uint64_t> gHookMaxNs{0};

// redirectPath() with timing, so the log can show whether file redirection costs any frame time.
static bool timedRedirect(const char *in, int intent, char *out, size_t outSize) {
    uint64_t t0 = nowNs();
    bool r = redirectPath(in, intent, out, outSize);
    uint64_t dt = nowNs() - t0;
    gHookCalls.fetch_add(1, std::memory_order_relaxed);
    gHookNs.fetch_add(dt, std::memory_order_relaxed);
    uint64_t prev = gHookMaxNs.load(std::memory_order_relaxed);
    while (dt > prev && !gHookMaxNs.compare_exchange_weak(prev, dt, std::memory_order_relaxed)) {
    }
    return r;
}

static int hooked_open(const char *path, int oflag, ...) {
    mode_t mode = 0;
    if (oflag & O_CREAT) {
        va_list ap;
        va_start(ap, oflag);
        mode = (mode_t)va_arg(ap, int);
        va_end(ap);
    }
    char buf[PATH_MAX];
    int intent = (oflag & (O_WRONLY | O_RDWR | O_CREAT | O_TRUNC | O_APPEND)) ? INTENT_WRITE : INTENT_READ;
    bool did = timedRedirect(path, intent, buf, sizeof(buf));
    const char *target = did ? buf : path;
    int fd = (oflag & O_CREAT) ? orig_open(target, oflag, mode) : orig_open(target, oflag);
    int e = errno;
    traceFileOp("open", path, did ? buf : NULL, fd < 0, e);
    errno = e;
    return fd;
}

static FILE *hooked_fopen(const char *__restrict path, const char *__restrict mode) {
    char buf[PATH_MAX];
    int intent = (mode != NULL && (strchr(mode, 'w') != NULL || strchr(mode, 'a') != NULL || strchr(mode, '+') != NULL))
                     ? INTENT_WRITE
                     : INTENT_READ;
    bool did = timedRedirect(path, intent, buf, sizeof(buf));
    FILE *f = orig_fopen(did ? buf : path, mode);
    int e = errno;
    traceFileOp("fopen", path, did ? buf : NULL, f == NULL, e);
    errno = e;
    return f;
}

static int hooked_stat(const char *__restrict path, struct stat *__restrict st) {
    char buf[PATH_MAX];
    bool did = timedRedirect(path, INTENT_READ, buf, sizeof(buf));
    int r = orig_stat(did ? buf : path, st);
    int e = errno;
    traceFileOp("stat", path, did ? buf : NULL, r != 0, e);
    errno = e;
    return r;
}

static int hooked_lstat(const char *__restrict path, struct stat *__restrict st) {
    char buf[PATH_MAX];
    bool did = timedRedirect(path, INTENT_READ, buf, sizeof(buf));
    int r = orig_lstat(did ? buf : path, st);
    int e = errno;
    traceFileOp("lstat", path, did ? buf : NULL, r != 0, e);
    errno = e;
    return r;
}

static int hooked_access(const char *path, int amode) {
    char buf[PATH_MAX];
    bool did = timedRedirect(path, INTENT_READ, buf, sizeof(buf));
    int r = orig_access(did ? buf : path, amode);
    int e = errno;
    traceFileOp("access", path, did ? buf : NULL, r != 0, e);
    errno = e;
    return r;
}

// dyld interposing: redirects calls made from system libraries (Foundation, libc's
// fopen -> open, AudioToolbox, ...). dyld never interposes the image that contains
// the table, so the runner's own direct calls are covered by the GOT rebinding below.
typedef struct {
    const void *replacement;
    const void *replacee;
} InterposeEntry;

#define DR_INTERPOSE(name)                                                             \
    __attribute__((used)) static const InterposeEntry kInterpose_##name                \
        __attribute__((section("__DATA,__interpose"))) = {(const void *)&hooked_##name, \
                                                          (const void *)&::name}

DR_INTERPOSE(open);
DR_INTERPOSE(fopen);
DR_INTERPOSE(stat);
DR_INTERPOSE(lstat);
DR_INTERPOSE(access);

// ============================================================================
// Main-image symbol rebinding.
// Adapted from facebook/fishhook (BSD 3-Clause), static + single-image.
//
// Copyright (c) 2013, Facebook, Inc.  All rights reserved.
// Redistribution and use in source and binary forms, with or without modification,
// are permitted provided that the following conditions are met:
//   * Redistributions of source code must retain the above copyright notice, this
//     list of conditions and the following disclaimer.
//   * Redistributions in binary form must reproduce the above copyright notice,
//     this list of conditions and the following disclaimer in the documentation
//     and/or other materials provided with the distribution.
//   * Neither the name Facebook nor the names of its contributors may be used to
//     endorse or promote products derived from this software without specific
//     prior written permission.
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
// ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
// WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
// IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT,
// INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING,
// BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
// DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF
// LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE
// OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF
// ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
// ============================================================================

struct DrRebinding {
    const char *name;
    void *replacement;
};

typedef struct mach_header_64 dr_mach_header_t;
typedef struct segment_command_64 dr_segment_command_t;
typedef struct section_64 dr_section_t;
typedef struct nlist_64 dr_nlist_t;

static int drRebindSection(const DrRebinding *rebs, size_t nel, dr_section_t *section, intptr_t slide,
                           dr_nlist_t *symtab, char *strtab, uint32_t *indirect_symtab) {
    int count = 0;
    uint32_t *indirect_symbol_indices = indirect_symtab + section->reserved1;
    void **indirect_symbol_bindings = (void **)((uintptr_t)slide + section->addr);

    for (uint i = 0; i < section->size / sizeof(void *); i++) {
        uint32_t symtab_index = indirect_symbol_indices[i];
        if (symtab_index == INDIRECT_SYMBOL_ABS || symtab_index == INDIRECT_SYMBOL_LOCAL ||
            symtab_index == (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS)) {
            continue;
        }
        uint32_t strtab_offset = symtab[symtab_index].n_un.n_strx;
        char *symbol_name = strtab + strtab_offset;
        bool symbol_name_longer_than_1 = symbol_name[0] && symbol_name[1];
        if (!symbol_name_longer_than_1) {
            continue;
        }
        for (size_t j = 0; j < nel; j++) {
            if (strcmp(&symbol_name[1], rebs[j].name) == 0) {
                kern_return_t err = vm_protect(mach_task_self(), (uintptr_t)indirect_symbol_bindings, section->size, 0,
                                               VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY);
                if (err == KERN_SUCCESS) {
                    indirect_symbol_bindings[i] = rebs[j].replacement;
                    count++;
                }
                break;
            }
        }
    }
    return count;
}

static int drRebindImage(const struct mach_header *header, intptr_t slide, const DrRebinding *rebs, size_t nel) {
    Dl_info info;
    if (dladdr(header, &info) == 0) {
        return 0;
    }

    dr_segment_command_t *cur_seg_cmd = NULL;
    dr_segment_command_t *linkedit_segment = NULL;
    struct symtab_command *symtab_cmd = NULL;
    struct dysymtab_command *dysymtab_cmd = NULL;

    uintptr_t cur = (uintptr_t)header + sizeof(dr_mach_header_t);
    for (uint i = 0; i < header->ncmds; i++, cur += cur_seg_cmd->cmdsize) {
        cur_seg_cmd = (dr_segment_command_t *)cur;
        if (cur_seg_cmd->cmd == LC_SEGMENT_64) {
            if (strcmp(cur_seg_cmd->segname, SEG_LINKEDIT) == 0) {
                linkedit_segment = cur_seg_cmd;
            }
        } else if (cur_seg_cmd->cmd == LC_SYMTAB) {
            symtab_cmd = (struct symtab_command *)cur_seg_cmd;
        } else if (cur_seg_cmd->cmd == LC_DYSYMTAB) {
            dysymtab_cmd = (struct dysymtab_command *)cur_seg_cmd;
        }
    }
    if (!symtab_cmd || !dysymtab_cmd || !linkedit_segment || !dysymtab_cmd->nindirectsyms) {
        return 0;
    }

    uintptr_t linkedit_base = (uintptr_t)slide + linkedit_segment->vmaddr - linkedit_segment->fileoff;
    dr_nlist_t *symtab = (dr_nlist_t *)(linkedit_base + symtab_cmd->symoff);
    char *strtab = (char *)(linkedit_base + symtab_cmd->stroff);
    uint32_t *indirect_symtab = (uint32_t *)(linkedit_base + dysymtab_cmd->indirectsymoff);

    int total = 0;
    cur = (uintptr_t)header + sizeof(dr_mach_header_t);
    for (uint i = 0; i < header->ncmds; i++, cur += cur_seg_cmd->cmdsize) {
        cur_seg_cmd = (dr_segment_command_t *)cur;
        if (cur_seg_cmd->cmd == LC_SEGMENT_64) {
            if (strcmp(cur_seg_cmd->segname, SEG_DATA) != 0 && strcmp(cur_seg_cmd->segname, "__DATA_CONST") != 0) {
                continue;
            }
            for (uint j = 0; j < cur_seg_cmd->nsects; j++) {
                dr_section_t *sect = (dr_section_t *)(cur + sizeof(dr_segment_command_t)) + j;
                uint32_t type = sect->flags & SECTION_TYPE;
                if (type == S_LAZY_SYMBOL_POINTERS || type == S_NON_LAZY_SYMBOL_POINTERS) {
                    total += drRebindSection(rebs, nel, sect, slide, symtab, strtab, indirect_symtab);
                }
            }
        }
    }
    return total;
}

static void installMainImageRebinds(void) {
    const DrRebinding rebs[] = {
        {"open", (void *)&hooked_open},   {"fopen", (void *)&hooked_fopen}, {"stat", (void *)&hooked_stat},
        {"lstat", (void *)&hooked_lstat}, {"access", (void *)&hooked_access},
    };
    // Image 0 is always the main executable (where the runner static library lives).
    int n = drRebindImage(_dyld_get_image_header(0), _dyld_get_image_vmaddr_slide(0), rebs,
                          sizeof(rebs) / sizeof(rebs[0]));
    drLog("[setup] main-image GOT slots rebound: %d", n);
}

#define DR_FIX_ORIG(fn)                                                                      \
    do {                                                                                     \
        if ((void *)orig_##fn == (void *)hooked_##fn) {                                      \
            void *p = dlsym(RTLD_NEXT, #fn);                                                 \
            if (p != NULL && p != (void *)hooked_##fn) {                                     \
                orig_##fn = (decltype(orig_##fn))p;                                          \
            } else {                                                                         \
                drLog("[setup] WARNING: cannot resolve the real " #fn);                      \
            }                                                                                \
        }                                                                                    \
    } while (0)

// ============================================================================
// Sandbox setup
// ============================================================================

// Set when an (empty) file named Documents/arch_gamepad_mode exists: keyboard keys then
// drive a virtual gamepad instead of injecting real keyboard events.
static bool gGamepadMode = false;
// Empty marker files in Documents/ (all optional):
//   arch_gamechange_off        do not take over game_change() at all
//   arch_gamechange_inprocess  EXPERIMENT: on game_change(), also ask the runner to game_restart() and see if it reloads
//   arch_launcher_patch_off    do not patch the launcher's OS switch (see findGameChangeSwitchFixes)
static bool gGameChangeOff = false;
static bool gGameChangeInProcess = false;
static bool gLauncherPatchOff = false;
// arch_keyboard_compat: never use the own keyboard backend (keep the runner's pressed/released events).
static bool gKeyboardCompat = false;
// Set when the previous run began tracing but never finished (it crashed): tracing is then skipped.
static bool gSkipTrace = false;

static void logListing(const char *label, const char *dir, int maxEntries) {
    DIR *d = opendir(dir);
    if (d == NULL) {
        drLog("[layout] %s: cannot open %s (errno=%d)", label, dir, errno);
        return;
    }
    int total = 0, shown = 0;
    struct dirent *e;
    while ((e = readdir(d)) != NULL) {
        if (e->d_name[0] == '.') {
            continue;
        }
        total++;
        if (shown < maxEntries) {
            char p[PATH_MAX];
            struct stat st;
            snprintf(p, sizeof(p), "%s/%s", dir, e->d_name);
            if (orig_stat(p, &st) == 0 && S_ISDIR(st.st_mode)) {
                drLog("[layout]   %s/  (dir)", e->d_name);
            } else {
                drLog("[layout]   %s  (%lld bytes)", e->d_name, (long long)st.st_size);
            }
            shown++;
        }
    }
    closedir(d);
    drLog("[layout] %s: %d entries%s", label, total, total > shown ? " (list truncated)" : "");
}

static void logLayoutInventory(void) {
    char p[PATH_MAX];
    struct stat st;
    const char *base = gChapterDir[0] != '\0' ? gChapterDir : gGameDir;
    snprintf(p, sizeof(p), "%s/game.ios", base);
    if (orig_stat(p, &st) == 0) {
        drLog("[setup] active game data: %s (%lld bytes)", p, (long long)st.st_size);
    } else {
        drLog("[setup] WARNING: no game.ios in %s", base);
    }
    snprintf(p, sizeof(p), "%s/mus", gGameDir);
    logListing("game/mus", p, 0);
    for (int n = 1; n <= 9; ++n) {
        if (chapterAvailable(n)) {
            drLog("[setup] chapter %d available", n);
        }
    }
    logListing("Documents", gDocsDir, 20);
    logListing("Documents/game", gGameDir, 40);
    logListing("Documents/saves", gSavesDir, 40);
}

// Selected chapter (0 = launcher), stored in saves/.arch_chapter. -1 if never chosen.
static int readChapterChoice(void) {
    char p[PATH_MAX];
    snprintf(p, sizeof(p), "%s/.arch_chapter", gSavesDir);
    int fd = orig_open(p, O_RDONLY);
    if (fd < 0) {
        return -1;
    }
    char c = 0;
    ssize_t r = read(fd, &c, 1);
    close(fd);
    return (r == 1 && c >= '0' && c <= '9') ? c - '0' : -1;
}

static bool writeChapterChoice(int n) {
    char p[PATH_MAX];
    snprintf(p, sizeof(p), "%s/.arch_chapter", gSavesDir);
    int fd = orig_open(p, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        return false;
    }
    char c = (char)('0' + (n < 0 || n > 9 ? 0 : n));
    ssize_t w = write(fd, &c, 1);
    close(fd);
    return w == 1;
}

// Builds (once per game.ios version) a copy of the launcher with the OS switch fixed, in the app's
// caches folder. The original in game/ is never modified; redirectPath() serves the copy instead.
static void prepareLauncherPatch(const char *cacheDir) {
    gLauncherPatchPath[0] = '\0';
    char src[PATH_MAX];
    struct stat st;
    if (!resolveUnder(gGameDir, "game.ios", src, sizeof(src)) || orig_stat(src, &st) != 0 || st.st_size < 1024 ||
        st.st_size > 64 * 1024 * 1024) {
        drLog("[patch] no launcher game.ios to patch in game/");
        return;
    }
    char dst[PATH_MAX];
    int n = snprintf(dst, sizeof(dst), "%s/arch_launcher_%lld_%lld.ios", cacheDir, (long long)st.st_size, (long long)st.st_mtime);
    if (n <= 0 || (size_t)n >= sizeof(dst)) {
        return;
    }
    struct stat st2;
    if (orig_stat(dst, &st2) == 0 && st2.st_size == st.st_size) {
        memcpy(gLauncherPatchPath, dst, strlen(dst) + 1);
        drLog("[patch] launcher patch ready: %s", dst);
        return;
    }
    std::vector<unsigned char> buf((size_t)st.st_size);
    int fd = orig_open(src, O_RDONLY);
    size_t got = 0;
    while (fd >= 0 && got < buf.size()) {
        ssize_t r = read(fd, buf.data() + got, buf.size() - got);
        if (r <= 0) {
            break;
        }
        got += (size_t)r;
    }
    if (fd >= 0) {
        close(fd);
    }
    if (got != buf.size()) {
        drLog("[patch] could not read %s", src);
        return;
    }
    char why[400];
    std::vector<OsSwitchFix> fixes;
    int rc = findGameChangeSwitchFixes(buf.data(), buf.size(), fixes, why, sizeof(why));
    drLog("[patch] launcher: %s", why);
    if (rc <= 0 || applySwitchFixes(buf.data(), buf.size(), fixes) != rc) {
        return;
    }
    char tmp[PATH_MAX];
    snprintf(tmp, sizeof(tmp), "%s.tmp", dst);
    int wfd = orig_open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    size_t done = 0;
    while (wfd >= 0 && done < buf.size()) {
        ssize_t w = write(wfd, buf.data() + done, buf.size() - done);
        if (w <= 0) {
            break;
        }
        done += (size_t)w;
    }
    if (wfd >= 0) {
        close(wfd);
    }
    if (done != buf.size() || rename(tmp, dst) != 0) {
        unlink(tmp);
        drLog("[patch] could not write the patched launcher");
        return;
    }
    DIR *d = opendir(cacheDir);  // drop copies made for older versions of game.ios
    if (d != NULL) {
        struct dirent *e;
        while ((e = readdir(d)) != NULL) {
            if (strncmp(e->d_name, "arch_launcher_", 14) == 0 && strstr(dst, e->d_name) == NULL) {
                char old[PATH_MAX];
                snprintf(old, sizeof(old), "%s/%s", cacheDir, e->d_name);
                unlink(old);
            }
        }
        closedir(d);
    }
    memcpy(gLauncherPatchPath, dst, strlen(dst) + 1);
    drLog("[patch] wrote %s", dst);
}

// ---- fixing the data of a loaded chapter in memory --------------------------------------------------------
// Chapters are ~150 MB, too big to copy. Instead the file is scanned (memory-mapped, only the code is read) and,
// once the runner has the same data in memory (g_pWADBaseAddress), the one branch word is changed there.
// Memory is read and written through the kernel's checked calls, so a wrong pointer cannot crash the app.

static bool safeRead(uintptr_t addr, void *out, size_t n) {
    vm_size_t got = 0;
    kern_return_t kr = vm_read_overwrite(mach_task_self(), (vm_address_t)addr, (vm_size_t)n, (vm_address_t)out, &got);
    return kr == KERN_SUCCESS && got == n;
}

static bool safeWrite32(uintptr_t addr, uint32_t value) {
    kern_return_t kr = vm_write(mach_task_self(), (vm_address_t)addr, (vm_offset_t)&value, (mach_msg_type_number_t)sizeof(value));
    if (kr != KERN_SUCCESS) {
        vm_address_t page = (vm_address_t)addr & ~((vm_address_t)getpagesize() - 1);
        if (vm_protect(mach_task_self(), page, (vm_size_t)getpagesize(), FALSE, VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY) != KERN_SUCCESS) {
            return false;
        }
        *(volatile uint32_t *)addr = value;
    }
    uint32_t back = 0;
    return safeRead(addr, &back, sizeof(back)) && back == value;
}

static void startWadPatch(const char *gamePath) {
    std::string path = gamePath;
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
        int fd = orig_open(path.c_str(), O_RDONLY);
        struct stat st;
        if (fd < 0 || fstat(fd, &st) != 0 || st.st_size < 1024) {
            if (fd >= 0) {
                close(fd);
            }
            drLog("[wadpatch] cannot read %s", path.c_str());
            return;
        }
        void *map = mmap(NULL, (size_t)st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
        close(fd);
        if (map == MAP_FAILED) {
            drLog("[wadpatch] cannot map %s", path.c_str());
            return;
        }
        uint64_t t0 = nowNs();
        std::vector<OsSwitchFix> fixes;
        char why[400];
        findGameChangeSwitchFixes((const unsigned char *)map, (size_t)st.st_size, fixes, why, sizeof(why));
        munmap(map, (size_t)st.st_size);
        drLog("[wadpatch] scan of %lld MB took %.0f ms: %s", (long long)(st.st_size >> 20), (double)(nowNs() - t0) / 1e6, why);
        std::vector<char> done(fixes.size(), 0);
        size_t remaining = fixes.size();
        for (int attempt = 0; remaining > 0 && attempt < 900; ++attempt) {  // up to 90 s for the runner to finish loading
            usleep(100000);
            uintptr_t base = (uintptr_t)g_pWADBaseAddress;
            uintptr_t end = (uintptr_t)g_pWADEndAddress;
            uint32_t magic = 0;
            if (base == 0 || end <= base || !safeRead(base, &magic, sizeof(magic)) || magic != 0x4D524F46u) {  // "FORM"
                continue;
            }
            for (size_t i = 0; i < fixes.size(); ++i) {
                const OsSwitchFix &f = fixes[i];
                uint32_t words[17];
                if (done[i] || f.ctxOffset + sizeof(words) > end - base || !safeRead(base + f.ctxOffset, words, sizeof(words))) {
                    continue;
                }
                int c = classifyWadWords(words, f);
                if (c == WAD_MISMATCH) {
                    continue;
                }
                bool ok = (c == WAD_ALREADY) || safeWrite32(base + f.offset, f.newWord);
                drLog("[wadpatch] switch at 0x%zx in memory: %s", f.ctxOffset, c == WAD_ALREADY ? "already fixed" : (ok ? "FIXED" : "could not write"));
                done[i] = 1;
                remaining--;
            }
        }
        if (remaining > 0) {
            drLog("[wadpatch] gave up: %zu switch(es) not found in memory", remaining);
        }
    });
}

static void prepareSandboxStorage(void) {
    @autoreleasepool {
        NSArray *docPaths = NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES);
        if (docPaths.count == 0) {
            NSLog(@"[SandboxSetup] ERROR: Could not resolve Documents directory");
            return;
        }
        NSString *docs = docPaths[0];
        if (docs.length == 0 || docs.length >= PATH_MAX - 64) {
            return;
        }
        strlcpy(gDocsDir, [docs fileSystemRepresentation], sizeof(gDocsDir));
        snprintf(gGameDir, sizeof(gGameDir), "%s/game", gDocsDir);
        snprintf(gSavesDir, sizeof(gSavesDir), "%s/saves", gDocsDir);

        NSFileManager *fm = [NSFileManager defaultManager];
        NSError *err = nil;
        if (![fm fileExistsAtPath:docs]) {
            if (![fm createDirectoryAtPath:docs withIntermediateDirectories:YES attributes:nil error:&err]) {
                NSLog(@"[SandboxSetup] Failed to create Documents directory: %@", err);
            }
        }

        // Log file (opened with the real open(); rewritten every launch).
        char logPath[PATH_MAX];
        snprintf(logPath, sizeof(logPath), "%s/arch_log.txt", gDocsDir);
        char prevLogPath[PATH_MAX];
        snprintf(prevLogPath, sizeof(prevLogPath), "%s/arch_log_prev.txt", gDocsDir);
        rename(logPath, prevLogPath);  // keep the previous session's log (fails harmlessly if there is none)
        gLogFd = orig_open(logPath, O_WRONLY | O_CREAT | O_TRUNC | O_APPEND, 0644);

        migrateLegacyLayout();
        mkdir(gGameDir, 0755);
        mkdir(gSavesDir, 0755);
        tidySaveFiles();

        int chapter = readChapterChoice();
        selectChapterDir(chapter);

        char flag[PATH_MAX];
        struct stat st;
        snprintf(flag, sizeof(flag), "%s/arch_gamepad_mode", gDocsDir);
        gGamepadMode = (orig_stat(flag, &st) == 0);
        snprintf(flag, sizeof(flag), "%s/.arch_trace_pending", gSavesDir);
        gSkipTrace = (orig_stat(flag, &st) == 0);
        snprintf(flag, sizeof(flag), "%s/arch_keyboard_compat", gDocsDir);
        gKeyboardCompat = (orig_stat(flag, &st) == 0);
        snprintf(flag, sizeof(flag), "%s/arch_gamechange_off", gDocsDir);
        gGameChangeOff = (orig_stat(flag, &st) == 0);
        snprintf(flag, sizeof(flag), "%s/arch_gamechange_inprocess", gDocsDir);
        gGameChangeInProcess = (orig_stat(flag, &st) == 0);
        snprintf(flag, sizeof(flag), "%s/arch_launcher_patch_off", gDocsDir);
        gLauncherPatchOff = (orig_stat(flag, &st) == 0);

        if (gChapterDir[0] == '\0' && !gLauncherPatchOff) {
            NSArray *cachePaths = NSSearchPathForDirectoriesInDomains(NSCachesDirectory, NSUserDomainMask, YES);
            if (cachePaths.count > 0) {
                NSString *caches = cachePaths[0];
                if (![fm fileExistsAtPath:caches]) {
                    [fm createDirectoryAtPath:caches withIntermediateDirectories:YES attributes:nil error:nil];
                }
                prepareLauncherPatch([caches fileSystemRepresentation]);
            }
        }
        if (gChapterDir[0] != '\0' && !gLauncherPatchOff) {
            char gameIos[PATH_MAX];
            if (resolveUnder(gChapterDir, "game.ios", gameIos, sizeof(gameIos))) {
                startWadPatch(gameIos);
            }
        }
        if (chdir(gGameDir) != 0) {
            NSLog(@"[SandboxSetup] WARNING: chdir to Documents/game failed (errno=%d)", errno);
        }

        NSBundle *mb = [NSBundle mainBundle];
        addBundlePathVariants([[mb bundlePath] fileSystemRepresentation]);
        addBundlePathVariants([[mb resourcePath] fileSystemRepresentation]);

        drLog("[setup] iOS %s", [[[UIDevice currentDevice] systemVersion] UTF8String]);
        drLog("[setup] Documents = %s", gDocsDir);
        for (int i = 0; i < gBundlePrefixCount; ++i) {
            drLog("[setup] bundle prefix %d = %s", i, gBundlePrefix[i]);
        }
        drLog("[setup] selected chapter = %d (%s)", chapter, gChapterDir[0] != '\0' ? gChapterDir : "launcher / game root");
        drLog("[setup] keyboard mode = %s", gGamepadMode ? "virtual gamepad" : (gKeyboardCompat ? "key injection, compatibility mode forced" : "key injection, own backend when the frame counter is usable"));
        drLog("[setup] game_change handling = %s", gGameChangeOff ? "off" : (gGameChangeInProcess ? "experiment: game_restart(), restart prompt as fallback" : "save chapter + restart prompt"));
        logLayoutInventory();

        gPathsReady.store(true, std::memory_order_release);
        NSLog(@"[SandboxSetup] Ready. Documents=%s (see arch_log.txt)", gDocsDir);
    }
}

// ============================================================================
// Magic Keyboard
// ============================================================================

namespace {
constexpr size_t kMaxHidUsage = 256;

struct KeyState {
    bool down = false;
    bool pressedEdge = false;
    bool releasedEdge = false;
};

std::mutex gKeyMutex;
KeyState gKeys[kMaxHidUsage];
}  // namespace

static bool recordKey(long usage, bool isDown) {
    if (usage < 0 || (size_t)usage >= kMaxHidUsage) {
        return false;
    }
    std::lock_guard<std::mutex> lock(gKeyMutex);
    KeyState &s = gKeys[usage];
    bool changed = (s.down != isDown);
    if (isDown) {
        if (!s.down) {
            s.pressedEdge = true;
        }
        s.down = true;
    } else {
        if (s.down) {
            s.releasedEdge = true;
        }
        s.down = false;
    }
    return changed;
}

static void clearAllKeys(void) {
    std::lock_guard<std::mutex> lock(gKeyMutex);
    for (size_t i = 0; i < kMaxHidUsage; ++i) {
        if (gKeys[i].down) {
            gKeys[i].releasedEdge = true;
        }
        gKeys[i].down = false;
    }
}

// ---------------------------------------------------------------------------
// Keyboard -> virtual gamepad.
// The runner already supports GCController gamepads (an Xbox controller works) and
// Deltarune reads them. +[GCController controllerWithExtendedGamepad] (iOS 13+) creates a
// software controller whose inputs can be set directly. While a hardware keyboard is
// attached it is appended to +[GCController controllers] and announced with
// GCControllerDidConnectNotification, so the runner treats it like any other pad.
// Everything is looked up at run time: no link-time dependency on GameController.
// ---------------------------------------------------------------------------

enum VPadInput { VP_UP, VP_DOWN, VP_LEFT, VP_RIGHT, VP_A, VP_B, VP_X, VP_Y, VP_MENU, VP_COUNT };

struct VPadKey {
    long usage;  // USB HID keyboard usage
    int input;   // VPadInput
};
// Edit this table to change the layout.
static const VPadKey kVPadKeys[] = {
    {0x52, VP_UP},    // Up arrow
    {0x51, VP_DOWN},  // Down arrow
    {0x50, VP_LEFT},  // Left arrow
    {0x4F, VP_RIGHT}, // Right arrow
    {0x1D, VP_A},     // Z      -> A (confirm)
    {0x28, VP_A},     // Return -> A (confirm)
    {0x1B, VP_B},     // X      -> B (cancel)
    {0xE1, VP_B},     // Left Shift  -> B (cancel)
    {0xE5, VP_B},     // Right Shift -> B (cancel)
    {0x06, VP_X},     // C      -> X (menu)
    {0xE0, VP_X},     // Left Ctrl   -> X (menu)
    {0xE4, VP_X},     // Right Ctrl  -> X (menu)
    {0x29, VP_MENU},  // Escape -> Menu / Start
};

static int gVPadHeld[VP_COUNT];  // number of mapped keys holding each input (main thread only)
static id gVirtualController = nil;
static bool gVirtualActive = false;
static IMP gOrigControllers = NULL;
static IMP gOrigVendorName = NULL;
static IMP gOrigProductCategory = NULL;

static id gpMember(id obj, const char *name) {
    SEL sel = sel_registerName(name);
    if (obj == nil || ![obj respondsToSelector:sel]) {
        return nil;
    }
    return ((id(*)(id, SEL))objc_msgSend)(obj, sel);
}

static void gpSetButton(id button, float value) {
    if (button != nil) {
        ((void (*)(id, SEL, float))objc_msgSend)(button, sel_registerName("setValue:"), value);
    }
}

static void gpSetPad(id pad, float x, float y) {
    if (pad != nil) {
        ((void (*)(id, SEL, float, float))objc_msgSend)(pad, sel_registerName("setValueForXAxis:yAxis:"), x, y);
    }
}

// Pushes the current key state into the virtual controller.
static void vpadApply(void) {
    id gp = gpMember(gVirtualController, "extendedGamepad");
    if (gp == nil) {
        return;
    }
    float x = (gVPadHeld[VP_RIGHT] > 0 ? 1.0f : 0.0f) - (gVPadHeld[VP_LEFT] > 0 ? 1.0f : 0.0f);
    float y = (gVPadHeld[VP_UP] > 0 ? 1.0f : 0.0f) - (gVPadHeld[VP_DOWN] > 0 ? 1.0f : 0.0f);
    gpSetPad(gpMember(gp, "dpad"), x, y);
    gpSetPad(gpMember(gp, "leftThumbstick"), x, y);
    gpSetButton(gpMember(gp, "buttonA"), gVPadHeld[VP_A] > 0 ? 1.0f : 0.0f);
    gpSetButton(gpMember(gp, "buttonB"), gVPadHeld[VP_B] > 0 ? 1.0f : 0.0f);
    gpSetButton(gpMember(gp, "buttonX"), gVPadHeld[VP_X] > 0 ? 1.0f : 0.0f);
    gpSetButton(gpMember(gp, "buttonY"), gVPadHeld[VP_Y] > 0 ? 1.0f : 0.0f);
    gpSetButton(gpMember(gp, "buttonMenu"), gVPadHeld[VP_MENU] > 0 ? 1.0f : 0.0f);
}

static void gamepadKeyChanged(long usage, bool down) {
    bool mapped = false;
    for (size_t i = 0; i < sizeof(kVPadKeys) / sizeof(kVPadKeys[0]); ++i) {
        if (kVPadKeys[i].usage != usage) {
            continue;
        }
        mapped = true;
        int in = kVPadKeys[i].input;
        if (down) {
            gVPadHeld[in]++;
        } else if (gVPadHeld[in] > 0) {
            gVPadHeld[in]--;
        }
    }
    if (mapped && gVirtualActive) {
        vpadApply();
    }
}

static void gamepadReleaseAll(void) {
    for (int i = 0; i < VP_COUNT; ++i) {
        gVPadHeld[i] = 0;
    }
    if (gVirtualActive) {
        vpadApply();
    }
}

static NSArray *swizzled_controllers(id self, SEL _cmd) {
    NSArray *real = ((NSArray * (*)(id, SEL))gOrigControllers)(self, _cmd);
    id v = gVirtualController;
    if (v == nil || !gVirtualActive || [real containsObject:v]) {
        return real;
    }
    return [real arrayByAddingObject:v];
}

static id swizzled_vendorName(id self, SEL _cmd) {
    if (self == gVirtualController) {
        return @"Keyboard";
    }
    return ((id(*)(id, SEL))gOrigVendorName)(self, _cmd);
}

static id swizzled_productCategory(id self, SEL _cmd) {
    if (self == gVirtualController) {
        return @"Keyboard";
    }
    return ((id(*)(id, SEL))gOrigProductCategory)(self, _cmd);
}

static void activateVirtualGamepad(void) {
    if (gVirtualActive) {
        return;
    }
    Class cls = NSClassFromString(@"GCController");
    SEL make = sel_registerName("controllerWithExtendedGamepad");
    if (cls == Nil || ![cls respondsToSelector:make]) {
        drLog("[vpad] controllerWithExtendedGamepad unavailable");
        return;
    }
    if (gVirtualController == nil) {
        id c = ((id(*)(id, SEL))objc_msgSend)((id)cls, make);
        if (c == nil) {
            drLog("[vpad] could not create the virtual controller");
            return;
        }
        gVirtualController = [c retain];

        Method mc = class_getClassMethod(cls, sel_registerName("controllers"));
        if (mc != NULL && gOrigControllers == NULL) {
            gOrigControllers = method_getImplementation(mc);
            method_setImplementation(mc, (IMP)swizzled_controllers);
        }
        // Some code reads vendorName with strlen/UTF8String; never let it be nil.
        Class vcls = object_getClass(c);
        Method mv = class_getInstanceMethod(vcls, sel_registerName("vendorName"));
        if (mv != NULL && gOrigVendorName == NULL) {
            gOrigVendorName = method_getImplementation(mv);
            method_setImplementation(mv, (IMP)swizzled_vendorName);
        }
        Method mp = class_getInstanceMethod(vcls, sel_registerName("productCategory"));
        if (mp != NULL && gOrigProductCategory == NULL) {
            gOrigProductCategory = method_getImplementation(mp);
            method_setImplementation(mp, (IMP)swizzled_productCategory);
        }
        BOOL snap = ((BOOL(*)(id, SEL))objc_msgSend)(c, sel_registerName("isSnapshot"));
        drLog("[vpad] virtual controller created (isSnapshot=%d, hasExtendedGamepad=%d, +controllers hooked=%d)",
              (int)snap, (int)(gpMember(c, "extendedGamepad") != nil), (int)(gOrigControllers != NULL));
    }
    gVirtualActive = true;
    vpadApply();
    [[NSNotificationCenter defaultCenter] postNotificationName:@"GCControllerDidConnectNotification"
                                                        object:gVirtualController];
    drLog("[vpad] virtual gamepad connected");
}

static void deactivateVirtualGamepad(void) {
    if (!gVirtualActive) {
        return;
    }
    gVirtualActive = false;
    for (int i = 0; i < VP_COUNT; ++i) {
        gVPadHeld[i] = 0;
    }
    vpadApply();
    [[NSNotificationCenter defaultCenter] postNotificationName:@"GCControllerDidDisconnectNotification"
                                                        object:gVirtualController];
    drLog("[vpad] virtual gamepad disconnected");
}

static void runOnMain(void (^block)(void)) {
    if ([NSThread isMainThread]) {
        block();
    } else {
        dispatch_async(dispatch_get_main_queue(), block);
    }
}

// ---------------------------------------------------------------------------
// Real keyboard injection.
// The runner exports the functions behind GML's keyboard_key_press() and
// keyboard_key_release(). Calling them sets the runner's own keyboard state, so
// keyboard_check / keyboard_check_pressed / keyboard_lastkey work for every key.
// Signatures come from the runner's symbol table:
//   F_KeyboardKeyPress(RValue&, CInstance*, CInstance*, int, RValue*)
// ---------------------------------------------------------------------------

struct CInstance;
struct RValue {  // GameMaker runtime value: 16 bytes, kind 0 = real number
    union {
        int v32;
        long long v64;
        double val;
        void *ptr;
    };
    unsigned int flags;
    unsigned int kind;
};
static_assert(sizeof(RValue) == 16, "RValue must be 16 bytes");

void F_KeyboardKeyPress(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void F_KeyboardKeyRelease(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void F_CheckKey(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void F_CheckKeyDirect(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
int YYGetInt32(const RValue *base, int index);
void F_CheckKeyPressed(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void F_CheckKeyReleased(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void F_KeyboardClear(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void IO_Key_Last_Set(int key);
void IO_Key_Current_Set(int key);
void Code_Function_GET_the_function(int index, const char **name, void **routine, int *argc);
void F_Platform_Function_Not_Supported(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void F_Function_Not_Supported(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
extern "C" volatile int g_IOFrameCount;  // the runner's per-step counter (validated at run time)
void F_GameRestart(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
void F_GameChange(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg);
typedef void (*TRoutine)(RValue &, CInstance *, CInstance *, int, RValue *);
void Function_Replace(const char *name, TRoutine routine);
void Code_Function_Find(const char *name, int *index);
const char *YYGetString(const RValue *base, int index);

// ---- BEGIN HID MAP ----
// USB HID keyboard usage -> GameMaker virtual-key code (the Windows VK values GameMaker
// uses: letters/digits are their ASCII codes). 0 = not mapped.
static int hidToVk(long u) {
    if (u >= 0x04 && u <= 0x1D) {
        return 'A' + (int)(u - 0x04);
    }
    if (u >= 0x1E && u <= 0x26) {
        return '1' + (int)(u - 0x1E);
    }
    if (u >= 0x3A && u <= 0x45) {
        return 112 + (int)(u - 0x3A);  // F1..F12
    }
    if (u >= 0x59 && u <= 0x61) {
        return 97 + (int)(u - 0x59);  // keypad 1..9
    }
    switch (u) {
        case 0x27: return '0';
        case 0x28: return 13;   // Return
        case 0x29: return 27;   // Escape
        case 0x2A: return 8;    // Backspace
        case 0x2B: return 9;    // Tab
        case 0x2C: return 32;   // Space
        case 0x2D: return 189;  // -
        case 0x2E: return 187;  // =
        case 0x2F: return 219;  // [
        case 0x30: return 221;  // ]
        case 0x31: return 220;  // backslash
        case 0x33: return 186;  // ;
        case 0x34: return 222;  // '
        case 0x35: return 192;  // `
        case 0x36: return 188;  // ,
        case 0x37: return 190;  // .
        case 0x38: return 191;  // /
        case 0x39: return 20;   // Caps Lock
        case 0x46: return 44;   // Print Screen
        case 0x47: return 145;  // Scroll Lock
        case 0x48: return 19;   // Pause
        case 0x49: return 45;   // Insert
        case 0x4A: return 36;   // Home
        case 0x4B: return 33;   // Page Up
        case 0x4C: return 46;   // Delete
        case 0x4D: return 35;   // End
        case 0x4E: return 34;   // Page Down
        case 0x4F: return 39;   // Right
        case 0x50: return 37;   // Left
        case 0x51: return 40;   // Down
        case 0x52: return 38;   // Up
        case 0x53: return 144;  // Num Lock
        case 0x54: return 111;  // keypad /
        case 0x55: return 106;  // keypad *
        case 0x56: return 109;  // keypad -
        case 0x57: return 107;  // keypad +
        case 0x58: return 13;   // keypad Enter
        case 0x62: return 96;   // keypad 0
        case 0x63: return 110;  // keypad .
        case 0xE0: return 162;  // Left Ctrl
        case 0xE1: return 160;  // Left Shift
        case 0xE2: return 164;  // Left Alt
        case 0xE4: return 163;  // Right Ctrl
        case 0xE5: return 161;  // Right Shift
        case 0xE6: return 165;  // Right Alt
        default: return 0;
    }
}
// ---- END HID MAP ----

static std::atomic<int> gVkHeld[256];  // how many physical keys hold each virtual key (main thread only)
static std::atomic<int> gInjectLog{0};

// ---------------------------------------------------------------------------
// Keyboard backend.
// The iOS runner has no hardware-keyboard layer: it forgets an injected key after about one
// step and clears "pressed" events on its own schedule, so a press that arrives in the middle of
// a step can be lost. This is the missing layer, supplied from outside:
//   * every physical key transition is recorded here (held state + pressed/released events);
//   * keyboard_check / _pressed / _released / _direct / _clear are replaced by wrappers that
//     answer from this state;
//   * events are committed once per game step, using the runner's frame counter g_IOFrameCount,
//     exactly as the PC runner does: a press is visible for the whole step that follows it,
//     and only that step.
// The frame counter is validated at run time. If it does not behave like a step counter, or
// stops, the code falls back to "compatibility mode": the key is injected into the runner once
// per transition and only keyboard_check is answered here.
// ---------------------------------------------------------------------------

// ---- BEGIN KB BACKEND ----

static std::mutex gEdgeMutex;
static bool gPendingPressed[256];   // happened since the last commit
static bool gPendingReleased[256];
static bool gActivePressed[256];    // visible during the current game step
static bool gActiveReleased[256];
static uint64_t gPressedAtNs[256];  // when the key went down, for the latency log
static int gClearedP1[256];         // (frame + 1) in which keyboard_clear(vk) last ran; 0 = never
static int gClearAllP1 = 0;
static bool gHaveCommit = false;
static int gCommitFrame = 0;
static uint64_t gLastChangeNs = 0;
static std::atomic<bool> gOwnBackend{false};
static std::atomic<uint64_t> gQueryCount{0};
static std::atomic<int> gKbLog{0};
static std::atomic<int> gLatencyLog{0};

static bool anyKeyHeld(void) {
    for (int vk = 1; vk < 256; ++vk) {
        if (gVkHeld[vk] > 0) {
            return true;
        }
    }
    return false;
}

static int firstHeldVk(void) {
    for (int vk = 1; vk < 256; ++vk) {
        if (gVkHeld[vk] > 0) {
            return vk;
        }
    }
    return 0;
}

static bool heldNow(int vk) {
    if (vk == 1) {  // vk_anykey
        return anyKeyHeld();
    }
    return vk > 1 && vk < 256 && gVkHeld[vk] > 0;
}

static bool anyTrue(const bool *flags) {
    for (int vk = 1; vk < 256; ++vk) {
        if (flags[vk]) {
            return true;
        }
    }
    return false;
}

static void setResultBool(RValue &Result, bool value) {
    switch (Result.kind & 0x00FFFFFF) {
        case 7:  // int32
            Result.v32 = value ? 1 : 0;
            break;
        case 10:  // int64
            Result.v64 = value ? 1 : 0;
            break;
        case 0:   // real
        case 13:  // bool
            Result.val = value ? 1.0 : 0.0;
            break;
        default:
            Result.kind = 0;
            Result.val = value ? 1.0 : 0.0;
            break;
    }
}

static bool resultIsTrue(const RValue &Result) {
    switch (Result.kind & 0x00FFFFFF) {
        case 7:
            return Result.v32 != 0;
        case 10:
            return Result.v64 != 0;
        default:
            return Result.val > 0.5;
    }
}

// --- frame counter validation --------------------------------------------------------------
static struct {
    bool decided = false;
    bool valid = false;
    uint64_t firstNs = 0;
    int last = 0;
    int changes = 0;
    bool decreased = false;
} gProbe;

// Called on every keyboard query until the counter has been judged (about 2 s of play).
static void probeFrameCounter(void) {
    if (gProbe.decided) {
        return;
    }
    uint64_t now = nowNs();
    int f = g_IOFrameCount;
    if (gProbe.firstNs == 0) {
        gProbe.firstNs = now;
        gProbe.last = f;
        return;
    }
    if (f != gProbe.last) {
        if (f < gProbe.last) {
            gProbe.decreased = true;
        }
        gProbe.changes++;
        gProbe.last = f;
    }
    double secs = (double)(now - gProbe.firstNs) / 1e9;
    if (secs < 2.0) {
        return;
    }
    double rate = (double)gProbe.changes / secs;
    gProbe.decided = true;
    gProbe.valid = !gProbe.decreased && rate >= 5.0 && rate <= 130.0;
    drLog("[kb] frame counter g_IOFrameCount: %.1f changes/s over %.1f s, decreased=%d -> %s", rate, secs,
          (int)gProbe.decreased, gProbe.valid ? "usable" : "NOT usable");
    if (gProbe.valid && !gKeyboardCompat) {
        gOwnBackend.store(true, std::memory_order_release);
        drLog("[kb] own keyboard backend ACTIVE (events are committed once per game step)");
    } else {
        drLog("[kb] staying in compatibility mode%s", gKeyboardCompat ? " (forced by arch_keyboard_compat)" : "");
    }
}

// --- per-step commit (caller holds gEdgeMutex) ----------------------------------------------
static void commitIfNewFrame(int f, uint64_t now) {
    if (gHaveCommit && f == gCommitFrame) {
        return;
    }
    gHaveCommit = true;
    gCommitFrame = f;
    gLastChangeNs = now;
    for (int vk = 1; vk < 256; ++vk) {
        if (gPendingPressed[vk] && gPressedAtNs[vk] != 0) {
            if (gLatencyLog.fetch_add(1) < 40) {
                drLog("[latency] vk=%d pressed -> first game step that could see it: %.1f ms", vk,
                      (double)(now - gPressedAtNs[vk]) / 1e6);
            }
            gPressedAtNs[vk] = 0;
        }
    }
    memcpy(gActivePressed, gPendingPressed, sizeof(gActivePressed));
    memcpy(gActiveReleased, gPendingReleased, sizeof(gActiveReleased));
    memset(gPendingPressed, 0, sizeof(gPendingPressed));
    memset(gPendingReleased, 0, sizeof(gPendingReleased));
}

// --- answering the game's queries -------------------------------------------------------------
enum KbQuery { KQ_CHECK = 0, KQ_PRESSED = 1, KQ_RELEASED = 2 };

static void kbAnswer(RValue &Result, int argc, const RValue *arg, KbQuery q) {
    gQueryCount.fetch_add(1, std::memory_order_relaxed);
    probeFrameCounter();
    if (arg == NULL || argc < 1) {
        return;
    }
    unsigned int kind = arg[0].kind & 0x00FFFFFF;
    if (kind != 0 && kind != 7 && kind != 10 && kind != 13) {  // real, int32, int64, bool
        return;
    }
    int vk = YYGetInt32(arg, 0);
    bool answer = resultIsTrue(Result);
    bool value = answer;
    bool own = gOwnBackend.load(std::memory_order_acquire);

    if (own) {
        std::lock_guard<std::mutex> lock(gEdgeMutex);
        uint64_t now = nowNs();
        int f = g_IOFrameCount;
        bool sameFrame = gHaveCommit && f == gCommitFrame;
        if (sameFrame && now - gLastChangeNs > 500000000ull) {
            // The counter has been standing still while the game keeps asking: it is not a step counter.
            gOwnBackend.store(false, std::memory_order_release);
            own = false;
            drLog("[kb] frame counter stopped changing: falling back to compatibility mode");
        } else {
            commitIfNewFrame(f, now);
            bool cleared = gClearAllP1 == f + 1 || (vk > 1 && vk < 256 && gClearedP1[vk] == f + 1);
            if (cleared) {
                value = false;  // keyboard_clear() earlier in this same step
            } else if (q == KQ_CHECK) {
                value = (vk == 0) ? (answer && !anyKeyHeld()) : (answer || heldNow(vk));
            } else if (q == KQ_PRESSED) {
                if (vk == 1) {
                    value = answer || anyTrue(gActivePressed);
                } else if (vk > 1 && vk < 256) {
                    value = answer || gActivePressed[vk];
                }
            } else {
                if (vk == 1) {
                    value = answer || anyTrue(gActiveReleased);
                } else if (vk > 1 && vk < 256) {
                    value = answer || gActiveReleased[vk];
                }
            }
        }
    }
    if (!own && q == KQ_CHECK) {  // compatibility mode: only the held state is added
        if (vk == 0) {
            if (answer && anyKeyHeld()) {
                value = false;
            }
        } else if (!answer && heldNow(vk)) {
            value = true;
        }
    }
    if (value != answer) {
        if (gKbLog.fetch_add(1) < 30) {
            drLog("[kb] %s(%d): runner said %d, answered %d (%s)", q == KQ_CHECK ? "check" : (q == KQ_PRESSED ? "pressed" : "released"),
                  vk, (int)answer, (int)value, own ? "own backend" : "compatibility");
        }
        setResultBool(Result, value);
    }
}

static void my_keyboard_check(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg) {
    static std::atomic<bool> seen{false};
    if (!seen.exchange(true)) {
        drLog("[hook] keyboard_check is now being called through the replacement");
    }
    F_CheckKey(Result, selfinst, otherinst, argc, arg);
    kbAnswer(Result, argc, arg, KQ_CHECK);
}

static void my_keyboard_check_direct(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg) {
    static std::atomic<bool> seen{false};
    if (!seen.exchange(true)) {
        drLog("[hook] keyboard_check_direct is now being called through the replacement");
    }
    F_CheckKeyDirect(Result, selfinst, otherinst, argc, arg);
    kbAnswer(Result, argc, arg, KQ_CHECK);
}

static void my_keyboard_check_pressed(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg) {
    static std::atomic<bool> seen{false};
    if (!seen.exchange(true)) {
        drLog("[hook] keyboard_check_pressed is now being called through the replacement");
    }
    F_CheckKeyPressed(Result, selfinst, otherinst, argc, arg);
    kbAnswer(Result, argc, arg, KQ_PRESSED);
}

static void my_keyboard_check_released(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg) {
    static std::atomic<bool> seen{false};
    if (!seen.exchange(true)) {
        drLog("[hook] keyboard_check_released is now being called through the replacement");
    }
    F_CheckKeyReleased(Result, selfinst, otherinst, argc, arg);
    kbAnswer(Result, argc, arg, KQ_RELEASED);
}

// keyboard_clear(vk): like the PC runner, the key reads as "up and not pressed" for the rest of
// this step only; a key that is still held is down again in the next step.
static void my_keyboard_clear(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg) {
    static std::atomic<bool> seen{false};
    if (!seen.exchange(true)) {
        drLog("[hook] keyboard_clear is now being called through the replacement");
    }
    F_KeyboardClear(Result, selfinst, otherinst, argc, arg);
    if (!gOwnBackend.load(std::memory_order_acquire) || arg == NULL || argc < 1) {
        return;
    }
    unsigned int kind = arg[0].kind & 0x00FFFFFF;
    if (kind != 0 && kind != 7 && kind != 10 && kind != 13) {
        return;
    }
    int vk = YYGetInt32(arg, 0);
    std::lock_guard<std::mutex> lock(gEdgeMutex);
    int f = g_IOFrameCount;
    if (vk == 1) {
        gClearAllP1 = f + 1;
        memset(gActivePressed, 0, sizeof(gActivePressed));
        memset(gActiveReleased, 0, sizeof(gActiveReleased));
    } else if (vk > 1 && vk < 256) {
        gClearedP1[vk] = f + 1;
        gActivePressed[vk] = false;
        gActiveReleased[vk] = false;
    }
}

// --- physical key transitions ------------------------------------------------------------------
// Called once for every real up<->down transition of a virtual key.
static void kbOnKeyTransition(int vk, bool down) {
    if (gOwnBackend.load(std::memory_order_acquire)) {
        {
            std::lock_guard<std::mutex> lock(gEdgeMutex);
            if (down) {
                gPendingPressed[vk] = true;
                gPressedAtNs[vk] = nowNs();
            } else {
                gPendingReleased[vk] = true;
            }
        }
        if (down) {
            IO_Key_Current_Set(vk);  // keyboard_key
            IO_Key_Last_Set(vk);     // keyboard_lastkey
        } else {
            IO_Key_Current_Set(firstHeldVk());
        }
        return;
    }
    // Compatibility mode: let the runner see one press / one release.
    RValue arg;
    RValue result;
    memset(&arg, 0, sizeof(arg));
    memset(&result, 0, sizeof(result));
    arg.val = (double)vk;
    arg.kind = 0;  // VALUE_REAL
    if (down) {
        F_KeyboardKeyPress(result, NULL, NULL, 1, &arg);
    } else {
        F_KeyboardKeyRelease(result, NULL, NULL, 1, &arg);
    }
}

static void injectVk(int vk, bool down) {
    if (vk <= 0 || vk >= 256) {
        return;
    }
    if (down) {
        if (gVkHeld[vk]++ > 0) {
            return;
        }
    } else {
        if (gVkHeld[vk] == 0) {
            return;
        }
        if (--gVkHeld[vk] > 0) {
            return;
        }
    }
    if (gInjectLog.fetch_add(1) < 60) {
        drLog("[inject] vk=%d %s (%s)", vk, down ? "down" : "up", gOwnBackend.load() ? "own backend" : "compatibility");
    }
    kbOnKeyTransition(vk, down);
}

static void injectKey(long usage, bool down) {
    int vk = hidToVk(usage);
    if (vk == 0) {
        return;
    }
    injectVk(vk, down);
    // GameMaker also reports the generic modifier keys.
    if (vk == 160 || vk == 161) {
        injectVk(16, down);
    } else if (vk == 162 || vk == 163) {
        injectVk(17, down);
    } else if (vk == 164 || vk == 165) {
        injectVk(18, down);
    }
}

static void injectReleaseAll(void) {
    for (int vk = 1; vk < 256; ++vk) {
        if (gVkHeld[vk] > 0) {
            gVkHeld[vk] = 1;
            injectVk(vk, false);
        }
    }
}

// ---- END KB BACKEND ----

static void releaseAllInput(void) {
    injectReleaseAll();
    gamepadReleaseAll();
}

// Key presses are only injected once the runner has been running for a moment.
static NSTimeInterval gFirstActive = 0;

static bool runnerReady(void) {
    if (gFirstActive == 0 || [[NSProcessInfo processInfo] systemUptime] - gFirstActive < 2.0) {
        return false;
    }
    id delegate = [UIApplication sharedApplication].delegate;
    SEL g = NSSelectorFromString(@"runnerViewController");
    return delegate != nil && [delegate respondsToSelector:g] && [delegate performSelector:g] != nil;
}

// ---------------------------------------------------------------------------
// Chapter picker.
// game_change() (used by the launcher's chapter menu) does nothing in the iOS runner,
// and a running runner cannot load another game.ios. So the chapter is chosen here, saved,
// and applied on the next start (the app closes after choosing). Open with F9 or by
// holding three fingers on the screen for about a second.
// ---------------------------------------------------------------------------

static bool gPickerVisible = false;

@interface DRChapterUI : NSObject
+ (DRChapterUI *)shared;
- (void)present;
- (void)promptRestartForChapter:(int)n;
- (void)attachGestureToKeyWindow;
@end

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
@implementation DRChapterUI {
    UIWindow *_gestureWindow;
}

+ (DRChapterUI *)shared {
    static DRChapterUI *instance = nil;
    static dispatch_once_t once;
    dispatch_once(&once, ^{
        instance = [[DRChapterUI alloc] init];
    });
    return instance;
}

- (UIWindow *)activeWindow {
    UIWindow *w = [UIApplication sharedApplication].keyWindow;
    if (w == nil) {
        w = [[UIApplication sharedApplication].windows firstObject];
    }
    return w;
}

- (UIViewController *)topViewController {
    UIViewController *vc = [self activeWindow].rootViewController;
    while (vc.presentedViewController != nil) {
        vc = vc.presentedViewController;
    }
    return vc;
}

- (void)attachGestureToKeyWindow {
    UIWindow *w = [self activeWindow];
    if (w == nil || w == _gestureWindow) {
        return;
    }
    _gestureWindow = w;
    UILongPressGestureRecognizer *g =
        [[[UILongPressGestureRecognizer alloc] initWithTarget:self action:@selector(longPress:)] autorelease];
    g.numberOfTouchesRequired = 3;
    g.minimumPressDuration = 1.0;
    g.cancelsTouchesInView = NO;
    g.delaysTouchesBegan = NO;
    [w addGestureRecognizer:g];
}

- (void)longPress:(UILongPressGestureRecognizer *)g {
    if (g.state == UIGestureRecognizerStateBegan) {
        [self present];
    }
}

- (void)present {
    if (gPickerVisible) {
        return;
    }
    UIViewController *top = [self topViewController];
    if (top == nil) {
        drLog("[chapter] no view controller available to show the picker");
        return;
    }
    releaseAllInput();
    gPickerVisible = true;

    int current = readChapterChoice();
    NSString *currentName = current <= 0 ? @"Launcher" : [NSString stringWithFormat:@"Chapter %d", current];
    UIAlertController *ac = [UIAlertController
        alertControllerWithTitle:@"Switch chapter"
                         message:[NSString stringWithFormat:@"Current: %@.\nThe app closes after you choose. Open it again to play.",
                                                            currentName]
                  preferredStyle:UIAlertControllerStyleAlert];
    [ac addAction:[UIAlertAction actionWithTitle:@"Launcher"
                                           style:UIAlertActionStyleDefault
                                         handler:^(UIAlertAction *a) {
                                             (void)a;
                                             [self choose:0];
                                         }]];
    for (int n = 1; n <= 9; ++n) {
        if (!chapterAvailable(n)) {
            continue;
        }
        [ac addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Chapter %d", n]
                                               style:UIAlertActionStyleDefault
                                             handler:^(UIAlertAction *a) {
                                                 (void)a;
                                                 [self choose:n];
                                             }]];
    }
    [ac addAction:[UIAlertAction actionWithTitle:@"Cancel"
                                           style:UIAlertActionStyleCancel
                                         handler:^(UIAlertAction *a) {
                                             (void)a;
                                             if (readChapterChoice() < 0) {
                                                 writeChapterChoice(0);  // do not ask again on every launch
                                             }
                                             gPickerVisible = false;
                                         }]];
    [top presentViewController:ac animated:YES completion:nil];
}

- (void)choose:(int)n {
    bool ok = writeChapterChoice(n);
    drLog("[chapter] selected %d (saved=%d)", n, (int)ok);
    [self promptRestartForChapter:n];
}

// The chapter is already saved. Tell the player, then close; iOS cannot relaunch an app by itself.
- (void)promptRestartForChapter:(int)n {
    gPickerVisible = true;
    releaseAllInput();
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.15 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{
        UIViewController *top = [self topViewController];
        if (top == nil) {
            exit(0);
        }
        NSString *name = n <= 0 ? @"the launcher" : [NSString stringWithFormat:@"chapter %d", n];
        UIAlertController *done = [UIAlertController
            alertControllerWithTitle:@"Chapter selected"
                             message:[NSString stringWithFormat:@"The app will close now. Open it again to play %@.", name]
                      preferredStyle:UIAlertControllerStyleAlert];
        [done addAction:[UIAlertAction actionWithTitle:@"OK"
                                                 style:UIAlertActionStyleDefault
                                               handler:^(UIAlertAction *a) {
                                                   (void)a;
                                                   exit(0);
                                               }]];
        [top presentViewController:done animated:YES completion:nil];
    });
}
@end
#pragma clang diagnostic pop

// ---------------------------------------------------------------------------
// game_change().
// The launcher's chapter menu and every chapter's "chapter select" button call game_change(dir, params) on macOS
// and do nothing on other systems; the data is fixed for iOS by findGameChangeSwitchFixes. The runner's own
// F_GameChange does nothing on iOS (the call returns and no new game data is ever loaded), so the switch is done
// by restarting the app: the chapter that was asked for is saved and the player is told to reopen the app (iOS
// cannot relaunch an app by itself). The app starts in the saved chapter (0 = the launcher).
// With the marker folder arch_gamechange_inprocess, game_restart() is also tried first, to find out whether the
// runner reloads game.ios by itself when it restarts (it then picks up the new chapter through the file redirect).
// ---------------------------------------------------------------------------

static bool gGameChangeHooked = false;

static void readStringArg(const RValue *arg, int argc, int i, char *out, size_t outSize) {
    out[0] = '\0';
    if (arg == NULL || i >= argc || (arg[i].kind & 0x00FFFFFF) != 1) {  // 1 = VALUE_STRING
        return;
    }
    const char *str = YYGetString(arg, i);
    if (str != NULL) {
        strlcpy(out, str, outSize);
    }
}

static void my_game_change(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg) {
    memset(&Result, 0, sizeof(Result));
    char a0[512];
    char a1[512];
    readStringArg(arg, argc, 0, a0, sizeof(a0));
    readStringArg(arg, argc, 1, a1, sizeof(a1));
    int n = chapterFromGameChangeArgs(a0, a1);
    bool saved = writeChapterChoice(n);
    drLog("[gamechange] game_change(\"%s\", \"%s\") -> %s %d, saved=%d", a0, a1, n > 0 ? "chapter" : "launcher", n, (int)saved);

    if (!gGameChangeInProcess) {
        [[DRChapterUI shared] promptRestartForChapter:n];
        return;
    }
    selectChapterDir(n);  // if the runner reloads, file lookups must already point at the new chapter
    gAwaitingReload.store(true);
    drLog("[gamechange] experiment: game_restart()");
    F_GameRestart(Result, selfinst, otherinst, 0, NULL);
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(2.0 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{
        if (gAwaitingReload.exchange(false)) {
            drLog("[gamechange] the runner did not reload game data: asking the player to reopen the app");
            [[DRChapterUI shared] promptRestartForChapter:n];
        }
    });
}

// ---------------------------------------------------------------------------
// Call tracer (diagnostics).
// Logs the arguments of a curated set of GameMaker built-ins (game_*, room_*, window_*,
// execute_*, url_open*, show_*) so the log shows what the launcher does when a chapter is
// picked. Every traced function is forwarded to the routine that was registered for it,
// read from the runner's own function table, so behaviour is unchanged. Each function logs
// at most 4 calls per "epoch"; an epoch starts at launch and again on every touch or
// confirm key press.
// ---------------------------------------------------------------------------

// ---- BEGIN TRACE CORE ----

static const int kTraceSlots = 40;

struct TraceSlot {
    const char *name;
    TRoutine orig;
    int count;
    int epoch;
};
static TraceSlot gTraceSlots[kTraceSlots];
static int gTraceUsed = 0;
static std::atomic<int> gTraceEpoch{1};
static std::atomic<int> gTraceLines{0};

static void describeArg(const RValue &a, char *out, size_t n) {
    switch (a.kind & 0x00FFFFFF) {
        case 0:
            snprintf(out, n, "%g", a.val);
            break;
        case 7:
            snprintf(out, n, "%d", a.v32);
            break;
        case 10:
            snprintf(out, n, "%lld", a.v64);
            break;
        case 13:
            snprintf(out, n, "%s", a.val > 0.5 ? "true" : "false");
            break;
        case 1: {  // string
            const char *str = YYGetString(&a, 0);
            if (str == NULL) {
                snprintf(out, n, "\"\"");
                break;
            }
            size_t pos = 0;
            if (pos + 1 < n) {
                out[pos++] = '"';
            }
            for (size_t i = 0; str[i] != '\0' && i < 100 && pos + 2 < n; ++i) {
                unsigned char c = (unsigned char)str[i];
                out[pos++] = (c < 32 || c == 127) ? '?' : (char)c;
            }
            if (pos + 1 < n) {
                out[pos++] = '"';
            }
            out[pos] = '\0';
            break;
        }
        default:
            snprintf(out, n, "<kind %u>", a.kind & 0x00FFFFFF);
            break;
    }
}

static void traceCall(int slot, int argc, const RValue *arg) {
    TraceSlot &t = gTraceSlots[slot];
    int epoch = gTraceEpoch.load();
    if (t.epoch != epoch) {
        t.epoch = epoch;
        t.count = 0;
    }
    if (t.count++ >= 4 || gTraceLines.fetch_add(1) >= 400) {
        return;
    }
    char line[700];
    int pos = snprintf(line, sizeof(line), "[trace] %s(", t.name);
    for (int i = 0; i < argc && i < 4 && arg != NULL; ++i) {
        char buf[140];
        describeArg(arg[i], buf, sizeof(buf));
        if (pos > 0 && pos < (int)sizeof(line)) {
            pos += snprintf(line + pos, sizeof(line) - (size_t)pos, "%s%s", i ? ", " : "", buf);
        }
    }
    if (pos > 0 && pos < (int)sizeof(line) - 2) {
        line[pos++] = ')';
        line[pos] = '\0';
    }
    drLog("%s (argc=%d)", line, argc);
}

template <int I>
static void traceTramp(RValue &Result, CInstance *selfinst, CInstance *otherinst, int argc, RValue *arg) {
    traceCall(I, argc, arg);
    gTraceSlots[I].orig(Result, selfinst, otherinst, argc, arg);
}

static const TRoutine kTraceTramps[kTraceSlots] = {&traceTramp<0>, &traceTramp<1>, &traceTramp<2>, &traceTramp<3>, &traceTramp<4>, &traceTramp<5>, &traceTramp<6>, &traceTramp<7>, &traceTramp<8>, &traceTramp<9>, &traceTramp<10>, &traceTramp<11>, &traceTramp<12>, &traceTramp<13>, &traceTramp<14>, &traceTramp<15>, &traceTramp<16>, &traceTramp<17>, &traceTramp<18>, &traceTramp<19>, &traceTramp<20>, &traceTramp<21>, &traceTramp<22>, &traceTramp<23>, &traceTramp<24>, &traceTramp<25>, &traceTramp<26>, &traceTramp<27>, &traceTramp<28>, &traceTramp<29>, &traceTramp<30>, &traceTramp<31>, &traceTramp<32>, &traceTramp<33>, &traceTramp<34>, &traceTramp<35>, &traceTramp<36>, &traceTramp<37>, &traceTramp<38>, &traceTramp<39>};

// ---- END TRACE CORE ----

static const char *const kTraceNames[] = {
    "game_restart", "game_end", "game_load", "game_save",
    "room_goto", "room_goto_next", "room_goto_previous", "room_restart",
    "window_set_visible", "window_set_fullscreen", "window_set_caption", "window_set_size",
    "execute_program", "execute_shell", "url_open", "url_open_ext", "url_open_full",
    "show_message", "show_debug_message", "show_error", "show_question",
    "os_is_network_connected", "directory_exists", "file_exists",
};

static bool gTraceDone = false;

static const char *routineIdentity(void *rt) {
    if (rt == (void *)&F_GameChange) {
        return "the runner's real F_GameChange";
    }
    if (rt == (void *)&F_Platform_Function_Not_Supported) {
        return "the 'platform function not supported' stub";
    }
    if (rt == (void *)&F_Function_Not_Supported) {
        return "the 'function not supported' stub";
    }
    return "some other routine";
}

// Runs once, as soon as the runner's function table exists, before the hooks are installed.
static void traceSetup(void) {
    if (gTraceDone) {
        return;
    }
    gTraceDone = true;
    if (gSkipTrace) {
        drLog("[trace] skipped: the previous run started tracing and never finished (crash guard)");
        return;
    }
    char marker[PATH_MAX];
    snprintf(marker, sizeof(marker), "%s/.arch_trace_pending", gSavesDir);
    int mfd = orig_open(marker, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (mfd >= 0) {
        close(mfd);
    }

    int idx = -1;
    Code_Function_Find("game_change", &idx);
    if (idx >= 0) {
        const char *nm = NULL;
        void *rt = NULL;
        int ac = -99;
        drLog("[trace] reading the function table entry of game_change (index %d)", idx);
        Code_Function_GET_the_function(idx, &nm, &rt, &ac);
        drLog("[trace] game_change: name=%s argc=%d routine=%p -> %s", nm ? nm : "?", ac, rt, routineIdentity(rt));
    }

    for (size_t k = 0; k < sizeof(kTraceNames) / sizeof(kTraceNames[0]) && gTraceUsed < kTraceSlots; ++k) {
        const char *name = kTraceNames[k];
        int index = -1;
        Code_Function_Find(name, &index);
        if (index < 0) {
            drLog("[trace] %s: not registered in this runner", name);
            continue;
        }
        const char *nm = NULL;
        void *rt = NULL;
        int ac = -99;
        Code_Function_GET_the_function(index, &nm, &rt, &ac);
        if (rt == NULL || nm == NULL || strcmp(nm, name) != 0) {
            drLog("[trace] %s: unexpected table entry (name=%s routine=%p), not traced", name, nm ? nm : "?", rt);
            continue;
        }
        int slot = gTraceUsed++;
        gTraceSlots[slot].name = name;
        gTraceSlots[slot].orig = (TRoutine)rt;
        gTraceSlots[slot].count = 0;
        gTraceSlots[slot].epoch = 0;
        Function_Replace(name, kTraceTramps[slot]);
        drLog("[trace] %s traced (argc=%d, %s)", name, ac, routineIdentity(rt));
    }
    unlink(marker);  // finished without crashing
}

static bool gKeyHooksInstalled = false;

// Swaps a GML built-in for `routine` if the runner has it registered.
static bool hookBuiltin(const char *name, TRoutine routine) {
    int index = -1;
    Code_Function_Find(name, &index);
    if (index < 0) {
        return false;
    }
    Function_Replace(name, routine);
    drLog("[hook] %s replaced (function index %d)", name, index);
    return true;
}

static void installRunnerHooks(int attempt) {
    if (!gTraceDone) {
        int probe = -1;
        Code_Function_Find("game_change", &probe);
        if (probe >= 0) {
            traceSetup();  // the function table exists now
        }
    }
    bool needKeys = !gKeyHooksInstalled && !gGamepadMode;
    bool needChange = !gGameChangeHooked && !gGameChangeOff;
    if (needKeys && hookBuiltin("keyboard_check", my_keyboard_check)) {
        hookBuiltin("keyboard_check_direct", my_keyboard_check_direct);
        hookBuiltin("keyboard_check_pressed", my_keyboard_check_pressed);
        hookBuiltin("keyboard_check_released", my_keyboard_check_released);
        hookBuiltin("keyboard_clear", my_keyboard_clear);
        gKeyHooksInstalled = true;
        needKeys = false;
    }
    if (needChange && hookBuiltin("game_change", my_game_change)) {
        gGameChangeHooked = true;
        needChange = false;
    }
    if (needKeys || needChange) {
        if (attempt < 80) {
            dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.25 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{
                installRunnerHooks(attempt + 1);
            });
        } else {
            drLog("[hook] gave up: keyboard_check hooked=%d, game_change hooked=%d", (int)gKeyHooksInstalled, (int)gGameChangeHooked);
        }
    }
}

// Single entry point for every captured key transition. UIKit presses and GCKeyboard
// both report here; only real state changes are forwarded, so nothing is sent twice.
static void keyChanged(long usage, bool down) {
    if (recordKey(usage, down)) {
        runOnMain(^{
            if (down && (usage == 0x28 || usage == 0x1D || usage == 0x2C)) {
                gTraceEpoch.fetch_add(1);  // Return / Z / Space: log what the game does next
            }
            if (usage == 0x42) {  // F9 opens the chapter picker
                if (down) {
                    [[DRChapterUI shared] present];
                }
                return;
            }
            if (gPickerVisible) {
                return;
            }
            if (gGamepadMode) {
                gamepadKeyChanged(usage, down);
            } else if (runnerReady()) {
                injectKey(usage, down);
            }
        });
    }
}

// The runner's own objects, reached through the app delegate (declared in
// include/libyoyo/iPad_RunnerAppDelegate.h). Only returned if they override `sel`.
static UIResponder *runnerPressTarget(SEL sel) {
    id delegate = [UIApplication sharedApplication].delegate;
    if (delegate == nil) {
        return nil;
    }
    IMP base = class_getMethodImplementation([UIResponder class], sel);
    NSString *props[2] = {@"glView", @"runnerViewController"};
    for (int i = 0; i < 2; ++i) {
        SEL getter = NSSelectorFromString(props[i]);
        if (![delegate respondsToSelector:getter]) {
            continue;
        }
        id obj = [delegate performSelector:getter];
        if (![obj isKindOfClass:[UIResponder class]]) {
            continue;
        }
        if (class_getMethodImplementation([obj class], sel) != base && ![(UIResponder *)obj isFirstResponder]) {
            return (UIResponder *)obj;
        }
    }
    return nil;
}

static void processPressesEvent(UIPressesEvent *event) {
    if (@available(iOS 13.4, *)) {
        NSMutableSet *began = [NSMutableSet set];
        NSMutableSet *ended = [NSMutableSet set];
        NSMutableSet *cancelled = [NSMutableSet set];
        for (UIPress *press in event.allPresses) {
            UIKey *key = press.key;
            if (key == nil) {
                continue;
            }
            long usage = (long)key.keyCode;
            switch (press.phase) {
                case UIPressPhaseBegan:
                    keyChanged(usage, true);
                    [began addObject:press];
                    break;
                case UIPressPhaseEnded:
                    keyChanged(usage, false);
                    [ended addObject:press];
                    break;
                case UIPressPhaseCancelled:
                    keyChanged(usage, false);
                    [cancelled addObject:press];
                    break;
                default:
                    break;
            }
            if (gKeyLog.fetch_add(1) < 100) {
                drLog("[key] usage=0x%02lx phase=%ld type=%ld", usage, (long)press.phase, (long)press.type);
            }
        }
        // Forward to the runner's view if it handles presses but is not first responder.
        if (began.count > 0) {
            UIResponder *t = runnerPressTarget(@selector(pressesBegan:withEvent:));
            if (t != nil) {
                [t pressesBegan:began withEvent:event];
            }
        }
        if (ended.count > 0) {
            UIResponder *t = runnerPressTarget(@selector(pressesEnded:withEvent:));
            if (t != nil) {
                [t pressesEnded:ended withEvent:event];
            }
        }
        if (cancelled.count > 0) {
            UIResponder *t = runnerPressTarget(@selector(pressesCancelled:withEvent:));
            if (t != nil) {
                [t pressesCancelled:cancelled withEvent:event];
            }
        }
    }
}

static IMP gOrigSendEvent = NULL;

static void swizzled_sendEvent(id self, SEL _cmd, UIEvent *event) {
    if (event.type == UIEventTypeTouches) {
        for (UITouch *touch in [event allTouches]) {
            if (touch.phase == UITouchPhaseBegan) {
                gTraceEpoch.fetch_add(1);  // a new tap: log what the game does next
                break;
            }
        }
    }
    if (event.type == UIEventTypePresses && [event isKindOfClass:[UIPressesEvent class]]) {
        processPressesEvent((UIPressesEvent *)event);
    }
    if (gOrigSendEvent != NULL) {
        ((void (*)(id, SEL, UIEvent *))gOrigSendEvent)(self, _cmd, event);
    }
}

// GCKeyboard (iOS 14+) as a second capture path. Looked up at run time so the app
// has no link-time dependency on GameController.
static void installGCKeyboardHandler(void) {
    Class cls = NSClassFromString(@"GCKeyboard");
    if (cls == Nil) {
        dlopen("/System/Library/Frameworks/GameController.framework/GameController", RTLD_LAZY);
        cls = NSClassFromString(@"GCKeyboard");
    }
    SEL sCoalesced = NSSelectorFromString(@"coalescedKeyboard");
    if (cls == Nil || ![cls respondsToSelector:sCoalesced]) {
        return;
    }
    id kb = ((id(*)(id, SEL))objc_msgSend)((id)cls, sCoalesced);
    SEL sInput = NSSelectorFromString(@"keyboardInput");
    if (kb == nil || ![kb respondsToSelector:sInput]) {
        return;
    }
    id input = ((id(*)(id, SEL))objc_msgSend)(kb, sInput);
    SEL sSet = NSSelectorFromString(@"setKeyChangedHandler:");
    if (input == nil || ![input respondsToSelector:sSet]) {
        return;
    }
    void (^handler)(id, id, long, BOOL) = ^(id keyboardInput, id key, long keyCode, BOOL pressed) {
        (void)keyboardInput;
        (void)key;
        if (gKeyLog.fetch_add(1) < 100) {
            drLog("[key/GC] code=0x%02lx pressed=%d", keyCode, (int)pressed);
        }
        keyChanged(keyCode, pressed != NO);
    };
    ((void (*)(id, SEL, id))objc_msgSend)(input, sSet, [[handler copy] autorelease]);
    drLog("[setup] GCKeyboard handler installed");
    if (gGamepadMode) {
        activateVirtualGamepad();
    }
}

static void logAudioSession(void) {
    AVAudioSession *s = [AVAudioSession sharedInstance];
    drLog("[audio] category=%s mode=%s otherAudioPlaying=%d outputVolume=%.2f",
          [s.category UTF8String], [s.mode UTF8String], (int)s.isOtherAudioPlaying, (double)s.outputVolume);
}

// Every 2 s for the first ~80 s: how fast the game ticks, how busy the keyboard layer is, and what the
// file redirection costs. Tells keyboard latency apart from plain game slowness.
static void startPerfReporter(void) {
    static int lines = 0;
    static uint64_t lastNs = nowNs();
    static uint64_t lastQueries = 0;
    static int lastFrame = g_IOFrameCount;
    NSTimer *timer = [NSTimer scheduledTimerWithTimeInterval:2.0
                                                     repeats:YES
                                                       block:^(NSTimer *t) {
                                                           uint64_t now = nowNs();
                                                           double dt = (double)(now - lastNs) / 1e9;
                                                           lastNs = now;
                                                           uint64_t q = gQueryCount.load();
                                                           int f = g_IOFrameCount;
                                                           uint64_t calls = gHookCalls.exchange(0);
                                                           uint64_t ns = gHookNs.exchange(0);
                                                           uint64_t mx = gHookMaxNs.exchange(0);
                                                           drLog("[perf] game keyboard queries/s=%.0f  frame counter/s=%.1f  file hooks: %llu calls, %.2f ms total, %.2f ms worst  backend=%s",
                                                                 (double)(q - lastQueries) / dt, (double)(f - lastFrame) / dt,
                                                                 (unsigned long long)calls, (double)ns / 1e6, (double)mx / 1e6,
                                                                 gOwnBackend.load() ? "own" : "compat");
                                                           lastQueries = q;
                                                           lastFrame = f;
                                                           if (++lines >= 40) {
                                                               [t invalidate];
                                                           }
                                                       }];
    (void)timer;
}

static void installKeyboardSupport(void) {
    Method m = class_getInstanceMethod([UIApplication class], @selector(sendEvent:));
    if (m != NULL) {
        gOrigSendEvent = method_getImplementation(m);
        method_setImplementation(m, (IMP)swizzled_sendEvent);
        drLog("[setup] UIApplication sendEvent: hook installed");
    }

    NSNotificationCenter *nc = [NSNotificationCenter defaultCenter];
    static std::atomic<bool> infoLogged{false};
    [nc addObserverForName:UIApplicationDidBecomeActiveNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
                    (void)note;
                    installGCKeyboardHandler();
                    if (gFirstActive == 0) {
                        gFirstActive = [[NSProcessInfo processInfo] systemUptime];
                        startPerfReporter();
                        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.5 * NSEC_PER_SEC)),
                                       dispatch_get_main_queue(), ^{
                                           installRunnerHooks(0);
                                       });
                    }
                    [[DRChapterUI shared] attachGestureToKeyWindow];
                    if (!infoLogged.exchange(true)) {
                        logAudioSession();
                    }
                }];
    [nc addObserverForName:@"GCKeyboardDidConnectNotification"
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
                    (void)note;
                    installGCKeyboardHandler();
                }];
    [nc addObserverForName:@"GCKeyboardDidDisconnectNotification"
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
                    (void)note;
                    runOnMain(^{
                        deactivateVirtualGamepad();
                    });
                }];
    [nc addObserverForName:UIApplicationWillResignActiveNotification
                    object:nil
                     queue:nil
                usingBlock:^(NSNotification *note) {
                    (void)note;
                    clearAllKeys();  // never leave a key "stuck" when losing focus
                    runOnMain(^{
                        releaseAllInput();
                    });
                }];
}

extern "C" {

// Returns 1 if the given HID usage (e.g. 0x1D = Z, 0x50 = Left Arrow) is held down.
double dr_keyboard_is_down(double hidCode) {
    int idx = (int)hidCode;
    if (idx < 0 || (size_t)idx >= kMaxHidUsage) {
        return 0.0;
    }
    std::lock_guard<std::mutex> lock(gKeyMutex);
    return gKeys[idx].down ? 1.0 : 0.0;
}

// Returns 1 once per up -> down transition.
double dr_keyboard_was_pressed(double hidCode) {
    int idx = (int)hidCode;
    if (idx < 0 || (size_t)idx >= kMaxHidUsage) {
        return 0.0;
    }
    std::lock_guard<std::mutex> lock(gKeyMutex);
    bool edge = gKeys[idx].pressedEdge;
    gKeys[idx].pressedEdge = false;
    return edge ? 1.0 : 0.0;
}

// Returns 1 once per down -> up transition.
double dr_keyboard_was_released(double hidCode) {
    int idx = (int)hidCode;
    if (idx < 0 || (size_t)idx >= kMaxHidUsage) {
        return 0.0;
    }
    std::lock_guard<std::mutex> lock(gKeyMutex);
    bool edge = gKeys[idx].releasedEdge;
    gKeys[idx].releasedEdge = false;
    return edge ? 1.0 : 0.0;
}

double dr_keyboard_clear_edges(void) {
    std::lock_guard<std::mutex> lock(gKeyMutex);
    for (size_t i = 0; i < kMaxHidUsage; ++i) {
        gKeys[i].pressedEdge = false;
        gKeys[i].releasedEdge = false;
    }
    return 1.0;
}

}  // extern "C"

__attribute__((constructor)) static void sandboxStorageInit(void) {
    @autoreleasepool {
        prepareSandboxStorage();
        DR_FIX_ORIG(open);
        DR_FIX_ORIG(fopen);
        DR_FIX_ORIG(stat);
        DR_FIX_ORIG(lstat);
        DR_FIX_ORIG(access);
        installMainImageRebinds();
        installKeyboardSupport();
    }
}

// Keep EXACTLY this C++-linkage form: it is what the previously working builds
// exported (mangled name). Do not wrap it in extern "C".
void minimalfunction() {
}
