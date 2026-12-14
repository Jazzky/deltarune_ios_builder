//
//  arch.mm
//  Deltarune
//
//  Sandbox storage setup for iPadOS Files access:
//  - Ensures Documents/ and Documents/mus/ exist
//  - Sets working directory to Documents/ so relative paths (like mus/*.ogg and saves)
//    resolve inside sandbox storage
//  - Checks for Documents/game.ios on launch and logs status
//  - Redirects relative / bundle file opens for game.ios and mus/ into Documents/
//

#import <Foundation/Foundation.h>
#import <UIKit/UIKit.h>
#include <dlfcn.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static NSString *gDocsDir = nil;
static NSString *gBundlePath = nil;

static FILE *(*orig_fopen)(const char *__restrict, const char *__restrict) = NULL;
static int (*orig_open)(const char *, int, ...) = NULL;

static NSString *resolveSandboxPathIfNeeded(const char *rawPath) {
    if (rawPath == NULL || rawPath[0] == '\0' || gDocsDir == nil) {
        return nil;
    }

    NSString *pathStr = [NSString stringWithUTF8String:rawPath];
    if (pathStr == nil) {
        return nil;
    }

    // If path is inside the app bundle, check if a matching override exists in Documents/
    if (gBundlePath != nil && [pathStr hasPrefix:gBundlePath]) {
        NSString *rel = [pathStr substringFromIndex:gBundlePath.length];
        if ([rel hasPrefix:@"/"]) {
            rel = [rel substringFromIndex:1];
        }
        if ([rel isEqualToString:@"game.ios"] || [rel hasPrefix:@"mus/"]) {
            NSString *candidate = [gDocsDir stringByAppendingPathComponent:rel];
            if ([[NSFileManager defaultManager] fileExistsAtPath:candidate]) {
                return candidate;
            }
        }
        return nil;
    }

    // For relative paths targeting game.ios or mus/*, resolve against Documents/
    if (![pathStr hasPrefix:@"/"]) {
        NSString *cleanRel = [pathStr hasPrefix:@"./"] ? [pathStr substringFromIndex:2] : pathStr;
        if ([cleanRel isEqualToString:@"game.ios"] || [cleanRel hasPrefix:@"mus/"]) {
            return [gDocsDir stringByAppendingPathComponent:cleanRel];
        }
    }

    return nil;
}

static FILE *hooked_fopen(const char *__restrict path, const char *__restrict mode) {
    if (!orig_fopen) {
        orig_fopen = (FILE *(*)(const char *__restrict, const char *__restrict))dlsym(RTLD_NEXT, "fopen");
    }
    NSString *redirected = resolveSandboxPathIfNeeded(path);
    const char *targetPath = redirected ? [redirected UTF8String] : path;
    return orig_fopen(targetPath, mode);
}

static int hooked_open(const char *path, int oflag, ...) {
    if (!orig_open) {
        orig_open = (int (*)(const char *, int, ...))dlsym(RTLD_NEXT, "open");
    }
    NSString *redirected = resolveSandboxPathIfNeeded(path);
    const char *targetPath = redirected ? [redirected UTF8String] : path;

    if (oflag & O_CREAT) {
        va_list args;
        va_start(args, oflag);
        mode_t mode = (mode_t)va_arg(args, int);
        va_end(args);
        return orig_open(targetPath, oflag, mode);
    }
    return orig_open(targetPath, oflag);
}

// dyld interposing entries (effective when symbols are dynamically bound)
typedef struct {
    const void *replacement;
    const void *replacee;
} InterposeEntry;

__attribute__((used, section("__DATA,__interpose")))
static const InterposeEntry kInterposeFopen = {
    (const void *)&hooked_fopen,
    (const void *)&fopen
};

__attribute__((used, section("__DATA,__interpose")))
static const InterposeEntry kInterposeOpen = {
    (const void *)&hooked_open,
    (const void *)&open
};

static void prepareSandboxStorage(void) {
    @autoreleasepool {
        NSArray *docPaths = NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES);
        if (docPaths.count == 0) {
            NSLog(@"[SandboxSetup] ERROR: Could not resolve Documents directory");
            return;
        }

        gDocsDir = [docPaths[0] copy];
        gBundlePath = [[[NSBundle mainBundle] bundlePath] copy];

        NSFileManager *fm = [NSFileManager defaultManager];
        NSError *err = nil;

        // Ensure Documents/ exists
        if (![fm fileExistsAtPath:gDocsDir]) {
            if (![fm createDirectoryAtPath:gDocsDir withIntermediateDirectories:YES attributes:nil error:&err]) {
                NSLog(@"[SandboxSetup] Failed to create Documents directory: %@", err);
            }
        }

        // Ensure Documents/mus/ exists for external .ogg files
        NSString *musDir = [gDocsDir stringByAppendingPathComponent:@"mus"];
        if (![fm fileExistsAtPath:musDir]) {
            if (![fm createDirectoryAtPath:musDir withIntermediateDirectories:YES attributes:nil error:&err]) {
                NSLog(@"[SandboxSetup] Failed to create Documents/mus directory: %@", err);
            }
        }

        // Switch working directory to Documents/ so relative paths & saves stay accessible
        if (chdir([gDocsDir UTF8String]) != 0) {
            NSLog(@"[SandboxSetup] WARNING: chdir to Documents failed (errno=%d)", errno);
        } else {
            NSLog(@"[SandboxSetup] Working directory set to: %@", gDocsDir);
        }

        // Check for game.ios in Documents/
        NSString *gameIosPath = [gDocsDir stringByAppendingPathComponent:@"game.ios"];
        if ([fm fileExistsAtPath:gameIosPath]) {
            NSLog(@"[SandboxSetup] Found game.ios at %@", gameIosPath);
        } else {
            NSLog(@"[SandboxSetup] WARNING: game.ios not found in %@. Place game.ios in the Files app under this app's folder.", gDocsDir);
        }
    }
}

__attribute__((constructor)) static void sandboxStorageInit(void) {
    prepareSandboxStorage();
}

void minimalfunction()
{
}
