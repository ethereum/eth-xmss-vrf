## Declarations of the internal `lxmss_*` bridge ABI and the link flags for its static archive.
##
## Pass `-d:leanXmssNativeDir=DIR` to link `liblean_xmss_native.a` from `DIR`.

{.push raises: [], gcsafe.}

from std/os import parentDir, `/`, quoteShell, fileExists

const
  leanXmssNativeDir {.strdefine.} = ""
  packageDir = currentSourcePath().parentDir().parentDir()
  lxmssHeader = packageDir / "include" / "lean_xmss_native.h"

  bundledTarget =
    when defined(linux) and defined(amd64): "x86_64-linux-gnu"
    elif defined(linux) and defined(arm64): "aarch64-linux-gnu"
    elif defined(macosx) and (defined(amd64) or defined(arm64)): "universal-macos"
    elif defined(windows) and defined(amd64) and not defined(vcc): "x86_64-windows-gnu"
    else: ""

when leanXmssNativeDir.len == 0 and bundledTarget.len == 0:
  {.error: "lean_xmss has no prebuilt native archive for this target; pass -d:leanXmssNativeDir=DIR".}

const nativeArchive =
  (when leanXmssNativeDir.len > 0: leanXmssNativeDir
   else: packageDir / "native" / bundledTarget) / "liblean_xmss_native.a"

when not fileExists(nativeArchive):
  {.error: "missing native archive: " & nativeArchive & " (pass -d:leanXmssNativeDir=DIR)".}

{.passl: quoteShell(nativeArchive).}
when defined(linux):
  {.passl: "-Wl,--no-relax -lgcc_s -lutil -lrt -lpthread -lm -ldl".}
elif defined(macosx):
  {.passl: "-lm".}
elif defined(windows):
  {.passl: "-lkernel32 -lntdll -luserenv -lws2_32 -ldbghelp -lsynchronization".}

type
  LxmssBuffer* {.importc: "lxmss_buffer", header: lxmssHeader, bycopy.} = object
    data*: ptr byte
    len*: csize_t

  LxmssSecretKey* {.importc: "lxmss_secret_key", header: lxmssHeader, incompleteStruct.} = object

proc lxmssAbi1*() {.importc: "lxmss_abi_1", header: lxmssHeader.}
proc lxmssProtocolVersion*(): uint32 {.importc: "lxmss_protocol_version", header: lxmssHeader.}
proc lxmssLastError*(output: ptr LxmssBuffer): int32 {.importc: "lxmss_last_error", header: lxmssHeader.}
proc lxmssBufferFree*(data: ptr byte, len: csize_t) {.importc: "lxmss_buffer_free", header: lxmssHeader.}

proc lxmssSecretKeyGenerate*(output: ptr ptr LxmssSecretKey): int32 {.
  importc: "lxmss_secret_key_generate", header: lxmssHeader.}
proc lxmssSecretKeyFromBytes*(data: ptr byte, len: csize_t, output: ptr ptr LxmssSecretKey): int32 {.
  importc: "lxmss_secret_key_from_bytes", header: lxmssHeader.}
proc lxmssSecretKeyFromSeedPruned*(
  seed: ptr byte, seedLen: csize_t, b: uint32, output: ptr ptr LxmssSecretKey): int32 {.
  importc: "lxmss_secret_key_from_seed_pruned", header: lxmssHeader.}
proc lxmssSecretKeyToBytes*(key: ptr LxmssSecretKey, output: ptr LxmssBuffer): int32 {.
  importc: "lxmss_secret_key_to_bytes", header: lxmssHeader.}
proc lxmssSecretKeyCacheToBytes*(key: ptr LxmssSecretKey, output: ptr LxmssBuffer): int32 {.
  importc: "lxmss_secret_key_cache_to_bytes", header: lxmssHeader.}
proc lxmssSecretKeyFromCacheBytes*(
  seed: ptr byte, seedLen: csize_t, publicKey: ptr byte, publicKeyLen: csize_t,
  cache: ptr byte, cacheLen: csize_t, output: ptr ptr LxmssSecretKey): int32 {.
  importc: "lxmss_secret_key_from_cache_bytes", header: lxmssHeader.}
proc lxmssSecretKeyPublicKey*(key: ptr LxmssSecretKey, output: ptr LxmssBuffer): int32 {.
  importc: "lxmss_secret_key_public_key", header: lxmssHeader.}
proc lxmssSecretKeyLeafIndices*(key: ptr LxmssSecretKey, first, last: ptr uint32): int32 {.
  importc: "lxmss_secret_key_leaf_indices", header: lxmssHeader.}
proc lxmssSecretKeySign*(
  key: ptr LxmssSecretKey, message: ptr byte, messageLen: csize_t, leafIndex: uint32,
  output: ptr LxmssBuffer): int32 {.
  importc: "lxmss_secret_key_sign", header: lxmssHeader.}
proc lxmssSecretKeyDestroy*(key: ptr LxmssSecretKey) {.
  importc: "lxmss_secret_key_destroy", header: lxmssHeader.}
proc lxmssVerify*(
  publicKey: ptr byte, publicKeyLen: csize_t, message: ptr byte, messageLen: csize_t,
  signature: ptr byte, signatureLen: csize_t): int32 {.
  importc: "lxmss_verify", header: lxmssHeader.}

# Referenced once at module initialization so a library of another ABI revision fails at link time.
lxmssAbi1()
