## Declarations of the internal `exv_*` bridge ABI and the link flags for its static archive.
##
## Pass `-d:ethXmssVrfNativeDir=DIR` to link `libeth_xmss_vrf_native.a` from `DIR`.

{.push raises: [], gcsafe.}

from std/os import parentDir, `/`, quoteShell, fileExists

const
  ethXmssVrfNativeDir {.strdefine.} = ""
  packageDir = currentSourcePath().parentDir().parentDir()
  exvHeader = packageDir / "include" / "eth_xmss_vrf_native.h"

  bundledTarget =
    when defined(linux) and defined(amd64): "x86_64-linux-gnu"
    elif defined(linux) and defined(arm64): "aarch64-linux-gnu"
    elif defined(macosx) and (defined(amd64) or defined(arm64)): "universal-macos"
    elif defined(windows) and defined(amd64) and not defined(vcc): "x86_64-windows-gnu"
    else: ""

when ethXmssVrfNativeDir.len == 0 and bundledTarget.len == 0:
  {.error: "eth_xmss_vrf has no prebuilt native archive for this target; pass -d:ethXmssVrfNativeDir=DIR".}

const nativeArchive =
  (when ethXmssVrfNativeDir.len > 0: ethXmssVrfNativeDir
   else: packageDir / "native" / bundledTarget) / "libeth_xmss_vrf_native.a"

when not fileExists(nativeArchive):
  {.error: "missing native archive: " & nativeArchive & " (pass -d:ethXmssVrfNativeDir=DIR)".}

{.passl: quoteShell(nativeArchive).}
when defined(linux):
  {.passl: "-Wl,--no-relax -lgcc_s -lutil -lrt -lpthread -lm -ldl".}
elif defined(macosx):
  {.passl: "-lm".}
elif defined(windows):
  {.passl: "-lkernel32 -lntdll -luserenv -lws2_32 -ldbghelp -lsynchronization".}

type
  ExvBuffer* {.importc: "exv_buffer", header: exvHeader, bycopy.} = object
    data*: ptr byte
    len*: csize_t

  ExvXmssSecretKey* {.importc: "exv_xmss_secret_key", header: exvHeader, incompleteStruct.} = object
  ExvVrfSecretKey* {.importc: "exv_vrf_secret_key", header: exvHeader, incompleteStruct.} = object

proc exvAbi1*() {.importc: "exv_abi_1", header: exvHeader.}
proc exvProtocolVersion*(): uint32 {.importc: "exv_protocol_version", header: exvHeader.}
proc exvLastError*(output: ptr ExvBuffer): int32 {.importc: "exv_last_error", header: exvHeader.}
proc exvBufferFree*(data: ptr byte, len: csize_t) {.importc: "exv_buffer_free", header: exvHeader.}

# XMSS
proc exvXmssSecretKeyGenerate*(output: ptr ptr ExvXmssSecretKey): int32 {.
  importc: "exv_xmss_secret_key_generate", header: exvHeader.}
proc exvXmssSecretKeyFromBytes*(data: ptr byte, len: csize_t, output: ptr ptr ExvXmssSecretKey): int32 {.
  importc: "exv_xmss_secret_key_from_bytes", header: exvHeader.}
proc exvXmssSecretKeyFromSeedPruned*(
  seed: ptr byte, seedLen: csize_t, b: uint32, output: ptr ptr ExvXmssSecretKey): int32 {.
  importc: "exv_xmss_secret_key_from_seed_pruned", header: exvHeader.}
proc exvXmssSecretKeyToBytes*(key: ptr ExvXmssSecretKey, output: ptr ExvBuffer): int32 {.
  importc: "exv_xmss_secret_key_to_bytes", header: exvHeader.}
proc exvXmssSecretKeyCacheToBytes*(key: ptr ExvXmssSecretKey, output: ptr ExvBuffer): int32 {.
  importc: "exv_xmss_secret_key_cache_to_bytes", header: exvHeader.}
proc exvXmssSecretKeyFromCacheBytes*(
  seed: ptr byte, seedLen: csize_t, publicKey: ptr byte, publicKeyLen: csize_t,
  cache: ptr byte, cacheLen: csize_t, output: ptr ptr ExvXmssSecretKey): int32 {.
  importc: "exv_xmss_secret_key_from_cache_bytes", header: exvHeader.}
proc exvXmssSecretKeyPublicKey*(key: ptr ExvXmssSecretKey, output: ptr ExvBuffer): int32 {.
  importc: "exv_xmss_secret_key_public_key", header: exvHeader.}
proc exvXmssSecretKeyLeafIndices*(key: ptr ExvXmssSecretKey, first, last: ptr uint32): int32 {.
  importc: "exv_xmss_secret_key_leaf_indices", header: exvHeader.}
proc exvXmssSecretKeySign*(
  key: ptr ExvXmssSecretKey, message: ptr byte, messageLen: csize_t, leafIndex: uint32,
  output: ptr ExvBuffer): int32 {.
  importc: "exv_xmss_secret_key_sign", header: exvHeader.}
proc exvXmssSecretKeyDestroy*(key: ptr ExvXmssSecretKey) {.
  importc: "exv_xmss_secret_key_destroy", header: exvHeader.}
proc exvXmssVerify*(
  publicKey: ptr byte, publicKeyLen: csize_t, message: ptr byte, messageLen: csize_t,
  signature: ptr byte, signatureLen: csize_t): int32 {.
  importc: "exv_xmss_verify", header: exvHeader.}

# VRF
proc exvVrfSecretKeyGenerate*(output: ptr ptr ExvVrfSecretKey): int32 {.
  importc: "exv_vrf_secret_key_generate", header: exvHeader.}
proc exvVrfSecretKeyFromBytes*(data: ptr byte, len: csize_t, output: ptr ptr ExvVrfSecretKey): int32 {.
  importc: "exv_vrf_secret_key_from_bytes", header: exvHeader.}
proc exvVrfSecretKeyFromSeedPruned*(
  seed: ptr byte, seedLen: csize_t, first, last: uint32, output: ptr ptr ExvVrfSecretKey): int32 {.
  importc: "exv_vrf_secret_key_from_seed_pruned", header: exvHeader.}
proc exvVrfSecretKeyToBytes*(key: ptr ExvVrfSecretKey, output: ptr ExvBuffer): int32 {.
  importc: "exv_vrf_secret_key_to_bytes", header: exvHeader.}
proc exvVrfSecretKeyCacheToBytes*(key: ptr ExvVrfSecretKey, output: ptr ExvBuffer): int32 {.
  importc: "exv_vrf_secret_key_cache_to_bytes", header: exvHeader.}
proc exvVrfSecretKeyFromCacheBytes*(
  seed: ptr byte, seedLen: csize_t, publicKey: ptr byte, publicKeyLen: csize_t,
  cache: ptr byte, cacheLen: csize_t, output: ptr ptr ExvVrfSecretKey): int32 {.
  importc: "exv_vrf_secret_key_from_cache_bytes", header: exvHeader.}
proc exvVrfSecretKeyPublicKey*(key: ptr ExvVrfSecretKey, output: ptr ExvBuffer): int32 {.
  importc: "exv_vrf_secret_key_public_key", header: exvHeader.}
proc exvVrfSecretKeySlots*(key: ptr ExvVrfSecretKey, first, last: ptr uint32): int32 {.
  importc: "exv_vrf_secret_key_slots", header: exvHeader.}
proc exvVrfSecretKeyProve*(
  key: ptr ExvVrfSecretKey, slot: uint32, output: ptr ExvBuffer): int32 {.
  importc: "exv_vrf_secret_key_prove", header: exvHeader.}
proc exvVrfSecretKeyDestroy*(key: ptr ExvVrfSecretKey) {.
  importc: "exv_vrf_secret_key_destroy", header: exvHeader.}
proc exvVrfVerify*(
  publicKey: ptr byte, publicKeyLen: csize_t, slot: uint64,
  proof: ptr byte, proofLen: csize_t): int32 {.
  importc: "exv_vrf_verify", header: exvHeader.}

# Referenced once at module initialization so a library of another ABI revision fails at link time.
exvAbi1()
