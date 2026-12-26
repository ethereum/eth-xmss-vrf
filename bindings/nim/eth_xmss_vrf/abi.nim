## Declarations of the internal `exv_*` bridge ABI and the link flags for its static archive.
##
## The archive is `native/<target>/libeth_xmss_vrf_native.a` inside this package. The first build
## downloads it from this version's GitHub Release (`eth-xmss-vrf-native-<target>.a`); pass
## `-d:ethXmssVrfNativeUrl=URL` to override the download base URL, or `-d:ethXmssVrfNativeDir=DIR`
## to link a local `libeth_xmss_vrf_native.a` directly (offline builds / custom targets).

{.push raises: [], gcsafe.}

from std/os import parentDir, `/`, quoteShell, fileExists

const
  ethXmssVrfVersion = "0.1.0" # x-release-please-version
  ethXmssVrfNativeDir {.strdefine.} = ""
  ethXmssVrfNativeUrl {.strdefine, used.} =
    "https://github.com/ethereum/eth-xmss-vrf/releases/download/v" & ethXmssVrfVersion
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

when ethXmssVrfNativeDir.len == 0 and not fileExists(nativeArchive):
  const
    nativeUrl = ethXmssVrfNativeUrl & "/eth-xmss-vrf-native-" & bundledTarget & ".a"
    partial = nativeArchive & ".part"
    # Download to a temp file and rename atomically so an interrupted download is never linked.
    fetch =
      when defined(windows):
        "cmd /c curl -fsSL --retry 3 --create-dirs -o " & quoteShell(partial) & " " &
          quoteShell(nativeUrl) & " && move /y " & quoteShell(partial) & " " & quoteShell(nativeArchive)
      else:
        "curl -fsSL --retry 3 --create-dirs -o " & quoteShell(partial) & " " & quoteShell(nativeUrl) &
          " && mv " & quoteShell(partial) & " " & quoteShell(nativeArchive)
    fetched = gorgeEx(fetch)
  when fetched.exitCode != 0 or not fileExists(nativeArchive):
    {.error: "eth_xmss_vrf could not download " & nativeUrl & ": " & fetched.output &
      "; pass -d:ethXmssVrfNativeDir=DIR to link a local libeth_xmss_vrf_native.a".}

when ethXmssVrfNativeDir.len > 0 and not fileExists(nativeArchive):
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
proc exvXmssSecretKeyFromSeed*(
  seed: ptr byte, seedLen: csize_t, logLifetime: uint32, output: ptr ptr ExvXmssSecretKey): int32 {.
  importc: "exv_xmss_secret_key_from_seed", header: exvHeader.}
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
proc exvVrfSecretKeyFromSeed*(
  seed: ptr byte, seedLen: csize_t, first, last: uint32, output: ptr ptr ExvVrfSecretKey): int32 {.
  importc: "exv_vrf_secret_key_from_seed", header: exvHeader.}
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
