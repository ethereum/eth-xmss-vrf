## Declarations of the internal `exv_*` bridge ABI and the link flags for its static archive.
##
## The archive is cached at `native/<target>/<sha256>/libeth_xmss_vrf_native.a` inside this package.
## When `-d:ethXmssVrfNativeDir=DIR` is not set, `abi.nim` downloads
## `eth-xmss-vrf-native-<target>.a` from the release's GitHub Release over HTTPS and verifies its
## SHA-256 digest against the pinned per-target checksum (embedded on checksum-pinned
## `nim-v<version>` tags, or overridden via `-d:ethXmssVrfNativeSha256=<64-hex>`) before caching
## and on every subsequent build before linking. Pass `-d:ethXmssVrfNativeUrl=URL` to override the
## download base URL (HTTPS required unless `-d:ethXmssVrfAllowInsecureUrl` is also set), or
## `-d:ethXmssVrfNativeDir=DIR` to link a local `libeth_xmss_vrf_native.a` directly (offline builds
## / custom targets).

{.push raises: [], gcsafe.}

from std/os import parentDir, `/`, fileExists

const
  ethXmssVrfVersion = "0.8.0" # x-release-please-version
  ethXmssVrfNativeDir {.strdefine.} = ""
  ethXmssVrfNativeUrl {.strdefine, used.} =
    "https://github.com/ethereum/eth-xmss-vrf/releases/download/v" & ethXmssVrfVersion
  ethXmssVrfNativeSha256 {.strdefine, used.} = ""
  ethXmssVrfAllowInsecureUrl {.booldefine, used.} = false
  packageDir = currentSourcePath().parentDir().parentDir()
  exvHeader = packageDir / "include" / "eth_xmss_vrf_native.h"

when hostOS == "windows":
  from std/os import quoteShellWindows
  func quoteHostShell(s: string): string {.compileTime.} = quoteShellWindows(s)
else:
  from std/os import quoteShellPosix
  func quoteHostShell(s: string): string {.compileTime.} = quoteShellPosix(s)

const
  bundledTarget {.used.} =
    when defined(linux) and not defined(musl) and not defined(android) and defined(amd64):
      "x86_64-linux-gnu"
    elif defined(linux) and not defined(musl) and not defined(android) and defined(arm64):
      "aarch64-linux-gnu"
    elif defined(macosx) and (defined(amd64) or defined(arm64)):
      "universal-macos"
    elif defined(windows) and defined(amd64) and not defined(vcc):
      "x86_64-windows-gnu"
    else:
      ""

  # Per-target SHA-256 digests of `eth-xmss-vrf-native-<target>.a`.
  # Empty on development refs and `v<version>`; populated automatically on the
  # checksum-pinned `nim-v<version>` tag by `bindings/nim/scripts/pin-checksums.sh`.
  bundledSha256 {.used.} =
    when bundledTarget == "x86_64-linux-gnu":
      "cbf6b0b0bb1050c8ec00d8dbe691c14c107c3ef8dcfdcb3471f21557b96b1577" # eth-xmss-vrf-sha256: x86_64-linux-gnu
    elif bundledTarget == "aarch64-linux-gnu":
      "c7f26315b64babd89fc7105d39eac56666af28737092a9c6c44e8cd927e7c616" # eth-xmss-vrf-sha256: aarch64-linux-gnu
    elif bundledTarget == "universal-macos":
      "6e9639dfd59bce08d0190debf509dca63d8725e862e8d21089f8ad0948627112" # eth-xmss-vrf-sha256: universal-macos
    elif bundledTarget == "x86_64-windows-gnu":
      "f58246fa146ef46735f47781fb2e41f7dcee494dcfafc66a29813c216d2635db" # eth-xmss-vrf-sha256: x86_64-windows-gnu
    else:
      ""

when ethXmssVrfNativeDir.len > 0:
  when ethXmssVrfNativeSha256.len > 0:
    {.error: "cannot combine -d:ethXmssVrfNativeDir with -d:ethXmssVrfNativeSha256".}
  const nativeArchive = ethXmssVrfNativeDir / "libeth_xmss_vrf_native.a"
  when not fileExists(nativeArchive):
    {.error: "missing native archive: " & nativeArchive & " (pass -d:ethXmssVrfNativeDir=DIR)".}
else:
  from std/strutils import startsWith, strip, toLowerAscii

  func isSha256Hex(s: string): bool {.compileTime.} =
    if s.len != 64:
      return false
    for c in s:
      if c notin {'0'..'9', 'a'..'f'}:
        return false
    true

  when bundledTarget.len == 0:
    {.error: "eth_xmss_vrf has no prebuilt native archive for this target; pass -d:ethXmssVrfNativeDir=DIR".}
  const
    expectedSha256 =
      (if ethXmssVrfNativeSha256.len > 0: ethXmssVrfNativeSha256 else: bundledSha256).strip().toLowerAscii()
  when not isSha256Hex(expectedSha256):
    when ethXmssVrfNativeSha256.len > 0:
      {.error: "invalid -d:ethXmssVrfNativeSha256 value (expected 64 lowercase/uppercase hex characters)".}
    else:
      {.error: "eth_xmss_vrf has no pinned SHA-256 digest for " & bundledTarget &
        " on this ref; depend on #nim-v" & ethXmssVrfVersion &
        ", pass -d:ethXmssVrfNativeSha256=<64-hex>, or pass -d:ethXmssVrfNativeDir=DIR".}
  const
    nativeArchive = packageDir / "native" / bundledTarget / expectedSha256 / "libeth_xmss_vrf_native.a"
    baseUrl = ethXmssVrfNativeUrl.strip(leading = false, chars = {'/'})
    nativeUrl = baseUrl & "/eth-xmss-vrf-native-" & bundledTarget & ".a"
  when not nativeUrl.startsWith("https://") and not ethXmssVrfAllowInsecureUrl:
    {.error: "eth_xmss_vrf refuses non-HTTPS archive URL: " & nativeUrl &
      " (pass -d:ethXmssVrfAllowInsecureUrl to override)".}
  const
    fetchScript =
      when hostOS == "windows":
        packageDir / "eth_xmss_vrf" / "fetch_native.ps1"
      else:
        packageDir / "eth_xmss_vrf" / "fetch_native.sh"
    fetchAndVerify =
      when hostOS == "windows":
        "powershell.exe -NoProfile -NonInteractive -ExecutionPolicy Bypass -File " &
          quoteHostShell(fetchScript) & " " &
          quoteHostShell(nativeArchive) & " " &
          quoteHostShell(nativeUrl) & " " &
          quoteHostShell(expectedSha256)
      else:
        "sh " & quoteHostShell(fetchScript) & " " &
          quoteHostShell(nativeArchive) & " " &
          quoteHostShell(nativeUrl) & " " &
          quoteHostShell(expectedSha256)
    fetched = gorgeEx(fetchAndVerify)
  when fetched.exitCode != 0 or not fileExists(nativeArchive):
    {.error: "eth_xmss_vrf failed to fetch/verify " & nativeUrl & ": " & fetched.output &
      "; pass -d:ethXmssVrfNativeDir=DIR to link a local libeth_xmss_vrf_native.a".}

{.passl: quoteHostShell(nativeArchive).}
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
proc exvXmssSecretKeyPrepareSubtree*(key: ptr ExvXmssSecretKey, leafIndex: uint32): int32 {.
  importc: "exv_xmss_secret_key_prepare_subtree", header: exvHeader.}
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
