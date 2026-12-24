## Nim bindings for Ethereum post-quantum leanXMSS signatures and leanVRF.
##
## - **leanXMSS** is stateful: never sign two different messages at the same leaf index.
## - **leanVRF** is a slotted Merkle VRF over SHAKE256 (`2^32` slots, 40-byte output, 1320-byte proof).
## - Fallible calls return `Result[T, string]` and never raise; `xmssVerify` and `vrfVerify` return
##   `bool`. A panic caught by the native library or an invalid native status raises a `Defect`.

{.push raises: [], gcsafe.}

import
  results,
  ./eth_xmss_vrf/abi

export results

const
  SeedLen* = 32
  XmssMessageLen* = 40
  XmssPublicKeyLen* = 40
  XmssSignatureLen* = 2264
  VrfPublicKeyLen* = 40
  VrfOutputLen* = 40
  VrfProofLen* = 1320

type
  Seed* = array[SeedLen, byte]
  XmssMessage* = array[XmssMessageLen, byte]
  XmssPublicKey* = array[XmssPublicKeyLen, byte]
  XmssSignature* = array[XmssSignatureLen, byte]
  VrfPublicKey* = array[VrfPublicKeyLen, byte]
  VrfOutput* = array[VrfOutputLen, byte]
  VrfProof* = array[VrfProofLen, byte]

  XmssSecretKeyObj = object
    handle: ptr ExvXmssSecretKey

  XmssSecretKey* = ref XmssSecretKeyObj

  VrfSecretKeyObj = object
    handle: ptr ExvVrfSecretKey

  VrfSecretKey* = ref VrfSecretKeyObj

const
  statusOk = 0'i32
  statusError = 1'i32
  statusInvalid = 3'i32

proc `=copy`(dest: var XmssSecretKeyObj, source: XmssSecretKeyObj) {.error.}
proc `=destroy`(x: var XmssSecretKeyObj) =
  if not x.handle.isNil:
    exvXmssSecretKeyDestroy(x.handle)
    x.handle = nil

proc `=copy`(dest: var VrfSecretKeyObj, source: VrfSecretKeyObj) {.error.}
proc `=destroy`(x: var VrfSecretKeyObj) =
  if not x.handle.isNil:
    exvVrfSecretKeyDestroy(x.handle)
    x.handle = nil

proc close*(key: XmssSecretKey) =
  if not key.isNil and not key.handle.isNil:
    exvXmssSecretKeyDestroy(key.handle)
    key.handle = nil

proc close*(key: VrfSecretKey) =
  if not key.isNil and not key.handle.isNil:
    exvVrfSecretKeyDestroy(key.handle)
    key.handle = nil

proc freeBuffer(buf: ExvBuffer) =
  if not buf.data.isNil and buf.len != 0:
    exvBufferFree(buf.data, buf.len)

proc takeBytes(buf: ExvBuffer): Result[seq[byte], string] =
  defer: freeBuffer(buf)
  if buf.len == 0:
    return ok(newSeq[byte]())
  if buf.data.isNil:
    return err("native operation returned a null buffer with non-zero length")
  if buf.len > csize_t(high(int)):
    return err("native buffer length exceeds Nim int limit")
  let n = int(buf.len)
  var bytes = newSeq[byte](n)
  copyMem(addr bytes[0], buf.data, n)
  ok(bytes)

proc takeArray[N: static int](buf: ExvBuffer, kind: string): Result[array[N, byte], string] =
  defer: freeBuffer(buf)
  if buf.len != csize_t(N):
    return err("unexpected " & kind & " length: " & $buf.len)
  if buf.data.isNil:
    return err("native " & kind & " buffer is null")
  var arr: array[N, byte]
  copyMem(addr arr[0], buf.data, N)
  ok(arr)

proc lastErrorString(status: int32): string =
  var buf: ExvBuffer
  if exvLastError(addr buf) == statusOk:
    defer: freeBuffer(buf)
    if not buf.data.isNil and buf.len > 0 and buf.len <= csize_t(high(int)):
      let n = int(buf.len)
      result = newString(n)
      copyMem(addr result[0], buf.data, n)
      return
  result = "native eth-xmss-vrf operation failed with status " & $status

proc checkStatus(status: int32): Result[void, string] =
  if status == statusOk:
    return ok()
  let msg = lastErrorString(status)
  if status == statusError:
    return err(msg)
  raise newException(Defect, msg)

proc ptrOrNil(s: openArray[byte]): ptr byte =
  if s.len == 0: nil else: unsafeAddr s[0]

proc protocolVersion*(): uint32 =
  exvProtocolVersion()

# ---------------------------------------------------------------------------
# leanXMSS
# ---------------------------------------------------------------------------

proc requireXmssHandle(key: XmssSecretKey): Result[ptr ExvXmssSecretKey, string] =
  if key.isNil or key.handle.isNil:
    return err("XMSS secret key is closed")
  ok(key.handle)

proc wrapXmssKey(h: ptr ExvXmssSecretKey): Result[XmssSecretKey, string] =
  if h.isNil:
    return err("native operation returned a null XMSS secret-key handle")
  ok(XmssSecretKey(handle: h))

proc generate*(_: type XmssSecretKey): Result[XmssSecretKey, string] =
  var h: ptr ExvXmssSecretKey
  ?checkStatus(exvXmssSecretKeyGenerate(addr h))
  wrapXmssKey(h)

proc fromSeed*(_: type XmssSecretKey, seed: Seed): Result[XmssSecretKey, string] =
  XmssSecretKey.fromBytes(seed)

proc fromBytes*(_: type XmssSecretKey, data: openArray[byte]): Result[XmssSecretKey, string] =
  var h: ptr ExvXmssSecretKey
  ?checkStatus(exvXmssSecretKeyFromBytes(ptrOrNil(data), csize_t(data.len), addr h))
  wrapXmssKey(h)

proc fromSeedPruned*(_: type XmssSecretKey, seed: Seed, b: uint32): Result[XmssSecretKey, string] =
  var h: ptr ExvXmssSecretKey
  ?checkStatus(exvXmssSecretKeyFromSeedPruned(unsafeAddr seed[0], csize_t(seed.len), b, addr h))
  wrapXmssKey(h)

proc fromCacheBytes*(
    _: type XmssSecretKey, seed: Seed, publicKey: XmssPublicKey, cache: openArray[byte]
): Result[XmssSecretKey, string] =
  var h: ptr ExvXmssSecretKey
  ?checkStatus(exvXmssSecretKeyFromCacheBytes(
    unsafeAddr seed[0], csize_t(seed.len),
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    ptrOrNil(cache), csize_t(cache.len),
    addr h))
  wrapXmssKey(h)

proc toBytes*(key: XmssSecretKey): Result[Seed, string] =
  let handle = ?requireXmssHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvXmssSecretKeyToBytes(handle, addr buf))
  takeArray[SeedLen](buf, "XMSS secret key")

proc cacheToBytes*(key: XmssSecretKey): Result[seq[byte], string] =
  let handle = ?requireXmssHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvXmssSecretKeyCacheToBytes(handle, addr buf))
  takeBytes(buf)

proc publicKey*(key: XmssSecretKey): Result[XmssPublicKey, string] =
  let handle = ?requireXmssHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvXmssSecretKeyPublicKey(handle, addr buf))
  takeArray[XmssPublicKeyLen](buf, "XMSS public key")

proc leafIndices*(key: XmssSecretKey): Result[(uint32, uint32), string] =
  let handle = ?requireXmssHandle(key)
  var first, last: uint32
  ?checkStatus(exvXmssSecretKeyLeafIndices(handle, addr first, addr last))
  ok((first, last))

proc sign*(key: XmssSecretKey, message: XmssMessage, leafIndex: uint32): Result[XmssSignature, string] =
  let handle = ?requireXmssHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvXmssSecretKeySign(
    handle, unsafeAddr message[0], csize_t(message.len), leafIndex, addr buf))
  takeArray[XmssSignatureLen](buf, "XMSS signature")

proc xmssVerify*(publicKey: XmssPublicKey, message: XmssMessage, signature: XmssSignature): bool =
  let status = exvXmssVerify(
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    unsafeAddr message[0], csize_t(message.len),
    unsafeAddr signature[0], csize_t(signature.len))
  if status == statusOk:
    return true
  if status == statusInvalid:
    return false
  raise newException(Defect, lastErrorString(status))

# ---------------------------------------------------------------------------
# leanVRF
# ---------------------------------------------------------------------------

proc requireVrfHandle(key: VrfSecretKey): Result[ptr ExvVrfSecretKey, string] =
  if key.isNil or key.handle.isNil:
    return err("VRF secret key is closed")
  ok(key.handle)

proc wrapVrfKey(h: ptr ExvVrfSecretKey): Result[VrfSecretKey, string] =
  if h.isNil:
    return err("native operation returned a null VRF secret-key handle")
  ok(VrfSecretKey(handle: h))

proc generate*(_: type VrfSecretKey): Result[VrfSecretKey, string] =
  var h: ptr ExvVrfSecretKey
  ?checkStatus(exvVrfSecretKeyGenerate(addr h))
  wrapVrfKey(h)

proc fromSeed*(_: type VrfSecretKey, seed: Seed): Result[VrfSecretKey, string] =
  VrfSecretKey.fromBytes(seed)

proc fromBytes*(_: type VrfSecretKey, data: openArray[byte]): Result[VrfSecretKey, string] =
  var h: ptr ExvVrfSecretKey
  ?checkStatus(exvVrfSecretKeyFromBytes(ptrOrNil(data), csize_t(data.len), addr h))
  wrapVrfKey(h)

proc fromSeedPruned*(_: type VrfSecretKey, seed: Seed, first, last: uint32): Result[VrfSecretKey, string] =
  var h: ptr ExvVrfSecretKey
  ?checkStatus(exvVrfSecretKeyFromSeedPruned(
    unsafeAddr seed[0], csize_t(seed.len), first, last, addr h))
  wrapVrfKey(h)

proc fromCacheBytes*(
    _: type VrfSecretKey, seed: Seed, publicKey: VrfPublicKey, cache: openArray[byte]
): Result[VrfSecretKey, string] =
  var h: ptr ExvVrfSecretKey
  ?checkStatus(exvVrfSecretKeyFromCacheBytes(
    unsafeAddr seed[0], csize_t(seed.len),
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    ptrOrNil(cache), csize_t(cache.len),
    addr h))
  wrapVrfKey(h)

proc toBytes*(key: VrfSecretKey): Result[Seed, string] =
  let handle = ?requireVrfHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvVrfSecretKeyToBytes(handle, addr buf))
  takeArray[SeedLen](buf, "VRF secret key")

proc cacheToBytes*(key: VrfSecretKey): Result[seq[byte], string] =
  let handle = ?requireVrfHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvVrfSecretKeyCacheToBytes(handle, addr buf))
  takeBytes(buf)

proc publicKey*(key: VrfSecretKey): Result[VrfPublicKey, string] =
  let handle = ?requireVrfHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvVrfSecretKeyPublicKey(handle, addr buf))
  takeArray[VrfPublicKeyLen](buf, "VRF public key")

proc slots*(key: VrfSecretKey): Result[(uint32, uint32), string] =
  let handle = ?requireVrfHandle(key)
  var first, last: uint32
  ?checkStatus(exvVrfSecretKeySlots(handle, addr first, addr last))
  ok((first, last))

proc prove*(key: VrfSecretKey, slot: uint32): Result[VrfProof, string] =
  let handle = ?requireVrfHandle(key)
  var buf: ExvBuffer
  ?checkStatus(exvVrfSecretKeyProve(handle, slot, addr buf))
  takeArray[VrfProofLen](buf, "VRF proof")

proc vrfVerify*(publicKey: VrfPublicKey, slot: uint64, proof: VrfProof): bool =
  let status = exvVrfVerify(
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    slot,
    unsafeAddr proof[0], csize_t(proof.len))
  if status == statusOk:
    return true
  if status == statusInvalid:
    return false
  raise newException(Defect, lastErrorString(status))
