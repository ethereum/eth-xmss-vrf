## Nim bindings for leanXMSS post-quantum signatures.
##
## - **leanXMSS** is stateful: a key signs at `2^32` leaf indices, and must never sign two
##   different messages at the same leaf index.
## - Public keys and messages are 40 bytes; signatures are 2264-byte arrays whose first four bytes
##   are the leaf index, big-endian.
## - Fallible calls return `Result[T, string]` and never raise; `xmssVerify` returns `bool`. A
##   panic caught by the native library or an invalid native status raises a `Defect`.
## - `XmssSecretKey` owns a native handle. The garbage collector frees the handle once nothing
##   refers to it; `close` frees it immediately, after which every call on that value returns an
##   error. **Do not `close` a value while another thread uses it.**

{.push raises: [], gcsafe.}

import
  results,
  ./lean_xmss/abi

export results

const
  XmssMessageLen* = 40
  XmssPublicKeyLen* = 40
  XmssSeedLen* = 32
  XmssSecretKeyLen* = 32
  XmssSignatureLen* = 2264

type
  XmssMessage* = array[XmssMessageLen, byte]
  XmssSeed* = array[XmssSeedLen, byte]
  XmssPublicKey* = array[XmssPublicKeyLen, byte]
  XmssSignature* = array[XmssSignatureLen, byte]

  XmssSecretKeyObj = object
    handle: ptr LxmssSecretKey

  XmssSecretKey* = ref XmssSecretKeyObj

const
  statusOk = 0'i32
  statusError = 1'i32
  statusPanic = 2'i32

proc `=copy`(dest: var XmssSecretKeyObj, source: XmssSecretKeyObj) {.error.}

proc `=destroy`(x: var XmssSecretKeyObj) =
  if not x.handle.isNil:
    lxmssSecretKeyDestroy(x.handle)
    x.handle = nil

proc close*(key: XmssSecretKey) =
  if not key.isNil and not key.handle.isNil:
    lxmssSecretKeyDestroy(key.handle)
    key.handle = nil

proc freeBuffer(buf: LxmssBuffer) =
  if not buf.data.isNil and buf.len != 0:
    lxmssBufferFree(buf.data, buf.len)

proc takeBytes(buf: LxmssBuffer): Result[seq[byte], string] =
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

proc takeArray[N: static int](buf: LxmssBuffer, kind: string): Result[array[N, byte], string] =
  defer: freeBuffer(buf)
  if buf.len != csize_t(N):
    return err("unexpected " & kind & " length: " & $buf.len)
  if buf.data.isNil:
    return err("native " & kind & " buffer is null")
  var arr: array[N, byte]
  copyMem(addr arr[0], buf.data, N)
  ok(arr)

proc lastErrorString(status: int32): string =
  var buf: LxmssBuffer
  if lxmssLastError(addr buf) == statusOk:
    let rawRes = takeBytes(buf)
    if rawRes.isOk and rawRes.get.len > 0:
      let raw = rawRes.get
      result = newString(raw.len)
      copyMem(addr result[0], unsafeAddr raw[0], raw.len)
      return
  result = "native lean-xmss operation failed with status " & $status

proc checkStatus(status: int32): Result[void, string] =
  if status == statusOk:
    return ok()
  let msg = lastErrorString(status)
  if status == statusError:
    return err(msg)
  raise newException(Defect, msg)

proc ptrOrNil(s: openArray[byte]): ptr byte =
  if s.len == 0: nil else: unsafeAddr s[0]

proc wrapKey(h: ptr LxmssSecretKey): Result[XmssSecretKey, string] =
  if h.isNil:
    return err("native operation returned a null secret-key handle")
  ok(XmssSecretKey(handle: h))

proc leanXmssProtocolVersion*(): uint32 =
  lxmssProtocolVersion()

proc generate*(_: type XmssSecretKey): Result[XmssSecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyGenerate(addr h))
  wrapKey(h)

proc fromSeed*(_: type XmssSecretKey, seed: XmssSeed): Result[XmssSecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromBytes(unsafeAddr seed[0], csize_t(seed.len), addr h))
  wrapKey(h)

proc fromBytes*(_: type XmssSecretKey, data: openArray[byte]): Result[XmssSecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromBytes(ptrOrNil(data), csize_t(data.len), addr h))
  wrapKey(h)

proc fromSeedPruned*(_: type XmssSecretKey, seed: XmssSeed, b: uint32): Result[XmssSecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromSeedPruned(unsafeAddr seed[0], csize_t(seed.len), b, addr h))
  wrapKey(h)

proc fromCacheBytes*(
    _: type XmssSecretKey, seed: XmssSeed, publicKey: XmssPublicKey, cache: openArray[byte]
): Result[XmssSecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromCacheBytes(
    unsafeAddr seed[0], csize_t(seed.len),
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    ptrOrNil(cache), csize_t(cache.len),
    addr h))
  wrapKey(h)

proc toBytes*(key: XmssSecretKey): Result[XmssSeed, string] =
  if key.isNil or key.handle.isNil:
    return err("secret key is closed")
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeyToBytes(key.handle, addr buf))
  takeArray[XmssSeedLen](buf, "secret key")

proc cacheToBytes*(key: XmssSecretKey): Result[seq[byte], string] =
  if key.isNil or key.handle.isNil:
    return err("secret key is closed")
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeyCacheToBytes(key.handle, addr buf))
  takeBytes(buf)

proc publicKey*(key: XmssSecretKey): Result[XmssPublicKey, string] =
  if key.isNil or key.handle.isNil:
    return err("secret key is closed")
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeyPublicKey(key.handle, addr buf))
  takeArray[XmssPublicKeyLen](buf, "public key")

proc leafIndices*(key: XmssSecretKey): Result[(uint32, uint32), string] =
  if key.isNil or key.handle.isNil:
    return err("secret key is closed")
  var first, last: uint32
  ?checkStatus(lxmssSecretKeyLeafIndices(key.handle, addr first, addr last))
  ok((first, last))

proc sign*(key: XmssSecretKey, message: XmssMessage, leafIndex: uint32): Result[XmssSignature, string] =
  if key.isNil or key.handle.isNil:
    return err("secret key is closed")
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeySign(
    key.handle, unsafeAddr message[0], csize_t(message.len), leafIndex, addr buf))
  takeArray[XmssSignatureLen](buf, "signature")

proc xmssVerify*(publicKey: XmssPublicKey, message: XmssMessage, signature: XmssSignature): bool =
  let status = lxmssVerify(
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    unsafeAddr message[0], csize_t(message.len),
    unsafeAddr signature[0], csize_t(signature.len))
  if status == statusOk:
    return true
  if status == statusError:
    return false
  if status == statusPanic:
    raise newException(Defect, lastErrorString(status))
  raise newException(Defect, "invalid native lean-xmss status: " & $status)
