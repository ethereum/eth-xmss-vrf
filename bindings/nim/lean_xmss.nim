## Nim bindings for leanXMSS post-quantum signatures.
##
## - **leanXMSS** is stateful: a key signs at `2^32` leaf indices, and must never sign two
##   different messages at the same leaf index.
## - Public keys and messages are 40 bytes; signatures are 2264-byte arrays whose first four bytes
##   are the leaf index, big-endian.
## - Fallible calls return `Result[T, string]` and never raise; `verify` returns `bool`. A panic
##   caught by the native library or an invalid native status raises a `Defect`.
## - `SecretKey` owns a native handle. The garbage collector frees the handle once nothing refers
##   to it; `close` frees it immediately, after which every call on that value returns an error.
##   **Do not `close` a value while another thread uses it.**

{.push raises: [], gcsafe.}

import
  results,
  ./lean_xmss/abi

export results

const
  MessageLen* = 40
  PublicKeyLen* = 40
  SeedLen* = 32
  SignatureLen* = 2264

type
  Message* = array[MessageLen, byte]
  Seed* = array[SeedLen, byte]
  PublicKey* = array[PublicKeyLen, byte]
  Signature* = array[SignatureLen, byte]

  SecretKeyObj = object
    handle: ptr LxmssSecretKey

  SecretKey* = ref SecretKeyObj

const
  statusOk = 0'i32
  statusError = 1'i32
  statusInvalidSignature = 3'i32

proc `=copy`(dest: var SecretKeyObj, source: SecretKeyObj) {.error.}

proc `=destroy`(x: var SecretKeyObj) =
  if not x.handle.isNil:
    lxmssSecretKeyDestroy(x.handle)
    x.handle = nil

proc close*(key: SecretKey) =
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
    defer: freeBuffer(buf)
    if not buf.data.isNil and buf.len > 0 and buf.len <= csize_t(high(int)):
      let n = int(buf.len)
      result = newString(n)
      copyMem(addr result[0], buf.data, n)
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

proc requireHandle(key: SecretKey): Result[ptr LxmssSecretKey, string] =
  if key.isNil or key.handle.isNil:
    return err("secret key is closed")
  ok(key.handle)

proc wrapKey(h: ptr LxmssSecretKey): Result[SecretKey, string] =
  if h.isNil:
    return err("native operation returned a null secret-key handle")
  ok(SecretKey(handle: h))

proc protocolVersion*(): uint32 =
  lxmssProtocolVersion()

proc generate*(_: type SecretKey): Result[SecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyGenerate(addr h))
  wrapKey(h)

proc fromSeed*(_: type SecretKey, seed: Seed): Result[SecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromBytes(unsafeAddr seed[0], csize_t(seed.len), addr h))
  wrapKey(h)

proc fromBytes*(_: type SecretKey, data: openArray[byte]): Result[SecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromBytes(ptrOrNil(data), csize_t(data.len), addr h))
  wrapKey(h)

proc fromSeedPruned*(_: type SecretKey, seed: Seed, b: uint32): Result[SecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromSeedPruned(unsafeAddr seed[0], csize_t(seed.len), b, addr h))
  wrapKey(h)

proc fromCacheBytes*(
    _: type SecretKey, seed: Seed, publicKey: PublicKey, cache: openArray[byte]
): Result[SecretKey, string] =
  var h: ptr LxmssSecretKey
  ?checkStatus(lxmssSecretKeyFromCacheBytes(
    unsafeAddr seed[0], csize_t(seed.len),
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    ptrOrNil(cache), csize_t(cache.len),
    addr h))
  wrapKey(h)

proc toBytes*(key: SecretKey): Result[Seed, string] =
  let handle = ?requireHandle(key)
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeyToBytes(handle, addr buf))
  takeArray[SeedLen](buf, "secret key")

proc cacheToBytes*(key: SecretKey): Result[seq[byte], string] =
  let handle = ?requireHandle(key)
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeyCacheToBytes(handle, addr buf))
  takeBytes(buf)

proc publicKey*(key: SecretKey): Result[PublicKey, string] =
  let handle = ?requireHandle(key)
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeyPublicKey(handle, addr buf))
  takeArray[PublicKeyLen](buf, "public key")

proc leafIndices*(key: SecretKey): Result[(uint32, uint32), string] =
  let handle = ?requireHandle(key)
  var first, last: uint32
  ?checkStatus(lxmssSecretKeyLeafIndices(handle, addr first, addr last))
  ok((first, last))

proc sign*(key: SecretKey, message: Message, leafIndex: uint32): Result[Signature, string] =
  let handle = ?requireHandle(key)
  var buf: LxmssBuffer
  ?checkStatus(lxmssSecretKeySign(
    handle, unsafeAddr message[0], csize_t(message.len), leafIndex, addr buf))
  takeArray[SignatureLen](buf, "signature")

proc verify*(publicKey: PublicKey, message: Message, signature: Signature): bool =
  let status = lxmssVerify(
    unsafeAddr publicKey[0], csize_t(publicKey.len),
    unsafeAddr message[0], csize_t(message.len),
    unsafeAddr signature[0], csize_t(signature.len))
  if status == statusOk:
    return true
  if status == statusInvalidSignature:
    return false
  raise newException(Defect, lastErrorString(status))
