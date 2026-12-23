import std/[os, strutils]
import unittest2
import ../lean_xmss

func filled[N: static int](v: byte): array[N, byte] =
  for i in 0 ..< N:
    result[i] = v

func unhex(s: string): seq[byte] =
  result = newSeq[byte](s.len div 2)
  for i in 0 ..< result.len:
    result[i] = byte(parseHexInt(s[2 * i .. 2 * i + 1]))

suite "lean_xmss":
  test "signs, verifies, and reloads from cache":
    let
      seed = filled[XmssSeedLen](7'u8)
      message = filled[XmssMessageLen](0x42'u8)
      other = filled[XmssMessageLen](0x43'u8)

    check:
      XmssSecretKey.fromSeedPruned(seed, 33'u32).isErr()
      XmssSecretKey.fromBytes(seed[0 .. ^2]).isErr()
    let key = XmssSecretKey.fromSeedPruned(seed, 3'u32).expect("key")
    check:
      key.leafIndices().expect("range") == (0'u32, 7'u32)
      key.toBytes().expect("seed") == seed
      key.sign(message, 8'u32).isErr()

    let
      pk = key.publicKey().expect("pk")
      sig = key.sign(message, 5'u32).expect("sig")
    check:
      xmssVerify(pk, message, sig)
      not xmssVerify(pk, other, sig)

    let
      cache = key.cacheToBytes().expect("cache")
      loaded = XmssSecretKey.fromCacheBytes(seed, pk, cache).expect("loaded")
    check:
      loaded.publicKey().expect("pk") == pk
      loaded.sign(message, 5'u32).expect("sig") == sig
      XmssSecretKey.fromCacheBytes(seed, pk, cache.toOpenArray(1, cache.high)).isErr()
      leanXmssProtocolVersion() >= 1'u32

    loaded.close()
    check loaded.publicKey().isErr()

  test "known answer verifies and all reject vectors fail":
    let
      fixtures = currentSourcePath().parentDir().parentDir().parentDir().parentDir() / "tests" / "lean_xmss"
      parts = readFile(fixtures / "known_answer.hex").strip().splitWhitespace()
      pkBytes = unhex(parts[0])
      sigBytes = unhex(parts[1])
    var
      pk: XmssPublicKey
      msg: XmssMessage
      sig: XmssSignature
    copyMem(addr pk[0], unsafeAddr pkBytes[0], pk.len)
    copyMem(addr sig[0], unsafeAddr sigBytes[0], sig.len)
    for i in 0 ..< msg.len:
      msg[i] = byte((7 * i + 3) mod 256)
    check xmssVerify(pk, msg, sig)

    let lines = readFile(fixtures / "known_answer_rejects.hex").strip().splitLines()
    check lines.len == 11
    for line in lines:
      let
        fields = line.splitWhitespace()
        raw = unhex(fields[1 .. ^1].join(""))
      var
        rpk: XmssPublicKey
        rmsg: XmssMessage
        rsig: XmssSignature
      copyMem(addr rpk[0], unsafeAddr raw[0], rpk.len)
      copyMem(addr rmsg[0], unsafeAddr raw[40], rmsg.len)
      copyMem(addr rsig[0], unsafeAddr raw[80], rsig.len)
      check not xmssVerify(rpk, rmsg, rsig)
