import std/[os, strutils]
import unittest2
import ../eth_xmss_vrf

func filled[N: static int](v: byte): array[N, byte] =
  for i in 0 ..< N:
    result[i] = v

func unhex(s: string): seq[byte] =
  result = newSeq[byte](s.len div 2)
  for i in 0 ..< result.len:
    result[i] = byte(parseHexInt(s[2 * i .. 2 * i + 1]))

suite "eth_xmss_vrf":
  test "XMSS signs, verifies, and reloads from cache":
    let
      seed = filled[SeedLen](7'u8)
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
      protocolVersion() >= 1'u32

    loaded.close()
    check loaded.publicKey().isErr()

  test "VRF proves, verifies, and reloads from cache":
    let
      seed = filled[SeedLen](9'u8)
      expectedRoot = unhex("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca")

    check VrfSecretKey.fromSeedPruned(seed, 5'u32, 4'u32).isErr()
    let key = VrfSecretKey.fromSeedPruned(seed, 100'u32, 199'u32).expect("vrf key")
    check:
      key.slots().expect("slots") == (100'u32, 199'u32)
      key.toBytes().expect("seed") == seed
      key.prove(99'u32).isErr()
      key.prove(200'u32).isErr()

    let pk = key.publicKey().expect("vrf pk")
    check @pk == expectedRoot

    let proof = key.prove(150'u32).expect("proof")
    check:
      vrfVerify(pk, 150'u64, proof)
      not vrfVerify(pk, 151'u64, proof)
      not vrfVerify(pk, 150'u64 + (1'u64 shl 32), proof)

    let
      cache = key.cacheToBytes().expect("vrf cache")
      loaded = VrfSecretKey.fromCacheBytes(seed, pk, cache).expect("loaded vrf")
    check:
      loaded.prove(150'u32).expect("proof") == proof
      VrfSecretKey.fromCacheBytes(seed, pk, cache.toOpenArray(1, cache.high)).isErr()

    loaded.close()
    check loaded.publicKey().isErr()

  test "XMSS known answer verifies and all reject vectors fail":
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

  test "VRF known answers verify, reload cache, and all reject vectors fail":
    let
      fixtures = currentSourcePath().parentDir().parentDir().parentDir().parentDir() / "tests" / "lean_vrf"
      validLines = readFile(fixtures / "known_answer.hex").strip().splitLines()
    check validLines.len == 4
    for line in validLines:
      let
        p = line.splitWhitespace()
        seedBytes = unhex(p[1])
        first = uint32(parseBiggestUInt(p[2]))
        last = uint32(parseBiggestUInt(p[3]))
        slot = uint32(parseBiggestUInt(p[4]))
        pkBytes = unhex(p[5])
        proofBytes = unhex(p[6])
      var
        seed: Seed
        expectedPk: VrfPublicKey
        expectedProof: VrfProof
      copyMem(addr seed[0], unsafeAddr seedBytes[0], seed.len)
      copyMem(addr expectedPk[0], unsafeAddr pkBytes[0], expectedPk.len)
      copyMem(addr expectedProof[0], unsafeAddr proofBytes[0], expectedProof.len)

      let key = VrfSecretKey.fromSeedPruned(seed, first, last).expect("vrf kat key")
      check:
        key.publicKey().expect("pk") == expectedPk
        key.slots().expect("slots") == (first, last)
        key.prove(slot).expect("proof") == expectedProof
        vrfVerify(expectedPk, uint64(slot), expectedProof)

      let
        cache = key.cacheToBytes().expect("cache")
        loaded = VrfSecretKey.fromCacheBytes(seed, expectedPk, cache).expect("loaded")
      check loaded.prove(slot).expect("proof") == expectedProof
      loaded.close()
      key.close()

    let rejectLines = readFile(fixtures / "known_answer_rejects.hex").strip().splitLines()
    check rejectLines.len == 11
    for line in rejectLines:
      let
        p = line.splitWhitespace()
        pkBytes = unhex(p[1])
        slot = uint64(parseBiggestUInt(p[2]))
        proofBytes = unhex(p[3])
      var
        pk: VrfPublicKey
        proof: VrfProof
      copyMem(addr pk[0], unsafeAddr pkBytes[0], pk.len)
      copyMem(addr proof[0], unsafeAddr proofBytes[0], proof.len)
      check not vrfVerify(pk, slot, proof)
