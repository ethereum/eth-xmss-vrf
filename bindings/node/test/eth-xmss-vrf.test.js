const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const test = require('node:test')

const exv = require('../index.js')

const seed = (byte) => new Uint8Array(exv.SEED_LEN).fill(byte)
const toSabViews = (...bufs) => {
  const sab = new SharedArrayBuffer(bufs.reduce((n, b) => n + b.length, 0))
  let offset = 0
  return bufs.map((b) => {
    const view = new Uint8Array(sab, offset, b.length)
    view.set(b)
    offset += b.length
    return view
  })
}
const REPO_ROOT = path.resolve(__dirname, '..', '..', '..')
const KNOWN_ANSWER = path.join(REPO_ROOT, 'tests', 'lean_xmss', 'known_answer.hex')
const REJECTS = path.join(REPO_ROOT, 'tests', 'lean_xmss', 'known_answer_rejects.hex')
const VRF_ROOT = Buffer.from(
  '7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca',
  'hex',
)

test('XMSS signs and verifies across range (Uint8Array and Buffer)', async () => {
  const message = new Uint8Array(exv.XMSS_MESSAGE_LEN).fill(0x42)
  const other = Buffer.alloc(exv.XMSS_MESSAGE_LEN, 0x43)

  const key = await exv.XmssSecretKey.fromSeed(seed(1), 3)
  assert.equal(key.firstLeafIndex, 0)
  assert.equal(key.lastLeafIndex, 7)
  assert.equal(key.publicKey.length, exv.XMSS_PUBLIC_KEY_LEN)

  assert.equal(await key.prepareSubtree(5), undefined)
  assert.equal(await key.prepareSubtree(5), undefined)

  const signature = await key.sign(message, 5)
  assert.equal(signature.length, exv.XMSS_SIGNATURE_LEN)
  assert.equal(signature.readUInt32BE(0), 5)

  assert.equal(exv.xmssVerify(key.publicKey, message, signature), true)
  assert.equal(exv.xmssVerify(key.publicKey, other, signature), false)

  const moved = Buffer.from(signature)
  moved.writeUInt32BE(6, 0)
  assert.equal(exv.xmssVerify(key.publicKey, message, moved), false)

  assert.throws(() => exv.xmssVerify(key.publicKey.subarray(1), message, signature))
  assert.throws(() => exv.xmssVerify(key.publicKey, message.subarray(1), signature))
  assert.throws(() => exv.xmssVerify(key.publicKey, message, signature.subarray(1)))

  await assert.rejects(key.prepareSubtree(8), /outside the key's range/)
  await assert.rejects(key.prepareSubtree(-1), /integer in \[0/)
  await assert.rejects(key.prepareSubtree(1.5), /integer in \[0/)
  await assert.rejects(key.prepareSubtree(2 ** 32), /integer in \[0/)
  await assert.rejects(key.sign(message, 8), /outside the key's range/)
  await assert.rejects(exv.XmssSecretKey.fromSeed(seed(1), 33), /above 32/)
  await assert.rejects(exv.XmssSecretKey.fromSeed(seed(1), -1), /integer in \[0/)
  await assert.rejects(exv.XmssSecretKey.fromSeed(seed(1), 1.5), /integer in \[0/)
})

test('bad argument lengths reject promises consistently', async () => {
  await assert.rejects(exv.XmssSecretKey.fromSeed(Buffer.alloc(31, 1), 3), /seed must be 32 bytes/)
  await assert.rejects(exv.VrfSecretKey.fromSeed(Buffer.alloc(31, 1), 0, 10), /seed must be 32 bytes/)
})

test('XMSS round trips secret key through bytes and cache', async () => {
  const message = Buffer.alloc(exv.XMSS_MESSAGE_LEN, 7)
  const key = await exv.XmssSecretKey.fromSeed(seed(7), 4)
  const cache = key.cacheToBytes()

  const restored = await exv.XmssSecretKey.fromSeed(key.toBytes(), 4)
  assert.deepEqual(restored.publicKey, key.publicKey)

  const loaded = await exv.XmssSecretKey.fromCacheBytes(seed(7), key.publicKey, cache)
  assert.deepEqual(loaded.publicKey, key.publicKey)
  assert.deepEqual([loaded.firstLeafIndex, loaded.lastLeafIndex], [0, 15])
  assert.deepEqual(loaded.cacheToBytes(), cache)
  const signature = await loaded.sign(message, 3)
  assert.deepEqual(signature, await key.sign(message, 3))
  assert.equal(exv.xmssVerify(key.publicKey, message, signature), true)

  const tampered = Buffer.from(cache)
  tampered[tampered.length - 1] ^= 1
  const other = (await exv.XmssSecretKey.fromSeed(seed(8), 4)).publicKey
  for (const [publicKey, bytes] of [[key.publicKey, cache.subarray(1)], [key.publicKey, tampered], [other, cache]]) {
    await assert.rejects(exv.XmssSecretKey.fromCacheBytes(seed(7), publicKey, bytes), /not this key's tree cache/)
  }
})

test('VRF reproduces pinned root, proves, verifies, and reloads cache', async () => {
  const key = await exv.VrfSecretKey.fromSeed(seed(9), 100, 199)
  assert.deepEqual(key.publicKey, VRF_ROOT)
  assert.equal(key.firstSlot, 100)
  assert.equal(key.lastSlot, 199)
  assert.deepEqual(key.toBytes(), Buffer.from(seed(9)))

  const proof = await key.prove(150)
  assert.equal(proof.length, exv.VRF_PROOF_LEN)
  assert.equal(exv.vrfVerify(VRF_ROOT, 150, proof), true)
  assert.equal(exv.vrfVerify(VRF_ROOT, 150n, proof), true)
  assert.equal(exv.vrfVerify(VRF_ROOT, 151, proof), false)
  assert.equal(exv.vrfVerify(VRF_ROOT, 150n + (1n << 32n), proof), false)

  const [sabVrfPk, sabProof] = toSabViews(VRF_ROOT, proof)
  assert.equal(exv.vrfVerify(sabVrfPk, 150, sabProof), true)
  assert.throws(() => exv.vrfVerify(sabVrfPk, 150, sabProof.subarray(1)))

  const cache = key.cacheToBytes()
  const loaded = await exv.VrfSecretKey.fromCacheBytes(seed(9), VRF_ROOT, cache)
  assert.deepEqual(loaded.cacheToBytes(), cache)
  assert.deepEqual(await loaded.prove(150), proof)

  await assert.rejects(exv.VrfSecretKey.fromSeed(seed(9), 5, 4), /empty/)
  await assert.rejects(key.prove(99), /outside the key's range/)
  await assert.rejects(key.prove(200), /outside the key's range/)
  await assert.rejects(exv.VrfSecretKey.fromCacheBytes(seed(9), VRF_ROOT, cache.subarray(1)), /not this key's tree cache/)
  assert.throws(() => exv.vrfVerify(VRF_ROOT, 150, proof.subarray(1)))

  // uint64 boundary cases (number & BigInt)
  assert.equal(exv.vrfVerify(VRF_ROOT, (1n << 64n) - 1n, proof), false)
  for (const badSlot of [Number.NaN, Number.POSITIVE_INFINITY, -1, 1.5, 2 ** 53, -1n, 1n << 64n]) {
    assert.throws(() => exv.vrfVerify(VRF_ROOT, badSlot, proof))
  }
})

test('XMSS known answer verifies and all reject vectors fail', () => {
  const [pkHex, sigHex] = fs.readFileSync(KNOWN_ANSWER, 'utf8').trim().split(/\s+/)
  const pk = Buffer.from(pkHex, 'hex')
  const sig = Buffer.from(sigHex, 'hex')
  const msg = Buffer.from(Array.from({ length: 40 }, (_, i) => (7 * i + 3) % 256))
  assert.equal(exv.xmssVerify(pk, msg, sig), true)

  const [sabPk, sabMsg, sabSig] = toSabViews(pk, msg, sig)
  assert.equal(exv.xmssVerify(sabPk, sabMsg, sabSig), true)
  assert.throws(() => exv.xmssVerify(sabPk, sabMsg, sabSig.subarray(1)))

  const moved = Buffer.from(sig)
  moved.writeUInt32BE((sig.readUInt32BE(0) + 1) >>> 0, 0)
  assert.equal(exv.xmssVerify(pk, msg, moved), false)

  const lines = fs.readFileSync(REJECTS, 'utf8').trim().split('\n')
  assert.equal(lines.length, 11)
  for (const line of lines) {
    const space = line.indexOf(' ')
    const name = line.slice(0, space)
    const raw = Buffer.from(line.slice(space + 1).replace(/\s+/g, ''), 'hex')
    const rpk = raw.subarray(0, 40)
    const rmsg = raw.subarray(40, 80)
    const rsig = raw.subarray(80)
    assert.equal(exv.xmssVerify(rpk, rmsg, rsig), false, `expected reject for ${name}`)
  }
})

test('VRF known answers verify, reload cache, and all reject vectors fail', async () => {
  const vrfDir = path.join(REPO_ROOT, 'tests', 'lean_vrf')
  const validLines = fs.readFileSync(path.join(vrfDir, 'known_answer.hex'), 'utf8').trim().split('\n')
  assert.equal(validLines.length, 4)
  for (const line of validLines) {
    const [name, seedHex, firstS, lastS, slotS, pkHex, proofHex] = line.split(/\s+/)
    const s = Buffer.from(seedHex, 'hex')
    const first = Number(firstS)
    const last = Number(lastS)
    const slot = Number(slotS)
    const expectedPk = Buffer.from(pkHex, 'hex')
    const expectedProof = Buffer.from(proofHex, 'hex')

    const key = await exv.VrfSecretKey.fromSeed(s, first, last)
    assert.deepEqual(key.publicKey, expectedPk, name)
    assert.deepEqual([key.firstSlot, key.lastSlot], [first, last], name)
    const proof = await key.prove(slot)
    assert.deepEqual(proof, expectedProof, name)
    assert.equal(exv.vrfVerify(expectedPk, BigInt(slotS), proof), true, name)

    const loaded = await exv.VrfSecretKey.fromCacheBytes(s, expectedPk, key.cacheToBytes())
    assert.deepEqual(await loaded.prove(slot), expectedProof, name)
  }

  const rejectLines = fs.readFileSync(path.join(vrfDir, 'known_answer_rejects.hex'), 'utf8').trim().split('\n')
  assert.equal(rejectLines.length, 11)
  for (const line of rejectLines) {
    const [name, pkHex, slotS, proofHex] = line.split(/\s+/)
    const pk = Buffer.from(pkHex, 'hex')
    const slot = BigInt(slotS)
    const proof = Buffer.from(proofHex, 'hex')
    assert.equal(exv.vrfVerify(pk, slot, proof), false, `expected VRF reject for ${name}`)
  }
})

test('exports size constants', () => {
  assert.equal(exv.SEED_LEN, 32)
  assert.equal(exv.XMSS_PUBLIC_KEY_LEN, 40)
  assert.equal(exv.XMSS_MESSAGE_LEN, 40)
  assert.equal(exv.XMSS_SIGNATURE_LEN, 2264)
  assert.equal(exv.XMSS_LOG_LIFETIME, 32)
  assert.equal(exv.VRF_PUBLIC_KEY_LEN, 40)
  assert.equal(exv.VRF_OUTPUT_LEN, 40)
  assert.equal(exv.VRF_PROOF_LEN, 1320)
  assert.equal(exv.VRF_TREE_DEPTH, 32)
})
