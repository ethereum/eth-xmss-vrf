import assert from 'node:assert/strict'
import test from 'node:test'

import {
  PROTOCOL_VERSION,
  SEED_LEN,
  VRF_OUTPUT_LEN,
  VRF_PROOF_LEN,
  VRF_PUBLIC_KEY_LEN,
  VRF_TREE_DEPTH,
  VrfSecretKey,
  XMSS_LOG_LIFETIME,
  XMSS_MESSAGE_LEN,
  XMSS_PUBLIC_KEY_LEN,
  XMSS_SIGNATURE_LEN,
  XmssSecretKey,
  vrfVerify,
  xmssVerify,
} from '../index.js'

test('named imports resolve', () => {
  assert.equal(typeof xmssVerify, 'function')
  assert.equal(typeof vrfVerify, 'function')
  assert.ok(PROTOCOL_VERSION >= 1)
  assert.equal(SEED_LEN, 32)
  assert.equal(XMSS_PUBLIC_KEY_LEN, 40)
  assert.equal(XMSS_MESSAGE_LEN, 40)
  assert.equal(XMSS_SIGNATURE_LEN, 2264)
  assert.equal(XMSS_LOG_LIFETIME, 32)
  assert.equal(VRF_PUBLIC_KEY_LEN, 40)
  assert.equal(VRF_OUTPUT_LEN, 40)
  assert.equal(VRF_PROOF_LEN, 1320)
  assert.equal(VRF_TREE_DEPTH, 32)
  assert.equal(typeof XmssSecretKey.fromSeedPruned, 'function')
  assert.equal(typeof VrfSecretKey.fromSeedPruned, 'function')
})
