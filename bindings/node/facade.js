const native = require('./index.js')

const { XmssSecretKey } = native

const rejecting = (fn) =>
  function (...args) {
    try {
      return Promise.resolve(fn.apply(this, args))
    } catch (error) {
      return Promise.reject(error)
    }
  }

const XMSS_PRUNED = 'fromSeedPruned(seed, b)'
const refusingExtra = (name, takes, arity, hint, fn) =>
  async function (...args) {
    if (args.length > arity) {
      throw new TypeError(hint ? `${name} takes ${takes}: ${hint}` : `${name} takes ${takes}`)
    }
    return fn(...args)
  }

XmssSecretKey.generate = refusingExtra('generate', 'no argument', 0, `a pruned key is ${XMSS_PRUNED}`, native.generateXmssSecretKey)
XmssSecretKey.fromSeed = refusingExtra('fromSeed', 'the seed only', 1, `a pruned key is ${XMSS_PRUNED}`, native.xmssSecretKeyFromSeed)
XmssSecretKey.fromSeedPruned = refusingExtra(
  'fromSeedPruned',
  'the seed and b',
  2,
  null,
  native.xmssSecretKeyFromSeedPruned,
)
XmssSecretKey.fromBytes = refusingExtra('fromBytes', 'the bytes only', 1, `a pruned key is ${XMSS_PRUNED}`, native.xmssSecretKeyFromBytes)
XmssSecretKey.fromCacheBytes = rejecting(native.xmssSecretKeyFromCacheBytes)
XmssSecretKey.prototype.sign = rejecting(XmssSecretKey.prototype.sign)

module.exports.PROTOCOL_VERSION = native.PROTOCOL_VERSION
module.exports.XmssSecretKey = XmssSecretKey
module.exports.verify = native.verify
