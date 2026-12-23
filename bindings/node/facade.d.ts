/** Signatures are compatible only between builds with the same protocol version. */
export declare const PROTOCOL_VERSION: number

/**
 * A stateful leanXMSS secret key. Never sign two different messages at the same leaf index.
 */
export declare class XmssSecretKey {
  private constructor()
  static generate(): Promise<XmssSecretKey>
  static fromSeed(seed: Buffer): Promise<XmssSecretKey>
  static fromSeedPruned(seed: Buffer, b: number): Promise<XmssSecretKey>
  static fromBytes(data: Buffer): Promise<XmssSecretKey>
  static fromCacheBytes(seed: Buffer, publicKey: Buffer, cache: Buffer): Promise<XmssSecretKey>
  /** SECRET KEY MATERIAL: the 32-byte seed. */
  toBytes(): Buffer
  /** The key's cache, without any secret: its range, then the lowest level of its tree it stores. */
  cacheToBytes(): Buffer
  get publicKey(): Buffer
  /** The first leaf index the key signs at: always 0. */
  get firstLeafIndex(): number
  /** The last leaf index the key signs at: `2^b - 1`. */
  get lastLeafIndex(): number
  /** Resolves to a 2264-byte signature, which starts with `leafIndex`. */
  sign(message: Buffer, leafIndex: number): Promise<Buffer>
}

/** Throws if `signature` is not a valid leanXMSS signature of `message` under `publicKey`. */
export declare function verify(publicKey: Buffer, message: Buffer, signature: Buffer): void
