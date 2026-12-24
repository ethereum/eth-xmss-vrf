package org.ethereum.ethxmssvrf;

/** Entry points for Ethereum leanXMSS signature verification, leanVRF verification, and protocol metadata. */
public final class EthXmssVrf {
    public static final int SEED_LENGTH = Native.SEED_LENGTH;
    public static final int XMSS_PUBLIC_KEY_LENGTH = Native.XMSS_PUBLIC_KEY_LENGTH;
    public static final int XMSS_MESSAGE_LENGTH = Native.XMSS_MESSAGE_LENGTH;
    public static final int XMSS_SIGNATURE_LENGTH = Native.XMSS_SIGNATURE_LENGTH;
    public static final int VRF_PUBLIC_KEY_LENGTH = Native.VRF_PUBLIC_KEY_LENGTH;
    public static final int VRF_OUTPUT_LENGTH = Native.VRF_OUTPUT_LENGTH;
    public static final int VRF_PROOF_LENGTH = Native.VRF_PROOF_LENGTH;

    private EthXmssVrf() {}

    /** Wire-format protocol version. */
    public static int protocolVersion() {
        return Native.protocolVersion();
    }

    /**
     * Returns whether the 2264-byte leanXMSS signature is valid for the public key and message.
     *
     * @throws NullPointerException if any argument is null
     * @throws IllegalArgumentException if any argument has the wrong byte length
     */
    public static boolean xmssVerify(byte[] publicKey, byte[] message, byte[] signature) {
        return Native.xmssVerify(
            Native.requireLength(publicKey, Native.XMSS_PUBLIC_KEY_LENGTH, "publicKey"),
            Native.requireLength(message, Native.XMSS_MESSAGE_LENGTH, "message"),
            Native.requireLength(signature, Native.XMSS_SIGNATURE_LENGTH, "signature"));
    }

    /**
     * Returns whether the 1320-byte leanVRF proof opens {@code slot} (interpreted as unsigned
     * 64-bit) under the 40-byte {@code publicKey}. The 40-byte VRF output is the first 40 bytes of
     * {@code proof}.
     *
     * @throws NullPointerException if any argument is null
     * @throws IllegalArgumentException if any argument has the wrong byte length
     */
    public static boolean vrfVerify(byte[] publicKey, long slot, byte[] proof) {
        return Native.vrfVerify(
            Native.requireLength(publicKey, Native.VRF_PUBLIC_KEY_LENGTH, "publicKey"),
            slot,
            Native.requireLength(proof, Native.VRF_PROOF_LENGTH, "proof"));
    }
}
