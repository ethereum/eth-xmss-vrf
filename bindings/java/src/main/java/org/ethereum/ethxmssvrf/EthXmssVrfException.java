package org.ethereum.ethxmssvrf;

/** An unchecked native validation or cryptographic error from eth-xmss-vrf. */
public final class EthXmssVrfException extends RuntimeException {
    EthXmssVrfException(String message) {
        super(message);
    }
}
