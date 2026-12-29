#!/bin/sh
# Smoke-test an assembled Go module as an external dependency with NO Rust toolchain: a fresh Go
# module fetches it from PROXY_DIR (GOPROXY=file:// from assemble-module.sh) and signs/verifies
# XMSS + proves/verifies VRF.
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: $0 PROXY_DIR VERSION" >&2
    exit 64
fi

# Optionally preserve the executable that passed the smoke test (Linux only).
out=${ETH_XMSS_VRF_CONSUMER_OUT:-}
if [ -n "$out" ]; then
    case "$(uname -s):$out" in
        Linux:/*) ;;
        *) echo "ETH_XMSS_VRF_CONSUMER_OUT requires an absolute path on Linux" >&2; exit 64 ;;
    esac
fi

proxy=$(CDPATH= cd -- "$1" && pwd)
version=$2
module=ethereum.github.io/eth-xmss-vrf/go
project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT

# Go on Windows requires a drive-letter file URL, not a MSYS POSIX path.
if command -v cygpath >/dev/null 2>&1; then
    proxy_url="file:///$(cygpath -m "$proxy")"
else
    proxy_url="file://$proxy"
fi

if command -v cargo >/dev/null 2>&1 || command -v rustc >/dev/null 2>&1; then
    echo "a Rust toolchain is on PATH; this check must run without one" >&2
    exit 1
fi

export GOPROXY="$proxy_url"
export GONOSUMDB="$module"
export CGO_ENABLED=1
if [ "$(go env GOOS)" = linux ]; then
    export CGO_LDFLAGS="${CGO_LDFLAGS:-} -Wl,--no-relax"
fi
go version
echo "C compiler: $(go env CC)"

cd "$project"
go mod init example.com/consumer
go get "$module@v$version"

cat > main.go <<'EOF'
package main

import (
	"fmt"
	"os"

	exv "ethereum.github.io/eth-xmss-vrf/go"
)

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func main() {
	var seed exv.Seed
	for i := range seed {
		seed[i] = 7
	}
	var msg exv.XmssMessage
	for i := range msg {
		msg[i] = 0x42
	}

	xmss, err := exv.XmssSecretKeyFromSeed(seed, 2)
	must(err)
	defer xmss.Close()
	xmssPK, err := xmss.PublicKey()
	must(err)
	sig, err := xmss.Sign(msg, 0)
	must(err)
	must(exv.XmssVerify(xmssPK, msg, sig))

	vrf, err := exv.VrfSecretKeyFromSeed(seed, 10, 20)
	must(err)
	defer vrf.Close()
	vrfPK, err := vrf.PublicKey()
	must(err)
	proof, err := vrf.Prove(15)
	must(err)
	must(exv.VrfVerify(vrfPK, 15, proof))
}
EOF

binary=consumer$(go env GOEXE)
if ! go build -ldflags=-v -o "$binary" . 2> build.log; then
    cat build.log >&2
    exit 1
fi
grep '^host link:' build.log
"./$binary"
if [ -n "$out" ]; then
    install -T -m 0755 "$binary" "$out"
fi
echo "consumer built and ran against $module@v$version"
