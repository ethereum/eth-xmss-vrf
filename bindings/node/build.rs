use std::env;

fn main() {
    napi_build::setup();
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=ETH_XMSS_VRF_LINK_RELAX");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        if env::var("ETH_XMSS_VRF_LINK_RELAX").as_deref() != Ok("allow") {
            println!("cargo:rustc-cdylib-link-arg=-Wl,--no-relax");
        }
        if env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64") {
            println!("cargo:rustc-cdylib-link-arg=-Wl,-z,separate-code");
            println!("cargo:rustc-cdylib-link-arg=-Wl,-e,0");
        }
    }
}
