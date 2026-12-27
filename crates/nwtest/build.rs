fn main() {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rerun-if-changed=link.ld");
    println!("cargo:rustc-link-arg-bins=-T{dir}/link.ld");
    // From aarch64-rt, whose build script tells the linker where it is.
    println!("cargo:rustc-link-arg-bins=-Timage.ld");
}
