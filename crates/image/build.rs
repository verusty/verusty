//! Hands the linker script to the linker, and builds and packs the two programs for S-EL0 that the image contains.
//!
//! They are built with the same profile as the image. This needs `cargo` a second time, with a folder of its own, since
//! the outer one has locked its own, and `python3` for scripts/pack.py.

use std::path::Path;
use std::process::Command;

const PACKAGE: &str = "verusty-user";

fn main() {
    let var = |name: &str| std::env::var(name).unwrap_or_else(|_| panic!("cargo sets {name}"));
    let dir = var("CARGO_MANIFEST_DIR");
    println!("cargo:rustc-link-arg-bins=-T{dir}/link.ld");
    for file in [
        "link.ld",
        "build.rs",
        "../user",
        "../../scripts/pack.py",
        "../../Cargo.toml",
    ] {
        println!("cargo:rerun-if-changed={file}");
    }

    let (out, target, profile) = (var("OUT_DIR"), var("TARGET"), var("PROFILE"));
    let folder = Path::new(&out).join("user");
    let mut cargo = Command::new(var("CARGO"));
    cargo
        .args(["build", "--locked", "--package", PACKAGE, "--bins"])
        .args(["--target", &target])
        .arg("--target-dir")
        .arg(&folder)
        .current_dir(&dir);
    if profile == "release" {
        cargo.arg("--release");
    }
    // What the outer cargo, or clippy, has set for the image does not hold for them.
    for name in [
        "CARGO_ENCODED_RUSTFLAGS",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "CLIPPY_ARGS",
        "CARGO_TARGET_DIR",
    ] {
        cargo.env_remove(name);
    }
    run(&mut cargo);

    for (program, name, kind) in [
        ("test-ta", "ta", None),
        ("service", "service", Some("--service")),
    ] {
        let mut pack = Command::new("python3");
        pack.arg(format!("{dir}/../../scripts/pack.py"))
            .args(kind)
            .arg(folder.join(&target).join(&profile).join(program))
            .args([&out, name]);
        run(&mut pack);
    }
}

fn run(command: &mut Command) {
    let status = command.status();
    assert!(
        status.as_ref().is_ok_and(|s| s.success()),
        "{command:?}: {status:?}"
    );
}
