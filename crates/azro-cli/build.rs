fn main() {
    println!("cargo:rerun-if-env-changed=AZRO_VERSION");

    let version =
        std::env::var("AZRO_VERSION").unwrap_or_else(|_| env!("CARGO_PKG_VERSION").to_owned());

    println!("cargo:rustc-env=AZRO_BUILD_VERSION={version}");
}
