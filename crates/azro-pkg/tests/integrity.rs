//! The record of integrity of an installed package: the SHA-256 of the crate,
//! the digest of the content, the commit and the digest recorded by an
//! installation, and the verification which fails closed.

mod common;

use std::fs;
use std::path::Path;

use azro_pkg::{
    InstallRecord, IntegrityError, Sha256, content_digest, install_cloned_package_in,
    installed_package_source_in, package_path_bytes, sha256_hex, verify_installed_in,
};
use common::{TempRoot, clone_local, local_repository_with_two_commits, manifest, write_file};

/// FIPS 180-4, appendix C.
const EMPTY: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
/// FIPS 180-4, appendix C.
const ABC: &str = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
/// FIPS 180-4, appendix C (56 bytes: the padding fills the first block).
const TWO_BLOCKS: &str = "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";
/// The digest of one million letters `a` (NIST, "The SHA-256 test vector").
const MILLION_A: &str = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Install `alpha` from the local repository: the test clones it, the library
/// completes the installation. The result is the identifiers of the two commits.
fn install_from_local_repository(packages_root: &Path, base: &Path) -> (String, String) {
    let (repository, first, second) = local_repository_with_two_commits(base);
    clone_local(&repository, &packages_root.join("alpha"));
    let source = repository.to_str().expect("the path is UTF-8");
    let message = install_cloned_package_in(packages_root, "alpha", source).expect("installed");
    assert!(message.starts_with("installed alpha v0.1.0"), "{message}");
    (first, second)
}

#[test]
fn sha256_matches_the_vectors_of_fips_180_4() {
    assert_eq!(sha256_hex(b""), EMPTY);
    assert_eq!(sha256_hex(b"abc"), ABC);
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        TWO_BLOCKS
    );
}

#[test]
fn sha256_of_a_message_longer_than_one_block() {
    let message: Vec<u8> = std::iter::repeat_n(b'a', 1_000_000).collect();
    assert_eq!(sha256_hex(&message), MILLION_A);

    // Any split of one input gives the digest of the whole input.
    let input = b"The quick brown fox jumps over the lazy dog, again and again, past one block of 64 bytes!";
    let whole = sha256_hex(input);
    assert_eq!(whole.len(), 64);
    for size in [1usize, 3, 7, 55, 56, 63, 64, 65, 1000] {
        let mut hasher = Sha256::new();
        for chunk in input.chunks(size) {
            hasher.update(chunk);
        }
        assert_eq!(hex(&hasher.finish()), whole, "chunks of {size} bytes");
    }
}

#[test]
fn a_package_without_a_file_has_the_digest_of_an_empty_input() {
    let root = TempRoot::new("empty-package");
    let package = root.packages().join("empty");
    fs::create_dir_all(&package).unwrap();
    assert_eq!(content_digest(&package).unwrap(), EMPTY);
}

#[test]
fn digest_walks_in_sorted_order_and_leaves_out_git_and_the_record() {
    let root = TempRoot::new("digest");
    let package = root.packages().join("digest");
    write_file(&package.join("b.txt"), "B");
    write_file(&package.join("a/c.txt"), "C");
    write_file(&package.join("a.txt"), "A");
    // Sorted after `a/c.txt` on every system: `/` sorts before `0`, while
    // the separator of Windows (`\`) would sort after it.
    write_file(&package.join("a0.txt"), "0");
    write_file(&package.join(".git/config"), "left out");
    write_file(&package.join(".azro-source"), "left out");
    write_file(
        &package.join("sub/.git/keep"),
        "kept: only the root .git is left out",
    );

    let entries: [(&str, &[u8]); 5] = [
        ("a.txt", b"A"),
        ("a/c.txt", b"C"),
        ("a0.txt", b"0"),
        ("b.txt", b"B"),
        ("sub/.git/keep", b"kept: only the root .git is left out"),
    ];
    let mut expected = Vec::new();
    for (path, content) in entries {
        expected.push(b'F');
        expected.extend(path.as_bytes());
        expected.push(0);
        expected.extend((content.len() as u64).to_le_bytes());
        expected.extend(content);
    }
    assert_eq!(content_digest(&package).unwrap(), sha256_hex(&expected));
}

/// The bytes hashed for a path: the relative path in the form of the
/// package, built from the relative paths of the tree whatever the separator
/// of the system. The path of `c.txt` under `a` is written with the separator
/// of Windows where that separator is the one of the system.
#[test]
fn the_path_hashed_is_relative_and_joined_by_slashes_on_every_system() {
    let root = TempRoot::new("path-form");
    // A path built by the system itself: `a\b\c.txt` on Windows.
    let native = Path::new("a").join("b").join("c.txt");
    assert_eq!(package_path_bytes(&native).unwrap(), b"a/b/c.txt");
    assert_eq!(package_path_bytes(Path::new("")).unwrap(), b"");
    // A prefix, a root or a parent directory is refused: the digest never
    // depends on the place of the package on the disk.
    assert!(package_path_bytes(root.path()).is_err(), "an absolute path");
    assert!(package_path_bytes(Path::new("/")).is_err(), "a root");
    assert!(
        package_path_bytes(Path::new("../a")).is_err(),
        "a parent directory"
    );
    if cfg!(unix) {
        // Where the backslash is an ordinary character of a name, a name
        // which holds one is one name: its bytes are hashed as they are.
        assert_eq!(
            package_path_bytes(Path::new("a\\c.txt")).unwrap(),
            b"a\\c.txt"
        );
    }

    let package = root.packages().join("form");
    write_file(&package.join("a.txt"), "A");
    let nested = if cfg!(windows) {
        package.join("a\\c.txt")
    } else {
        package.join("a/c.txt")
    };
    write_file(&nested, "C");
    let mut expected = Vec::new();
    for (path, content) in [("a.txt", b"A"), ("a/c.txt", b"C")] {
        expected.push(b'F');
        expected.extend(path.as_bytes());
        expected.push(0);
        expected.extend((content.len() as u64).to_le_bytes());
        expected.extend(content);
    }
    assert_eq!(content_digest(&package).unwrap(), sha256_hex(&expected));
}

#[test]
fn the_digest_does_not_depend_on_the_place_of_the_package() {
    let root = TempRoot::new("place");
    let here = root.packages().join("alpha");
    let there = root.path().join("elsewhere/deeper/a copy of alpha");
    for base in [&here, &there] {
        write_file(&base.join("lib.az"), "one");
        write_file(&base.join("sub/.git/keep"), "kept");
    }
    assert!(here.is_dir() && there.is_dir());
    assert_eq!(
        content_digest(&here).unwrap(),
        content_digest(&there).unwrap()
    );
}

#[test]
fn an_installation_records_the_commit_it_resolved_and_its_digest() {
    let root = TempRoot::new("install");
    let packages = root.packages();
    let (_first, second) = install_from_local_repository(&packages, root.path());

    assert!(!packages.join("alpha/.git").exists());
    let text = fs::read_to_string(packages.join("alpha/.azro-source")).unwrap();
    let record = InstallRecord::parse(&text).unwrap();
    assert_eq!(record.commit.as_deref(), Some(second.as_str()));
    assert_eq!(record.digest.len(), 64);
    assert_eq!(
        record.digest,
        content_digest(&packages.join("alpha")).unwrap()
    );

    let verified = verify_installed_in(&packages, "alpha").unwrap();
    assert_eq!(verified.package, "alpha");
    assert_eq!(verified.commit.as_deref(), Some(second.as_str()));
    assert_eq!(verified.digest, record.digest);
    assert_eq!(
        installed_package_source_in(&packages, "alpha").unwrap(),
        Some(verified.source.clone())
    );
}

#[test]
fn a_file_changed_after_the_installation_fails_the_verification() {
    let root = TempRoot::new("changed");
    let packages = root.packages();
    install_from_local_repository(&packages, root.path());
    write_file(
        &packages.join("alpha/lib.az"),
        "fn value()\n    3\n\nexport value\n",
    );

    let error = verify_installed_in(&packages, "alpha").unwrap_err();
    let IntegrityError::DigestMismatch {
        package,
        expected,
        found,
        ..
    } = &error
    else {
        panic!("a changed content is a mismatch of the digest, got {error:?}");
    };
    assert_eq!(package, "alpha");
    assert_eq!(expected, &expected_from_record(&packages));
    assert_ne!(found, expected);
    let text = error.to_string();
    assert!(text.contains("package 'alpha'"), "{text}");
    assert!(
        text.contains(&format!("expected digest sha256:{expected}")),
        "{text}"
    );
    assert!(
        text.contains(&format!("found digest sha256:{found}")),
        "{text}"
    );
}

fn expected_from_record(packages_root: &Path) -> String {
    InstallRecord::parse(&fs::read_to_string(packages_root.join("alpha/.azro-source")).unwrap())
        .unwrap()
        .digest
}

#[test]
fn a_file_added_or_removed_after_the_installation_fails_the_verification() {
    let root = TempRoot::new("added-removed");
    let packages = root.packages();
    install_from_local_repository(&packages, root.path());
    assert!(verify_installed_in(&packages, "alpha").is_ok());

    write_file(
        &packages.join("alpha/extra.az"),
        "fn extra()\n    1\n\nexport extra\n",
    );
    assert!(matches!(
        verify_installed_in(&packages, "alpha"),
        Err(IntegrityError::DigestMismatch { .. })
    ));

    fs::remove_file(packages.join("alpha/extra.az")).unwrap();
    assert!(verify_installed_in(&packages, "alpha").is_ok());

    fs::remove_file(packages.join("alpha/lib.az")).unwrap();
    assert!(matches!(
        verify_installed_in(&packages, "alpha"),
        Err(IntegrityError::DigestMismatch { .. })
    ));
}

#[test]
fn the_removal_of_the_record_fails_the_verification() {
    let root = TempRoot::new("no-record");
    let packages = root.packages();
    install_from_local_repository(&packages, root.path());
    fs::remove_file(packages.join("alpha/.azro-source")).unwrap();

    let error = verify_installed_in(&packages, "alpha").unwrap_err();
    let IntegrityError::MissingRecord { package, path } = &error else {
        panic!("a removed record is a missing record, got {error:?}");
    };
    assert_eq!(package, "alpha");
    // The record is named in the directory of the package, as the library
    // resolved it (the canonical form of the system).
    let resolved = fs::canonicalize(packages.join("alpha")).unwrap();
    assert_eq!(path, &resolved.join(".azro-source"));
    let text = error.to_string();
    assert!(
        text.contains("'alpha'") && text.contains(".azro-source"),
        "{text}"
    );
}

#[test]
fn a_record_which_cannot_be_read_fails_the_verification() {
    let root = TempRoot::new("unreadable-record");
    let packages = root.packages();
    install_from_local_repository(&packages, root.path());
    let record = packages.join("alpha/.azro-source");

    write_file(&record, "this is not a record\n");
    let error = verify_installed_in(&packages, "alpha").unwrap_err();
    assert!(
        matches!(error, IntegrityError::UnreadableRecord { .. }),
        "{error:?}"
    );
    assert!(error.to_string().contains("'alpha'"), "{error}");

    write_file(
        &record,
        "source = https://example.invalid/alpha.git\ndigest = sha256:0000000000000000000000000000000000000000000000000000000000000000\n",
    );
    assert!(matches!(
        verify_installed_in(&packages, "alpha"),
        Err(IntegrityError::DigestMismatch { .. })
    ));

    // A record which claims a digest without naming the algorithm is not a record.
    write_file(
        &record,
        "source = https://example.invalid/alpha.git\ndigest = 0000000000000000000000000000000000000000000000000000000000000000\n",
    );
    assert!(matches!(
        verify_installed_in(&packages, "alpha"),
        Err(IntegrityError::UnreadableRecord { .. })
    ));
}

#[cfg(unix)]
#[test]
fn a_record_which_is_a_symlink_is_not_read() {
    let root = TempRoot::new("symlinked-record");
    let packages = root.packages();
    install_from_local_repository(&packages, root.path());
    let record = packages.join("alpha/.azro-source");
    let elsewhere = root.path().join("record-elsewhere");
    fs::rename(&record, &elsewhere).unwrap();
    std::os::unix::fs::symlink(&elsewhere, &record).unwrap();

    assert!(matches!(
        verify_installed_in(&packages, "alpha"),
        Err(IntegrityError::UnreadableRecord { .. })
    ));
}

#[test]
fn a_package_which_is_not_installed_is_not_verified() {
    let root = TempRoot::new("not-installed");
    let error = verify_installed_in(&root.packages(), "alpha").unwrap_err();
    assert!(
        matches!(error, IntegrityError::NotInstalled { ref package, .. } if package == "alpha"),
        "{error:?}"
    );
    assert!(verify_installed_in(&root.packages(), "../elsewhere").is_err());
}

#[test]
fn a_commit_which_was_not_read_is_not_written() {
    let root = TempRoot::new("no-commit");
    let packages = root.packages();
    write_file(
        &packages.join("alpha/package.toml"),
        &manifest("alpha", "0.1.0"),
    );
    write_file(
        &packages.join("alpha/lib.az"),
        "fn value()\n    1\n\nexport value\n",
    );

    let message =
        install_cloned_package_in(&packages, "alpha", "https://example.invalid/alpha.git").unwrap();
    assert_eq!(message, "installed alpha v0.1.0");
    let text = fs::read_to_string(packages.join("alpha/.azro-source")).unwrap();
    assert!(!text.contains("commit"), "{text}");
    let record = InstallRecord::parse(&text).unwrap();
    assert_eq!(record.commit, None);
    let verified = verify_installed_in(&packages, "alpha").unwrap();
    assert_eq!(verified.commit, None);
    assert_eq!(verified.source, "https://example.invalid/alpha.git");
}

#[test]
fn an_installation_whose_manifest_names_another_package_is_removed() {
    let root = TempRoot::new("wrong-name");
    let packages = root.packages();
    write_file(
        &packages.join("alpha/package.toml"),
        &manifest("beta", "0.1.0"),
    );
    write_file(
        &packages.join("alpha/lib.az"),
        "fn value()\n    1\n\nexport value\n",
    );

    let error = install_cloned_package_in(&packages, "alpha", "https://example.invalid/alpha.git")
        .unwrap_err();
    assert!(error.contains("does not match"), "{error}");
    assert!(!packages.join("alpha").exists());
}
