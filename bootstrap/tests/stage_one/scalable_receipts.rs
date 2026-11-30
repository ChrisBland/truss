use super::*;
use std::collections::BTreeMap;
use std::os::unix::fs::MetadataExt;
use truss::digest::sha256;

const CHUNK_BYTES: usize = 4 * 1024 * 1024;

fn entries(receipt: &[u8]) -> Vec<Vec<u8>> {
    assert_eq!(&receipt[..8], b"TRAFP\x01\0\0");
    let count = u32::from_le_bytes(receipt[8..12].try_into().unwrap());
    let mut cursor = 12;
    let mut result = Vec::new();
    for _ in 0..count {
        let length = u32::from_le_bytes(receipt[cursor + 32..cursor + 36].try_into().unwrap());
        let end = cursor + 36 + length as usize;
        result.push(receipt[cursor..end].to_vec());
        cursor = end;
    }
    assert_eq!(cursor, receipt.len());
    result
}

fn assert_compact_certificate(entry: &[u8]) {
    let steps = u32::from_le_bytes(entry[36..40].try_into().unwrap()) as usize;
    let mut cursor = 40;
    let mut parents = Vec::with_capacity(steps);
    for index in 0..steps {
        let (width, pair) = match entry[cursor] {
            0 => (3, None),
            1 => (1, None),
            2 => {
                let left = u16::from_le_bytes(entry[cursor + 1..cursor + 3].try_into().unwrap());
                let right = u16::from_le_bytes(entry[cursor + 3..cursor + 5].try_into().unwrap());
                let (left, right) = (usize::from(left), usize::from(right));
                assert!(left < index && right < index);
                (37, Some((left, right)))
            }
            tag => panic!("unexpected affine step tag {tag}"),
        };
        parents.push(pair);
        cursor += width;
    }
    assert_eq!(cursor, entry.len());
    let mut retained = vec![false; steps];
    retained[steps - 1] = true;
    for (index, pair) in parents.into_iter().enumerate().rev() {
        if retained[index]
            && let Some((left, right)) = pair
        {
            retained[left] = true;
            retained[right] = true;
        }
    }
    assert!(
        retained.into_iter().all(|step| step),
        "fresh affine certificate contains steps outside the final contradiction"
    );
}

fn bundle(entries: impl IntoIterator<Item = Vec<u8>>) -> Vec<u8> {
    let mut chunks = Vec::new();
    let mut chunk = b"TRAFP\x01\0\0\0\0\0\0".to_vec();
    let mut count = 0_u32;
    let mut steps = 0_u32;
    for entry in entries {
        let added = u32::from_le_bytes(entry[36..40].try_into().unwrap());
        if count != 0
            && (count == 32768
                || chunk.len() + entry.len() > CHUNK_BYTES
                || steps + added > 1048576)
        {
            chunk[8..12].copy_from_slice(&count.to_le_bytes());
            chunks.push(chunk);
            chunk = b"TRAFP\x01\0\0\0\0\0\0".to_vec();
            count = 0;
            steps = 0;
        }
        chunk.extend_from_slice(&entry);
        count += 1;
        steps += added;
    }
    assert_ne!(count, 0);
    chunk[8..12].copy_from_slice(&count.to_le_bytes());
    chunks.push(chunk);
    let mut result = b"TRAFP\x02\0\0".to_vec();
    result.extend_from_slice(&(chunks.len() as u64).to_le_bytes());
    for chunk in chunks {
        result.extend_from_slice(&(chunk.len() as u64).to_le_bytes());
        result.extend_from_slice(&chunk);
    }
    result
}

#[test]
fn both_compilers_replay_large_chunked_receipts_and_reject_bad_boundaries() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("scalable-receipts");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"scalable-receipts\" {}\n",
    )
    .unwrap();
    let mut source = String::new();
    for amount in 1..=20 {
        source.push_str(&format!(
            "function add{amount}(value: UInt16) -> UInt16\n    requires value <= 5000\n    ensures result == value + {amount}\n    terminates\n{{ value + {amount} }}\n"
        ));
    }
    source.push_str("function main() -> UInt8 { if add19(12) == 31 { 0 } else { 1 } }\n");
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    succeed(bounded_output(
        Command::new(c0).current_dir(&package).arg("build"),
    ));
    let receipt_path = package.join("build/aarch64-apple-darwin/.proof-cache");
    let bootstrap_legacy = fs::read(&receipt_path).unwrap();
    succeed(bounded_output(
        Command::new(&stage_one).current_dir(&package).arg("build"),
    ));
    let self_hosted_legacy = fs::read(&receipt_path).unwrap();
    let self_hosted_entries = entries(&self_hosted_legacy);
    assert!(!self_hosted_entries.is_empty());
    for entry in &self_hosted_entries {
        assert_compact_certificate(entry);
    }
    let mut original = entries(&bootstrap_legacy);
    original.extend(self_hosted_entries);
    assert!(original.len() >= 2);
    let sample = original.iter().min_by_key(|entry| entry.len()).unwrap();
    let mut retained = BTreeMap::<[u8; 32], Vec<u8>>::new();
    // Unused candidate certificates remain untrusted. Only the original
    // obligations will be selected and replayed against their actual rows.
    for index in 0..CHUNK_BYTES / sample.len() + 1024 {
        let mut entry = sample.clone();
        let mut key = [0; 32];
        key[..8].copy_from_slice(&(index as u64).to_be_bytes());
        entry[..32].copy_from_slice(&key);
        retained.insert(key, entry);
    }
    for entry in original {
        retained.insert(entry[..32].try_into().unwrap(), entry);
    }
    let large = bundle(retained.into_values());
    assert!(large.len() > CHUNK_BYTES);
    assert!(u64::from_le_bytes(large[8..16].try_into().unwrap()) > 1);

    for (compiler, legacy) in [
        (c0, &bootstrap_legacy),
        (stage_one.as_path(), &self_hosted_legacy),
    ] {
        for receipt in [legacy, &large] {
            fs::write(&receipt_path, receipt).unwrap();
            let checked = bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .args(["check", "--replay-only"]),
            );
            assert!(
                checked.status.success(),
                "{} rejected {} receipt bytes: {}",
                compiler.display(),
                receipt.len(),
                String::from_utf8_lossy(&checked.stderr)
            );
        }
        let first_len = u64::from_le_bytes(large[16..24].try_into().unwrap()) as usize;
        let second_chunk = 24 + first_len + 8;
        let mut duplicate = large.clone();
        duplicate[second_chunk + 12..second_chunk + 44].copy_from_slice(&large[36..68]);
        let mut extent = large.clone();
        extent[16..24].copy_from_slice(&u64::MAX.to_le_bytes());
        for invalid in [duplicate, extent, large[..large.len() - 1].to_vec()] {
            fs::write(&receipt_path, invalid).unwrap();
            let rejected = bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .args(["check", "--replay-only"]),
            );
            assert_rejected(
                &rejected,
                &["proof", "receipt", "cache", "certificate", "verification"],
            );
        }
        fs::write(&receipt_path, &large).unwrap();
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("build"),
        ));
        let published = fs::read(&receipt_path).unwrap();
        if compiler == c0 {
            assert_eq!(published, large);
        } else {
            assert_eq!(&published[..8], b"TRAFP\x01\0\0");
        }
    }

    // Give the large receipt the current C2 source and lock snapshot. Exact
    // native replay preserves its extra well-formed entries and file identity;
    // fresh search writes a small receipt containing only current obligations.
    let snapshot_path = receipt_path.with_file_name(".proof-snapshot");
    let mut snapshot = fs::read(&snapshot_path).unwrap();
    assert_eq!(&snapshot[..8], b"TRUSSP07");
    snapshot[72..104].copy_from_slice(sha256(&large).as_bytes());
    let image_path = receipt_path.with_file_name("scalable-receipts");
    let image = fs::read(&image_path).unwrap();
    fs::write(&receipt_path, &large).unwrap();
    fs::write(&snapshot_path, &snapshot).unwrap();
    let receipt_inode = fs::metadata(&receipt_path).unwrap().ino();
    let snapshot_inode = fs::metadata(&snapshot_path).unwrap().ino();
    fs::write(package.join("package.tests"), "native at . run\n").unwrap();
    for args in [&["build"][..], &["test", "--case", "native"][..]] {
        succeed(bounded_output(
            Command::new(&stage_one).current_dir(&package).args(args),
        ));
        assert_eq!(fs::metadata(&receipt_path).unwrap().ino(), receipt_inode);
        assert_eq!(fs::metadata(&snapshot_path).unwrap().ino(), snapshot_inode);
        assert_eq!(fs::read(&receipt_path).unwrap(), large);
        assert_eq!(fs::read(&snapshot_path).unwrap(), snapshot);
        assert_eq!(fs::read(&image_path).unwrap(), image);
    }
    succeed(bounded_output(
        Command::new(&stage_one)
            .current_dir(&package)
            .args(["check", "--replay-only"]),
    ));
}

#[test]
fn truss_receipt_store_publishes_and_reimports_large_canonical_chunks() {
    let fixture = Fixture::new();
    let package = fixture.0.join("receipt-store-driver");
    compiler_package::copy_to(&package);
    let main = package.join("main.truss");
    let mut source = fs::read_to_string(&main).unwrap().replacen(
        "function main()",
        "function saved_compiler_main()",
        1,
    );
    source.push_str(
        r#"
function receipt_driver_key(entry: &mutable Slice<UInt8>, key: UnsignedWord) -> ()
    effects { write(entry) } {
    let mutable remaining = key
    let mutable byte: UnsignedWord = 8
    while byte != 0 {
        byte = byte - 1
        entry[byte] = UInt8(remaining modulo 256)
        remaining = remaining / 256
    }
}
function main() -> UInt8 imports M = Memory effects { host_io } {
    let budget: UnsignedWord = 5242880
    let words = proof_engine_words(0, budget)
    let mutable engine = match workspace_words(words) {
        Success(found) => found,
        Error(_) => { return 1 },
    }
    defer release_storage(engine)
    let empty: [UInt8; 1] = [0]
    if proof_engine_layout(&mutable engine, 0, budget) == false
        or proof_engine_cache_import(&empty[0..0], PROOF_ENGINE_CACHE_COLLECT, &mutable engine) == false { return 2 }
    let mutable entry: [UInt8; 41] = [0; 41]
    // One structurally valid candidate step. No theorem is accepted merely
    // by storing or importing an entry; use still requires obligation replay.
    entry[32] = 5
    entry[36] = 1
    entry[40] = 1
    let mutable key: UnsignedWord = 105000
    while key != 0 {
        receipt_driver_key(&mutable entry, key)
        let place = proof_store_lookup(&engine, &entry)
        if place.exact or proof_store_insert(&mutable engine, &entry, place.index) == false { return 3 }
        key = key - 1
    }
    if engine[PROOF_STORE_COUNT] != 105000 { return 4 }
    let mutable output = M.reserve(budget)
    defer M.release(output)
    if output.len != budget { return 5 }
    let used = proof_engine_cache_export(&mutable engine, &mutable output)
    if used <= PROOF_CACHE_MAX_BYTES or proof_cache_version(&output[0..used]) != 2 { return 6 }
    let mutable restored = match workspace_words(proof_engine_words(0, used)) {
        Success(found) => found,
        Error(_) => { return 7 },
    }
    defer release_storage(restored)
    if proof_engine_layout(&mutable restored, 0, used) == false
        or proof_engine_cache_import(&output[0..used], PROOF_ENGINE_CACHE_REPLAY_ONLY, &mutable restored) == false
        or restored[PROOF_STORE_COUNT] != 105000 { return 8 }
    receipt_driver_key(&mutable entry, 1)
    if proof_store_lookup(&restored, &entry).exact == false { return 9 }
    receipt_driver_key(&mutable entry, 105000)
    if proof_store_lookup(&restored, &entry).exact == false { return 10 }
    if filesystem_write_descriptor(1, &output, used) { 0 } else { 11 }
}
"#,
    );
    fs::write(main, source).unwrap();
    let image = fixture.0.join("receipt-store-driver-image");
    fixture.bootstrap(&package, &image);
    let actual = succeed(bounded_output(&mut Command::new(image)));
    let expected = bundle((1..=105000_u64).map(|key| {
        let mut entry = vec![0; 41];
        entry[..8].copy_from_slice(&key.to_be_bytes());
        entry[32] = 5;
        entry[36] = 1;
        entry[40] = 1;
        entry
    }));
    assert_eq!(actual, expected);
}
