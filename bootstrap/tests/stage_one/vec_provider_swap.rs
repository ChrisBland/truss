use super::*;

const CLIENT: &str = r#"
function grow_or_keep(values: Storage<UInt16>, minimum: UnsignedWord) -> Storage<UInt16>
    imports V = Vec
    effects { host_io }
    ensures same_elements(result, old(values))
        and (if minimum <= old(values.capacity) {
            result.capacity == old(values.capacity) and same_allocation(result, old(values))
        } else { true })
{
    match V.grow<UInt16>(values, minimum) {
        Success(grown) => grown,
        Error(failure) => failure.original,
    }
}

function exercise(minimum: UnsignedWord) -> Result<UInt8, AllocationError>
    imports V = Vec effects { host_io }
{
    let mutable values = try V.with_capacity<UInt16>(2)
    let first = initialize_next(values, 41)
    let second = initialize_next(values, 87)
    proof { assert first and second }
    let mutable returned = grow_or_keep(values, minimum)
    let last = match pop_initialized(returned) { Some(value) => value, None => 0 }
    let head = match pop_initialized(returned) { Some(value) => value, None => 0 }
    release_storage(returned)
    Success(if head == 41 and last == 87 { 0 } else { 1 })
}

function main() -> UInt8 effects { host_io } {
    match exercise(2) { Success(code) => { if code != 0 { return 1 } }, Error(_) => { return 1 } }
    match exercise(4) { Success(code) => { if code != 0 { return 2 } }, Error(_) => { return 2 } }
    match exercise(18446744073709551615) { Success(code) => code, Error(_) => 3 }
}
"#;

const REUSE: &str = "        if minimum <= vector.capacity { return Success(vector) }";

fn select(package: &Path, provider: &str) {
    fs::write(
        package.join("package.truss"),
        format!(
            r#"package "vec-client" {{
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "{provider}" version "1.0.0"
}}"#
        ),
    )
    .unwrap();
    compiler_package::copy_dependencies(package);
    succeed(provider_cli(package, "lock", &[]));
}

fn add_provider(package: &Path, coordinate: &str, module: &str) {
    let release = package.join("packages").join(coordinate).join("1.0.0");
    fs::create_dir_all(&release).unwrap();
    fs::write(
        release.join("package.truss"),
        format!("package \"{coordinate}\" {{}}"),
    )
    .unwrap();
    fs::write(release.join("module.truss"), module).unwrap();
}

#[test]
fn both_compilers_check_published_vec_guarantees_across_provider_swaps() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("vec-client");
    fs::create_dir(&package).unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, CLIENT).unwrap();
    let inline = include_str!("../../../library/collections/vec/inline/inline_vec.truss");
    assert_eq!(inline.matches(REUSE).count(), 1);
    let alternate = inline.replace(
        REUSE,
        "        if minimum == vector.capacity { return Success(vector) }\n        if minimum < vector.capacity { return Success(vector) }",
    );
    add_provider(&package, "other/vec", &alternate);

    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let export_proof = |name: &str| {
        let proof = fixture.0.join(name);
        succeed(provider_cli(
            &package,
            "prove-caller",
            &["-o".as_ref(), proof.as_os_str()],
        ));
        fs::read(proof).unwrap()
    };
    let mut proofs = Vec::new();
    for provider in ["truss/collections/vec/inline", "other/vec"] {
        select(&package, provider);
        proofs.push(export_proof(&format!("{}.proof", proofs.len())));
        for compiler in compilers {
            succeed(run(compiler, &["build"]));
            succeed(run(compiler, &["check", "--replay-only"]));
            succeed(bounded_output(&mut Command::new(
                package.join("build/aarch64-apple-darwin/vec-client"),
            )));
            fs::remove_dir_all(package.join("build")).unwrap();
        }
    }
    assert_eq!(proofs[0], proofs[1], "the portable caller proof changed");

    let reordered = inline.replace(
        REUSE,
        r#"        if minimum <= vector.capacity {
            let mutable changed = vector
            if changed.len >= 2 {
                let first = changed[0]
                changed[0] = changed[1]
                changed[1] = first
            }
            return Success(changed)
        }"#,
    );
    add_provider(&package, "other/reordered-vec", &reordered);

    let replaced_on_error = inline.replace(
        REUSE,
        &format!(
            r#"{REUSE}
        if vector.len == 0 and vector.capacity > 0 {{
            let replacement = match allocate<Element>(vector.capacity) {{
                Success(next) => next,
                Error(reason) => {{ return Error(GrowthFailure {{ original: vector, reason: reason }}) }},
            }}
            close_empty<Element>(vector)
            return Error(GrowthFailure {{ original: replacement, reason: AllocationError.SizeOverflow }})
        }}"#
        ),
    );
    add_provider(&package, "other/replaced-vec", &replaced_on_error);

    let replaced_on_reuse = inline.replace(
        REUSE,
        r#"        if minimum <= vector.capacity {
            if vector.len == 0 and vector.capacity > 0 {
                match allocate<Element>(vector.capacity) {
                    Success(replacement) => { close_empty<Element>(vector); return Success(replacement) },
                    Error(_) => {},
                }
            }
            return Success(vector)
        }"#,
    );
    add_provider(&package, "other/reallocated-vec", &replaced_on_reuse);

    let (prefix, grow) = inline.split_once(REUSE).unwrap();
    let (_, suffix) = grow
        .split_once("        Success(move_to<Element>(vector, grown))")
        .unwrap();
    let always_error = format!(
        "{prefix}        Error(GrowthFailure {{ original: vector, reason: AllocationError.SizeOverflow }}){suffix}"
    );
    add_provider(&package, "other/failing-vec", &always_error);
    let (signature, rest) = CLIENT.split_once("\n    ensures ").unwrap();
    let (_, body) = rest.split_once("\n{").unwrap();
    fs::write(&entry, format!("{signature}\n{{{body}")).unwrap();
    for compiler in compilers {
        select(&package, "truss/collections/vec/inline");
        succeed(run(compiler, &["build"]));
        for provider in [
            "other/reordered-vec",
            "other/replaced-vec",
            "other/reallocated-vec",
            "other/failing-vec",
        ] {
            select(&package, provider);
            for args in [&["check"][..], &["check", "--replay-only"]] {
                assert_proof_rejected(
                    &run(compiler, args),
                    "source verification",
                    args.contains(&"--replay-only"),
                );
            }
        }
    }
}
