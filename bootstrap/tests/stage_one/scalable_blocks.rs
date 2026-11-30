use super::*;
use std::fmt::Write;

fn invoke(compiler: &Path, package: &Path, command: &str) -> Output {
    process_support::bounded_output_for(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .arg(command),
        std::time::Duration::from_secs(45),
    )
}

#[test]
fn both_compilers_lower_deep_control_and_aggregate_expressions() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-executable-syntax");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-executable-syntax\" {}\n",
    )
    .unwrap();
    let depth = 1_050;
    let mut source = String::from("enum Choice { Only }\nenum Fault { Failed }\n");
    writeln!(
        source,
        "function conditional() -> UInt8 {{ {}0{} }}",
        "if true { ".repeat(depth),
        " } else { 1 }".repeat(depth),
    )
    .unwrap();
    writeln!(
        source,
        "function loops() -> UInt8 {{ {}()\n{}0 }}",
        "while false {\n".repeat(depth),
        "}\n".repeat(depth),
    )
    .unwrap();
    writeln!(
        source,
        "function alternatives() -> UInt8 {{ {}0{} }}",
        "match Only { Only => ".repeat(depth),
        ", }".repeat(depth),
    )
    .unwrap();
    writeln!(
        source,
        "function propagated() -> Result<UInt8, Fault> {{ Success({}0{}) }}",
        "try Success(".repeat(depth),
        ")".repeat(depth),
    )
    .unwrap();
    for index in 0..depth {
        writeln!(source, "record R{index} {{ value: R{} }}", index + 1).unwrap();
    }
    writeln!(source, "record R{depth} {{ value: UInt8 }}").unwrap();
    source.push_str("function records() -> UInt8 { let value: R0 = ");
    for index in 0..=depth {
        write!(source, "R{index} {{ value: ").unwrap();
    }
    writeln!(
        source,
        "0{}; value{} }}",
        " }".repeat(depth + 1),
        ".value".repeat(depth + 1),
    )
    .unwrap();
    source.push_str(
        "function first(view: &Slice<UInt8>) -> UInt8 effects { read(view) } { view[0] }\n",
    );
    writeln!(
        source,
        "function borrowed_arrays() -> UInt8 {{ {}0{} }}",
        "first(&[".repeat(depth),
        "])".repeat(depth),
    )
    .unwrap();
    source.push_str(
        "function main() -> UInt8 {\n\
         if conditional() != 0 or loops() != 0 or alternatives() != 0 { return 1 }\n\
         if records() != 0 or borrowed_arrays() != 0 { return 2 }\n\
         match propagated() { Success(value) => value, Error(_) => 3, }\n}\n",
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        succeed(invoke(compiler, &package, "run"));
    }

    // An unterminated deep literal must produce a diagnostic, never an
    // accepted partial program or an exhausted native parser stack.
    fs::write(
        &entry,
        source.replace(
            &format!("0{}; value", " }".repeat(depth + 1)),
            &format!("0{}; value", " }".repeat(depth)),
        ),
    )
    .unwrap();
    for compiler in compilers {
        let rejected = invoke(compiler, &package, "check");
        assert_rejected(&rejected, &["expected", "invalid"]);
    }
}

#[test]
fn both_compilers_unwind_deep_owned_scopes_in_reverse_order() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-owned-scopes");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-owned-scopes\" {\n\
         requires Memory from \"truss/memory/regions\" version \"1.0.0\"\n\
         bind Memory to provider \"truss/memory/regions/system\" version \"1.0.0\"\n}\n",
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let mut source = String::from(
        "record Parcel { owner: ByteRegion, marker: UInt8 }\n\
         function close(parcel: Parcel) -> () imports H = Memory effects { host_io, write_stdout } {\n\
         write_byte(parcel.marker)\nH.release(parcel.owner)\n}\n\
         function main() -> UInt8 imports H = Memory effects { host_io, write_stdout } {\n",
    );
    let depth = 1_050;
    for index in 0..depth {
        writeln!(
            source,
            "if true {{\nlet owner{index} = Parcel {{ owner: H.reserve(0), marker: {} }}\ndefer close(owner{index})",
            index % 256,
        )
        .unwrap();
    }
    source.push_str("return 0\n");
    source.push_str(&"}\n".repeat(depth));
    source.push_str("0\n}\n");
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let expected = (0..depth)
        .rev()
        .map(|index| (index % 256) as u8)
        .collect::<Vec<_>>();
    for compiler in compilers {
        assert_eq!(succeed(invoke(compiler, &package, "run")), expected);
    }

    fs::write(
        entry,
        source.replace(&format!("defer close(owner{})\n", depth - 1), ""),
    )
    .unwrap();
    for compiler in compilers {
        let rejected = invoke(compiler, &package, "check");
        assert_rejected(&rejected, &["released", "resource", "owned"]);
    }
}
