use super::*;
use std::fmt::Write;

fn invoke(compiler: &Path, package: &Path, command: &str) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .arg(command),
    )
}

#[test]
fn both_compilers_preserve_colliding_names_and_restore_local_scopes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("scoped-name-indexes");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"scoped-name-indexes\" {}\n",
    )
    .unwrap();

    let mut source = String::new();
    let mut total = 0;
    let mut calls = String::new();
    // Replacing any Aa pair with BB preserves the base-31 hash. The index
    // must retain every declaration and compare the full name on lookup.
    for id in 0..128 {
        let mut name = String::from("f");
        for bit in 0..7 {
            name.push_str(if id & (1 << bit) == 0 { "Aa" } else { "BB" });
        }
        writeln!(source, "const C{name}: UnsignedWord = {id}").unwrap();
        writeln!(source, "record R{name} {{ value{id}: UnsignedWord }}").unwrap();
        writeln!(
            source,
            "function {name}() -> UnsignedWord {{ let item = R{name} {{ value{id}: C{name} }}; item.value{id} }}"
        )
        .unwrap();
        writeln!(calls, "total = total + {name}()").unwrap();
        total += id;
    }
    source.push_str(
        r#"
function scoped(Aa: UnsignedWord) -> UnsignedWord {
    let mutable total: UnsignedWord = Aa
    if true {
        let first: UnsignedWord = 11
        let BB: UnsignedWord = 17
        total = total + first + BB
    }
    if true {
        let BB: UnsignedWord = 29
        let first: UnsignedWord = 31
        total = total + BB + first
    }
    let choice: Option<UnsignedWord> = Some(3)
    match choice {
        Some(BB) => { total = total + BB },
        None => {},
    };
    let BB: UnsignedWord = 5
    total + BB
}
function main() -> UInt8 {
    let mutable total: UnsignedWord = 0
"#,
    );
    source.push_str(&calls);
    writeln!(
        source,
        "if total == {total} and scoped(7) == 103 {{ 0 }} else {{ 1 }}\n}}"
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        succeed(invoke(compiler, &package, "run"));
    }

    for invalid in [
        // The match payload's binding must disappear when its arm ends.
        source.replace("    let BB: UnsignedWord = 5\n", ""),
        // An existing binding remains visible when entering a nested block.
        source.replace("let first: UnsignedWord = 11", "let Aa: UnsignedWord = 11"),
    ] {
        fs::write(&entry, invalid).unwrap();
        for compiler in compilers {
            let output = invoke(compiler, &package, "check");
            assert_rejected(
                &output,
                &["unknown", "duplicate", "invalid expression or statement"],
            );
        }
    }
}
