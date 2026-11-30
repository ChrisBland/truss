use super::*;
use std::fmt::Write;

fn check(tool: &Path, package: &Path) -> Output {
    bounded_output(
        Command::new(tool)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .arg("check"),
    )
}

#[test]
fn both_compilers_check_large_generic_dependency_frontiers() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("generic-frontiers");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"generic-frontiers\" {}\n",
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let count = 4096;
    for shape in ["forward", "reverse-roots", "dense"] {
        let mut source = String::new();
        for id in 0..count {
            write!(
                source,
                "function keep{id}<Value>(value: Value) -> Value {{ "
            )
            .unwrap();
            if id + 1 < count {
                if shape == "dense" && id + 2 < count {
                    write!(source, "let other = keep{}<Value>(value); ", id + 2).unwrap();
                }
                write!(source, "keep{}<Value>(value)", id + 1).unwrap();
            } else {
                source.push_str("value");
            }
            source.push_str(" }\n");
        }
        source.push_str("function main() -> UInt8 {\n");
        if shape == "reverse-roots" {
            // Declaration order alone does not reverse dependency discovery.
            // Queue every root before checking bodies, with the tail first.
            for id in (0..count).rev() {
                writeln!(source, "let other{id} = keep{id}<UInt8>(0)").unwrap();
            }
            source.push('0');
        } else {
            source.push_str("keep0<UInt8>(0)");
        }
        source.push_str("\n}\n");
        fs::write(package.join("main.truss"), source).unwrap();
        for compiler in compilers {
            succeed(check(compiler, &package));
        }
    }
}

#[test]
fn both_compilers_preserve_deferred_generic_instances_and_finite_cycles() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("generic-deferred");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"generic-deferred\" {}\n",
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let source = r#"
record Wrapped<Value> { flag: Bool }
function identity<Value>(value: Value) -> Value { value }
function outer<Value>(value: Value) -> Value { identity<Value>(value) }
function permute<First, Second>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { permute<Second, First>(count - 1) }
}
function grow<Value>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { reset<Wrapped<Value>>(count - 1) }
}
function reset<Value>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { grow<UInt8>(count - 1) }
}
function main() -> UInt8 {
    let a = outer<UInt8>(37)
    let b = outer<UInt16>(541)
    let c = outer<UInt32>(8193)
    if a != 37 or b != 541 or c != 8193 { return 1 }
    if permute<UInt8, UInt16>(6) != 0 { return 2 }
    grow<UInt8>(6)
}
"#;
    fs::write(package.join("main.truss"), source).unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        succeed(bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg("run"),
        ));
    }
}

#[test]
fn both_compilers_reject_growing_sccs_before_processing_deferred_bodies() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("generic-expansion");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"generic-expansion\" {}\n",
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for body in [
        "function left<T>(n: UInt8) -> UInt8 { left<Wrapped<T>>(n) }\nfunction main() -> UInt8 { left<UInt8>(0) }",
        "function left<T>(n: UInt8) -> UInt8 { right<Wrapped<T>>(n) }\nfunction right<T>(n: UInt8) -> UInt8 { left<T>(n) }\nfunction main() -> UInt8 { left<UInt8>(0) }",
        "function left<First, Second>(n: UInt8) -> UInt8 { right<Second, First>(n); right<Wrapped<Second>, First>(n) }\nfunction right<First, Second>(n: UInt8) -> UInt8 { left<First, Second>(n) }\nfunction main() -> UInt8 { left<UInt8, UInt16>(0) }",
    ] {
        fs::write(
            package.join("main.truss"),
            format!("record Wrapped<Value> {{ flag: Bool }}\n{body}\n"),
        )
        .unwrap();
        for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
            let output = check(compiler, &package);
            assert_rejected(&output, &["generic recursion expands type arguments"]);
            assert!(
                !package
                    .join("build/aarch64-apple-darwin/generic-expansion")
                    .exists()
            );
        }
    }
}
