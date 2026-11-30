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
fn both_compilers_check_deep_unused_and_specialized_generic_bodies() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-generic-syntax");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-generic-syntax\" {}\n",
    )
    .unwrap();
    let depth = 1_205;
    let mut source = String::from("function identity<Value>(value: Value) -> Value { value }\n");
    for (name, prefix, suffix) in [
        ("parentheses", "(", ")"),
        ("binary", "0 + (", ")"),
        ("prefix", "- ", ""),
        ("calls", "identity<Value>(", ")"),
        ("arrays", "[", "]"),
        ("records", "Box { value: ", " }"),
        ("conditionals", "if true { ", " } else { value }"),
        ("matches", "match value { Only => ", ", }"),
    ] {
        writeln!(
            source,
            "function unused_{name}<Value>(value: Value) -> Value {{ {}value{} }}",
            prefix.repeat(depth),
            suffix.repeat(depth),
        )
        .unwrap();
    }
    writeln!(
        source,
        "function unused_loops<Value>(value: Value) -> Value {{ {}value\n{}value }}",
        "while false invariant true decreases 0 {\n".repeat(depth),
        "}\n".repeat(depth),
    )
    .unwrap();
    // These shallow cases exercise the continuation boundaries that determine
    // statement separators and which syntactic places may be assigned.
    source.push_str(
        "function unused_shapes<Value>(value: Value, values: &mutable Slice<Value>) -> Value {\n\
         let mutable result: Value = value; result = value\n\
         values[0] = result\n\
         let range = &values[0..1]\n\
         let item = Namespace.identity<Value>(result)\n\
         let comparison = value < result\n\
         let repeated = [value; 1]\n\
         let listed = [value, result,]\n\
         let boxed = Box { value: result, }\n\
         let projection = boxed.value\n\
         if false { return value } let next = value\n\
         proof { assert true; assert true }\n\
         match value { One(item,) => { return item }, None => next, }\n\
         }\n",
    );
    writeln!(
        source,
        "function specialized<Value>(value: Value) -> Value {{ {}value{} }}",
        "if true { ".repeat(depth),
        " } else { value }".repeat(depth),
    )
    .unwrap();
    source.push_str(
        "function main() -> UInt8 { if specialized<UInt8>(37) == 37 { 0 } else { 1 } }\n",
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        succeed(invoke(compiler, &package, "run"));
    }

    for (before, after) in [
        (
            "let mutable result: Value = value;",
            "let mutable result: Value = ;",
        ),
        ("values[0] = result", "identity(value) = result"),
        ("[value; 1]", "[value; ]"),
        ("Box { value: result, }", "Box { value result, }"),
        ("assert true; assert true", "assert true; true"),
        ("One(item,) =>", "One(item,)"),
        (
            "if false { return value } let next",
            "if false { return value } else { value } let next",
        ),
    ] {
        let malformed = source.replacen(before, after, 1);
        assert_ne!(malformed, source, "missing malformed fixture: {before}");
        fs::write(&entry, malformed).unwrap();
        for compiler in compilers {
            let rejected = invoke(compiler, &package, "check");
            assert_rejected(&rejected, &["expected", "invalid", "assignment", "proof"]);
        }
    }

    // A missing delimiter after thousands of nested expressions must unwind
    // the template scratch stack and reject the unused declaration.
    let malformed = source.replacen(
        &format!("value{} }}\n", ")".repeat(depth)),
        &format!("value{} }}\n", ")".repeat(depth - 1)),
        1,
    );
    assert_ne!(malformed, source);
    fs::write(entry, malformed).unwrap();
    for compiler in compilers {
        let rejected = invoke(compiler, &package, "check");
        assert_rejected(&rejected, &["expected", "invalid", "assignment", "proof"]);
    }
}
