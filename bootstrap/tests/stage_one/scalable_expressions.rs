use super::*;

#[test]
fn both_compilers_resume_deep_expression_operands_and_integer_intrinsics() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-expressions");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-expressions\" {}\n",
    )
    .unwrap();
    let depth = 1_200;
    let parentheses = format!("{}37{}", "(".repeat(depth), ")".repeat(depth));
    let binary = format!("{}1{}", "1 + (".repeat(depth), ")".repeat(depth));
    let negative = format!("{}value", "- ".repeat(depth));
    let logical = format!("{}false{}", "true and (".repeat(depth), ")".repeat(depth));
    let bitwise = format!("{}value{}", "bitwise_not(".repeat(depth), ")".repeat(depth));
    let wrapping = format!(
        "{}value{}",
        "wrapping_add(0, ".repeat(depth),
        ")".repeat(depth)
    );
    let conversion = format!(
        "{}value{}",
        "reinterpret_bits<UInt64>(".repeat(depth),
        ")".repeat(depth)
    );
    let bound = format!("{}0{}", "(".repeat(depth), ")".repeat(depth));
    let source = format!(
        r#"
function parenthesized() -> UInt64 {{ {parentheses} }}
function sum() -> UInt64 {{ {binary} }}
function negate(value: Int64) -> Int64 {{ {negative} }}
function boolean() -> Bool {{ {logical} }}
function bitwise(value: UInt8) -> UInt8 {{ {bitwise} }}
function wrapping(value: UInt32) -> UInt32 {{ {wrapping} }}
function convert(value: UInt64) -> UInt64 {{ {conversion} }}
function inspect(view: &Slice<UInt8>) -> UInt8 effects {{ read(view) }} {{ view[{bound}] }}
function main() -> UInt8 {{
    let bytes: [UInt8; 1] = [19]
    if parenthesized() != 37 or sum() != 1201 or negate(-7) != -7 or boolean() {{ return 1 }}
    if bitwise(19) != 19 or wrapping(37) != 37 or convert(53) != 53 {{ return 2 }}
    if inspect(&bytes[{bound}..1]) != 19 {{ return 3 }}
    0
}}
"#,
    );
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("build"),
        ));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/deep-expressions"),
        )));
        succeed(bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .args(["check", "--replay-only"]),
        ));
    }
}
