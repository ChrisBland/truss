use super::*;

fn format(compiler: &Path, directory: &Path, args: &[&str]) -> Output {
    bounded_output(
        Command::new(compiler)
            .env_clear()
            .env("PATH", "/nonexistent")
            .current_dir(directory)
            .args(args),
    )
}

#[test]
fn both_compilers_format_sources() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let input = b"\r\nfunction mark()\r\n ->(){\r\n()\r\n     }\r\n\r\n\r\nfunction main()->UInt8{\r\n\tmark() // keep  this\r\nmark()\r\n if 'x'=='x'\r\n and true{\r\n0\r\n }else{ 1 }\r\n}";
    let expected = b"function mark()\n    -> () {\n    ()\n}\n\nfunction main() -> UInt8 {\n    mark() // keep  this\n    mark()\n    if 'x' == 'x'\n        and true {\n        0\n    } else { 1 }\n}\n";
    let source = fixture.0.join("main.truss");
    let other = fixture.0.join("-comment.truss");
    let malformed = fixture.0.join("malformed.truss");
    let invalid = b"function main() -> UInt8 { \"unterminated";
    fs::write(&malformed, invalid).unwrap();

    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        fs::write(&source, input).unwrap();
        fs::write(&other, b" /* outer /* nested  */ comment */").unwrap();

        let abbreviated = format(compiler, &fixture.0, &["fmt", "main.truss"]);
        assert_eq!(abbreviated.status.code(), Some(1));
        assert_eq!(fs::read(&source).unwrap(), input);

        let check = format(
            compiler,
            &fixture.0,
            &["format", "--check", "--", "main.truss", "-comment.truss"],
        );
        assert_eq!(check.status.code(), Some(1));
        assert_eq!(check.stdout, b"main.truss\n-comment.truss\n");
        assert_eq!(fs::read(&source).unwrap(), input);

        let printed = format(compiler, &fixture.0, &["format", "--stdout", "main.truss"]);
        assert_eq!(succeed(printed), expected);
        assert_eq!(fs::read(&source).unwrap(), input);

        let wrong_args = format(compiler, &fixture.0, &["format", "main.truss", "--check"]);
        assert_rejected(&wrong_args, &["usage: truss format"]);
        assert_eq!(fs::read(&source).unwrap(), input);

        let changed = format(
            compiler,
            &fixture.0,
            &["format", "--", "main.truss", "-comment.truss"],
        );
        assert!(succeed(changed).is_empty());
        assert_eq!(fs::read(&source).unwrap(), expected);
        assert_eq!(
            fs::read(&other).unwrap(),
            b"/* outer /* nested  */ comment */\n"
        );

        let check = format(
            compiler,
            &fixture.0,
            &["format", "--check", "--", "main.truss", "-comment.truss"],
        );
        assert!(succeed(check).is_empty());
        assert_eq!(fs::read(&source).unwrap(), expected);

        let error = format(compiler, &fixture.0, &["format", "malformed.truss"]);
        assert_rejected(&error, &["malformed.truss"]);
        assert_eq!(fs::read(&malformed).unwrap(), invalid);
    }

    let package = fixture.0.join("package");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        b"package \"format-check\" {}\n",
    )
    .unwrap();
    fs::write(package.join("main.truss"), expected).unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(format(compiler, &package, &["lock"]));
        succeed(format(compiler, &package, &["run"]));
    }
}
