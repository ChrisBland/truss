#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

use std::{
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

const DRIVER: &str = r#"
function emit_word(word: UnsignedWord) -> () effects { write_stdout } {
    let mutable value = word
    let mutable byte: UnsignedWord = 0
    while byte < 8 {
        write_byte(UInt8(value modulo 256));
        value = value / 256
        byte = byte + 1
    }
}

function main() -> UInt8 effects { read_stdin, write_stdout } {
    let mutable input: [UInt8; 1024] = [0; 1024]
    let mutable tokens: [UnsignedWord; 96] = [0; 96]
    let mutable used: UnsignedWord = 0
    let mutable byte = read_byte()
    while byte < 256 {
        if used == input.len { return 2 }
        input[used] = UInt8(byte)
        used = used + 1
        byte = read_byte()
    }
    let count = lex(&input, used, &mutable tokens)
    if count == 0 { return 1 }
    let mutable i: UnsignedWord = 0
    while i < count * 3 {
        emit_word(tokens[i]);
        i = i + 1
    }
    0
}
"#;

struct Lexer(PathBuf);

impl Lexer {
    fn build() -> Self {
        let root = loop {
            let id = NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed);
            let candidate =
                std::env::temp_dir().join(format!("truss-lexer-{}-{id}", std::process::id()));
            match fs::create_dir(&candidate) {
                Ok(()) => break candidate,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("creating lexer fixture: {error}"),
            }
        };
        let fixture = Self(root);
        fs::write(
            fixture.0.join("package.truss"),
            "package \"token-dump\" {}\n",
        )
        .unwrap();
        fs::write(fixture.0.join("main.truss"), DRIVER).unwrap();
        fs::write(
            fixture.0.join("lexer.truss"),
            include_str!("../../compiler/lexer.truss"),
        )
        .unwrap();
        for args in [&["lock"][..], &["build", "--output", "token-dump"]] {
            let output = Command::new(env!("CARGO_BIN_EXE_truss"))
                .current_dir(&fixture.0)
                .args(args)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{args:?}: {}",
                String::from_utf8_lossy(&output.stderr),
            );
        }
        fixture
    }

    fn run(&self, bytes: &[u8]) -> Output {
        let mut child = Command::new(self.0.join("token-dump"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(bytes).unwrap();
        child.wait_with_output().unwrap()
    }
}

impl Drop for Lexer {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn tokens(output: Output) -> Vec<[u64; 3]> {
    assert!(
        output.status.success(),
        "lexer failed with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
    );
    let (records, rest) = output.stdout.as_chunks::<24>();
    assert!(rest.is_empty());
    records
        .iter()
        .map(|record| {
            std::array::from_fn(|index| {
                let start = index * 8;
                u64::from_le_bytes(record[start..start + 8].try_into().unwrap())
            })
        })
        .collect()
}

#[test]
fn emits_token_kinds_and_byte_spans() {
    let lexer = Lexer::build();
    let source =
        "\u{a0}foo /* outer /* inner */ */ bar('x',\"é\\n\",18446744073709551615)->Result // end\n";
    let mut start = 0;
    let mut expected = Vec::new();
    for (kind, spelling) in [
        (1, "foo"),
        (1, "bar"),
        (40, "("),
        (4, "'x'"),
        (44, ","),
        (3, "\"é\\n\""),
        (44, ","),
        (2, "18446744073709551615"),
        (41, ")"),
        (256, "->"),
        (1, "Result"),
    ] {
        start += source[start..].find(spelling).unwrap();
        let end = start + spelling.len();
        expected.push([kind, start as u64, end as u64]);
        start = end;
    }
    expected.push([0, source.len() as u64, source.len() as u64]);
    assert_eq!(tokens(lexer.run(source.as_bytes())), expected);
    assert_eq!(
        tokens(lexer.run(b"=> == != <= >="))
            .iter()
            .map(|token| token[0])
            .collect::<Vec<_>>(),
        [257, 258, 259, 260, 261, 0],
    );
    assert_eq!(tokens(lexer.run(b"")), [[0, 0, 0]]);
    assert_eq!(tokens(lexer.run(b"/*ok*/")), [[0, 6, 6]]);
}

#[test]
fn rejects_malformed_input_and_insufficient_capacity() {
    let lexer = Lexer::build();
    for invalid in [
        &b"18446744073709551616"[..],
        b"42name",
        b"/* outer /* inner */",
        b"\"unterminated",
        b"\"invalid \\q\"",
        b"\"raw\x01control\"",
        b"'ab'",
        b"!",
        b"// invalid UTF-8: \xED\xA0\x80",
        b"\"invalid UTF-8: \xF4\x90\x80\x80\"",
        b"\"Unicode control: \xC2\x85\"",
        &b"a ".repeat(32),
    ] {
        let output = lexer.run(invalid);
        assert_eq!(
            output.status.code(),
            Some(1),
            "invalid input {invalid:?} exited {}",
            output.status,
        );
        assert!(output.stdout.is_empty(), "unexpected partial token stream");
    }
}
