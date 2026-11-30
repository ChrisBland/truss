use super::*;
use std::time::{SystemTime, UNIX_EPOCH};

#[test]
fn both_compilers_read_unix_seconds_alongside_the_pinned_monotonic_clock() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("clock-readings");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "clock-readings" {
    requires Clock from "truss/system/clock" version "1.0.0"
    bind Clock to provider "truss/system/clock/system" version "1.0.0"
    requires Tcp from "truss/network/tcp" version "1.0.0"
    bind Tcp to provider "truss/network/tcp/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
function main() -> UInt8 imports C = Clock effects { host_io, write_stdout } {
    let start = match C.monotonic_nanoseconds() {
        Reading(now) => now,
        ClockUnavailable => { return 1 },
    }
    let mutable seconds = match C.unix_seconds() {
        Reading(now) => now,
        ClockUnavailable => { return 2 },
    }
    let end = match C.monotonic_nanoseconds() {
        Reading(now) => now,
        ClockUnavailable => { return 3 },
    }
    if end < start { return 4 }
    let mutable at: UnsignedWord = 0
    while at < 8 {
        write_byte(UInt8(seconds modulo 256));
        seconds = seconds / 256
        at = at + 1
    }
    0
}
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let lock = fs::read_to_string(package.join("package.lock")).unwrap();
    assert!(
        lock.contains("contract Clock truss/system/clock 1.0.0"),
        "{lock}"
    );
    assert!(
        lock.contains("proof truss/system/clock/system 1.0.0 "),
        "{lock}"
    );
    assert!(
        lock.contains(
            "dependency truss/network/tcp/system 1.0.0 contract Clock truss/system/clock 1.0.0"
        ),
        "{lock}"
    );
    let now = || {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
    };
    let build = |compiler: &Path, image: &Path| {
        succeed(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(image)
                .output()
                .unwrap(),
        );
    };
    for (index, compiler) in [c0, stage_one.as_path()].into_iter().enumerate() {
        let image = fixture.0.join(format!("wall-clock-{index}"));
        build(compiler, &image);
        let earliest = now();
        let output = succeed(Command::new(&image).output().unwrap());
        let latest = now();
        let seconds = u64::from_le_bytes(output.try_into().unwrap());
        assert!((earliest..=latest).contains(&seconds), "{seconds}");
        if compiler == stage_one {
            let report = String::from_utf8(succeed(
                Command::new(c0)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(["verify", "--host", "--image"])
                    .arg(&image)
                    .output()
                    .unwrap(),
            ))
            .unwrap();
            assert!(
                report.contains("darwin.libSystem.time.unix-seconds.v1"),
                "{report}"
            );
        }
    }
    let provider = package.join("packages/truss/system/clock/system/1.0.0");
    let provider_source = provider.join("macos/darwin_clock.truss");
    let provider_proof = provider.join("macos/package.proof");
    let original = fs::read_to_string(&provider_source).unwrap();
    let published_proof = fs::read(&provider_proof).unwrap();
    let invoke = |compiler: &Path, directory: &Path, arguments: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env_clear()
                .env("PATH", "/nonexistent")
                .current_dir(directory)
                .args(arguments),
        )
    };
    let host_read = "let now = host_unix_seconds()";
    assert_eq!(original.matches(host_read).count(), 1);
    for (value, status) in [(0, 0), (u64::MAX, 2)] {
        let simulated = original.replace(host_read, &format!("let now: UnsignedWord = {value}"));
        fs::write(&provider_source, &simulated).unwrap();
        fs::write(&provider_proof, &published_proof).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        for compiler in [c0, stage_one.as_path()] {
            assert_rejected(&invoke(compiler, &package, &["check"]), &["package.proof"]);
        }

        let author = fixture.0.join(format!("simulated-clock-author-{value}"));
        let contract = author.join("packages/truss/system/clock/1.0.0");
        fs::create_dir_all(&contract).unwrap();
        for name in ["package.truss", "clock.truss", "package.proof"] {
            fs::copy(
                package.join("packages/truss/system/clock/1.0.0").join(name),
                contract.join(name),
            )
            .unwrap();
        }
        compiler_package::copy_published_package(&provider, &author, Some("macos"));
        succeed(invoke(c0, &author, &["lock"]));
        succeed(invoke(c0, &author, &["proof", "update"]));
        succeed(invoke(stage_one.as_path(), &author, &["proof", "check"]));
        fs::copy(author.join("macos/package.proof"), &provider_proof).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        for (index, compiler) in [c0, stage_one.as_path()].into_iter().enumerate() {
            let image = fixture.0.join(format!("simulated-clock-{value}-{index}"));
            build(compiler, &image);
            let output = Command::new(image).output().unwrap();
            assert_eq!(output.status.code(), Some(status), "{output:?}");
            if status == 0 {
                assert_eq!(output.stdout, [0; 8]);
            }
        }
    }
}

#[test]
fn both_compilers_check_the_length_of_an_open_regular_file() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("file-length");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "file-length" {
    requires Files from "truss/io/files" version "1.0.0"
    bind Files to provider "truss/io/files/local" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = package.join("main.truss");
    fs::write(
        &source,
        r#"
function has_length(file: &F.File, expected: UnsignedWord) -> Bool
    imports F = Files effects { host_io, read(file) }
{
    match F.regular_length(file) {
        Regular(count) => count == expected,
        LengthUnavailable => false,
    }
}

function absent_length(path: &Slice<UInt8>, should_open: Bool) -> Bool
    imports F = Files effects { host_io, read(path) }
{
    let file = F.open_read(path)
    let opened = F.open_error(&file) == 0
    let unavailable = match F.regular_length(&file) {
        Regular(_) => false,
        LengthUnavailable => true,
    }
    let closed = F.close(file)
    opened == should_open and unavailable and closed
}

function main() -> UInt8 imports F = Files effects { host_io } {
    let empty = F.open_read(&"empty\0")
    let is_empty = has_length(&empty, 0)
    let empty_closed = F.close(empty)
    if is_empty == false or empty_closed == false { return 1 }
    if absent_length(&"directory\0", true) == false or absent_length(&"missing\0", false) == false {
        return 2
    }
    let sparse = F.open_read(&"sparse\0")
    let sparse_length = has_length(&sparse, 4294967333)
    let sparse_closed = F.close(sparse)
    if sparse_length == false or sparse_closed == false { return 3 }
    let payload = F.open_read(&"payload\0")
    let before = has_length(&payload, 3)
    let removed = F.remove(&"payload\0")
    let after = has_length(&payload, 3)
    let mutable data: [UInt8; 3] = [0; 3]
    let read = match F.read_all(&payload, &mutable data) {
        Complete(count) => count == 3,
        Limit => false,
        ReadFailed(_) => false,
    }
    let payload_closed = F.close(payload)
    if before and removed and after and read and payload_closed
        and data[0] == 'a' and data[1] == 'b' and data[2] == 'c'
    { 0 } else { 4 }
}
"#,
    )
    .unwrap();
    fs::write(package.join("empty"), []).unwrap();
    fs::create_dir(package.join("directory")).unwrap();
    File::create(package.join("sparse"))
        .unwrap()
        .set_len(4_294_967_333)
        .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let invoke = |compiler: &Path, command: &str, args: &[&OsStr]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(command)
            .args(args)
            .output()
            .unwrap()
    };
    for (index, compiler) in [c0, stage_one.as_path()].into_iter().enumerate() {
        fs::write(package.join("payload"), b"abc").unwrap();
        let image = fixture.0.join(format!("file-length-{index}"));
        succeed(invoke(
            compiler,
            "build",
            &["-o".as_ref(), image.as_os_str()],
        ));
        succeed(Command::new(&image).current_dir(&package).output().unwrap());
        assert!(!package.join("payload").exists());
        if compiler == stage_one {
            let report = String::from_utf8(succeed(invoke(
                c0,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            assert!(
                report.contains("darwin.libSystem.fstat.regular-file-length.v1"),
                "{report}"
            );
        }
    }
    fs::write(
        source,
        r#"
external function length(fd: UInt32) -> UnsignedWord
    effects { host_io } = "regular_file_length";
function main() -> UInt8 effects { host_io } { if length(0) == 0 { 0 } else { 1 } }
"#,
    )
    .unwrap();
    for compiler in [c0, stage_one.as_path()] {
        let output = invoke(compiler, "check", &[]);
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && diagnostic.contains("external"),
            "{diagnostic}"
        );
    }
}

#[test]
fn both_compilers_use_shared_bytes_files_and_process_packages() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("library-io");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "library-io" {
    requires Bytes from "truss/memory/bytes" version "1.0.0"
    bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
    requires Files from "truss/io/files" version "1.0.0"
    bind Files to provider "truss/io/files/local" version "1.0.0"
    requires Process from "truss/system/process" version "1.0.0"
    bind Process to provider "truss/system/process/system" version "1.0.0"
    requires Paths from "truss/io/paths" version "1.0.0"
    bind Paths to provider "truss/io/paths/inline" version "1.0.0"
    requires Clock from "truss/system/clock" version "1.0.0"
    bind Clock to provider "truss/system/clock/system" version "1.0.0"
    requires WordVector from "truss/collections/word-vector" version "1.0.0"
    bind WordVector to provider "truss/collections/word-vector/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
function main() -> UInt8 imports B = Bytes, F = Files, P = Process, C = Clock effects { host_io } {
    let argc = P.argument_count()
    let mutable argument: [UInt8; 1024] = [0; 1024]
    if argc > 1 {
        if argc == 4098 {
            let many = match P.copy_argument(1, &mutable argument) {
                Present(count) => count == 5 and B.starts_with(&argument, 0, &"many\0"),
                Missing => false, Truncated => false,
            }
            let last = match P.copy_argument(4097, &mutable argument) {
                Present(count) => count == 2 and B.starts_with(&argument, 0, &"x\0"),
                Missing => false, Truncated => false,
            }
            return if many and last { 44 } else { 45 }
        }
        let child = match P.copy_argument(1, &mutable argument) {
            Present(count) => count == 6 and B.starts_with(&argument, 0, &"child\0"),
            Missing => false,
            Truncated => false,
        }
        if child { return 42 }
        return 43
    }
    let started = match C.monotonic_nanoseconds() {
        Reading(time) => time,
        ClockUnavailable => { return 17 },
    }
    let have_path = match P.copy_argument(0, &mutable argument) {
        Present(count) => count > 1,
        Missing => false,
        Truncated => false,
    }
    if have_path == false { return 1 }
    let status = P.run(&argument, &"child\0")
    if match status { Status(code) => code != 42, RunFailed => true } { return 2 }
    let mutable many: [UInt8; 8197] = [0; 8197]
    if B.copy(&mutable many, 0, &"many\0", 0, 5).ok == false { return 23 }
    let mutable index: UnsignedWord = 0
    while index < 4096 {
        many[5 + 2 * index] = 'x'
        index = index + 1
    }
    if match P.run(&argument, &many) { Status(code) => code != 44, RunFailed => true } { return 24 }
    if match P.run(&argument, &"unterminated") { Status(_) => true, RunFailed => false } { return 25 }
    if match P.run(&"bad-path", &"") { Status(_) => true, RunFailed => false } { return 3 }
    let mutable short: [UInt8; 1] = [0]
    if match P.copy_argument(0, &mutable short) {
        Present(_) => true, Missing => true, Truncated => false,
    } { return 4 }
    if match P.copy_argument(1, &mutable argument) {
        Present(_) => true, Missing => false, Truncated => true,
    } { return 5 }
    if check_paths() == false { return 21 }
    if check_words() == false { return 22 }

    let mutable template: [UInt8; 12] = [0; 12]
    let copied = B.copy(&mutable template, 0, &"file-XXXXXX\0", 0, 12)
    if copied.ok == false or copied.next != template.len { return 6 }
    let invalid = B.copy(&mutable template, 11, &"ab", 0, 2)
    if invalid.ok or invalid.next != 0 or template[11] != 0 { return 7 }
    if B.starts_with(&template, 0, &"file-XXXXXX\0") == false { return 8 }
    let file = F.create_temporary(&mutable template)
    if F.open_error(&file) != 0 {
        F.close(file);
        return 9
    }
    let written = F.write_all(&file, &"abc")
    let closed = F.close(file)
    if written == false or closed == false or F.rename(&template, &"payload\0") == false {
        F.remove(&template);
        return 10
    }
    let result = check_reads()
    let directory_result = check_directory()
    let removed = F.remove(&"payload\0")
    if result != 0 { return result }
    if directory_result != 0 { return directory_result }
    if removed == false { return 11 }
    let missing = F.open_read(&"payload\0")
    let open_error = F.open_error(&missing)
    let discarded = F.close(missing)
    if open_error == 0 or discarded == false { return 12 }
    let invalid_path = F.open_read(&"no-nul")
    let path_error = F.open_error(&invalid_path)
    let closed_invalid = F.close(invalid_path)
    if path_error == 0 or closed_invalid == false { return 13 }
    match C.monotonic_nanoseconds() {
        Reading(time) => if time >= started { 0 } else { 18 },
        ClockUnavailable => 17,
    }
}

function check_paths() -> Bool imports B = Bytes, P = Paths {
    let mutable path: [UInt8; 12] = [255; 12]
    if P.join(&mutable path, &"dir\0", &"xxleaf", 2, 4) == false { return false }
    let measured = P.measure(&path)
    if measured.valid == false or measured.count != 8 { return false }
    if P.join(&mutable path, &"dir\0", &"long-suffix", 0, 11)
        or P.join(&mutable path, &"dir\0", &"a\0b", 0, 3)
    { return false }
    B.starts_with(&path, 0, &"dir/leaf\0") and path[9] == 255
}

function check_words() -> Bool imports V = WordVector {
    let mutable words: [UnsignedWord; 2] = [12, 13]
    let first = V.append(&mutable words, 0, 17)
    let second = V.append(&mutable words, first.length, 19)
    let full = V.append(&mutable words, second.length, 23)
    let invalid = V.append(&mutable words, 18446744073709551615, 29)
    let last = V.pop(&words, second.length)
    let empty = V.pop(&words, 0)
    let outside = V.pop(&words, 3)
    first.ok and first.length == 1 and second.ok and second.length == 2
        and full.ok == false and full.length == 2
        and invalid.ok == false and invalid.length == 18446744073709551615
        and last.ok and last.value == 19 and last.length == 1
        and empty.ok == false and outside.ok == false and words[0] == 17 and words[1] == 19
}

function check_directory() -> UInt8 imports F = Files effects { host_io } {
    let directory = F.open_directory(&".\0", false)
    if F.directory_open(&directory) == false {
        F.close_directory(directory);
        return 19
    }
    let found = find_payload(&directory)
    let closed = F.close_directory(directory)
    if found and closed { 0 } else { 20 }
}

function find_payload(directory: &F.Directory) -> Bool
    imports B = Bytes, F = Files effects { host_io, read(directory) }
{
    let mutable bytes: [UInt8; 8192] = [0; 8192]
    let invalid = F.directory_entry(&bytes, 0)
    if invalid.bytes != 0 or invalid.name_length != 0 { return false }
    let mutable batch = F.read_directory(directory, &mutable bytes)
    while batch.ok and batch.count > 0 {
        let mutable index: UInt32 = 0
        let mutable offset: UnsignedWord = 0
        while index < batch.count {
            let entry = F.directory_entry(&bytes, offset)
            if entry.bytes == 0 { return false }
            if entry.name_length == 7 and B.starts_with(&bytes, entry.name_offset, &"payload") {
                return entry.regular_file and entry.directory == false
            }
            offset = offset + entry.bytes
            index = index + 1
        }
        batch = F.read_directory(directory, &mutable bytes)
    }
    false
}

function check_reads() -> UInt8 imports F = Files effects { host_io } {
    let file = F.open_read(&"payload\0")
    if F.open_error(&file) != 0 { F.close(file); return 14 }
    let mutable output: [UInt8; 3] = [0; 3]
    let empty = match F.read(&file, &mutable output[0..0]) {
        Progress(count) => count == 0,
        EndOfInput => false,
        Interrupted => false,
        Failed(_) => false,
    }
    let complete = match F.read_all(&file, &mutable output) {
        Complete(count) => count == output.len,
        Limit => false,
        ReadFailed(_) => false,
    }
    let eof = match F.read(&file, &mutable output) {
        Progress(_) => false,
        EndOfInput => true,
        Interrupted => false,
        Failed(_) => false,
    }
    let closed = F.close(file)
    if empty == false or complete == false or eof == false or closed == false
        or output[0] != 'a' or output[1] != 'b' or output[2] != 'c'
    { return 15 }
    let reopened = F.open_read(&"payload\0")
    let limited = match F.read_all(&reopened, &mutable output[0..2]) {
        Complete(_) => false,
        Limit => true,
        ReadFailed(_) => false,
    }
    let closed_again = F.close(reopened)
    if limited and closed_again { 0 } else { 16 }
}
"#,
    )
    .unwrap();

    succeed(provider_cli(&package, "lock", &[]));
    for (suffix, tool) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", compiler.as_path()),
    ] {
        let image = fixture.0.join(format!("library-io-{suffix}"));
        succeed(
            Command::new(tool)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image)
                .output()
                .unwrap(),
        );
        succeed(
            Command::new(&image)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .output()
                .unwrap(),
        );
    }

    let main = package.join("main.truss");
    let original = fs::read_to_string(&main).unwrap();
    let opened = "let file = F.open_read(&\"payload\\0\")";
    assert_eq!(original.matches(opened).count(), 1);
    for (invalid, expected) in [
        (
            "if F.open_error(&file) != 0 { return 14 }",
            "must be released or transferred",
        ),
        ("consume(file);", "resource belonging to this provider"),
    ] {
        fs::write(
            &main,
            original.replace(opened, &format!("{opened}\n    {invalid}")),
        )
        .unwrap();
        for tool in [Path::new(env!("CARGO_BIN_EXE_truss")), &compiler] {
            let checked = Command::new(tool)
                .current_dir(&package)
                .arg("check")
                .output()
                .unwrap();
            let diagnostic = String::from_utf8_lossy(&checked.stderr);
            assert!(
                !checked.status.success() && diagnostic.contains(expected),
                "{} accepted or misdiagnosed {invalid}: {diagnostic}",
                tool.display(),
            );
        }
    }
    fs::write(main, original).unwrap();

    let provider = package
        .join("packages/truss/collections/word-vector/inline/1.0.0/inline_word_vector.truss");
    let source = fs::read_to_string(&provider).unwrap();
    let no_room = "if length >= storage.len { return WordAppend { ok: false, length: length } }";
    assert_eq!(source.matches(no_room).count(), 1);
    fs::write(
        provider,
        source.replace(
            no_room,
            r#"if length >= storage.len {
            if storage.len > 0 { storage[0] = value }
            return WordAppend { ok: false, length: length }
        }"#,
        ),
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for tool in [Path::new(env!("CARGO_BIN_EXE_truss")), &compiler] {
        let checked = Command::new(tool)
            .current_dir(&package)
            .arg("check")
            .output()
            .unwrap();
        assert!(
            !checked.status.success()
                && String::from_utf8_lossy(&checked.stderr).contains("package.proof"),
            "{checked:?}"
        );
    }
}

#[test]
fn both_compilers_replay_published_darwin_tcp() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let owner = fixture.0.join("tcp");
    compiler_package::copy_published_package(
        &library.join("network/tcp/system"),
        &owner,
        Some("macos"),
    );
    compiler_package::copy_dependencies(&owner);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&owner)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    let proof = owner.join("macos/package.proof");
    let published = fs::read(&proof).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &["proof", "check"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(run(compiler, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
    let body = owner.join("macos/darwin_tcp.truss");
    let original = fs::read_to_string(&body).unwrap();
    for (before, after) in [
        (
            "bind_socket(fd, &native_address)",
            "bind_socket(fd, &native_address[0..15])",
        ),
        (
            "socket_name6(fd, &mutable bound_address)",
            "socket_name6(fd, &mutable bound_address[0..27])",
        ),
        ("if count > capacity {", "if false {"),
    ] {
        let changed = original.replace(before, after);
        assert_ne!(changed, original);
        fs::write(&body, changed).unwrap();
        for compiler in compilers {
            assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_replay_published_darwin_memory() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let owner = fixture.0.join("memory");
    compiler_package::copy_published_package(
        &library.join("memory/regions/system"),
        &owner,
        Some("macos"),
    );
    compiler_package::copy_dependencies(&owner);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&owner)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    let proof = owner.join("macos/package.proof");
    let published = fs::read(&proof).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &["proof", "check"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(run(compiler, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
    let body = owner.join("macos/darwin_memory.truss");
    let original = fs::read_to_string(&body).unwrap();
    let changed = original.replace(
        "Byte.copy(destination, 0, source, 0, used)",
        "Byte.copy(destination, 0, source, 0, 0)",
    );
    assert_ne!(changed, original);
    fs::write(&body, changed).unwrap();
    for compiler in compilers {
        assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
}

#[test]
fn both_compilers_replay_published_darwin_tls_server() {
    assert_published_tls_proof(
        "network/tls-server/secure-transport",
        "darwin_tls_server.truss",
        &[
            ("text.len >= PATH_BYTES", "text.len > PATH_BYTES"),
            (
                "bind_socket(fd, &address)",
                "bind_socket(fd, &address[0..15])",
            ),
        ],
    );
}

fn assert_published_tls_proof(path: &str, source: &str, mutations: &[(&str, &str)]) {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let release = library.join(path);
    let owner = fixture.0.join("tls");
    compiler_package::copy_published_package(&release, &owner, Some("macos"));
    compiler_package::copy_dependencies(&owner);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&owner)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };

    let proof = owner.join("macos/package.proof");
    let published = fs::read(&proof).unwrap();
    fs::remove_file(&proof).unwrap();
    for writer in compilers {
        succeed(run(writer, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
        for reader in compilers {
            succeed(run(reader, &["proof", "check"]));
            succeed(run(reader, &["check", "--replay-only"]));
        }
        fs::remove_file(&proof).unwrap();
    }
    fs::write(&proof, &published).unwrap();
    let body = owner.join("macos").join(source);
    let original = fs::read_to_string(&body).unwrap();
    for &(before, after) in mutations {
        let changed = original.replace(before, after);
        assert_ne!(changed, original);
        fs::write(&body, changed).unwrap();
        for compiler in compilers {
            assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}
