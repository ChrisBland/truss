// Copyright Bret Taylor

use std::{
    ffi::OsString,
    fs,
    io::{self, Write},
    path::Path,
    process::ExitCode,
};

use crate::{format, native::Stage};

const USAGE: &str = "usage: truss format [--check | --stdout] [--] <file.truss>...";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Write,
    Check,
    Stdout,
}

pub fn execute(mut args: &[OsString]) -> Result<ExitCode, String> {
    let mode = match args.first().and_then(|arg| arg.to_str()) {
        Some("--check") => Mode::Check,
        Some("--stdout") => Mode::Stdout,
        _ => Mode::Write,
    };
    if mode != Mode::Write {
        args = &args[1..];
    }
    let separated = args.first().is_some_and(|arg| arg == "--");
    if separated {
        args = &args[1..];
    }
    if args.is_empty()
        || mode == Mode::Stdout && args.len() != 1
        || args.iter().any(|arg| {
            !arg.as_encoded_bytes().ends_with(b".truss")
                || !separated && arg.as_encoded_bytes().starts_with(b"-")
        })
    {
        return Err(USAGE.into());
    }

    let mut clean = true;
    let mut stdout = io::stdout().lock();
    for arg in args {
        let path = Path::new(arg);
        match format_file(path, mode, &mut stdout) {
            Ok(unchanged_or_written) => clean &= unchanged_or_written,
            Err(error) => {
                eprintln!("truss: {}: {error}", path.display());
                clean = false;
            }
        }
    }
    stdout.flush().map_err(|error| error.to_string())?;
    Ok(if clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn format_file(path: &Path, mode: Mode, stdout: &mut impl Write) -> Result<bool, String> {
    let metadata = path.symlink_metadata().map_err(|error| error.to_string())?;
    if !metadata.is_file() {
        return Err("expected a regular source file".into());
    }
    let original = fs::read_to_string(path).map_err(|error| error.to_string())?;
    let formatted = format::source(&original)?;
    if mode == Mode::Stdout {
        stdout
            .write_all(formatted.as_bytes())
            .map_err(|error| error.to_string())?;
    } else if original != formatted {
        if mode == Mode::Check {
            stdout
                .write_all(path.as_os_str().as_encoded_bytes())
                .and_then(|()| stdout.write_all(b"\n"))
                .map_err(|error| error.to_string())?;
            return Ok(false);
        }
        replace_source(path, formatted.as_bytes(), metadata.permissions())?;
    }
    Ok(true)
}

fn replace_source(
    path: &Path,
    contents: &[u8],
    permissions: fs::Permissions,
) -> Result<(), String> {
    let stage = Stage::near(path)?;
    let temporary = stage.path().join("source");
    fs::write(&temporary, contents)
        .and_then(|()| fs::set_permissions(&temporary, permissions))
        .and_then(|()| fs::rename(&temporary, path))
        .map_err(|error| error.to_string())
}
