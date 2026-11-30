// Copyright Bret Taylor

mod configuration;
mod session;

use std::slice;

use session::{Report, Session, Status};

/// Open a session by copying its counted configuration into owned TLS state.
///
/// # Safety
/// `configuration` must be readable for `length` bytes for this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn truss_tls_engine_open(configuration: *const u8, length: usize) -> u64 {
    if configuration.is_null() || length == 0 || length > configuration::CONFIGURATION_LIMIT {
        return 0;
    }
    // SAFETY: The caller lends this exact readable span until the call returns.
    let configuration = unsafe { slice::from_raw_parts(configuration, length) };
    match Session::open(configuration) {
        Some(session) => Box::into_raw(Box::new(session)) as u64,
        None => 0,
    }
}

/// Run one engine operation over a counted view.
///
/// # Safety
/// `handle` must be a live result of `truss_tls_engine_open` and borrowed exclusively.
/// For nonzero `length`, `bytes` must be a disjoint readable and writable span
/// for `length` bytes, exclusively borrowed until the call returns.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn truss_tls_engine_call(
    handle: u64,
    operation: u32,
    bytes: *mut u8,
    length: usize,
) -> u64 {
    if handle == 0 || length > session::SPAN_LIMIT || (length != 0 && bytes.is_null()) {
        return if operation == 13 {
            0
        } else {
            Report::status(Status::InvalidArgument).packed()
        };
    }
    // SAFETY: The host adapter supplies a live, exclusively borrowed owner handle.
    let session = unsafe { &mut *(handle as *mut Session) };
    if operation == 13 {
        return if length == 0 {
            session
                .start_server()
                .map_or(0, |server| Box::into_raw(Box::new(server)) as u64)
        } else {
            0
        };
    }
    let bytes = if length == 0 {
        &mut []
    } else {
        // SAFETY: The caller lends this exact mutable span and it is disjoint from the session.
        unsafe { slice::from_raw_parts_mut(bytes, length) }
    };
    session.call(operation, bytes).packed()
}

/// Release the engine state. A zero handle has no state to release.
///
/// # Safety
/// A nonzero `handle` must be the sole live owner returned by `truss_tls_engine_open`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn truss_tls_engine_close(handle: u64) {
    if handle != 0 {
        // SAFETY: Ownership of the original Box travels with the opaque handle.
        drop(unsafe { Box::from_raw(handle as *mut Session) });
    }
}
