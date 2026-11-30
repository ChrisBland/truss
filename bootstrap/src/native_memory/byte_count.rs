// Copyright Bret Taylor

//! Check exact SIMD bundles that count equal bytes in one contiguous group.
//!
//! Every bundle includes its own marker duplication. The vector temporaries
//! are caller-saved, and only X0 changes outside the vector register bank.

#[derive(Clone, Copy)]
pub(super) struct ByteCount {
    pub marker: u8,
    pub base: u8,
    pub index: u8,
    pub lanes: usize,
    pub words: usize,
}

pub(super) enum Slot {
    Scalar,
    Count(ByteCount),
    Interior,
}

pub(super) fn slots(words: &[[u8; 4]]) -> impl Iterator<Item = Slot> {
    let mut interior = 0;
    (0..words.len()).map(move |pc| {
        if interior != 0 {
            interior -= 1;
            return Slot::Interior;
        }
        if let Some(count) = decode(&words[pc..]) {
            interior = count.words - 1;
            Slot::Count(count)
        } else {
            Slot::Scalar
        }
    })
}

fn decode(words: &[[u8; 4]]) -> Option<ByteCount> {
    let dup = u32::from_le_bytes(*words.first()?);
    let word = |index: usize| words.get(index).copied().map(u32::from_le_bytes);
    let (address, lanes, size) = match dup & !0x0000_03e0 {
        0x4e01_0c01 => {
            let load = word(1)?;
            if load & !0x001f_03e0 != 0x3ce0_6800 {
                return None;
            }
            let reduction = [0x6e21_8c00, 0x6e20_b800, 0x4e31_b800, 0x0e01_3c00];
            match_tail(words, 2, &reduction)?;
            (load, 16, 2 + reduction.len())
        }
        0x4e01_0c04 => {
            let address = word(1)?;
            if address & !0x001f_03e0 != 0x8b00_0000 {
                return None;
            }
            // The LD1 reads four consecutive 16-byte vectors through X0.
            // Each matching lane contributes -1 to a modular byte sum. The
            // final NEG and byte extraction recover an exact count in 0..=64.
            let reduction = [
                0x4c40_2000, // LD1 {V0.16B-V3.16B}, [X0].
                0x6e24_8c00,
                0x6e24_8c21,
                0x6e24_8c42,
                0x6e24_8c63,
                0x4e21_8400,
                0x4e23_8442,
                0x4e22_8400,
                0x4e31_b800,
                0x6e20_b800,
                0x0e01_3c00,
            ];
            match_tail(words, 2, &reduction)?;
            (address, 64, 2 + reduction.len())
        }
        _ => return None,
    };
    let base = ((address >> 5) & 31) as u8;
    if base == 31 {
        return None;
    }
    Some(ByteCount {
        marker: ((dup >> 5) & 31) as u8,
        base,
        index: ((address >> 16) & 31) as u8,
        lanes,
        words: size,
    })
}

fn match_tail(words: &[[u8; 4]], start: usize, expected: &[u32]) -> Option<()> {
    let actual = words.get(start..start + expected.len())?;
    actual
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .eq(expected.iter().copied())
        .then_some(())
}
