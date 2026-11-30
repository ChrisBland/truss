// Copyright Bret Taylor

//! Independent semantics for power-of-two remainder and scaled remainder.

use crate::linear::{Linear, implies};

type Path = Vec<Linear>;
type Check<T> = Result<T, String>;

#[derive(Clone, Copy)]
pub(crate) struct LowMask {
    pub dst: u8,
    pub src: u8,
    pub bits: u8,
    pub width: u8,
    pub shift: u8,
}

pub(crate) fn decode_low_mask(word: u32) -> Option<LowMask> {
    let dst = (word & 31) as u8;
    let src = ((word >> 5) & 31) as u8;
    let bits = ((word >> 10) & 63) as u8 + 1;
    if dst == 31 || src == 31 {
        return None;
    }
    // Unrotated full-register AND, or UBFIZ with a proper low-bit mask.
    let (width, shift) = match word & 0xffff_0000 {
        0x1200_0000 if bits < 32 => (32, 0),
        0x9240_0000 if bits < 64 => (64, 0),
        _ if word & 0xffc0_0000 == 0xd340_0000 => {
            let rotation = ((word >> 16) & 63) as u8;
            if bits >= rotation {
                return None;
            }
            (64, 64 - rotation)
        }
        _ => return None,
    };
    Some(LowMask {
        dst,
        src,
        bits,
        width,
        shift,
    })
}

pub(crate) fn power_of_two(value: &Linear) -> Option<i128> {
    let number = u64::try_from(value.constant).ok()?;
    (value.terms.is_empty() && number >= 2 && number.is_power_of_two()).then_some(value.constant)
}

/// On the range 0..2N, both unsigned remainder by N and the mask retaining
/// the low log2(N) bits return the dividend or the dividend minus N.
pub(crate) fn residue_paths(
    path: &[Linear],
    dividend: &Linear,
    divisor: i128,
) -> Check<Vec<(Path, Linear)>> {
    if power_of_two(&Linear::constant(divisor)).is_none() {
        return Err("native residue rule requires a positive power-of-two divisor".into());
    }
    let ceiling = Linear::constant(2 * divisor - 1).sub(dividend.clone())?;
    if !implies(path, dividend)? || !implies(path, &ceiling)? {
        return Err("native residue dividend is outside the verified range".into());
    }

    let adjusted = dividend.clone().sub(Linear::constant(divisor))?;
    let below = Linear::constant(-1).sub(adjusted.clone())?;
    let mut paths = Vec::new();
    for (fact, result) in [(below, dividend.clone()), (adjusted.clone(), adjusted)] {
        let mut premises = path.to_vec();
        if !premises.contains(&fact) {
            premises.push(fact);
        }
        if !implies(&premises, &Linear::constant(-1))? {
            paths.push((premises, result));
        }
    }
    Ok(paths)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_only_canonical_low_masks() {
        let word_mask = decode_low_mask(0x1200_1c00).unwrap();
        let wide_mask = decode_low_mask(0x9240_1d20).unwrap();
        assert_eq!(
            (
                word_mask.dst,
                word_mask.src,
                word_mask.bits,
                word_mask.width
            ),
            (0, 0, 8, 32)
        );
        assert_eq!(
            (
                wide_mask.dst,
                wide_mask.src,
                wide_mask.bits,
                wide_mask.width
            ),
            (0, 9, 8, 64)
        );
        assert!(decode_low_mask(0x9241_1d20).is_none());
        assert!(decode_low_mask(0x9240_fd20).is_none());
        assert!(decode_low_mask(0x9240_1d3f).is_none());
        let scaled_mask = decode_low_mask(0xd37d_258b).unwrap();
        assert_eq!(
            (
                scaled_mask.dst,
                scaled_mask.src,
                scaled_mask.bits,
                scaled_mask.width,
                scaled_mask.shift
            ),
            (11, 12, 10, 64, 3)
        );
        assert!(decode_low_mask(0xd37d_f000).is_none()); // LSL alias.
        assert!(decode_low_mask(0xd340_258b).is_none()); // Unscaled extraction.
        assert!(decode_low_mask(0xd37d_259f).is_none()); // Writes XZR.
    }

    #[test]
    fn residue_requires_a_proved_range_and_checks_both_cases() -> Check<()> {
        let dividend = Linear::symbol(0);
        let ceiling = Linear::constant(510).sub(dividend.clone())?;
        let path = [dividend.clone(), ceiling];
        assert_eq!(residue_paths(&path, &dividend, 256)?.len(), 2);
        assert!(residue_paths(&path, &dividend, 128).is_err());
        assert!(residue_paths(&path, &dividend, 255).is_err());
        assert!(residue_paths(&path[..1], &dividend, 256).is_err());
        let exact = Linear::constant(256);
        let cases = residue_paths(&[], &exact, 256)?;
        assert_eq!(cases.len(), 1);
        assert_eq!(cases[0].1, Linear::constant(0));
        Ok(())
    }
}
