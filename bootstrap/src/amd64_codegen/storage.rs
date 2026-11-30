// Copyright Bret Taylor

use super::{
    CallTarget, Element, Expr, SCOPE, Syscall, Ty, VALUE_REGISTERS, Writer, indirect_type,
};
use crate::ir::AllocationError;

pub(super) fn storage_element_width(element: Element) -> Option<usize> {
    match element {
        Element::Unsigned(_) | Element::Signed(_) | Element::Record { .. } => element.bytes(),
        _ => None,
    }
}

impl Writer<'_> {
    pub(super) fn storage_element_type(&self, element: Element) -> bool {
        storage_element_width(element).is_some()
            && match element {
                Element::Record { id, words } => self
                    .program
                    .flat_scalar_records
                    .get(&id)
                    .is_some_and(|fields| {
                        fields.len() == usize::from(words)
                            && fields.iter().copied().all(|ty| self.scalar_cell(ty))
                    }),
                _ => true,
            }
    }

    pub(super) fn storage_slot(&self, local: usize, element: Element) -> Result<i32, String> {
        let (slot, ty) = self.local(local)?;
        if ty != (Ty::Storage { element }) || !self.storage_element_type(element) {
            return Err("invalid amd64 flat storage slot".into());
        }
        Ok(slot)
    }

    pub(super) fn allocate_storage(
        &mut self,
        element: Element,
        capacity: &Expr,
        depth: usize,
    ) -> Result<(), String> {
        let width = storage_element_width(element).ok_or("unsupported amd64 storage allocation")?;
        let maximum = element
            .allocation_capacity()
            .ok_or("invalid storage capacity")?;
        self.scalar(capacity, depth)?;
        self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
        let empty = self.branch(&[0x0f, 0x84]);
        self.number_in_r10(maximum);
        self.emit(&[0x4c, 0x39, 0xd0]); // cmp rax, r10
        let overflow = self.branch(&[0x0f, 0x87]);

        self.save(); // preserve the element capacity across the syscall
        self.emit(&[0x48, 0x6b, 0xf8, width as u8]); // imul rdi, rax, stride
        self.linked_call(CallTarget::Host(Syscall::Map));
        self.restore(0x5e); // rsi = capacity
        self.emit(&[0x48, 0x85, 0xd2]); // test rdx, rdx (mapped extent)
        let exhausted = self.branch(&[0x0f, 0x84]);
        self.emit(&[0x48, 0x89, 0xc2, 0x31, 0xc0, 0x31, 0xc9]); // success, base, zero length
        let mapped = self.branch(&[0xe9]);

        self.here(empty)?;
        self.emit(&[0x31, 0xc0, 0x31, 0xd2, 0x31, 0xc9, 0x31, 0xf6]); // empty success
        let empty_done = self.branch(&[0xe9]);
        self.here(overflow)?;
        self.emit(&[0xba]); // mov edx, allocation error
        self.emit(&(AllocationError::SizeOverflow as u32).to_le_bytes());
        let error = self.branch(&[0xe9]);
        self.here(exhausted)?;
        self.emit(&[0xba]);
        self.emit(&(AllocationError::OutOfMemory as u32).to_le_bytes());
        self.here(error)?;
        self.emit(&[0xb8, 1, 0, 0, 0, 0x31, 0xc9, 0x31, 0xf6]); // error tag, zero unused words
        self.here(mapped)?;
        self.here(empty_done)
    }

    pub(super) fn initialize_storage(
        &mut self,
        local: usize,
        element: Element,
        value: &Expr,
        return_on_full: bool,
        depth: usize,
    ) -> Result<(), String> {
        let slot = self.storage_slot(local, element)?;
        let width = storage_element_width(element).unwrap();
        if let Element::Record { words, .. } = element {
            if indirect_type(value.ty) {
                return self.initialize_stack_record_storage(
                    local,
                    element,
                    value,
                    return_on_full,
                    depth,
                );
            }
            return self.initialize_record_storage(
                slot,
                usize::from(words),
                value,
                return_on_full,
                depth,
            );
        }
        self.scalar(value, depth)?;
        self.frame_word(0x8b, 6, slot); // base
        self.frame_word(0x8b, 1, slot + 8); // initialized count
        self.frame_word(0x8b, 2, slot + 16); // capacity
        self.emit(&[0x48, 0x39, 0xd1]); // cmp rcx, rdx
        let full = self.branch(&[0x0f, 0x83]);
        self.emit_store_opcode(width);
        self.emit(&[0x04, 0x0e | ((width.trailing_zeros() as u8) << 6)]);
        self.emit(&[0x48, 0xff, 0xc1]); // inc rcx
        self.frame_word(0x89, 1, slot + 8);
        if return_on_full {
            self.emit(&[0x31, 0xc0, 0x31, 0xd2]); // Success(())
        } else {
            self.emit(&[0xb8, 1, 0, 0, 0]); // true
        }
        let stored = self.branch(&[0xe9]);
        self.here(full)?;
        if return_on_full {
            self.emit(&[0x48, 0x89, 0xc2, 0xb8, 1, 0, 0, 0]); // Error(original value)
        } else {
            self.emit(&[0x31, 0xc0]); // false
        }
        self.here(stored)
    }

    fn initialize_record_storage(
        &mut self,
        slot: i32,
        words: usize,
        value: &Expr,
        return_on_full: bool,
        depth: usize,
    ) -> Result<(), String> {
        if return_on_full && words >= VALUE_REGISTERS.len() {
            return Err(format!("amd64 try-initialize record payload is {SCOPE}"));
        }
        self.value(value, depth)?;
        // The full check and address use scratch registers, so all offered
        // words remain available for the error result on the full edge.
        self.frame_word(0x8b, 11, slot + 8); // initialized count
        self.frame_word(0x8b, 9, slot + 16); // capacity
        self.emit(&[0x4d, 0x39, 0xcb]); // cmp r11, r9
        let full = self.branch(&[0x0f, 0x83]);
        self.storage_record_address(slot, words);
        for (lane, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
            self.record_word(0x89, register, lane);
        }
        self.emit(&[0x49, 0xff, 0xc3]); // inc r11
        self.frame_word(0x89, 11, slot + 8);
        if return_on_full {
            self.zero_record_result(words); // Success(())
        } else {
            self.emit(&[0xb8, 1, 0, 0, 0]); // true
        }
        let stored = self.branch(&[0xe9]);
        self.here(full)?;
        if return_on_full {
            for lane in (0..words).rev() {
                let from = VALUE_REGISTERS[lane];
                let to = VALUE_REGISTERS[lane + 1];
                self.emit(&[0x48, 0x89, 0xc0 | (from << 3) | to]);
            }
            self.emit(&[0xb8, 1, 0, 0, 0]); // Error(original record)
        } else {
            self.emit(&[0x31, 0xc0]); // false
        }
        self.here(stored)
    }

    // Wide records and wide tagged results use the existing aligned stack ABI.
    pub(super) fn initialize_stack_record_storage(
        &mut self,
        local: usize,
        element: Element,
        value: &Expr,
        return_on_full: bool,
        depth: usize,
    ) -> Result<(), String> {
        let Element::Record { words, .. } = element else {
            return Err("invalid amd64 indirect storage initialization".into());
        };
        let slot = self.storage_slot(local, element)?;
        let words = usize::from(words);
        let extent = if indirect_type(value.ty) {
            self.indirect_temporary(value, depth)?
        } else {
            // A five-word record fits registers, but its tagged result does not.
            self.value(value, depth)?;
            let extent = 16 * words.div_ceil(2);
            self.adjust_stack(0xec, extent);
            for (word, &register) in VALUE_REGISTERS[..words].iter().enumerate() {
                self.stack_word(0x89, register, word);
            }
            extent
        };
        self.frame_word(0x8b, 11, slot + 8); // initialized count
        self.frame_word(0x8b, 9, slot + 16); // capacity
        self.emit(&[0x4d, 0x39, 0xcb]); // cmp r11, r9
        let full = self.branch(&[0x0f, 0x83]); // jae
        self.storage_record_address(slot, words);
        for word in 0..words {
            self.stack_word(0x8b, 0, word);
            self.record_word(0x89, 0, word);
        }
        self.emit(&[0x49, 0xff, 0xc3]); // inc r11
        self.frame_word(0x89, 11, slot + 8);
        if return_on_full {
            self.clear_stack_result(extent / 8, words + 1); // Success(())
        } else {
            self.emit(&[0xb8, 1, 0, 0, 0]); // true
        }
        let done = self.branch(&[0xe9]);
        self.here(full)?;
        if return_on_full {
            self.copy_stack_words(0, extent / 8 + 1, words);
            self.emit(&[0xb8, 1, 0, 0, 0]); // Error(original record)
            self.stack_word(0x89, 0, extent / 8);
        } else {
            self.emit(&[0x31, 0xc0]); // false
        }
        self.here(done)?;
        self.adjust_stack(0xc4, extent);
        Ok(())
    }

    pub(super) fn pop_stack_record_storage(
        &mut self,
        local: usize,
        element: Element,
    ) -> Result<(), String> {
        let Element::Record { words, .. } = element else {
            return Err("invalid amd64 indirect storage pop".into());
        };
        let slot = self.storage_slot(local, element)?;
        let words = usize::from(words);
        self.frame_word(0x8b, 11, slot + 8);
        self.emit(&[0x4d, 0x85, 0xdb]); // test r11, r11
        let empty = self.branch(&[0x0f, 0x84]); // je
        self.emit(&[0x49, 0xff, 0xcb]); // dec r11
        self.frame_word(0x89, 11, slot + 8);
        self.storage_record_address(slot, words);
        for word in 0..words {
            self.record_word(0x8b, 0, word);
            self.stack_word(0x89, 0, word + 1);
        }
        self.emit(&[0xb8, 1, 0, 0, 0]); // Some(record)
        self.stack_word(0x89, 0, 0);
        let done = self.branch(&[0xe9]);
        self.here(empty)?;
        self.clear_stack_result(0, words + 1); // None
        self.here(done)
    }

    fn clear_stack_result(&mut self, word: usize, width: usize) {
        self.emit(&[0x31, 0xc0]); // xor eax, eax
        for lane in word..word + width {
            self.stack_word(0x89, 0, lane);
        }
    }

    // R11 is the checked element index. R10 holds the exact record address.
    fn storage_record_address(&mut self, slot: i32, words: usize) {
        self.frame_word(0x8b, 10, slot); // base
        self.emit(&[0x4d, 0x6b, 0xcb, (8 * words) as u8]); // imul r9, r11, stride
        self.emit(&[0x4f, 0x8d, 0x14, 0x0a]); // lea r10, [r10 + r9]
    }

    fn zero_record_result(&mut self, payload_words: usize) {
        for &register in &VALUE_REGISTERS[..=payload_words] {
            self.emit(&[0x31, 0xc0 | (register << 3) | register]);
        }
    }

    fn pop_record_storage(&mut self, slot: i32, words: usize) -> Result<(), String> {
        if words >= VALUE_REGISTERS.len() {
            return Err(format!("amd64 popped record payload is {SCOPE}"));
        }
        self.frame_word(0x8b, 11, slot + 8); // initialized count
        self.emit(&[0x4d, 0x85, 0xdb]); // test r11, r11
        let empty = self.branch(&[0x0f, 0x84]);
        self.emit(&[0x49, 0xff, 0xcb]); // dec r11
        self.frame_word(0x89, 11, slot + 8);
        self.storage_record_address(slot, words);
        for (lane, &register) in VALUE_REGISTERS[1..=words].iter().enumerate() {
            self.record_word(0x8b, register, lane);
        }
        self.emit(&[0xb8, 1, 0, 0, 0]); // Some(record)
        let popped = self.branch(&[0xe9]);
        self.here(empty)?;
        self.zero_record_result(words); // None
        self.here(popped)
    }

    pub(super) fn pop_storage(&mut self, local: usize, element: Element) -> Result<(), String> {
        let slot = self.storage_slot(local, element)?;
        let width = storage_element_width(element).unwrap();
        if let Element::Record { words, .. } = element {
            return self.pop_record_storage(slot, usize::from(words));
        }
        self.frame_word(0x8b, 0, slot + 8); // initialized count
        self.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
        let empty = self.branch(&[0x0f, 0x84]);
        self.emit(&[0x48, 0xff, 0xc8]); // dec rax
        self.frame_word(0x89, 0, slot + 8);
        self.frame_word(0x8b, 1, slot); // base
        self.emit_index_load(width);
        self.emit(&[0x48, 0x89, 0xc2, 0xb8, 1, 0, 0, 0]); // Some(value)
        let popped = self.branch(&[0xe9]);
        self.here(empty)?;
        self.emit(&[0x31, 0xc0, 0x31, 0xd2]); // None
        self.here(popped)
    }

    pub(super) fn transfer_storage(
        &mut self,
        source: usize,
        destination: usize,
        element: Element,
    ) -> Result<(), String> {
        let source = self.storage_slot(source, element)?;
        let destination = self.storage_slot(destination, element)?;
        let width = storage_element_width(element).unwrap();
        self.frame_word(0x8b, 0, destination + 16); // capacity
        self.frame_word(0x8b, 1, destination + 8); // used
        self.frame_word(0x8b, 2, source + 8); // incoming count
        self.emit(&[0x48, 0x29, 0xc8, 0x48, 0x39, 0xc2]); // sub rax, rcx; cmp rdx, rax
        let full = self.branch(&[0x0f, 0x87]);
        self.frame_word(0x8b, 7, destination);
        if matches!(element, Element::Record { .. }) {
            self.emit(&[0x4c, 0x6b, 0xd9, width as u8]); // imul r11, rcx, stride
            self.emit(&[0x4c, 0x01, 0xdf]); // add rdi, r11
        } else {
            self.emit(&[
                0x48,
                0x8d,
                0x3c,
                0x0f | ((width.trailing_zeros() as u8) << 6),
            ]);
        }
        self.emit(&[0x4c, 0x8d, 0x14, 0x11]); // lea r10, [rcx + rdx] (new count)
        self.frame_word(0x8b, 6, source);
        // The checked source has two distinct storage owners. Each operand
        // exposes only its live initialized prefix.
        if let Element::Record { words, .. } = element {
            self.emit(&[0x48, 0x6b, 0xca, words]); // imul rcx, rdx, words per record
            self.emit(&[0xfc, 0xf3, 0x48, 0xa5]); // cld; rep movsq
        } else {
            self.emit(&[0x48, 0x89, 0xd1, 0xfc]); // mov rcx, rdx; cld
            self.emit(match width {
                1 => &[0xf3, 0xa4],       // rep movsb
                2 => &[0x66, 0xf3, 0xa5], // rep movsw
                4 => &[0xf3, 0xa5],       // rep movsd
                8 => &[0xf3, 0x48, 0xa5], // rep movsq
                _ => unreachable!(),
            });
        }
        self.frame_word(0x89, 10, destination + 8);
        self.frame_word(0x89, 1, source + 8); // rcx is zero after the copy
        self.emit(&[0xb8, 1, 0, 0, 0]);
        let moved = self.branch(&[0xe9]);
        self.here(full)?;
        self.emit(&[0x31, 0xc0]);
        self.here(moved)
    }

    pub(super) fn release_storage(
        &mut self,
        owner: &Expr,
        return_on_nonempty: bool,
        depth: usize,
    ) -> Result<(), String> {
        let Ty::Storage { element } = owner.ty else {
            return Err("invalid amd64 storage release".into());
        };
        let width = storage_element_width(element).ok_or("unsupported amd64 storage release")?;
        self.value(owner, depth)?;
        let retain = return_on_nonempty.then(|| {
            self.emit(&[0x48, 0x85, 0xd2]); // test rdx, rdx (initialized count)
            self.branch(&[0x0f, 0x85])
        });
        self.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax (base)
        self.emit(&[0x48, 0x6b, 0xf1, width as u8]); // imul rsi, rcx, stride (mapping extent)
        self.linked_call(CallTarget::Host(Syscall::Unmap));
        if let Some(retain) = retain {
            self.emit(&[0x31, 0xc0, 0x31, 0xd2, 0x31, 0xc9, 0x31, 0xf6]); // None
            let released = self.branch(&[0xe9]);
            self.here(retain)?;
            self.emit(&[0x48, 0x89, 0xce, 0x48, 0x89, 0xd1, 0x48, 0x89, 0xc2]);
            self.emit(&[0xb8, 1, 0, 0, 0]); // Some(original owner)
            self.here(released)?;
        }
        Ok(())
    }
}
