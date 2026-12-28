//! The four parameters of an open or invoke.

use crate::{Error, Result};

/// The type of a parameter, with GlobalPlatform's numbers. "In" and "out" are as the client sees it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum Kind {
    None = 0,
    ValueIn = 1,
    ValueOut = 2,
    ValueInOut = 3,
    MemoryIn = 5,
    MemoryOut = 6,
    MemoryInOut = 7,
}

pub struct Params {
    types: u32,
    words: [[u64; 2]; 4],
}

impl Params {
    pub(crate) fn new(types: u32, words: [[u64; 2]; 4]) -> Self {
        Params { types, words }
    }

    /// All four types, four bits each, the first one lowest.
    pub fn types(&self) -> u32 {
        self.types
    }

    fn kind(&self, i: usize) -> u32 {
        self.types >> (4 * i) & 0xf
    }

    fn is_memory(&self, i: usize) -> bool {
        self.kind(i) & 4 != 0
    }

    fn is_output(&self, i: usize) -> bool {
        self.kind(i) & 2 != 0
    }

    /// `BAD_PARAMETERS` unless the types are these.
    pub fn expect(&self, kinds: [Kind; 4]) -> Result {
        let good = (0..4).all(|i| self.kind(i) == kinds[i] as u32);
        if good {
            Ok(())
        } else {
            Err(Error::BAD_PARAMETERS)
        }
    }

    /// The two values of parameter `i`. Zeros if it is none.
    pub fn value(&self, i: usize) -> (u64, u64) {
        if self.is_memory(i) {
            return (0, 0);
        }
        (self.words[i][0], self.words[i][1])
    }

    /// Does nothing if parameter `i` is not a value for output.
    pub fn set_value(&mut self, i: usize, a: u64, b: u64) {
        if !self.is_memory(i) && self.is_output(i) {
            self.words[i] = [a, b];
        }
    }

    /// The memory of parameter `i`. Empty if it is none.
    pub fn memory(&self, i: usize) -> Shared {
        let [at, len] = if self.is_memory(i) {
            self.words[i]
        } else {
            [0, 0]
        };
        Shared {
            at: at as *mut u8,
            len: len as usize,
            write: self.is_output(i),
        }
    }

    /// Tells the client how many bytes were written. More than it has room for goes with `SHORT_BUFFER`.
    /// Does nothing if parameter `i` is not memory for output.
    pub fn set_size(&mut self, i: usize, size: usize) {
        if self.is_memory(i) && self.is_output(i) {
            self.words[i][1] = size as u64;
        }
    }

    /// The memory of parameter `i`, for `size` bytes of output, which the client is told. `SHORT_BUFFER` if it is smaller.
    pub fn output(&mut self, i: usize, size: usize) -> Result<Shared> {
        let memory = self.memory(i);
        self.set_size(i, size);
        if memory.len < size {
            return Err(Error::SHORT_BUFFER);
        }
        Ok(memory)
    }

    pub(crate) fn words(&self) -> &[[u64; 2]; 4] {
        &self.words
    }
}

/// Memory of the client. Linux may change it at any time, so there is no reference to it, and each byte should be read
/// only once: copy, then check the copy.
#[derive(Clone, Copy)]
pub struct Shared {
    at: *mut u8,
    len: usize,
    write: bool,
}

impl Shared {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Of the first byte. 0 for NULL.
    pub fn address(&self) -> u64 {
        self.at as u64
    }

    fn check(&self, from: usize, len: usize) -> Result {
        if from <= self.len && len <= self.len - from {
            Ok(())
        } else {
            Err(Error::BAD_PARAMETERS)
        }
    }

    /// Copies the bytes from `from` on into `to`.
    pub fn read(&self, from: usize, to: &mut [u8]) -> Result {
        self.check(from, to.len())?;
        let mut at = self.at.wrapping_add(from).cast_const();
        let mut rest = to;
        // Eight bytes at a time where both sides are aligned for it.
        while rest.len() >= 8 && at.cast::<u64>().is_aligned() {
            let (first, more) = core::mem::take(&mut rest).split_at_mut(8);
            // SAFETY: mapped for reading until the TA finishes this entry, and aligned. Volatile, since others write there.
            first.copy_from_slice(&unsafe { at.cast::<u64>().read_volatile() }.to_ne_bytes());
            at = at.wrapping_add(8);
            rest = more;
        }
        for byte in rest {
            // SAFETY: as above.
            *byte = unsafe { at.read_volatile() };
            at = at.wrapping_add(1);
        }
        Ok(())
    }

    /// Copies `from` to the bytes from `to` on. `ACCESS_DENIED` for an input: writing there would be a crash.
    pub fn write(&self, to: usize, from: &[u8]) -> Result {
        if !self.write {
            return Err(Error::ACCESS_DENIED);
        }
        self.check(to, from.len())?;
        let mut at = self.at.wrapping_add(to);
        let mut rest = from;
        while let Some((first, more)) = rest.split_first_chunk::<8>() {
            if !at.cast::<u64>().is_aligned() {
                break;
            }
            // SAFETY: mapped for writing until the TA finishes this entry, and aligned. Volatile, since others use it.
            unsafe { at.cast::<u64>().write_volatile(u64::from_ne_bytes(*first)) };
            at = at.wrapping_add(8);
            rest = more;
        }
        for byte in rest {
            // SAFETY: as above.
            unsafe { at.write_volatile(*byte) };
            at = at.wrapping_add(1);
        }
        Ok(())
    }
}
