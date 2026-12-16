use std::io::{ErrorKind, Read, Write};

use crate::{
    Error,
    v3::{Input, Output},
};

/// A standard reader. Interrupted reads are retried inside this adapter.
#[cfg(feature = "std")]
pub struct Reader<R>(pub R);
#[cfg(feature = "std")]
impl<R: Read> Input for Reader<R> {
    fn read(&mut self, bytes: &mut [u8]) -> Result<usize, Error> {
        loop {
            match self.0.read(bytes) {
                Ok(n) if n > bytes.len() => {
                    return Err(std::io::Error::new(
                        ErrorKind::InvalidData,
                        "reader returned more bytes than the supplied buffer can hold",
                    )
                    .into());
                }
                Ok(n) => return Ok(n),
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                Err(e) => return Err(Error::Io(e)),
            }
        }
    }
}
/// A standard writer. Records may span several short writes.
#[cfg(feature = "std")]
pub struct Writer<W>(pub W);
#[cfg(feature = "std")]
impl<W: Write> Output for Writer<W> {
    fn write(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.0.write_all(bytes).map_err(Error::Io)
    }
    fn flush(&mut self) -> Result<(), Error> {
        self.0.flush().map_err(Error::Io)
    }
}
