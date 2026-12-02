use crate::{
    Error,
    v3::{Input, Output},
};

/// A standard reader. Interrupted reads are retried inside this adapter.
#[cfg(feature = "std")]
pub struct Reader<R>(pub R);
#[cfg(feature = "std")]
impl<R: std::io::Read> Input for Reader<R> {
    fn read(&mut self, bytes: &mut [u8]) -> Result<usize, Error> {
        loop {
            match self.0.read(bytes) {
                Ok(n) => return Ok(n),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(e) => return Err(Error::Io(e)),
            }
        }
    }
}
/// A standard writer. Records may span several short writes.
#[cfg(feature = "std")]
pub struct Writer<W>(pub W);
#[cfg(feature = "std")]
impl<W: std::io::Write> Output for Writer<W> {
    fn write(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.0.write_all(bytes).map_err(Error::Io)
    }
    fn flush(&mut self) -> Result<(), Error> {
        self.0.flush().map_err(Error::Io)
    }
}
