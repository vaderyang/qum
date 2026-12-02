//! Host-side consumer of the experimental u32-error device.
use qum::{
    Error, SecretKey,
    stream::{self, CHUNK_LEN, Device, ReadStep},
};

struct Port<'a> {
    input: &'a [u8],
    output: Vec<u8>,
    interrupted: bool,
    flush: Result<(), u32>,
}

impl<'a> Port<'a> {
    fn new(input: &'a [u8]) -> Self {
        Self {
            input,
            output: Vec::new(),
            interrupted: true,
            flush: Ok(()),
        }
    }
}

impl Device for Port<'_> {
    fn read(&mut self, dst: &mut [u8]) -> ReadStep {
        if core::mem::take(&mut self.interrupted) {
            return ReadStep::Interrupted;
        }
        let n = self.input.len().min(dst.len()).min(73);
        dst[..n].copy_from_slice(&self.input[..n]);
        self.input = &self.input[n..];
        ReadStep::Count(n)
    }

    fn write(&mut self, src: &[u8]) -> Result<(), u32> {
        self.output.extend_from_slice(src);
        Ok(())
    }

    fn flush(&mut self) -> Result<(), u32> {
        self.flush
    }
}

#[test]
fn short_reads_and_core_error_payload() {
    let sk = SecretKey::from_seed(&[7; 32]);
    let pt = vec![42; CHUNK_LEN + 13];
    let mut writer = Port::new(&pt);
    stream::encrypt_derand(sk.public_key(), &[9; 64], &mut writer).unwrap();
    let file = stream::encrypt_bytes_derand(sk.public_key(), &[9; 64], &pt).unwrap();
    assert_eq!(writer.output, file);

    let mut reader = Port::new(&file);
    reader.flush = Err(17);
    assert!(matches!(
        stream::decrypt(&sk, &mut reader),
        Err(Error::Io(17))
    ));
    assert_eq!(reader.output, pt);

    let mut bad = file;
    *bad.last_mut().unwrap() ^= 1;
    let mut reader = Port::new(&bad);
    assert!(matches!(
        stream::decrypt(&sk, &mut reader),
        Err(Error::Decryption)
    ));
    assert_eq!(reader.output, pt[..CHUNK_LEN]);
}
