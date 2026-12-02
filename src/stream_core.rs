//! Streaming file operations over the three effects supplied by std::io.
use crate::Error;
use crate::format::{
    CHUNK_LEN, HEADER_LEN, MAGIC, TAG_LEN, make_header, open_chunk, payload_key, seal_chunk,
};
use crate::hybrid::{self, CIPHERTEXT_LEN, PublicKey, SecretKey};
use crate::keccak::h;
use crate::kpke::{bytes_eq, copy_bytes};
use crate::primitives::{random_fill, wipe_bytes, wipe_vec, wipe32};
use std::io;

pub(crate) enum ReadStep {
    Count(usize),
    Interrupted,
    Failed(io::Error),
}

pub(crate) trait Device {
    fn read(&mut self, dst: &mut [u8]) -> ReadStep;
    fn write(&mut self, src: &[u8]) -> io::Result<()>;
    fn flush(&mut self) -> io::Result<()>;
}

fn read_full<D: Device>(io: &mut D, buf: &mut [u8]) -> io::Result<usize> {
    let mut used = 0;
    let len = buf.len();
    while used < len {
        match io.read(&mut buf[used..len]) {
            ReadStep::Count(0) => break,
            ReadStep::Count(n) => used += n,
            ReadStep::Interrupted => {}
            ReadStep::Failed(e) => return Err(e),
        }
    }
    Ok(used)
}

enum Mode {
    Seal,
    Open,
}

impl Mode {
    fn block_len(&self) -> usize {
        match self {
            Self::Seal => CHUNK_LEN,
            Self::Open => CHUNK_LEN + TAG_LEN,
        }
    }

    fn transform(
        &self,
        key: &[u8; 32],
        aad: &[u8; 32],
        counter: u64,
        last: bool,
        block: &[u8],
    ) -> Option<Vec<u8>> {
        match self {
            Self::Seal => Some(seal_chunk(key, aad, counter, last, block)),
            Self::Open if block.len() < TAG_LEN => None,
            Self::Open => open_chunk(key, aad, counter, last, block),
        }
    }
}

fn chunks<D: Device>(mode: Mode, key: &[u8; 32], aad: &[u8; 32], io: &mut D) -> Result<(), Error> {
    let len = mode.block_len();
    let mut buf = vec![0; len];
    let mut counter = 0u64;
    let res = loop {
        let n = match read_full(io, &mut buf) {
            Ok(n) => n,
            Err(e) => break Err(Error::Io(e)),
        };
        let last = n < len;
        let Some(mut bytes) = mode.transform(key, aad, counter, last, &buf[0..n]) else {
            break Err(Error::Decryption);
        };
        let written = io.write(&bytes);
        if let Mode::Open = mode {
            wipe_vec(&mut bytes);
        }
        if let Err(e) = written {
            break Err(Error::Io(e));
        }
        if last {
            break match io.flush() {
                Ok(()) => Ok(()),
                Err(e) => Err(Error::Io(e)),
            };
        }
        counter = counter.checked_add(1).expect("more than 2^64 chunks");
    };
    if let Mode::Seal = mode {
        wipe_vec(&mut buf);
    }
    res
}

pub(crate) fn encrypt_derand<D: Device>(
    pk: &PublicKey,
    eseed: &[u8; 64],
    io: &mut D,
) -> Result<(), Error> {
    #[allow(clippy::question_mark)] // Using `?` adds Try::branch to the Lean model and breaks the stream proof.
    let (mut ss, enc) = match hybrid::encapsulate_derand(pk, eseed) {
        Ok(pair) => pair,
        Err(e) => return Err(e),
    };
    let mut key = payload_key(&ss);
    wipe32(&mut ss);
    let header = make_header(&enc);
    let res = match io.write(&header) {
        Err(e) => Err(Error::Io(e)),
        Ok(()) => chunks(Mode::Seal, &key, &h(&header), io),
    };
    wipe32(&mut key);
    res
}

pub(crate) fn encrypt<D: Device>(pk: &PublicKey, io: &mut D) -> Result<(), Error> {
    let mut eseed = [0u8; 64];
    let res = if random_fill(&mut eseed) {
        encrypt_derand(pk, &eseed, io)
    } else {
        Err(Error::Rng)
    };
    wipe_bytes(&mut eseed);
    res
}

pub(crate) fn decrypt<D: Device>(sk: &SecretKey, io: &mut D) -> Result<(), Error> {
    let mut header = [0u8; HEADER_LEN];
    match read_full(io, &mut header) {
        Err(e) => return Err(Error::Io(e)),
        Ok(n) if n != HEADER_LEN => return Err(Error::Format),
        Ok(_) => {}
    }
    if !bytes_eq(&header[0..4], &MAGIC) {
        return Err(Error::Format);
    }
    let mut enc = [0u8; CIPHERTEXT_LEN];
    copy_bytes(&mut enc, 0, &header[4..HEADER_LEN]);
    #[allow(clippy::question_mark)] // Using `?` adds Try::branch to the Lean model and breaks the stream proof.
    let mut ss = match hybrid::decapsulate(sk, &enc) {
        Ok(ss) => ss,
        Err(e) => return Err(e),
    };
    let mut key = payload_key(&ss);
    wipe32(&mut ss);
    let res = chunks(Mode::Open, &key, &h(&header), io);
    wipe32(&mut key);
    res
}
