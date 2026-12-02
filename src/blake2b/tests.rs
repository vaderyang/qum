use super::*;
use alloc::{vec, vec::Vec};
use blake2::{
    Blake2bVar,
    digest::{Update, VariableOutput},
};

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn vectors() {
    for row in include_str!("../../tests/data/blake2b.txt").lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let [name, data, len, expected] = fields[..] else {
            panic!("invalid BLAKE2b vector: {row}");
        };
        let mut out = vec![0; len.parse().unwrap()];
        hash(&hex(data), &mut out);
        assert_eq!(out, hex(expected), "{name}");
    }
}

#[test]
fn differential_hashes() {
    let mut data = [0; 4100];
    let mut choices = [0; 256];
    getrandom::fill(&mut data).unwrap();
    getrandom::fill(&mut choices).unwrap();
    let lengths = [0, 1, 7, 8, 127, 128, 129, 255, 256, 257, 4096]
        .into_iter()
        .chain(
            choices
                .chunks_exact(4)
                .map(|c| u16::from_le_bytes([c[0], c[1]]) as usize % data.len()),
        );
    for (i, n) in lengths.enumerate() {
        let input = &data[..n];
        let out_len = 1 + choices[4 * (i % 64) + 2] as usize % 64;
        let mut expect = vec![0; out_len];
        let mut reference = Blake2bVar::new(out_len).unwrap();
        reference.update(input);
        reference.finalize_variable(&mut expect).unwrap();
        let mut out = vec![0; out_len];
        hash(input, &mut out);
        assert_eq!(out, expect, "input {n}, output {out_len}");

        let mut state = Hasher::new(out_len);
        let stride = 1 + choices[4 * (i % 64) + 3] as usize;
        for chunk in input.chunks(stride) {
            state.update(chunk);
            state.update(&[]);
        }
        state.finish(&mut out);
        assert_eq!(out, expect, "input {n}, output {out_len}, stride {stride}");
    }
}
