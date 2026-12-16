"""Audited entry states. Offsets are relative to fingerprinted ELF functions."""
from dataclasses import dataclass

NTT = "qum::ntt::multiply_ntts_dispatched"
CRYPT = "qum::chacha::crypt_dispatched"
TAG = "qum::chacha::tag"
DECAPS = "qum::kpke::decaps_internal_for"
ENCRYPT = "qum::kpke::kpke_encrypt"
COMPRESS = "qum::kpke::compress_poly"
MLDSA = "qum::mldsa::"
MLDSA_Q = 8_380_417
RETURN = 0x900000
MLKEM1024_CASES = ("ct-select-1024", "compress-5", "compress-11")
MLDSA_BALL_TAU = {"mldsa-ball-44": 39, "mldsa-ball-65": 49, "mldsa-ball-87": 60}
MLDSA_CASES = ("mldsa-ntt", "mldsa-ntt-inv", "mldsa-matrix-y", "mldsa-product-s1",
               "mldsa-product-s2", "mldsa-product-t0", "mldsa-power2round", "mldsa-highbits-44",
               "mldsa-highbits-65-87", "mldsa-norm-z", "mldsa-hints-44", "mldsa-hints-65-87",
               "mldsa-verdict-prefix", *MLDSA_BALL_TAU)
FRODOKEM_CASES = ("frodo-cdf", "frodo-row-mac", "frodo-compare-select")
CASES = ("keccak", "ntt-avx2", "ntt-avx512", "tag-prefix", "tag-verdict",
         "leaky-control", "ct-select", "x25519-cswap", "x25519-ladder-step",
         "poly1305-avx2", "poly1305-generic", "chacha-batch-avx2",
         "chacha-batch-generic", "ntt-reductions", "compress-1", "compress-4", "compress-10",
         *MLKEM1024_CASES, *MLDSA_CASES, "v3-select", "v3-scan-xwing", "v3-scan-mixed",
         *FRODOKEM_CASES)


@dataclass
class Region:
    entry: int
    ends: list
    inputs: str
    leak: int | None = None

    def script(self, load_rodata=True):
        return "\n".join([f"starting from {self.entry:#x}",
                          *(["load sections .rodata from file"] if load_rodata else []),
                          "rsp := 0x0000000000800000", self.inputs,
                          *(f"reach {pc:#x}\nhalt at {pc:#x}" for pc in self.ends),
                          "explore all", ""])


def leaf(fn, state):
    return Region(fn.address, [RETURN], "rsp := 0x0000000000800008\n"
                  "@[rsp, 8] := 0x0000000000900000\n" + state)


def block(fn, first, end, state):
    return Region(fn.pc(first), [fn.pc(end)], state)


def chunks(base, length, symbolic, label):
    return "\n".join(f"@[{base} + {offset}, {min(512, length - offset)}] := {symbolic} as {label}_{offset}"
                     for offset in range(0, length, 512))


def configure_frodokem(img, case):
    prefix = "qum::frodokem::"
    if case == "frodo-cdf":
        return leaf(img.function(prefix + "sample_word"), "edi := 0\ndi := secret as draw")
    if case == "frodo-row-mac":
        return leaf(img.function(prefix + "add_scaled_row"), """
rdi := 0x700000
rsi := 0x600000
edx := 0
dx := secret as factor
""" + chunks("rdi", 2688, "secret", "accumulator") + "\n" +
            chunks("rsi", 2688, "secret", "row"))
    caller = img.function(prefix + "decaps_internal")
    name = prefix + "select_key"
    selector = img.callee(caller, 0x38e, name, name)
    return leaf(selector, """
rdi := 0x700000
rsi := 0x600000
rdx := 0x500000
rcx := 0x400000
r8 := 0x300000
r9 := 0x200000
@[rcx, 128] := secret as recomputed_c2
@[r8, 32] := secret as candidate_key
@[r9, 32] := secret as fallback_key
""" + chunks("rsi", 21632, "nondet", "received") + "\n" +
        chunks("rdx", 21504, "secret", "recomputed_c1"))


def configure(img, case):
    if case in FRODOKEM_CASES:
        return configure_frodokem(img, case)
    if case == "v3-select":
        return leaf(img.function("qum::envelope::select_key"), """
rdi := 0x700000
rsi := 0x600000
dl := secret as mask
@[rdi, 32] := secret as initial_key
@[rsi, 32] := secret as candidate_key""")
    if case.startswith("v3-scan-"):
        return lookup_scan(img, case == "v3-scan-mixed")
    if case in MLDSA_CASES:
        return configure_mldsa(img, case)
    if case == "leaky-control":
        f = img.function("leaky")
        return Region(f.address, [f.pc(8), f.pc(9)], "edi := secret as input", f.pc(6))
    if case == "keccak":
        return leaf(img.function("qum::keccak::keccak_f1600"),
                    "rdi := 0x700000\n@[rdi, 200] := secret as state")
    if case in ("ntt-avx2", "ntt-avx512"):
        return leaf(img.specialization(NTT, case.split("-")[1]), """
rdi := 0x700000
rsi := 0x600000
rdx := 0x500000
@[rsi, 512] := secret as left_poly
@[rdx, 512] := secret as right_poly""")
    if case.startswith("tag-"):
        f = img.function("qum::chacha::aead_open")
        verdict = f.pc(0x92)
        ends = [verdict] if case == "tag-prefix" else [f.pc(0x94), f.pc(0xb3)]
        return Region(f.pc(0x3d), ends, f"""
r14 := 0x700000
r12 := 16
@[r14, 16] := nondet as received
@[rsp + 0x20, 16] := secret as expected
at {verdict:#x} assert zf = (expected = received)""", verdict if len(ends) == 2 else None)
    if case in ("ct-select", "ct-select-1024"):
        # All NTT backends reconverge at the same direct call to this leaf.
        caller = img.function(DECAPS)
        name = "qum::implicit_rejection::ct_select"
        f = img.callee(caller, 0x1699 if case.endswith("-1024") else 0x1446, name, name)
        length = 1568 if case == "ct-select-1024" else 1088
        return leaf(f, f"""
rdi := 0x700000
rsi := 0x600000
rdx := 0x500000
rcx := 0x400000
r8 := 0x300000
@[rsi, 32] := secret as key
@[rdx, 32] := secret as reject
@[rcx, {length}] := nondet as received
@[r8, {length}] := secret as recomputed""")
    if case.startswith("x25519-"):
        f = img.function("qum::x25519::x25519")
        # All the loop-carried scalar/coordinate data, including spilled limbs.
        # r10 is the public bit index. Code accesses only the stack frame.
        regs = "rax rbx rcx rdx rsi rdi rbp r8 r9 r11 r12 r13 r14 r15 xmm0".split()
        inputs = [f"{reg} := secret as initial_{reg}" for reg in regs]
        inputs += [f"@[rsp + {off}, 32] := secret as frame_{off}"
                   for off in range(0, 0x5c0, 32)]
        inputs += ["r10 := nondet as bit_index", "assume bit_index <u 255"]
        # cswap is fused with the first addition. The longer prefix includes
        # every instruction of one ladder_step, through the counter decrement.
        end = 0x35a if case == "x25519-cswap" else 0x3031
        return block(f, 0x1c0, end, "\n".join(inputs))
    if case.startswith("poly1305-"):
        img.function("qum::poly1305::load")
        # Seal and open both call the same scalar tag body. Begin after the
        # counter-zero block with arbitrary secret bytes in its output slot.
        caller = img.function("qum::chacha::aead_seal" if case == "poly1305-avx2"
                              else "qum::chacha::aead_open")
        f = img.callee(caller, 0x55 if case == "poly1305-avx2" else 0x38, TAG, TAG)
        # 32-byte AAD, 17-byte ciphertext including a partial last block.
        # Treat both message inputs as secret as well as the one-time key.
        data = """
r14 := rsp + 0x90
r15 := 0x00000fffffffffff
rbx := 0
r12 := 32
@[rsp + 0x38, 8] := 0x700000
@[rsp + 0x40, 8] := 0x400000
@[rsp + 0x48, 8] := 0x500000
@[rsp + 0x90, 64] := secret as otk
@[rsp + 0x110, 8] := 17
@[0x500000, 32] := secret as aad
@[0x400000, 17] := secret as ciphertext"""
        if case == "poly1305-avx2":
            # The seal case continues through the one-time key wipe and
            # the six callee-save restores to the synthetic return address.
            return Region(f.pc(0x41), [RETURN], data + f"""
@[rsp + 0xd8, 48] := secret as saved_registers
@[rsp + 0x108, 8] := {RETURN:#x}
at {f.pc(0x5f1):#x} assert @[rsp - 0x78, 64] = 0""")
        return block(f, 0x41, 0x5b8, data)
    if case.startswith("chacha-batch-"):
        data = "@[0x700000, 1024] := secret as message\n"
        # Entry just after scratch zeroing. The 64-byte base state includes
        # constants, key, counter and nonce. Mark all words conservatively.
        if case.endswith("avx2"):
            return block(img.specialization(CRYPT, "avx2"), 0x118, 0x1095, data + """
rbx := 0x700000
r14 := 0
r15 := 1024
@[rsp + 0x20, 64] := secret as base_state""")
        return block(img.function(CRYPT), 0x1c4, 0x1d07, data + """
rbx := 0
rbp := 0x700000
r12 := rsp + 0x20
r14 := 1024
@[rsp + 0x430, 64] := secret as base_state""")
    if case == "ntt-reductions":
        # Complete forward NTT with all inlined reciprocal reductions.
        return leaf(img.function("qum::ntt::ntt"), "rdi := 0x700000\n@[rdi, 512] := secret as poly")
    if case == "compress-1":
        f = img.function(DECAPS)
        img.callee(f, 0xd54, COMPRESS, COMPRESS + "/1")
        return block(f, 0xce9, 0xd59,
                     "@[rsp + 0xa80, 512] := secret as poly\n@[rsp + 0x80, 512] := secret as su")
    # Follow poly_add, the wipe and the direct call through the complete
    # specialized compression loop. Each addend is independently secret.
    compression = {
        "compress-4": (0x1a10, 0x1b8c, 0x4a0),
        "compress-5": (0x1f00, 0x207c, 0x4a0),
        "compress-10": (0xfe5, 0x11c7, 0x2a0),
        "compress-11": (0x1470, 0x1657, 0x220),
    }.get(case)
    if compression is not None:
        first, call, poly_slot = compression
        f = img.function(ENCRYPT)
        width = case.split("-")[1]
        img.callee(f, call, COMPRESS, f"{COMPRESS}/{width}")
        if width in ("4", "5"):
            # These constants were loaded before the preceding decompression.
            setup = "xmm8 := nondet as recip_low\nxmm9 := nondet as recip_high\nxmm10 := nondet as q"
        else:
            base = "rbp" if width == "10" else "rbx"
            setup = f"{base} := rsp + {poly_slot:#x}\n@[rsp + 0x4a0, 128] := secret as prf_scratch"
        return block(f, first, call + 5, f"""
{setup}
@[rsp + {poly_slot:#x}, 512] := secret as poly
@[rsp + 0x10, 512] := secret as addend""")
    raise ValueError(case)


def configure_mldsa(img, case):
    if case in ("mldsa-ntt", "mldsa-ntt-inv"):
        name = case.removeprefix("mldsa-").replace("-", "_")
        return leaf(img.function(MLDSA + "arith::" + name),
                    "rdi := 0x700000\n@[rdi, 1024] := secret as poly")
    if case == "mldsa-matrix-y":
        # Start after memset. An arbitrary accumulator also covers zero.
        return block(img.function(MLDSA + "matrix_product_row"), 0x24, 0x110, """
r14 := 7
r12 := 0x500000
r15 := 0x600000
rbx := 0x700000
@[r12, 7168] := nondet as matrix_row
@[r15, 7168] := secret as y_hat
@[rbx, 1024] := secret as accumulator""")
    if case == "mldsa-power2round":
        return block(img.function(MLDSA + "keygen_internal"), 0x50c, 0x584, f"""
rbx := 0x500000
r15 := 0x600000
ebp := {MLDSA_Q}
@[rsp + 0x1a0, 1024] := secret as t
@[r15 - 0x2000, 1024] := secret as s2""")
    if case in MLDSA_BALL_TAU:
        # SHAKE's output is already on the frame. Cover all scan iterations,
        # the exhaustion test and the wipe before the epilogue.
        return block(img.function(MLDSA + "sampling::sample_in_ball"), 0x98, 0x2b9, f"""
r14 := {MLDSA_BALL_TAU[case]}
rbx := 0x600000
@[rsp + 0x10, 221] := secret as xof
@[rbx, 1024] := secret as initial_poly""")

    f = img.function(MLDSA + "sign_core")
    products = {
        "mldsa-product-s1": (0x2412, 0x24ce, 0x9638, "rbp := rsp + 0xdf0\n@[rsp + 0x28, 8] := 7"),
        "mldsa-product-s2": (0x25b0, 0x2657, 0xb638, """
rcx := 0
rbp := rsp + 0xb638
r13 := rsp + 0x2df0
rax := rsp + 0x3638"""),
        "mldsa-product-t0": (0x266c, 0x26f7, 0xd638, "r12 := rsp + 0xd638"),
    }
    if case in products:
        first, end, slot, setup = products[case]
        return block(f, first, end, f"""
{setup}
@[rsp + 0x9f0, 1024] := secret as challenge
@[rsp + {slot:#x}, 1024] := secret as secret_poly""")
    if case == "mldsa-norm-z":
        return block(f, 0x24db, 0x2553, """
rbx := rsp + 0xdf0
r14d := secret as norm_bad
@[rsp + 0xec, 4] := nondet as lower
@[rsp + 0xe8, 4] := nondet as upper
@[rbx, 1024] := secret as y
@[rsp + 0x5f0, 1024] := secret as cs1""")
    if case == "mldsa-verdict-prefix":
        # The first branch distinguishes exhaustion. The next branch, taken
        # only with a sampled challenge, uses the aggregated norm/weight bit.
        stop = f.pc(0x2de7)
        return block(f, 0x28f4, 0x2de7, f"""
rbx := secret as weight
r14d := secret as norms
@[rsp + 0xf8, 8] := nondet as omega
@[rsp + 0x1f, 1] := secret as ball_ok
assume ball_ok <=u 1
at {stop:#x} assert zf = (ball_ok = 0)
at {stop:#x} assert (r14d = 0) = ((norms = 0) && (weight <=u omega))""")
    gamma2 = 95_232 if case.endswith("-44") else 261_888
    input_shift, reciprocal, output_shift = (11, 2819, 18) if gamma2 == 95_232 else (9, 32801, 25)
    if case.startswith("mldsa-highbits-"):
        # sign_core selects these public parameters before entering the attempt.
        alpha_lanes = f"{2 * gamma2:08x}" * 4
        bias_lanes = f"{gamma2 - 1:08x}" * 4
        reciprocal_lanes = f"{reciprocal:08x}" * 4
        return block(f, 0x1531, 0x15eb, f"""
@[rsp + 0x80, 16] := {input_shift}
@[rsp + 0x90, 16] := 0x{alpha_lanes}
@[rsp + 0xa0, 16] := 0x{reciprocal_lanes}
@[rsp + 0xb0, 16] := 0x{bias_lanes}
@[rsp + 0xc0, 16] := {output_shift}
@[rsp + 0x3638, 1024] := secret as w""")
    if case.startswith("mldsa-hints-"):
        # LowBits (Decompose), both residual norm checks and MakeHint are fused.
        return block(f, 0x270f, 0x28ac, f"""
r12d := {MLDSA_Q}
rbx := secret as weight
r14d := secret as norm_bad
@[rsp + 0x10, 4] := {output_shift}
@[rsp + 0x30, 8] := rsp + 0x2df0
@[rsp + 0x40, 8] := rsp + 0x3638
@[rsp + 0x5c, 4] := nondet as low_norm_lower
@[rsp + 0x68, 4] := {MLDSA_Q - gamma2}
@[rsp + 0x70, 4] := nondet as low_norm_upper
@[rsp + 0x78, 4] := {reciprocal}
@[rsp + 0xd8, 4] := {gamma2}
@[rsp + 0xe0, 4] := {2 * gamma2}
@[rsp + 0xe4, 4] := {input_shift}
@[rsp + 0x110, 8] := {gamma2 - 1}
@[rsp + 0x3638, 1024] := secret as w
@[rsp + 0x5f0, 1024] := secret as cs2
@[rsp + 0x1f0, 1024] := secret as ct0""")
    raise ValueError(case)

def lookup_scan(img, mixed):
    # Execute the release scanner, algorithm dispatch, index/count updates,
    # candidate clearing and actual masked key selection. Treat each private
    # fixed-width primitive result as arbitrary secret bytes.
    scanner = img.function("qum::envelope::scan")
    img.function("qum::envelope::scan_stanza")
    img.function("qum::envelope::select_key")
    candidate = img.function("qum::envelope::open_candidate")
    kinds = [i % 2 if mixed else 0 for i in range(32)]
    pos = 174
    desc = []
    for i, alg in enumerate(kinds):
        ct_len = (1120, 1568)[alg]
        base = 0x200000 + i * 24
        desc.extend([f"@[{base:#x},8] := {pos+4:#018x}",
                     f"@[{base+8:#x},8] := {pos+4+ct_len:#018x}",
                     f"@[{base+16:#x},1] := {alg:#04x}"])
        pos += 4 + ct_len + 48
    size = pos + 64*32 + 16 + 64
    state = f"""
rdi := 0x700000
rsi := 0x600000
rdx := 0x500000
rcx := {size:#018x}
r8 := 0x300000
@[rsi+0x70,1] := 0x00
@[r8+8,8] := 0x0000000000200000
@[r8+16,8] := 0x0000000000000020
calls<64> := 0
""" + "\n".join(desc) + f"""
replace {candidate.address:#x} by
  @[rdi,32] := secret
  @[rdi+32,1] := secret
  calls := calls + 1
  return
end
at {RETURN:#x} assert calls = {kinds.count(0):#018x}"""
    return leaf(scanner, state)
