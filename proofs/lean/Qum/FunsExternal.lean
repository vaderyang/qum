-- Hand-written Lean models of the opaque primitives and CPU dispatcher.
-- The signatures must match
-- `FunsExternal_Template.lean` as produced by `extract.sh`.
--
-- * The OS random number generator is opaque. Theorems quantify over the
--   result of each call.
-- * The helpers are given their intended meaning as definitions: zeroisation
--   (`zeroize`) zeroes, and `declassify` (a no-op outside the valgrind check)
--   does nothing. The compiler value barrier is the identity. These models
--   are part of the trusted base.
module
public import Aeneas
public import Qum.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace qum

instance {α : Type} : Inhabited (Result α) := ⟨fail .panic⟩

/-- In-place OS RNG fill. Aeneas returns the success flag and the buffer after
    the call. On failure its contents may also have changed. -/
opaque primitives.random_fill {n : Std.Usize} :
  Array Std.U8 n → Result (Bool × Array Std.U8 n)

/-- `zeroize`'s in-place wiping methods. Reachable only through the trait
    dictionaries built for `Zeroizing::new`; never called by the translated code. -/
opaque zeroize.Zeroize.Blanket.zeroize {Z : Type} (_ : zeroize.DefaultIsZeroes Z) :
  Z → Result Z
opaque Array.Insts.ZeroizeZeroize.zeroize {Z : Type} {N : Std.Usize} (_ : zeroize.Zeroize Z) :
  Array Z N → Result (Array Z N)

/-- `Zeroizing::new(x)` wraps `x` (wiping happens on drop). -/
def zeroize.Zeroizing.new {Z : Type} (_ : zeroize.Zeroize Z) (x : Z) : Result (zeroize.Zeroizing Z) :=
  ok x

def primitives.declassify (_ : Slice Std.U8) : Result Unit := ok ()

def primitives.ct_barrier {T : Type} (value : T) : Result T := ok value

def primitives.wipe32 (_ : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) :=
  ok (Array.repeat 32#usize 0#u8)

def primitives.wipe_poly (_ : Array Std.U16 256#usize) : Result (Array Std.U16 256#usize) :=
  ok (Array.repeat 256#usize 0#u16)

def primitives.wipe_dsa_poly (_ : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) :=
  ok (Array.repeat 256#usize 0#u32)

def primitives.wipe_matrix {r c : Std.Usize} (_ : Array (Array Std.U16 c) r) :
    Result (Array (Array Std.U16 c) r) :=
  ok (Array.repeat r (Array.repeat c 0#u16))

def primitives.wipe_polyvec {k : Std.Usize} (_ : Array (Array Std.U16 256#usize) k) :
    Result (Array (Array Std.U16 256#usize) k) :=
  ok (Array.repeat k (Array.repeat 256#usize 0#u16))

/-- `Vec::zeroize` zeroes the elements and then clears the vector. -/
def primitives.wipe_vec (_ : alloc.vec.Vec Std.U8) : Result (alloc.vec.Vec Std.U8) :=
  ok ⟨.from [] (by simp)⟩

/-- The reservation preserves the vector's bytes. The model checks the length limit and
    assumes the allocator can supply every representable reservation. -/
def primitives.try_reserve_private (x : alloc.vec.Vec Std.U8) (additional : Usize) :
    Result (Bool × alloc.vec.Vec Std.U8) :=
  ok (decide (x.length + additional.val ≤ Isize.max.toNat), x)

def primitives.wipe_bytes (x : Slice Std.U8) : Result (Slice Std.U8) :=
  ok (.from (List.replicate x.val.length 0#u8) (by have := x.property; simp [*]))

def primitives.wipe_lanes {n : Std.Usize} (_ : Array Std.U64 n) : Result (Array Std.U64 n) :=
  ok (Array.repeat n 0#u64)

def primitives.wipe_words (_ : Array Std.U32 16#usize) : Result (Array Std.U32 16#usize) :=
  ok (Array.repeat 16#usize 0#u32)

/-- Each target-feature wrapper invokes the supplied verified operation once. -/
def simd.x86.dispatch {R F : Type} (inst : core.ops.function.FnOnce F Unit R) (body : F) :
    Result R := inst.call_once body ()

end qum
