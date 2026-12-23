/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsCallInVis
import VerifiedCC.C.RevealSharedFacts
import VerifiedCCSpec.C.Libc

/-!
# Regression tests of the C semantics: memory-aware contracts (#237)

The contracts of external calls (`Contract.pre`, `Contract.allowed`) and
of the top-level caller (`EnvSpec.topLevel`) see memory through the
shared view (`Mem.sharedView`; docs/C-SEMANTICS.md, *External
contracts*, *The shared view*). Tests of the definitions, like the
earlier `SemTests*.lean`, though this file also imports
`SemTestsCallInVis` (and through it the proof module
`VerifiedCC.Proof.CStep.CallInMono`) for two closure lemmas;
`scripts/mutation_check.py` checks that they reject their mutations.

* the view: it hides private blocks and their bytes (`view_hides_private`),
  masks indeterminate bytes (`view_masks_undef`), does not change when
  blocks are renamed (`view_rename`), and keeps the `va_list` records of
  shared blocks, by address (`view_va_slot`);
* a `strlen` contract whose result is the length in memory: the string's
  length in the view is unique (`strlen_len`); the return of that length is
  allowed (`strlen_allowed`) and the contract refuses every other result,
  whatever the operations (`strlen_wrong_refused`); a well-shaped return
  of 3 with no operations is the environment's violation
  (`strlen_wrong_envBad`). Not every refused return steps there: one of
  the wrong ABI shape, or one claiming a read that disagrees with memory
  (`.read 0x1000 0`, where the byte is `0x61`), has no step; one with an
  operation the environment may not perform (`.free 0x1000` of the
  units' block, `EnvBadOps.freeBad`) is a violation too; a string in a private block is not in the view,
  so the contract admits no return there (`strlen_private_refused`);
* `strlen`'s precondition sees the memory after the call shares its
  argument's block (`pre_sees_shared_buffer`): a local buffer, private
  before the call, is not in the view there (`pre_private_before_share`);
* a decrement that frees at zero: its `envStep` writes the count less one
  (`dec_write_ops`, `dec_step`); the return then judges the count in the
  memory just before it, after that write: it must free at zero
  (`dec_free_at_zero`; `dec_keep_refused`, `dec_keep_at_zero_envBad`) and
  must not free otherwise (`dec_free_before_zero_refused`);
* a top-level contract that requires a valid object behind a pointer
  argument: a call in with a pointer to a live shared `int` object is
  allowed (`toplevel_obj_ok`); one with a pointer to nothing
  (`toplevel_dangling_refused`, `toplevel_dangling_envBad`: the
  environment's violation, and nothing else), or whose own operations
  free the object first (`toplevel_freed_refused`,
  `toplevel_freed_envBad`: the check sees the memory after the event's
  operations), is refused;
* a top-level contract that names the called function (#1072): the
  view's function blocks carry the defining unit and the name
  (`ShKind.function`), so a contract that admits only some symbols
  (`admitE`) allows a call in to an admitted one at its address
  (`toplevel_admitted_ok`, `toplevel_h_ok`) and refuses one at another
  defined function's address (`toplevel_other_refused`;
  `toplevel_other_envBad`: the environment's violation, and nothing
  else), or where the block has another name (`toplevel_renamed_refused`;
  the two views differ, `memG_memGh_view`); of two static functions of
  one name in different units, it admits only the one whose unit it names
  (`toplevel_static_unit`); an environment-defined function is in the
  view with no unit (`view_env_fn`); a `va_list` record in a function
  block is not in the view (`view_va_function`), and a live `va_list` in
  an object is when it fits (`view_va_live`); a function pointer's view
  names the function (`argView_fn`); a function the call in's own read
  shares is named in the view the check sees (`toplevel_shared_by_read`).
  A top-level contract that
  ignores the view gives the same verdict at any two memories with the
  same projected history (`toplevel_view_free`).

`IR/Lc/SemTestsEnvMem.lean` and `IR/Cfg/SemTestsEnvMem.lean` run the
same contracts on the same memories in `Lc` and `Cfg`, except the #1072
cases, which are C-only.
-/

namespace VerifiedCC.C.SemTestsEnvMem

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

variable (log : List Event)

/-! ### Fixtures -/

/-- An object holding the bytes `bs` at `addr`, owned by `owner`, shared
or not, of the declared type `ty`: by default a unit's `char` array, and
`.unknown` for storage the environment allocated. -/
def bytesBlk (bs : List (BitVec 8)) (addr : Nat) (shared : Bool) (owner : Owner := .unit)
    (ty : DeclTy := fxBytes bs.length) : Block :=
  { blk0 ty bs.length 1 (.object true) owner (some addr) shared with contents := fun i => .int (bs.getD i 0) }


/-- A two-block memory. -/
def mem2 (b0 b1 : Block) : Mem :=
  { blocks := fun b => if b = 0 then some b0 else if b = 1 then some b1 else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mem1_blocks {b0 blk : Block} {b : BlockId} (h : (mem1 b0).blocks b = some blk) : b = 0 ∧ blk = b0 := by
  by_cases h0 : b = 0
  · subst h0; simp [mem1] at h; exact ⟨rfl, h.symm⟩
  · simp [mem1, h0] at h

theorem mem2_blocks {b0 b1 blk : Block} {b : BlockId} (h : (mem2 b0 b1).blocks b = some blk) :
    (b = 0 ∧ blk = b0) ∨ (b = 1 ∧ blk = b1) := by
  by_cases h0 : b = 0
  · subst h0; simp [mem2] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [mem2] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [mem2, h0, h1] at h

/-- A block of the view is a live shared block of the memory, at its
address. -/
theorem shBlock?_eq {m : Mem} {b : BlockId} {B : ShBlock} (h : m.shBlock? b = some B) :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.shared = true ∧ blk.addr = some a ∧
      B = ⟨a, blk.size, blk.shKind⟩ := by
  unfold Mem.shBlock? at h
  split at h
  · rename_i blk hb
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      cases ha : blk.addr with
      | none => simp [ha] at h
      | some a =>
        simp only [ha, Option.map_some, Option.some.injEq] at h
        exact ⟨blk, a, hb, hs.1, hs.2, ha, h.symm⟩
    · cases h
  · cases h

/-- `"ab"` at `0x1000`, shared with the environment. -/
def strBlk : Block := bytesBlk [0x61, 0x62, 0] 0x1000 true

/-- `"xyz"` at `0x2000`, private: revealed, but not shared. -/
def privBlk : Block := bytesBlk [0x78, 0x79, 0x7a, 0] 0x2000 false

abbrev memS : Mem := mem2 strBlk privBlk

/-- A 64-bit ABI value. -/
def a64 (n : Nat) : AbiVal := .mk 64 (BitVec.ofNat 64 n)

/-- The bytes of `memS`'s view: those of `"ab"`, at `0x1000`. -/
theorem memS_byte {a : Nat} {v : BitVec 8} (h : memS.sharedView.byte a v) :
    0x1000 ≤ a ∧ a < 0x1003 ∧ v = [0x61, 0x62, 0].getD (a - 0x1000) 0 := by
  obtain ⟨b, blk, base, ⟨hb, -, -, hsh, ha, h1, h2⟩, hv⟩ := h
  rcases mem2_blocks hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [strBlk, bytesBlk, blk0, Option.some.injEq] at ha
    subst ha
    simp only [strBlk, bytesBlk, blk0, Mem.intByte, Option.some.injEq, List.length] at h2 hv
    exact ⟨h1, by omega, hv.symm⟩
  · exact absurd hsh (by decide)

/-- `"ab"`'s bytes are in the view of any memory with `strBlk`. -/
theorem strBlk_byte {m : Mem} {b : BlockId} (h : m.blocks b = some strBlk) (i : Nat) (hi : i < 3) :
    m.sharedView.byte (0x1000 + i) ([0x61, 0x62, 0].getD i 0) :=
  ⟨b, strBlk, 0x1000, ⟨h, rfl, rfl, rfl, rfl, by omega, by simp [strBlk, bytesBlk, blk0]; omega⟩,
    by simp [Mem.intByte, strBlk, bytesBlk, blk0]⟩

/-! ### The view -/

/-- **The view hides private blocks**: none of `"xyz"`'s bytes is in
`memS`'s view, and neither is its block. -/
theorem view_hides_private :
    (∀ i v, i < 4 → ¬ memS.sharedView.byte (0x2000 + i) v) ∧
      ∀ B : ShBlock, memS.sharedView.blocks B → B = ⟨0x1000, 3, .object true .unit⟩ := by
  refine ⟨fun i v _ h => by have := memS_byte h; omega, fun B ⟨b, hb⟩ => ?_⟩
  -- Directly from `Mem.shBlock?`, not through `shBlock?_eq`.
  by_cases h0 : b = 0
  · subst h0
    simp [Mem.shBlock?, memS, mem2, strBlk, bytesBlk, blk0, Block.shKind] at hb
    exact hb.symm
  · by_cases h1 : b = 1
    · subst h1
      simp [Mem.shBlock?, memS, mem2, privBlk, bytesBlk, blk0] at hb
    · simp [Mem.shBlock?, memS, mem2, h0, h1] at hb

/-- **Indeterminate bytes are masked**: a shared object whose bytes are
indeterminate has no byte in the view, though its block is there. -/
theorem view_masks_undef :
    (∀ a v, ¬ (mem1 (blk0 fxInt 4 4 (.object true) .unit (some 0x40) true .undef)).sharedView.byte a v) ∧
      (mem1 (blk0 fxInt 4 4 (.object true) .unit (some 0x40) true .undef)).sharedView.blocks ⟨0x40, 4, .object true .unit⟩ := by
  refine ⟨fun a v h => ?_, 0, rfl⟩
  obtain ⟨b, blk, base, ⟨hb, -⟩, hv⟩ := h
  obtain ⟨-, rfl⟩ := mem1_blocks hb
  simp [blk0, Mem.intByte] at hv

/-- Integer bytes do not depend on the memory. -/
theorem intByte_int (m m' : Mem) (v : BitVec 8) : m.intByte (.int v) = m'.intByte (.int v) := rfl

/-- `memS` with its blocks' identifiers swapped has the same blocks in
its view, at the same addresses. -/
theorem swap_shBlock {B : ShBlock} : (∃ b, (mem2 privBlk strBlk).shBlock? b = some B) ↔ ∃ b, memS.shBlock? b = some B := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨blk, a, hb', hal, hsh, ha, rfl⟩ := shBlock?_eq hb
    rcases mem2_blocks hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hsh (by decide)
    · exact ⟨0, by simp [Mem.shBlock?, mem2, hal, hsh, ha]⟩
  · rintro ⟨b, hb⟩
    obtain ⟨blk, a, hb', hal, hsh, ha, rfl⟩ := shBlock?_eq hb
    rcases mem2_blocks hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by simp [Mem.shBlock?, mem2, hal, hsh, ha]⟩
    · exact absurd hsh (by decide)

theorem swap_byte {a : Nat} {v : BitVec 8} :
    (mem2 privBlk strBlk).sharedView.byte a v ↔ memS.sharedView.byte a v := by
  constructor
  · rintro ⟨b, blk, base, ⟨hb, h⟩, hv⟩
    rcases mem2_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, privBlk, base, ⟨rfl, h⟩, hv⟩
    · exact ⟨0, strBlk, base, ⟨rfl, h⟩, hv⟩
  · rintro ⟨b, blk, base, ⟨hb, h⟩, hv⟩
    rcases mem2_blocks hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, strBlk, base, ⟨rfl, h⟩, hv⟩
    · exact ⟨0, privBlk, base, ⟨rfl, h⟩, hv⟩

/-- **Renaming blocks does not change the view**: `memS` with its two
blocks' identifiers swapped has the same view. -/
theorem view_rename : (mem2 privBlk strBlk).sharedView = memS.sharedView := by
  unfold Mem.sharedView
  congr 1
  · funext B; exact propext swap_shBlock
  · funext a v; exact propext (swap_byte (a := a) (v := v))
  · funext a s; apply propext; simp [memS, mem2]
  · funext a; apply propext; simp [memS, mem2]

/-- A 16-byte object at `0x1000`, shared or not, whose offset 8 is a
variadic argument slot (of unit 0, an `int`, at cursor position
`gp_offset` 8, `fp_offset` 64, its overflow area at offset 4 of block 0). -/
def vaMem (sh : Bool) : Mem :=
  { mem1 (blk0 .untyped 16 8 (.object true) .unit (some 0x1000) sh) with
    vaSlots := fun b o => if b = 0 ∧ o = 8 then some (0, .int .int, 8, 64, 0, 4) else none }

/-- **The `va_list` records of a shared block are in the view, by
address**: the slot at offset 8 of the shared block at `0x1000` is the
view's slot at `0x1008`, with its `fp_offset` 64 and its overflow area
by address; the same slot of a private block is not in the view. -/
theorem view_va_slot :
    (vaMem true).sharedView.vaSlot 0x1008 ⟨0, .int .int, 8, 64, some 0x1004⟩ ∧ ∀ a s, ¬ (vaMem false).sharedView.vaSlot a s := by
  refine ⟨⟨0, ⟨0x1000, 16, .object true .unit⟩, 8, 0, .int .int, 8, 64, 0, 4, rfl, rfl, rfl, rfl, by decide, fun _ _ => nofun⟩, ?_⟩
  rintro a s ⟨b, B, -, -, -, -, -, -, -, hb, -⟩
  obtain ⟨blk, -, hb', -, hsh, -⟩ := shBlock?_eq hb
  obtain ⟨-, rfl⟩ := mem1_blocks (b0 := blk0 .untyped 16 8 (.object true) .unit (some 0x1000) false) hb'
  exact absurd hsh (by decide)

/-- A `va_list` save area at `0x1000` (shared, block 0) whose slot's
overflow area is block 1, revealed at `0x2000` but private. -/
def vaMem2 : Mem :=
  { mem2 (blk0 .untyped 16 8 (.object true) .unit (some 0x1000) true) (blk0 .untyped 16 8 (.object true) .unit (some 0x2000) false) with
    vaSlots := fun b o => if b = 0 ∧ o = 8 then some (0, .int .int, 8, 48, 1, 4) else none }

/-- **A private overflow area's address is not in the view**: the shared
slot's record is there, its overflow area unknown. -/
theorem view_va_private_overflow :
    vaMem2.sharedView.vaSlot 0x1008 ⟨0, .int .int, 8, 48, none⟩ ∧
      ∀ u t gp fp a, ¬ vaMem2.sharedView.vaSlot 0x1008 ⟨u, t, gp, fp, some a⟩ := by
  refine ⟨⟨0, ⟨0x1000, 16, .object true .unit⟩, 8, 0, .int .int, 8, 48, 1, 4, rfl, rfl, rfl, rfl, by decide, fun _ _ => nofun⟩, ?_⟩
  rintro u t gp fp a ⟨b, B, off, u', t', gp', fp', bo, o, hb, -, hs, he, -⟩
  by_cases h0 : b = 0
  · subst h0
    simp only [vaMem2] at hs
    split at hs
    · rename_i hc
      obtain ⟨-, rfl⟩ := hc
      cases hs
      simp [Mem.shBlock?, vaMem2, mem2, blk0] at he
    · cases hs
  · simp [vaMem2, h0] at hs

/-- `x`, private, revealed at `0x5000`; block 1, shared at `0x6000`. -/
abbrev fragMem : Mem :=
  mem2 (blk0 fxLong 8 8 (.object true) .unit (some 0x5000) false) (blk0 fxLong 8 8 (.object true) .unit (some 0x6000) true)

/-- **A pointer fragment does not disclose a private object's address**
(round 2 of the review): a fragment of `&x` in an argument's bytes (a
structure's padding, which the call need not pass) has no address and
no block in the view, while a fragment of a pointer into the shared
block 1 has both. -/
theorem view_frag_private_addr :
    fragMem.argView (.agg [.frag (.blk 0 0 .whole) 0, .frag (.blk 1 2 .whole) 0]) =
      .agg [.frag ⟨none, []⟩ 0, .frag ⟨some 0x6002, [⟨0x6000, 8, .object true .unit⟩]⟩ 0] := by
  simp [Mem.argView, Mem.byteView, Mem.ptrView, Mem.norm, Mem.shBlock?, mem2, blk0, Block.shKind, fxLong, fixTy] <;> decide

/-- A slot record and a live `va_list` mark at offset 16 of the 16-byte
shared object at `0x1000`, one past its end. -/
def vaMemOut : Mem :=
  { mem1 (blk0 .untyped 16 8 (.object true) .unit (some 0x1000) true) with
    vaSlots := fun b o => if b = 0 ∧ o = 16 then some (0, .int .int, 8, 48, 0, 4) else none,
    vaLive := fun b o => b = 0 ∧ o = 16 }

/-- **A `va_list` record outside every shared object is not in the
view** (round 3 of the review): neither the slot nor the live mark one
past the object's end. -/
theorem view_va_outside : (∀ s, ¬ vaMemOut.sharedView.vaSlot 0x1010 s) ∧ ¬ vaMemOut.sharedView.vaLive 0x1010 := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨b, B, off, _, _, _, _, _, _, hb, ha, hs, -, hlt, -⟩
    obtain ⟨blk, a, hb', -, -, hra, rfl⟩ := shBlock?_eq hb
    obtain ⟨-, rfl⟩ := mem1_blocks hb'
    simp [blk0] at hra; subst hra; simp [blk0] at ha hlt; omega
  · rintro ⟨b, B, off, hb, ha, hl, hlt, -⟩
    obtain ⟨blk, a, hb', -, -, hra, rfl⟩ := shBlock?_eq hb
    obtain ⟨-, rfl⟩ := mem1_blocks hb'
    simp [blk0] at hra; subst hra; simp [blk0] at ha hlt

/-- A slot record and a live `va_list` mark at offset 0 of a shared
function block at 64, of the function of unit `uo` (or the environment's).
Startup gives a function block size 1 (`InitBlock`); this one is a
synthetic 24-byte block, so that both records are within its bounds. -/
def vaMemFn (uo : Option Nat) : Mem :=
  { mem1 (blk0 .untyped 24 1 (.function uo "g") .unit (some 64) true) with
    vaSlots := fun b o => if b = 0 ∧ o = 0 then some (0, .int .int, 8, 48, 0, 4) else none,
    vaLive := fun b o => b = 0 ∧ o = 0 }

/-- **A `va_list` record in a function block is not in the view**, a
unit's function or the environment's: the records are within its
bounds, so only its kind excludes them. -/
theorem view_va_function (uo : Option Nat) :
    (∀ s, ¬ (vaMemFn uo).sharedView.vaSlot 64 s) ∧ ¬ (vaMemFn uo).sharedView.vaLive 64 := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨b, B, _, _, _, _, _, _, _, hb, -, -, -, -, hk⟩
    obtain ⟨blk, a, hb', -, -, -, rfl⟩ := shBlock?_eq hb
    obtain ⟨-, rfl⟩ := mem1_blocks hb'
    exact hk _ _ rfl
  · rintro ⟨b, B, _, hb, -, -, -, hk⟩
    obtain ⟨blk, a, hb', -, -, -, rfl⟩ := shBlock?_eq hb
    obtain ⟨-, rfl⟩ := mem1_blocks hb'
    exact hk _ _ rfl

/-- A live `va_list` mark at offset 0 of an `n`-byte shared object at
`0x1000`. -/
def vaMemLive (n : Nat) : Mem :=
  { mem1 (blk0 .untyped n 8 (.object true) .unit (some 0x1000) true) with vaLive := fun b o => b = 0 ∧ o = 0 }

/-- **A live `va_list` in a shared object is in the view, by address**,
when its 24 bytes are inside the object: at 24 bytes, not at 23. -/
theorem view_va_live : (vaMemLive 24).sharedView.vaLive 0x1000 ∧ ¬ (vaMemLive 23).sharedView.vaLive 0x1000 := by
  refine ⟨⟨0, ⟨0x1000, 24, .object true .unit⟩, 0, rfl, rfl, by simp [vaMemLive], by decide, fun _ _ => nofun⟩, ?_⟩
  rintro ⟨b, B, off, hb, ha, hl, hlt, -⟩
  obtain ⟨blk, a, hb', -, -, hra, rfl⟩ := shBlock?_eq hb
  obtain ⟨-, rfl⟩ := mem1_blocks hb'
  simp [blk0] at hra; subst hra; simp [blk0] at ha hlt

/-! ### `strlen`: a result read from memory -/

/-- The string at `a` in the view `V` has length `n`: `n` nonzero bytes,
then a zero. -/
def StrLenIn (V : SharedView) (a n : Nat) : Prop := (∀ i < n, ∃ v, V.byte (a + i) v ∧ v ≠ 0) ∧ V.byte (a + n) 0

/-- The string at `a`, of length `n`, lies within the shared block `B`
(its terminator included). -/
def StrIn (V : SharedView) (B : ShBlock) (a n : Nat) : Prop := B.base ≤ a ∧ a + n < B.base + B.size ∧ StrLenIn V a n

/-- `size_t strlen(const char *s)` (C17 7.24.6.3): the precondition, that
`s` points into a shared block its provenance designates, at a string
that lies within that block; the one response allowed, a return of its
length, with no operations (no other event: the environment neither
changes memory nor calls back during the call). The contract models
whole buffers, not subobjects, and only strings whose bytes through the
terminator are visible integer bytes in the view (`StrLenIn`): a byte
that is a fragment of a pointer with no revealed address, or
indeterminate, is masked, and a string with such a byte is outside this
example's precondition, though C17 7.24.6.3 gives it a length. -/
def strlenC : Contract where
  pre _ _ args V := ∃ p a n B, args = [.ptr p] ∧ p.addr = some a ∧ B ∈ p.blocks ∧ StrIn V B a n
  allowed _ _ args _ _ V ev := match ev with
    | .extRet r ops => ∃ a n B, args = [.mk 64 a] ∧ V.blocks B ∧ StrIn V B a.toNat n ∧
        r = some (.mk 64 (BitVec.ofNat 64 n)) ∧ ops = []
    | _ => False

/-- Every function's contract is `strlenC` (the tests call only `strlen`). -/
def strlenE : EnvSpec := { contract := fun _ => strlenC }

def sizeTy : QualType := .mk (.int .ulong) {} none

/-- `strlen(s)` pending, with `s` at `a`. -/
def strFrame (a : Nat) : Frame := .pending "strlen" [a64 a] [] sizeTy (.hole []) .discard .stop actA

/-- Any memory holding `strBlk` has `"ab"` at `0x1000` in its view. -/
theorem strlen_two {m : Mem} {b : BlockId} (h : m.blocks b = some strBlk) : StrLenIn m.sharedView 0x1000 2 := by
  refine ⟨fun i hi => ⟨_, strBlk_byte h i (by omega), ?_⟩, strBlk_byte h 2 (by omega)⟩
  rcases i with _ | _ | i
  · decide
  · decide
  · omega

/-- **The length of `"ab"` in the view is 2, and nothing else.** -/
theorem strlen_len (n : Nat) : StrLenIn memS.sharedView 0x1000 n ↔ n = 2 := by
  constructor
  · rintro ⟨hnz, hz⟩
    obtain ⟨-, h3, hv⟩ := memS_byte hz
    rcases n with _ | _ | _ | n
    · simp at hv
    · simp at hv
    · rfl
    · omega
  · rintro rfl
    exact strlen_two (b := 0) rfl

/-- **The contract allows the return of the length in memory.** -/
theorem strlen_allowed :
    ContractOK L2 strlenE log memS [strFrame 0x1000] (.extRet (some (a64 2)) []) :=
  ⟨0x1000#64, 2, ⟨0x1000, 3, .object true .unit⟩, rfl, ⟨0, rfl⟩, ⟨by decide, by decide, (strlen_len 2).mpr rfl⟩,
    rfl, rfl⟩

/-- **The contract refuses every other result**, whatever the
operations. -/
theorem strlen_wrong_refused (r : Option AbiVal) (ops : List EnvOp) (hr : r ≠ some (a64 2)) :
    ¬ ContractOK L2 strlenE log memS [strFrame 0x1000] (.extRet r ops) := by
  rintro ⟨a, n, B, ha, -, ⟨-, -, hl⟩, hr', -⟩
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  have hn := (strlen_len n).mp hl
  subst hn
  exact hr hr'

/-- In particular a return of 3. -/
theorem strlen_three_refused :
    ¬ ContractOK L2 strlenE log memS [strFrame 0x1000] (.extRet (some (a64 3)) []) :=
  strlen_wrong_refused log _ _ (by simp [a64])

/-- **Nor may the environment change the string first**: a write during
the call is refused. -/
theorem strlen_write_refused :
    ¬ ContractOK L2 strlenE log memS [strFrame 0x1000] (.envStep [.write 0x1000 0]) := id

/-- **A wrong, well-shaped return is the environment's violation**: a
return of 3 (a 64-bit `size_t`) with no operations steps to `envWrong`,
and only there. Not every refused return has that step: one of the wrong
ABI shape (`RetShape`), or one claiming a read that disagrees with memory
(`.read 0x1000 0`: the byte is `0x61`), has none; one with an operation
the environment may not perform (`.free 0x1000`, `EnvBadOps.freeBad`)
steps to `envWrong` as well. -/
theorem strlen_wrong_envBad :
    Step L2 strlenE log (.wait [strFrame 0x1000] memS) (some (.extRet (some (a64 3)) [])) .envWrong ∧
      ∀ s', Step L2 strlenE log (.wait [strFrame 0x1000] memS) (some (.extRet (some (a64 3)) [])) s' →
        s' = .envWrong := by
  have hc := strlen_three_refused log
  refine ⟨.envBad ⟨by exact rfl, .inr ⟨memS, .nil, .inr (.inl hc)⟩⟩, fun s' h => ?_⟩
  cases h with
  | extRet hal => exact absurd hal hc
  | extRetNoreturnUB hal => exact absurd hal hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- **A string in a private block is not in the view**: with `s` at
`"xyz"`, no return of `strlen` is allowed, whatever its result. -/
theorem strlen_private_refused (r : Option AbiVal) (ops : List EnvOp) :
    ¬ ContractOK L2 strlenE log memS [strFrame 0x2000] (.extRet r ops) := by
  rintro ⟨a, n, B, ha, -, ⟨-, -, -, hz⟩, -⟩
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  have := memS_byte hz
  simp at this
  omega

/-! ### `strlen`'s precondition sees the memory after sharing -/

/-- The buffer `"ab"` at `0x1000`, not yet shared (a local of the caller
whose address is revealed). -/
def localBlk : Block := bytesBlk [0x61, 0x62, 0] 0x1000 false

/-- **Before the call shares it, the buffer is not in the view**: the
precondition fails at the memory before the call. -/
theorem pre_private_before_share (std : Std) (v : Val) :
    ¬ strlenC.pre std log [(mem1 localBlk).argView v] (mem1 localBlk).sharedView := by
  rintro ⟨p, a, n, B, -, -, -, -, -, -, ⟨b, blk, base, ⟨hb, -, -, hsh, -⟩, -⟩⟩
  obtain ⟨-, rfl⟩ := mem1_blocks hb
  exact absurd hsh (by decide)

/-- **At the call, after sharing, it is**: `strlen(buf)` is made (with
`buf` block 7), its precondition judged on the memory `m₃` after the call
has shared the argument's block and resolved the shared bytes' dead
fragments (`CallStep.external`), in which the buffer is a live shared
object, whatever the memory `m` before. -/
theorem pre_sees_shared_buffer {L : Linked} {e e' : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m m₁ m₂ m₃ : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {kids : List RExpr} {p : Ptr} {fps : List Footprint} {b : BlockId} {blk : Block} {h : Nat} {t : FunType}
    {knr : Bool} {abis : List AbiVal}
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: [.ptr (.blk 7 0 .whole)], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none "strlen")
    (hx : ExtCallOK L strlenE m a.unit "strlen" fty (args.toList.map (·.ty.ty)) [.ptr (.blk 7 0 .whole)] h t knr)
    (hr : noAbiTy L.target fty.ret.ty = false) (hva : ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)))
    (hta : ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip [.ptr (.blk 7 0 .whole)])
      m₁ abis)
    (hl : abis.length = 1) (hcl : m₁.ExposeClosure [.ptr (.blk 7 0 .whole)] m₂) (hrs : m₂.RevealShared m₃)
    (h7 : m₂.blocks 7 = some strBlk)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false) :
    CallStep L strlenE log e c k a stk m (some (.extCall "strlen" abis 0))
      (.wait (.pending "strlen" abis [] fty.ret e' c k a :: stk) (m₃.recordExt "strlen" h ⟨a.unit, fty, args.toList.map (·.ty.ty), [.ptr (.blk 7 0 .whole)]⟩).pushView) := by
  refine .external hp hv hnc hn hb hal hk hx hr hva ?_ hta hl hcl hrs hrm
  have h7 : m₃.blocks 7 = some strBlk := hrs.blocks_live h7 rfl rfl
  obtain ⟨t', ts, hts⟩ : ∃ t' ts, args.toList.map (·.ty.ty) = t' :: ts := by
    cases hts : args.toList.map (·.ty.ty) with
    | nil => rw [hts, List.zip_nil_left] at hta; cases hta; simp at hl
    | cons t' ts => exact ⟨t', ts, rfl⟩
  rw [hts]
  simp only [Mem.argViewsAt, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Mem.argViewAt]
  refine ⟨_, 0x1000, 2, ⟨0x1000, 3, .object true .unit⟩, rfl, ?_, ?_, by decide, by decide, strlen_two h7⟩
  · simp [Mem.ptrView, Mem.norm, Mem.shBlock?, Block.shKind, fxBytes, fixTy, h7, strBlk, bytesBlk, blk0] <;> decide
  · simp [Mem.ptrView, Mem.norm, Mem.shBlock?, h7, strBlk, bytesBlk, blk0, Block.shKind, fxBytes, fixTy] <;> decide

/-! ### The precondition sees a pointer passed only inside a structure

`f((struct S){ &x })` for a private `x`: the structure's bytes are the
only route to `x` (`Mem.ValReach` sees no top-level pointer). The call
exposes the pointer's fragments as it converts the structure
(`ToAbi.agg`, `Mem.ExposeFrags`), which exposes `x`, and the closure then
shares it; `ExtPreOK` checks `pre` after both (`argFrags`). -/

/-- `x`: a private, unexposed object with no address yet. -/
def aggX : Block := blk0 fxLong 8 8 (.object true) .unit none false
abbrev aggMem : Mem := mem1 aggX
/-- The structure argument: a pointer fragment of `x`. -/
def aggArgs : List Val := [.agg [.frag (.blk 0 0 .whole) 0]]
/-- A contract requiring some shared object in the view. -/
def aggC : Contract := { pre := fun _ _ _ V => ∃ B, V.blocks B }
def aggE : EnvSpec := { contract := fun _ => aggC }

/-- Every exposure of the fragment leaves `x` live, exposed and
addressed. -/
theorem agg_frag_exposed {m₁ : Mem} (h : aggMem.ExposeFrags [.frag (.blk 0 0 .whole) 0] m₁) :
    ∃ blk a, m₁.blocks 0 = some blk ∧ blk.alive = true ∧ blk.exposed = true ∧ blk.addr = some a := by
  cases h with
  | fragLive _ hp hrest =>
    cases hrest with
    | nil =>
      simp only [Mem.norm] at hp
      cases hp with
      | blk _ _ he =>
        cases he with
        | mk hr hb' =>
          cases hr with
          | known hb _ ha => simp [mem1] at hb; subst hb; simp [aggX, blk0] at ha
          | fresh hb hal _ _ =>
            simp [mem1] at hb; subst hb
            simp [Mem.update, mem1] at hb'; subst hb'
            exact ⟨_, _, rfl, hal, rfl, rfl⟩
  | fragDead hl _ => exact absurd ⟨aggX, rfl, rfl⟩ hl
  | other hne _ => exact absurd rfl (hne _ _)

/-- **`pre` is judged after the structure's fragments are exposed**: at
every outcome, `x` is shared, and `aggC` holds. -/
theorem agg_pre_ok (L : Linked) (u₀ : Nat) (ts : List CType) : ExtPreOK L aggE log u₀ "f" aggMem ts aggArgs := by
  refine ⟨?_, fun _ hno => absurd ?_ hno⟩
  rotate_left
  · -- A resolution exists, so the completions' clause does not apply:
    -- `x` placed at 0x1000, the fragment exposes it, the closure shares it
    -- and no shared byte is a fragment.
    let xA : Block := { aggX with addr := some 0x1000 }
    have hb0 : aggMem.blocks 0 = some aggX := rfl
    have hv : Mem.ValidAddr aggMem 0 aggX 0x1000 :=
      ⟨by decide, by decide, by simp [aggX, blk0, Mem.addrBound],
        fun b' _ _ hne hb' _ _ => by simp [mem1, hne] at hb',
        ⟨_, Mem.placement_of_bounded (consistent_one aggX 0x1000 (by decide) (by decide)
          (by simp [aggX, blk0, Mem.addrBound]) (by simp [aggX, blk0]))
          (fun b blk hb => by
            by_cases h0 : b = 0
            · subst h0; simp [mem1] at hb; subst hb; simp [aggX, blk0, Mem.addrBound]
            · simp [mem1, h0] at hb), rfl⟩⟩
    have hb1 : (aggMem.update 0 xA).blocks 0 = some xA := by simp [Mem.update]
    refine ⟨_, _, _,
      .fragLive (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, mem1, aggX, blk0])
        (.blk hb0 (by simp [aggX, blk0]) (.mk (.fresh hb0 rfl rfl hv) hb1)) .nil,
      .step (.mk (b := 0) ⟨⟨_, by simp [Mem.update]; rfl, rfl⟩, .inl ⟨_, by simp [Mem.update]; rfl, rfl⟩⟩
        (by simp [Mem.update]; rfl) rfl (.mk (.known (by simp [Mem.update]; rfl) rfl rfl) (by simp [Mem.update]; rfl)))
        (.done fun b blk _ hb' => ?_), .done fun p hf => ?_⟩
    · by_cases h0 : b = 0
      · subst h0; simp [Mem.update] at hb'; subst hb'; rfl
      · simp [Mem.update, mem1, h0] at hb'
    · obtain ⟨a, b, blk, base, i, ⟨hb, -⟩, hc⟩ := hf
      by_cases h0 : b = 0
      · subst h0; simp [Mem.update] at hb; subst hb; simp [xA, aggX, blk0] at hc
      · simp [Mem.update, mem1, h0] at hb
  intro m₁ m₂ m₃ h1 h2 h3
  obtain ⟨blk, a, hb, hal, hex, ha⟩ := agg_frag_exposed (by simpa [argFrags, aggArgs] using h1)
  obtain ⟨blk', hb', hal', hex', ha', -⟩ := (SemTestsCallInVis.keeps_exposeClosure h2).2 0 blk a hb hal hex ha
  have hsh := SemTestsCallInVis.exposeClosure_final h2 0 blk' ⟨⟨blk', hb', hal'⟩, .inl ⟨blk', hb', hex'⟩⟩ hb'
  have hb'' := h3.blocks_live hb' hal' (by simp [ha'])
  show ∃ B, m₃.sharedView.blocks B
  exact ⟨⟨a, blk'.size, blk'.shKind⟩, 0, by simp [Mem.shBlock?, hb'', hal', hsh, ha']⟩

/-- ... and only then (the regression of the review): sharing alone,
from the call's memory, has an outcome, the memory itself, where `x`
stays private and `aggC` fails. -/
theorem agg_pre_needs_frags (L : Linked) (u₀ : Nat) :
    ¬ ∀ m₂, aggMem.ExposeClosure aggArgs m₂ →
      (aggE.contract "f").pre (L.profile u₀).std (Event.eraseLog (m₂.histView log)) (aggArgs.map m₂.argView) m₂.sharedView := by
  intro h
  have hd : aggMem.ExposeClosure aggArgs aggMem := .done fun b blk hr hb => by
    obtain ⟨rfl, rfl⟩ := mem1_blocks hb
    rcases hr with ⟨-, ⟨blk', hb', he⟩ | ⟨v, hv, hv'⟩ | ⟨b', blk', i, hb'', -, hsh, -⟩⟩
    · obtain ⟨-, rfl⟩ := mem1_blocks hb'; simp [aggX, blk0] at he
    · simp [aggArgs] at hv; subst hv; exact hv'.elim
    · obtain ⟨-, rfl⟩ := mem1_blocks hb''; simp [aggX, blk0] at hsh
  obtain ⟨B, b, hB⟩ := h _ hd
  obtain ⟨blk, -, hb, -, hsh, -⟩ := shBlock?_eq hB
  obtain ⟨-, rfl⟩ := mem1_blocks hb
  simp [aggX, blk0] at hsh

/-! ### A decrement that frees at zero -/

/-- A reference count of one byte at `0x3000`, in storage the environment
allocated. -/
def cntBlk (c : BitVec 8) : Block := bytesBlk [c] 0x3000 true .envHeap .unknown

abbrev memC (c : BitVec 8) : Mem := mem1 (cntBlk c)

/-- `void dec(obj *p)`: one `envStep` writes the count less one; the
return then frees the object if, and only if, the count it sees is 0.
No other event is allowed during the call (no `exit`, `abort` or
callback, which could free the object otherwise). -/
def decC : Contract where
  allowed _ _ args hist _ V ev := match ev with
    | .envStep ops => hist = [] ∧ ∃ a c, args = [.mk 64 a] ∧ V.byte a.toNat c ∧ ops = [.write a.toNat (c - 1)]
    | .extRet r ops => r = none ∧ (∃ ops', hist = [.envStep ops']) ∧ ∃ a, args = [.mk 64 a] ∧
        ((V.byte a.toNat 0 ∧ ops = [.free a.toNat]) ∨ (∃ c, V.byte a.toNat c ∧ c ≠ 0 ∧ ops = []))
    | _ => False

/-- Every function's contract is `decC` (the tests call only `dec`). -/
def decE : EnvSpec := { contract := fun _ => decC }

def voidTy : QualType := .mk .void {} none

/-- `dec(p)` pending, with the history `hist`. -/
def decFrame (hist : List Event) : Frame := .pending "dec" [a64 0x3000] hist voidTy (.hole []) .discard .stop actA

theorem memC_byte {c v : BitVec 8} {a : Nat} (h : (memC c).sharedView.byte a v) : a = 0x3000 ∧ v = c := by
  obtain ⟨b, blk, base, ⟨hb, -, -, -, ha, h1, h2⟩, hv⟩ := h
  obtain ⟨-, rfl⟩ := mem1_blocks hb
  simp only [cntBlk, bytesBlk, blk0, Option.some.injEq] at ha
  subst ha
  simp only [cntBlk, bytesBlk, blk0, List.length] at h2
  have ha : a = 0x3000 := by omega
  subst ha
  simp [Mem.intByte, cntBlk, bytesBlk, blk0] at hv
  exact ⟨rfl, hv.symm⟩

theorem memC_byte_at (c : BitVec 8) : (memC c).sharedView.byte 0x3000 c :=
  ⟨0, cntBlk c, 0x3000, ⟨rfl, rfl, rfl, rfl, rfl, by omega, by simp [cntBlk, bytesBlk, blk0]⟩,
    by simp [Mem.intByte, cntBlk, bytesBlk, blk0]⟩

/-- The memory after the decrement of a count of 1. -/
def memC₁ : Mem := (memC 1).update 0 (Mem.setBytes (cntBlk 1) (0x3000 - 0x3000) [.int 0])

theorem memC₁_eq : memC₁ = memC 0 := by
  unfold memC₁ memC mem1 Mem.update
  congr 1
  funext b
  by_cases h : b = 0
  · subst h; simp [Mem.setBytes, cntBlk, bytesBlk, blk0]; funext i; cases i <;> rfl
  · simp [h]

/-- The decrement's operations: writing 0 over the count of 1. -/
theorem dec_write_ops {A : Nat → Prop} : (memC 1).EnvOps A [.write 0x3000 0] memC₁ :=
  .write ⟨rfl, rfl, rfl, rfl, rfl, by omega, by simp [cntBlk, bytesBlk, blk0]⟩ (by writable_bytes) .nil

/-- **The decrement**: from a count of 1 the environment writes 0, and
the call stays pending. -/
theorem dec_step :
    Step L2 decE log (.wait [decFrame []] (memC 1)) (some (.envStep [.write 0x3000 0]))
      (.wait [decFrame [.envStep [.write 0x3000 0]]] memC₁) :=
  .envStep ⟨rfl, 0x3000#64, 1, rfl, memC_byte_at 1, rfl⟩ dec_write_ops

/-- **At zero, the return must free**: the return that frees the object
is allowed, judged on the memory just before it, after the decrement. -/
theorem dec_free_at_zero :
    ContractOK L2 decE log memC₁ [decFrame [.envStep [.write 0x3000 0]]] (.extRet none [.free 0x3000]) := by
  rw [memC₁_eq]
  exact ⟨rfl, ⟨_, rfl⟩, 0x3000#64, rfl, .inl ⟨memC_byte_at 0, rfl⟩⟩

/-- ... and a return that keeps it is refused ... -/
theorem dec_keep_refused :
    ¬ ContractOK L2 decE log memC₁ [decFrame [.envStep [.write 0x3000 0]]] (.extRet none []) := by
  rw [memC₁_eq]
  rintro ⟨-, -, a, -, ⟨-, h⟩ | ⟨c, hb, hc, -⟩⟩
  · cases h
  · exact hc (memC_byte hb).2

/-- ... so it is the environment's violation, and nothing else. -/
theorem dec_keep_at_zero_envBad :
    Step L2 decE log (.wait [decFrame [.envStep [.write 0x3000 0]]] memC₁) (some (.extRet none [])) .envWrong ∧
      ∀ s', Step L2 decE log (.wait [decFrame [.envStep [.write 0x3000 0]]] memC₁) (some (.extRet none [])) s' →
        s' = .envWrong := by
  have hc := dec_keep_refused log
  refine ⟨.envBad ⟨trivial, .inr ⟨memC₁, .nil, .inr (.inl hc)⟩⟩, fun s' h => ?_⟩
  cases h with
  | extRet hal => exact absurd hal hc
  | extRetNoreturnUB hal => exact absurd hal hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- **Above zero, the return must not free**: with the count at 1 (after
a decrement from 2), freeing is not allowed. -/
theorem dec_free_before_zero_refused :
    ¬ ContractOK L2 decE log (memC 1) [decFrame [.envStep [.write 0x3000 1]]] (.extRet none [.free 0x3000]) := by
  rintro ⟨-, -, a, ha, ⟨hb, -⟩ | ⟨c, -, -, hops⟩⟩
  · exact absurd (memC_byte hb).2 (by decide)
  · cases hops

/-! ### A top-level contract that requires an object behind a pointer -/

/-- `int *`. -/
def intPtrTy : QualType := .mk (.pointer intTy) {} none

/-- `int g(int *p) { return 0; }`, exported. -/
def gTy : FunType := .mk intTy [intPtrTy] false true

def gBody : FunctionBody :=
  { params := #[⟨{ name := "p", type := intPtrTy, align := 8, loc := default }, intPtrTy, false, none⟩], locals := #[],
    body := .ret (some (ex (.intConst 0))) }

def gDecl : FunctionDecl := { fd "g" .external .external (some gBody) with type := gTy }

def unitG : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[gDecl]

def LG : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitG] }

/-- `g`'s block. -/
def gBlk : Block := blk0 .untyped 1 1 (.function (some 0) "g") .unit (some 64) true

/-- An `int` object at `0x3000` the environment allocated. -/
def objBlk : Block := bytesBlk [7, 0, 0, 0] 0x3000 true .envHeap .unknown

/-- `g`'s block, shared at 64, and the object. -/
abbrev memG : Mem := mem2 gBlk objBlk

/-- Some live shared object of `V` holds the `n` bytes at `a`, which is
aligned to `n`. This is storage for an `int` (its size and alignment on
x86-64, C17 6.2.8), not a check of the object's declared or effective
type, which the view does not carry. -/
def ObjAt (V : SharedView) (a n : Nat) : Prop :=
  ∃ B, V.blocks B ∧ (∃ w o, B.kind = .object w o) ∧ B.base ≤ a ∧ a + n ≤ B.base + B.size ∧ a % n = 0

/-- The top-level caller calls in only with a pointer to aligned storage
for an `int` in a live shared object. -/
def objE : EnvSpec :=
  { topLevel := fun _ _ V ev => ∀ fa args ops lo top, ev = .callIn fa args ops lo top → ∃ a, args = [.mk 64 a] ∧ ObjAt V a.toNat 4 }

theorem callIn_g {m : Mem} (h : m.blocks 0 = some gBlk) : CallInTarget LG m 64 0 gDecl gBody :=
  ⟨0, _, "g", h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shape_g {m : Mem} (h : m.blocks 0 = some gBlk) (a : Nat) : CallInShape LG m 64 [a64 a] :=
  .inr ⟨0, gDecl, gBody, callIn_g h, by decide, rfl⟩

theorem memG_obj {a n : Nat} (h : ObjAt memG.sharedView a n) : 0x3000 ≤ a ∧ a + n ≤ 0x3004 := by
  obtain ⟨B, ⟨b, hb⟩, ⟨w, o, hk⟩, h1, h2, -⟩ := h
  obtain ⟨blk, a', hb', -, -, ha, rfl⟩ := shBlock?_eq hb
  rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · cases hk
  · simp only [objBlk, bytesBlk, blk0, Option.some.injEq] at ha
    subst ha
    simp only [objBlk, bytesBlk, blk0, List.length] at h1 h2
    omega

/-- **A call in with a pointer to the object is allowed.** -/
theorem toplevel_obj_ok : ContractOK LG objE log memG [] (.callIn 64 [a64 0x3000] [] 0 0) := by
  intro fa args ops lo top h
  cases h
  exact ⟨0x3000#64, rfl, ⟨0x3000, 4, .object true .envHeap⟩, ⟨1, rfl⟩, ⟨true, .envHeap, rfl⟩, by decide, by decide, by decide⟩

/-- **A call in with a pointer to nothing is refused** ... -/
theorem toplevel_dangling_refused : ¬ ContractOK LG objE log memG [] (.callIn 64 [a64 0x5000] [] 0 0) := by
  intro h
  obtain ⟨a, ha, hobj⟩ := h _ _ _ _ _ rfl
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  have := memG_obj hobj
  simp at this

/-- ... so it is the environment's violation, and the step to `envWrong`
is the only one on that event: `g` is not entered, so its body cannot be
blamed. -/
theorem toplevel_dangling_envBad :
    Step LG objE log (.wait [] memG) (some (.callIn 64 [a64 0x5000] [] 0 0)) .envWrong ∧
      ∀ s', Step LG objE log (.wait [] memG) (some (.callIn 64 [a64 0x5000] [] 0 0)) s' → s' = .envWrong := by
  have hc := toplevel_dangling_refused log
  refine ⟨.envBad (.inr ⟨memG, .nil, shape_g rfl _, .inl hc⟩), fun s' h => ?_⟩
  cases h with
  | callIn h _ _ hops => cases hops; exact absurd h hc
  | callInVol h _ _ hops => cases hops; exact absurd h hc
  | callInUB h _ _ hops => cases hops; exact absurd h hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- The memory after the environment frees the object. -/
def memGf : Mem := memG.free 1 objBlk

theorem memGf_shBlock {b : BlockId} {B : ShBlock} (h : memGf.shBlock? b = some B) :
    B.kind = .function (some 0) "g" := by
  obtain ⟨blk, a, hb, hal, -, -, rfl⟩ := shBlock?_eq h
  by_cases h1 : b = 1
  · subst h1
    simp [memGf, Mem.free, Mem.update] at hb
    subst hb
    simp at hal
  · have hb' : memG.blocks b = some blk := by simpa [memGf, Mem.free, Mem.update, h1] using hb
    rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd rfl h1

/-- The operations that free the object. -/
theorem toplevel_free_ops {A : Nat → Prop} : memG.EnvOps A [.free 0x3000] memGf := .free rfl rfl rfl rfl .nil

/-- After them, no object is in the view, so a call in with the pointer
that was the object's is refused. -/
theorem toplevel_freed_refused :
    ¬ ContractOK LG objE log memGf [] (.callIn 64 [a64 0x3000] [.free 0x3000] 0 0) := by
  intro h
  obtain ⟨a, -, B, ⟨b, hb⟩, ⟨w, o, hk⟩, -⟩ := h _ _ _ _ _ rfl
  rw [memGf_shBlock hb] at hk
  cases hk

/-- **The check sees the memory after the call in's operations**: a call
in whose operations free the object first passes a pointer to nothing,
so it is the environment's violation, though the object was there
before the operations (`toplevel_obj_ok`). -/
theorem toplevel_freed_envBad :
    Step LG objE log (.wait [] memG) (some (.callIn 64 [a64 0x3000] [.free 0x3000] 0 0)) .envWrong :=
  .envBad (.inr ⟨memGf, toplevel_free_ops, shape_g rfl _, .inl (toplevel_freed_refused log)⟩)

/-! ### A top-level contract that names the called function (#1072)

The view's function blocks carry their function (`ShKind.function`): the
unit that defines it, or the environment, and its name, as the block's
kind (`BlockKind.function`). With the link, a top-level contract can map
the address of a call in to a symbol (`Sym`): a unit's function block of
name `s.name` is `s`'s when that unit defines `s` (`InitBlock.fnUnit`). -/

/-- The function at `fa` in the view `V` is `name`, defined in unit `u`,
or by the environment (`u = none`). -/
def FnAt (V : SharedView) (fa : Nat) (u : Option Nat) (name : String) : Prop :=
  ∃ B, V.blocks B ∧ B.base = fa ∧ B.kind = .function u name

/-- In `V`, the function at `fa` is the symbol `s` of `L`: the unit that
defines `s` has the block of its name there. -/
def SymAt (L : Linked) (V : SharedView) (fa : Nat) (s : Sym) : Prop :=
  ∃ u d body, L.funDefs s = [(u, d, body)] ∧ FnAt V fa (some u) s.name

/-- The top-level caller calls in only to an admitted symbol. -/
def admitE (L : Linked) (admitted : List Sym) : EnvSpec :=
  { topLevel := fun _ _ V ev => ∀ fa args ops lo top, ev = .callIn fa args ops lo top → ∃ s ∈ admitted, SymAt L V fa s }

/-- The exported `g`. -/
def gSym : Sym := ⟨none, "g"⟩

/-- `memG` with the function block's name `h` in place of `g`. Nothing
else differs: the address, the size, the unit, the object. -/
abbrev memGh : Mem := mem2 { gBlk with kind := .function (some 0) "h" } objBlk

/-- The only function in `memG`'s view is `g`, of unit 0, at 64. -/
theorem memG_fn {fa : Nat} {u : Option Nat} {name : String} (h : FnAt memG.sharedView fa u name) :
    fa = 64 ∧ u = some 0 ∧ name = "g" := by
  obtain ⟨B, ⟨b, hb⟩, rfl, hk⟩ := h
  obtain ⟨blk, a, hb', -, -, ha, rfl⟩ := shBlock?_eq hb
  rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [gBlk, blk0, Block.shKind, Block.viewKind, Option.some.injEq, ShKind.function.injEq] at ha hk ⊢
    exact ⟨ha.symm, hk.1.symm, hk.2.symm⟩
  · cases hk

/-- The only function in `memGh`'s view is `h`. -/
theorem memGh_fn {fa : Nat} {u : Option Nat} {name : String} (h : FnAt memGh.sharedView fa u name) :
    name = "h" := by
  obtain ⟨B, ⟨b, hb⟩, rfl, hk⟩ := h
  obtain ⟨blk, a, hb', -, -, -, rfl⟩ := shBlock?_eq hb
  rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [Block.shKind, Block.viewKind, ShKind.function.injEq] at hk
    exact hk.2.symm
  · cases hk

/-- **A call in to an admitted symbol is allowed**: `g` is defined by
unit 0, whose block named `g` is at 64. -/
theorem toplevel_admitted_ok : ContractOK LG (admitE LG [gSym]) log memG [] (.callIn 64 [a64 0x3000] [] 0 0) := by
  intro fa args ops lo top h
  cases h
  exact ⟨gSym, List.mem_singleton_self _, 0, gDecl, gBody, rfl, ⟨64, 1, .function (some 0) "g"⟩, ⟨0, rfl⟩, rfl, rfl⟩

/-- **The name in the view decides**: with `g` still the admitted symbol,
the same call in at 64 is refused in `memGh`, which differs from `memG`
only in that the block there is named `h`. -/
theorem toplevel_renamed_refused :
    ¬ ContractOK LG (admitE LG [gSym]) log memGh [] (.callIn 64 [a64 0x3000] [] 0 0) := by
  intro h
  obtain ⟨s, hs, _, _, _, _, hfn⟩ := h _ _ _ _ _ rfl
  rw [List.mem_singleton] at hs
  subst hs
  exact absurd (memGh_fn hfn) (by decide)

/-- `int h(int *p) { return 0; }`, exported like `g`. -/
def hDecl : FunctionDecl := { fd "h" .external .external (some gBody) with type := gTy }

/-- `g` and `h`, both defined by unit 0. -/
def LGH : Linked := { LG with units := [{ unitG with functions := #[gDecl, hDecl] }] }

/-- `h`'s block, shared at 72. -/
def hBlk : Block := blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 72) true

/-- `g`'s block at 64, `h`'s at 72, and the object. -/
def memGH : Mem :=
  { mem2 gBlk hBlk with
    blocks := fun b => if b = 0 then some gBlk else if b = 1 then some hBlk else if b = 2 then some objBlk else none,
    next := 3 }

/-- The functions in `memGH`'s view: `g` at 64 and `h` at 72, both of
unit 0. -/
theorem memGH_fn {fa : Nat} {u : Option Nat} {name : String} (h : FnAt memGH.sharedView fa u name) :
    u = some 0 ∧ ((fa = 64 ∧ name = "g") ∨ (fa = 72 ∧ name = "h")) := by
  obtain ⟨B, ⟨b, hb⟩, rfl, hk⟩ := h
  obtain ⟨blk, a, hb', -, -, ha, rfl⟩ := shBlock?_eq hb
  by_cases h0 : b = 0
  · subst h0
    simp only [memGH, ite_true, Option.some.injEq] at hb'
    subst hb'
    simp only [gBlk, blk0, Block.shKind, Block.viewKind, Option.some.injEq, ShKind.function.injEq] at ha hk ⊢
    exact ⟨hk.1.symm, .inl ⟨ha.symm, hk.2.symm⟩⟩
  · by_cases h1 : b = 1
    · subst h1
      simp only [memGH, h0, ite_false, ite_true, Option.some.injEq] at hb'
      subst hb'
      simp only [hBlk, blk0, Block.shKind, Block.viewKind, Option.some.injEq, ShKind.function.injEq] at ha hk ⊢
      exact ⟨hk.1.symm, .inr ⟨ha.symm, hk.2.symm⟩⟩
    · by_cases h2 : b = 2
      · subst h2
        simp only [memGH, h0, h1, ite_false, ite_true, Option.some.injEq] at hb'
        subst hb'
        cases hk
      · simp [memGH, h0, h1, h2] at hb'

/-- The exported `h`. -/
def hSym : Sym := ⟨none, "h"⟩

/-- **A call in to the other defined symbol, at its own address, is
allowed** when it is the admitted one: `h` at 72. -/
theorem toplevel_h_ok : ContractOK LGH (admitE LGH [hSym]) log memGH [] (.callIn 72 [a64 0x3000] [] 0 0) := by
  intro fa args ops lo top h
  cases h
  exact ⟨hSym, List.mem_singleton_self _, 0, hDecl, gBody, rfl, ⟨72, 1, .function (some 0) "h"⟩, ⟨1, rfl⟩, rfl, rfl⟩

/-- **A call in at another defined function's address is refused**: with
`h` admitted (and defined, at 72), the call in at 64, where `g` is, is
refused. -/
theorem toplevel_other_refused :
    ¬ ContractOK LGH (admitE LGH [hSym]) log memGH [] (.callIn 64 [a64 0x3000] [] 0 0) := by
  intro h
  obtain ⟨s, hs, _, _, _, _, hfn⟩ := h _ _ _ _ _ rfl
  rw [List.mem_singleton] at hs
  subst hs
  rcases (memGH_fn hfn).2 with ⟨-, hn⟩ | ⟨hfa, -⟩
  · exact absurd hn (by decide)
  · exact absurd hfa (by decide)

theorem shape_gh (a : Nat) : CallInShape LGH memGH 64 [a64 a] :=
  .inr ⟨0, gDecl, gBody, ⟨0, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, rfl⟩

/-- ... and that call in, to `g`, which the environment may call, is the
environment's violation, and the step to `envWrong` is the only one on
that event. -/
theorem toplevel_other_envBad :
    Step LGH (admitE LGH [hSym]) log (.wait [] memGH) (some (.callIn 64 [a64 0x3000] [] 0 0)) .envWrong ∧
      ∀ s', Step LGH (admitE LGH [hSym]) log (.wait [] memGH) (some (.callIn 64 [a64 0x3000] [] 0 0)) s' →
        s' = .envWrong := by
  have hc := toplevel_other_refused log
  refine ⟨.envBad (.inr ⟨memGH, .nil, shape_gh _, .inl hc⟩), fun s' h => ?_⟩
  cases h with
  | callIn h _ _ hops => cases hops; exact absurd h hc
  | callInVol h _ _ hops => cases hops; exact absurd h hc
  | callInUB h _ _ hops => cases hops; exact absurd h hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- Two units, each with a static `s` (`hDecl`'s type and body). -/
def LSS : Linked :=
  { LG with units := [{ unitG with functions := #[{ hDecl with name := "s", symbol := "s", linkage := .internal }] },
                      { unitG with functions := #[{ hDecl with name := "s", symbol := "s", linkage := .internal }] }] }

/-- Unit 0's `s` at 64, unit 1's at 72. -/
def memSS : Mem :=
  mem2 (blk0 .untyped 1 1 (.function (some 0) "s") .unit (some 64) true)
    (blk0 .untyped 1 1 (.function (some 1) "s") .unit (some 72) true)

/-- **The defining unit decides between two functions of one name**: with
unit 1's static `s` admitted, the call in at its address is allowed and
the one at unit 0's `s` is refused (C17 6.2.2p3: two functions). -/
theorem toplevel_static_unit :
    ContractOK LSS (admitE LSS [⟨some 1, "s"⟩]) log memSS [] (.callIn 72 [a64 0x3000] [] 0 0) ∧
      ¬ ContractOK LSS (admitE LSS [⟨some 1, "s"⟩]) log memSS [] (.callIn 64 [a64 0x3000] [] 0 0) := by
  refine ⟨fun fa args ops lo top h => ?_, fun h => ?_⟩
  · cases h
    exact ⟨_, List.mem_singleton_self _, 1, _, gBody, rfl, ⟨72, 1, .function (some 1) "s"⟩, ⟨1, rfl⟩, rfl, rfl⟩
  · obtain ⟨s, hs, u, _, _, hd, B, ⟨b, hb⟩, hfa, hk⟩ := h _ _ _ _ _ rfl
    rw [List.mem_singleton] at hs
    subst hs
    have hu : u = 1 := by
      have : LSS.funDefs ⟨some 1, "s"⟩ = [(1, _, gBody)] := rfl
      rw [this] at hd
      simp only [List.cons.injEq, Prod.mk.injEq] at hd
      exact hd.1.1.symm
    subst hu
    obtain ⟨blk, a, hb', -, -, ha, rfl⟩ := shBlock?_eq hb
    rcases mem2_blocks hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [blk0, Block.shKind, Block.viewKind] at hk
    · simp only [blk0, Option.some.injEq] at ha
      subst ha
      exact absurd hfa (by decide)

/-- **An environment-defined function is in the view as one** (`unit =
none`): a declared function no unit defines, its block shared at 80. -/
theorem view_env_fn :
    (mem1 (blk0 .untyped 1 1 (.function none "e") .env (some 80) true)).sharedView.blocks ⟨80, 1, .function none "e"⟩ :=
  ⟨0, rfl⟩

/-- The two views differ (before #1072 they were equal: a function block
was only `ShKind.function`). -/
theorem memG_memGh_view : memG.sharedView ≠ memGh.sharedView := by
  intro h
  have : FnAt memGh.sharedView 64 (some 0) "g" := h ▸ ⟨⟨64, 1, .function (some 0) "g"⟩, ⟨0, rfl⟩, rfl, rfl⟩
  exact absurd (memGh_fn this) (by decide)

/-- **A pointer to a function, passed or in an aggregate's bytes, shows
the function** (`Mem.ptrView`): its address and its block, with the
defining unit and the name. -/
theorem argView_fn :
    memG.argView (.ptr (.blk 0 0 .whole)) = .ptr ⟨some 64, [⟨64, 1, .function (some 0) "g"⟩]⟩ ∧
      memG.argView (.agg [.frag (.blk 0 0 .whole) 0]) = .agg [.frag ⟨some 64, [⟨64, 1, .function (some 0) "g"⟩]⟩ 0] := by
  constructor <;> simp [Mem.argView, Mem.byteView, Mem.ptrView, Mem.norm, Mem.shBlock?, mem2, gBlk, blk0, Block.shKind, Block.viewKind]

/-- **A function the call in's own operations share is named in the view
the check sees** (`Step.callIn` judges `ContractOK` at the memory after
the operations): the static `f` of `SemTestsCallInVis`, private before
the environment reads the buffer holding a pointer to it, shared after
(`read_shares`). With `f` admitted, the call in is allowed after the
read and refused before it. -/
theorem toplevel_shared_by_read :
    ContractOK SemTestsCallInVis.LF (admitE SemTestsCallInVis.LF [⟨some 0, "f"⟩]) log SemTestsCallInVis.m₂ []
        (.callIn 64 [] [.read 128 64] 0 0) ∧
      ¬ ContractOK SemTestsCallInVis.LF (admitE SemTestsCallInVis.LF [⟨some 0, "f"⟩]) log SemTestsCallInVis.m₀ []
        (.callIn 64 [] [.read 128 64] 0 0) := by
  refine ⟨fun fa args ops lo top h => ?_, fun h => ?_⟩
  · cases h
    exact ⟨_, List.mem_singleton_self _, 0, SemTestsCallInVis.fDecl, SemTestsCallInVis.fBody, rfl,
      ⟨64, 1, .function (some 0) "f"⟩, ⟨0, rfl⟩, rfl, rfl⟩
  · obtain ⟨s, hs, _, _, _, _, B, ⟨b, hb⟩, -, hk⟩ := h _ _ _ _ _ rfl
    obtain ⟨blk, a, hb', -, hsh, -, rfl⟩ := shBlock?_eq hb
    by_cases h0 : b = 0
    · subst h0
      simp only [SemTestsCallInVis.m₀, SemTestsCallInVis.mem, ite_true, Option.some.injEq] at hb'
      subst hb'
      simp [SemTestsCallInVis.fBlk] at hsh
    · by_cases h1 : b = 1
      · subst h1
        simp only [SemTestsCallInVis.m₀, SemTestsCallInVis.mem, h0, ite_false, ite_true, Option.some.injEq] at hb'
        subst hb'
        simp [SemTestsCallInVis.bufBlk, Block.shKind, Block.viewKind] at hk
      · simp [SemTestsCallInVis.m₀, SemTestsCallInVis.mem, h0, h1] at hb'

/-- **A top-level contract that ignores the views is unaffected**: with
nothing pending, its verdict is the same at any two memories with the
same projected history, so at `memG` and `memGh` too. -/
theorem toplevel_view_free {L : Linked} {E : EnvSpec} (hE : ∀ log V₀ V V₀' V' ev, E.topLevel log V₀ V ev ↔ E.topLevel log V₀' V' ev)
    {m m' : Mem} (hh : m.histView log = m'.histView log) (ev : Event) :
    ContractOK L E log m [] ev ↔ ContractOK L E log m' [] ev := by
  simp only [ContractOK, hh]
  exact hE _ _ _ _ _ _

/-- The hosted program's top-level caller (`Libc.hostedTop`) ignores the
views, so it gives the same verdict at `memG` and `memGh`. -/
example (ev : Event) :
    ContractOK LG { topLevel := Libc.hostedTop } log memG [] ev ↔
      ContractOK LG { topLevel := Libc.hostedTop } log memGh [] ev :=
  toplevel_view_free log (fun _ _ _ _ _ _ => Iff.rfl) rfl ev

/-! ### The projected history (#699) and the erased witnesses (#751, #789)

The top-level caller's contract sees the history projected (`Mem.histView`:
a past return's snapshot restricted to the addresses it shared) and with
the layout witnesses erased (`Event.eraseLog`), and the response erased
too. The `Lc` and `Cfg` tests reuse this fixture. -/

/-- A past return's snapshot: 0 at the shared address 96, 5 at the
private address 32. -/
def snapPQ : Snapshot := fun a => if a = 96 then some 0 else if a = 32 then some 5 else none

/-- A memory whose one recorded return shared only 96. -/
def memPQ : Mem := { Mem.empty with retMasks := [fun a => a = 96] }

/-- A call in with the low end 3 and the stack top 9, then its return. -/
def logPQ : List Event := [.callIn 80 [] [] 3 9, .retOut none snapPQ]

/-- A top-level caller that calls in at 64 only with the witnesses erased,
the past private byte masked and the past shared byte kept. -/
def projE : EnvSpec :=
  { topLevel := fun log _ _ ev => ev = .callIn 64 [] [] 0 0 ∧ Event.callIn 80 [] [] 0 0 ∈ log ∧
      (∀ r s, Event.retOut r s ∈ log → s 32 = none) ∧ ∃ r s, Event.retOut r s ∈ log ∧ s 96 = some 0 }

/-- **The contract sees the projected, erased history**: the call in with
the low end 2 and the stack top 7 is allowed. -/
theorem toplevel_projected (L : Linked) : ContractOK L projE logPQ memPQ [] (.callIn 64 [] [] 2 7) := by
  simp [ContractOK, projE, logPQ, memPQ, Mem.histView, histViewOf, Event.eraseLog, Snapshot.restrict]
  exact ⟨_, _, ⟨rfl, rfl⟩, by simp [Snapshot.restrict, snapPQ]⟩

end VerifiedCC.C.SemTestsEnvMem
