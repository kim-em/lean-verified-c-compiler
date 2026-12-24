/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Abi
import VerifiedCCSpec.C.AbiDomain

/-!
# Tests of the ABI relation (decision 50, PR B)

Direct tests of `Abi.AbiMatch`, `Abi.AccsMatch` and `C.SigCovered`
(docs/design/ABI-MATCH.md, section 4), against the System V placement the
shared classifier gives. This file imports only those definitions, so a
mutant of them reaches these tests (docs/design/MUTATIONS.md).
-/

namespace VerifiedCC.Target.AbiTests

open VerifiedCC.Target.Abi
open VerifiedCC.Target (DataAccess)
open X86Asm.Call (retLocOf)
open VerifiedCC.C (AbiVal Dir SigCovered DefCovered)

/-- Machine data with the given argument registers, `%rax`, `%rsp`, and
`%xmm0`'s low 64 bits. -/
def md (rdi rsi rax rsp : UInt64) (x0 : BitVec 64 := 0) : MachineData :=
  { regs := { rdi, rsi, rax, rsp }, zmms := { zmm0 := x0.setWidth 512 } }

/-! ## Arguments in registers -/

/-- Two INTEGER arguments are in `%rdi` and `%rsi`. -/
theorem argsAt_two_ints : ArgsAt [.mk 64 5, .mk 32 7] (md 5 7 0 0x1000) 0x1008 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 1, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 2, hv, _ => simp at hv

/-- ... and not swapped. -/
theorem not_argsAt_swapped : ¬ ArgsAt [.mk 64 5, .mk 32 7] (md 7 5 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-- A `char` and a `short` argument are the low 8 and 16 bits of `%rdi`
and `%rsi`, whatever is above them. -/
theorem argsAt_narrow : ArgsAt [.mk 8 0x34, .mk 16 0x1234] (md 0xFF34 0xABCD1234 0 0x1000) 0x1008 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 2, hv, _ => simp at hv

/-- A `char` result is the low 8 bits of `%rax`. -/
theorem retAt_char : RetAt (some (.mk 8 0x01)) { regs := { rax := 0xFF01 } } := by
  refine ⟨_, rfl, ?_⟩
  rw [show retLocOf (some (.scalar (.int .b1 false))) = .regs [⟨.gpr .rax, 0, 1⟩] from by decide]
  decide

/-- A `float` argument is the low 32 bits of `%xmm0`, whatever is above
them. -/
theorem argsAt_float : ArgsAt [.sse 32 0x3F800000] (md 0 0 0 0x1000 0xDEADBEEF3F800000) 0x1008 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

theorem not_argsAt_float : ¬ ArgsAt [.sse 32 0x3F800000] (md 0 0 0 0x1000 0x3F80000000000000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-- A `double` argument is in `%xmm0`, not in an INTEGER register. -/
theorem argsAt_double : ArgsAt [.sse 64 0x4000000000000000] (md 0 0 0 0x1000 0x4000000000000000) 0x1008 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

theorem not_argsAt_double_in_rdi : ¬ ArgsAt [.sse 64 0x4000000000000000] (md 0x4000000000000000 0 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-! ## Stack arguments and the window -/

/-- Seven `long`s: the seventh is on the stack, at offset 0 from `%rsp` at
the call. -/
theorem seventh_on_stack :
    ((X86Asm.Call.classify ⟨none, List.replicate 7 (.scalar (.int .b8 false)), false⟩).args[6]?.map
      (·.loc)) = some (.stack 0) := by decide

/-- The seventh argument must lie in the stack window: with the window
ending at the return slot's end, no memory can supply it. -/
theorem not_argsAt_outside_window :
    ¬ ArgsAt (List.replicate 7 (.mk 64 0)) (md 0 0 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 6 _ _ rfl rfl).1
  dsimp only [InWindow] at this; revert this; decide

/-- `m` with `[lo, lo + n)` mapped to the bytes `f`. -/
def fill (f : Nat → BitVec 8) (m : DataMem) (lo : Nat) : Nat → DataMem
  | 0 => m
  | n + 1 => (fill f m lo n).insert (BitVec.ofNat 64 (lo + n)) (UInt8.ofBitVec (f (lo + n)))

theorem ite_t' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem byte_ins (m : DataMem) {a : Nat} (ha : a < 2 ^ 64) (v : BitVec 8) (b : Nat) :
    X64.byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) b = if b = a then some v else X64.byte m b := by
  unfold X64.byte
  by_cases hb : b < 2 ^ 64
  · rw [ite_t' hb, ite_t' hb, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases hab : b = a
    · subst hab; simp
    · have : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply hab
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
      simp [this, hab]
  · rw [ite_f' hb, ite_f' hb, ite_f' (by omega)]

theorem byte_fill (f : Nat → BitVec 8) (m : DataMem) (lo : Nat) :
    ∀ n, lo + n ≤ 2 ^ 64 → ∀ b, X64.byte (fill f m lo n) b = if lo ≤ b ∧ b < lo + n then some (f b) else X64.byte m b
  | 0, _, b => by rw [ite_f' (by omega)]; rfl
  | n + 1, h, b => by
    rw [fill, byte_ins _ (by omega), byte_fill f m lo n (by omega)]
    by_cases e : b = lo + n
    · subst e; rw [ite_t' rfl, ite_t' (by omega)]
    · rw [ite_f' e]
      by_cases h1 : lo ≤ b ∧ b < lo + n
      · rw [ite_t' h1, ite_t' (by omega)]
      · rw [ite_f' h1, ite_f' (by omega)]

/-- The empty memory maps nothing. -/
theorem byte_empty (a : Nat) : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp

/-- The stack `[0x1000, 0x1030)`, each byte its offset plus one: the
return slot holds bytes 1–8, the slots above it 9–16, 17–24, 25–32,
33–40 and 41–48. -/
def stk : DataMem := fill (fun a => BitVec.ofNat 8 (a - 0x1000 + 1)) ∅ 0x1000 48

theorem byte_stk (a : Nat) :
    X64.byte stk a = if 0x1000 ≤ a ∧ a < 0x1000 + 48 then some (BitVec.ofNat 8 (a - 0x1000 + 1)) else none := by
  unfold stk; rw [byte_fill _ _ _ _ (by omega)]
  have : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp
  rw [this]

/-- Eight `long`s, the last two on the stack. -/
def eight : List AbiVal := [.mk 64 5, .mk 64 7, .mk 64 3, .mk 64 4, .mk 64 6, .mk 64 8,
  .mk 64 0x100F0E0D0C0B0A09, .mk 64 0x1817161514131211]

def stkMd : MachineData :=
  { regs := { rdi := 5, rsi := 7, rdx := 3, rcx := 4, r8 := 6, r9 := 8, rsp := 0x1000 }, dmem := stk }

theorem stack_slot (a : Nat) (h : 0x1000 ≤ a ∧ a + 8 ≤ 0x1030) :
    memBytes stk a 8 = some ((List.range 8).map fun i => BitVec.ofNat 8 (a + i - 0x1000 + 1)) := by
  rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_stk, List.map_cons, List.map_nil]
  rw [ite_t' (by omega), ite_t' (by omega), ite_t' (by omega), ite_t' (by omega), ite_t' (by omega),
    ite_t' (by omega), ite_t' (by omega), ite_t' (by omega)]
  rfl

theorem stack7 : memBytes stk 0x1008 8 = some (valBytes (.mk 64 0x100F0E0D0C0B0A09)) := by
  rw [stack_slot _ (by omega)]; decide

theorem stack8 : memBytes stk 0x1010 8 = some (valBytes (.mk 64 0x1817161514131211)) := by
  rw [stack_slot _ (by omega)]; decide

theorem stack9 : memBytes stk 0x1018 8 = some (valBytes (.mk 64 0x201F1E1D1C1B1A19)) := by
  rw [stack_slot _ (by omega)]; decide

theorem stack_slot16 (a : Nat) (h : 0x1000 ≤ a ∧ a + 16 ≤ 0x1030) :
    memBytes stk a 16 = some ((List.range 16).map fun i => BitVec.ofNat 8 (a + i - 0x1000 + 1)) := by
  rw [memBytes, show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_stk, List.map_cons, List.map_nil]
  repeat rw [ite_t' (by omega)]
  rfl

/-- An `__int128` in the slots at `0x1008` (bytes 9–24) and at `0x1018`
(bytes 25–40). -/
def i128a : BitVec 128 := 0x1817161514131211100F0E0D0C0B0A09
def i128b : BitVec 128 := 0x2827262524232221201F1E1D1C1B1A19

theorem stack16a : memBytes stk 0x1008 16 = some (valBytes (.mk 128 i128a)) := by
  rw [stack_slot16 _ (by omega)]; decide

theorem stack16b : memBytes stk 0x1018 16 = some (valBytes (.mk 128 i128b)) := by
  rw [stack_slot16 _ (by omega)]; decide

def i128c : BitVec 128 := 0x302F2E2D2C2B2A292827262524232221

theorem stack16c : memBytes stk 0x1020 16 = some (valBytes (.mk 128 i128c)) := by
  rw [stack_slot16 _ (by omega)]; decide

/-- An `int` in the slot at `0x1010` is its 4 bytes, 17–20, not the
slot's padding 21–24. -/
theorem stack4 : memBytes stk 0x1010 4 = some (valBytes (.mk 32 0x14131211)) := by
  rw [memBytes, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_stk]
  rw [ite_t' (by omega), ite_t' (by omega), ite_t' (by omega), ite_t' (by omega)]
  decide

/-- The seventh and eighth arguments are in the stack slots above the
return address, inside the window. -/
theorem argsAt_stack : ArgsAt eight stkMd 0x1018 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 6, hv, ha => 
    cases hv; cases ha
    refine ⟨by dsimp only [InWindow]; decide, ?_⟩
    exact stack7
  | 7, hv, ha =>
    cases hv; cases ha
    refine ⟨by dsimp only [InWindow]; decide, ?_⟩
    exact stack8
  | _ + 8, hv, _ => simp [eight] at hv

/-- ... and not when the window ends below the eighth, though its bytes
are mapped. -/
theorem not_argsAt_stack_window : ¬ ArgsAt eight stkMd 0x1010 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 7 _ _ rfl rfl).1
  dsimp only [InWindow] at this; revert this; decide

/-- ... nor when the window ends inside the eighth. -/
theorem not_argsAt_stack_crossing : ¬ ArgsAt eight stkMd 0x1014 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 7 _ _ rfl rfl).1
  dsimp only [InWindow] at this; revert this; decide

/-- Seven bytes `[0x1008, 0x100F)` mapped to zero, the eighth unmapped. -/
def hole : DataMem := fill (fun _ => 0) ∅ 0x1008 7

theorem byte_hole (a : Nat) : X64.byte hole a = if 0x1008 ≤ a ∧ a < 0x1008 + 7 then some 0 else none := by
  unfold hole; rw [byte_fill _ _ _ _ (by omega)]
  have : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp
  rw [this]

/-- A stack argument with an unmapped byte inside the window is not
there, though its value is zero. -/
theorem not_argsAt_hole :
    ¬ ArgsAt (List.replicate 7 (.mk 64 0)) { regs := { rsp := 0x1000 }, dmem := hole } 0x1028 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 6 _ _ rfl rfl).2
  change memBytes hole 0x1008 8 = _ at this
  rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at this
  simp only [List.mapM_cons, List.mapM_nil, byte_hole] at this
  rw [ite_t' (by omega), ite_t' (by omega), ite_t' (by omega), ite_t' (by omega), ite_t' (by omega),
    ite_t' (by omega), ite_t' (by omega), ite_f' (by omega)] at this
  simp at this

/-- An `__int128` argument with two INTEGER registers free takes `%rdi`
(low half) and `%rsi` (high half) ... -/
theorem argsAt_int128_regs : ArgsAt [.mk 128 i128a] (md 0x100F0E0D0C0B0A09 0x1817161514131211 0 0x1000) 0x1008 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

/-- ... not the other way round. -/
theorem not_argsAt_int128_regs_swapped :
    ¬ ArgsAt [.mk 128 i128a] (md 0x1817161514131211 0x100F0E0D0C0B0A09 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-- An `__int128` needs two INTEGER registers: with only `%r9` left it
goes on the stack whole, and the next `long` still takes `%r9`. -/
theorem argsAt_int128_spill :
    ArgsAt [.mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .mk 128 i128a, .mk 64 9]
      { regs := { rsp := 0x1000, r9 := 9 }, dmem := stk } 0x1028 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 6, hv, ha =>
    cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 5, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack16a⟩
  | _ + 7, hv, _ => simp at hv

/-- A stack `__int128` is 16-byte aligned: after one stack `long` (at
offset 0) it is at offset 16, not 8. -/
theorem argsAt_int128_aligned :
    ArgsAt [.mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0x100F0E0D0C0B0A09, .mk 128 i128b]
      { regs := { rsp := 0x1000 }, dmem := stk } 0x1028 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack7⟩
  | 7, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack16b⟩
  | _ + 8, hv, _ => simp at hv

/-- Nine `double`s interleaved with `long`s: the doubles take `%xmm0`–`%xmm7`
in order and the ninth goes on the stack; the longs take `%rdi`, `%rsi`. -/
def mixed : List AbiVal :=
  [.sse 64 10, .mk 64 1, .sse 64 11, .sse 64 12, .mk 64 2, .sse 64 13, .sse 64 14, .sse 64 15, .sse 64 16,
   .sse 64 17, .sse 64 0x100F0E0D0C0B0A09]

def mixedMd : MachineData :=
  { regs := { rdi := 1, rsi := 2, rax := 8, rsp := 0x1000 }, dmem := stk,
    zmms := { zmm0 := (10 : BitVec 64).setWidth 512, zmm1 := (11 : BitVec 64).setWidth 512,
              zmm2 := (12 : BitVec 64).setWidth 512, zmm3 := (13 : BitVec 64).setWidth 512,
              zmm4 := (14 : BitVec 64).setWidth 512, zmm5 := (15 : BitVec 64).setWidth 512,
              zmm6 := (16 : BitVec 64).setWidth 512, zmm7 := (17 : BitVec 64).setWidth 512 } }

theorem stack7_sse : memBytes stk 0x1008 8 = some (valBytes (.sse 64 0x100F0E0D0C0B0A09)) := stack7

theorem argsAt_mixed : ArgsAt mixed mixedMd 0x1028 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha | 6, hv, ha | 7, hv, ha
  | 8, hv, ha | 9, hv, ha =>
    cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 10, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack7_sse⟩
  | _ + 11, hv, _ => simp [mixed] at hv

/-- `%al = 8` bounds them: only eight are in vector registers. -/
theorem alOk_mixed : AlOk mixed mixedMd := ⟨_, rfl, by decide, by decide⟩

/-- `%al = 7` undercounts the eight vector registers they take. -/
theorem not_alOk_mixed_seven : ¬ AlOk mixed { mixedMd with regs := { mixedMd.regs with rax := 7 } } := by
  rintro ⟨tys, htys, h, -⟩
  cases htys; revert h; decide

/-! ## `%al` -/

/-- `%al = 0` bounds the vector registers of an all-INTEGER call. -/
theorem alOk_ints : AlOk [.mk 64 5] (md 5 0 0 0x1000) := ⟨_, rfl, by decide, by decide⟩

/-- `%al` is an upper bound, not an exact count, and only its low byte
counts: `%rax = 0x102` gives `%al = 2` for one `double`. -/
theorem alOk_bound : AlOk [.sse 64 0] (md 0 0 0x102 0x1000) := ⟨_, rfl, by decide, by decide⟩

/-- `%al` must count a `double` argument. -/
theorem not_alOk_double : ¬ AlOk [.sse 64 0] (md 0 0 0 0x1000) := by
  rintro ⟨tys, htys, h, -⟩
  cases htys; revert h; decide

/-- `%al` is at most 8. -/
theorem not_alOk_nine : ¬ AlOk [] (md 0 0 9 0x1000) := by
  rintro ⟨tys, htys, -, h⟩
  cases htys; revert h; decide

/-! ## Results -/

/-- An `__int128` result is in `%rax` (low half) and `%rdx` (high half). -/
theorem retAt_int128 :
    RetAt (some (.mk 128 ((2 : BitVec 128) <<< 64 ||| 1))) { regs := { rax := 1, rdx := 2 } } :=
  ⟨_, rfl, by rw [show retLocOf (some (.scalar (.int128 false))) =
    .regs [⟨.gpr .rax, 0, 8⟩, ⟨.gpr .rdx, 8, 8⟩] from by decide]; decide⟩

theorem not_retAt_int128_swapped :
    ¬ RetAt (some (.mk 128 ((2 : BitVec 128) <<< 64 ||| 1))) { regs := { rax := 2, rdx := 1 } } := by
  rintro ⟨ty, hty, h⟩
  cases hty; rw [show retLocOf (some (.scalar (.int128 false))) =
    .regs [⟨.gpr .rax, 0, 8⟩, ⟨.gpr .rdx, 8, 8⟩] from by decide] at h; revert h; decide

/-- A `double` result is in `%xmm0`, not `%rax`. -/
theorem not_retAt_double_in_rax : ¬ RetAt (some (.sse 64 1)) { regs := { rax := 1 } } := by
  rintro ⟨ty, hty, h⟩
  cases hty
  rw [show retLocOf (some (.scalar .double)) = .regs [⟨.xmm 0, 0, 8⟩] from by decide] at h
  simp [piecesBytes, regVal, valBytes, leBytes] at h
  have := h 0 (by decide)
  simp [zmmZero] at this

/-- A `double` result in `%xmm0`. -/
theorem retAt_double : RetAt (some (.sse 64 0x4000000000000000)) (md 0 0 1 0x1000 0x4000000000000000) := by
  refine ⟨_, rfl, ?_⟩
  rw [show retLocOf (some (.scalar .double)) = .regs [⟨.xmm 0, 0, 8⟩] from by decide]
  decide

/-- An `unread` result of a supported width is classified, but no
result registers hold it: they always hold bytes, and it has none (both
returns check `RetAt`). Neither an INTEGER one ... -/
theorem not_retAt_unread_int (x : UInt64) : ¬ RetAt (some (.unread false 64)) { regs := { rax := x } } := by
  rintro ⟨ty, hty, h⟩
  cases hty
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide] at h
  simp [piecesBytes, regVal, valBytes, leBytes] at h

/-- ... nor an SSE one. -/
theorem not_retAt_unread_sse (x : BitVec 64) : ¬ RetAt (some (.unread true 64)) (md 0 0 0 0x1000 x) := by
  rintro ⟨ty, hty, h⟩
  cases hty
  rw [show retLocOf (some (.scalar .double)) = .regs [⟨.xmm 0, 0, 8⟩] from by decide] at h
  simp [piecesBytes, regVal, valBytes, leBytes] at h

/-- A `float` result is the low 32 bits of `%xmm0`. -/
theorem retAt_float : RetAt (some (.sse 32 0x3F800000)) (md 0 0 1 0x1000 0xDEADBEEF3F800000) := by
  refine ⟨_, rfl, ?_⟩
  rw [show retLocOf (some (.scalar .float)) = .regs [⟨.xmm 0, 0, 4⟩] from by decide]
  decide

/-- An eight-byte aggregate is no INTEGER scalar: not an argument in
`%rdi`, nor a result in `%rax`, though its bytes are there. -/
theorem not_argsAt_agg8 : ¬ ArgsAt [.agg [1, 0, 0, 0, 0, 0, 0, 0]] (md 1 0 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -⟩; cases htys

theorem not_retAt_agg8 : ¬ RetAt (some (.agg [1, 0, 0, 0, 0, 0, 0, 0])) { regs := { rax := 1 } } := by
  rintro ⟨ty, hty, -⟩; cases hty

/-- An aggregate result has no case. -/
theorem not_retAt_agg : ¬ RetAt (some (.agg [0])) {} := by
  rintro ⟨ty, hty, -⟩; cases hty

/-- An argument the environment did not pass (`AbiVal.unread`) is no
argument of a call out: it has no bytes, so no register holds it. -/
theorem not_argsAt_unread (x : UInt64) : ¬ ArgsAt [.unread false 64] (md x 0 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  obtain ⟨a, ha⟩ : ∃ a, (X86Asm.Call.classify ⟨none, [.scalar (.int .b8 false)], false⟩).args[0]? = some a := ⟨_, rfl⟩
  have hl : a.loc = .regs [⟨.gpr .rdi, 0, 8⟩] := by
    have : ((X86Asm.Call.classify ⟨none, [.scalar (.int .b8 false)], false⟩).args[0]?).map (·.loc) =
        some (.regs [⟨.gpr .rdi, 0, 8⟩]) := by decide
    rw [ha] at this; simpa using this
  have := (h 0 _ a rfl ha).2
  simp [argBytes, hl, piecesBytes, regVal, md, valBytes, leBytes] at this

/-! ## Calls out -/

/-- A context where `f` is at `0x2000` and `[0x3000, 0x3004)` is a static
volatile object. -/
def X : Ctx := { addr := fun s => if s = "f" then some 0x2000 else none, volRanges := [(0x3000, 0x3004)] }

/-- A call out to `f()`, aligned (`%rsp + 8` a multiple of 16), with the
direction flag clear and `%al = 0`. -/
theorem abiMatch_callOut : AbiMatch X (.extCall "f" [] (outWitness (md 0 0 0 0x1008) 0x2000)) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) :=
  ⟨rfl, ⟨_, rfl, by decide, fun i _ _ hv => by simp at hv⟩, ⟨_, rfl, by decide, by decide⟩, rfl, by decide⟩

/-- **A call out's layout witness** is the end of its argument window,
`rsp + 8 + Open.argWindow` (#645, PR B): `0x1008 + 8 + 128`. -/
theorem outWitness_window : outWitness (md 0 0 0 0x1008) 0x2000 = 0x1090 := by decide

/-- A call out whose witness is the end of its return slot (`rsp + 8`, the
free stack's bound, `Open.bound`), not of its argument window, does not
match. -/
theorem not_abiMatch_callOut_slot : ¬ AbiMatch X (.extCall "f" [] 0x1010) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) := by
  rintro ⟨-, -, -, -, -, h⟩; revert h; decide

/-- A misaligned call out does not match. -/
theorem not_abiMatch_misaligned : ¬ AbiMatch X (.extCall "f" [] (outWitness (md 0 0 0 0x1000) 0x2000)) (.callOut 0x2000 (md 0 0 0 0x1000) 0x2000) := by
  rintro ⟨-, -, -, -, h⟩; revert h; decide

/-- A call out with the direction flag set does not match. -/
theorem not_abiMatch_df : ¬ AbiMatch X (.extCall "f" [] (outWitness { md 0 0 0 0x1008 with df := true } 0x2000)) (.callOut 0x2000 { md 0 0 0 0x1008 with df := true } 0x2000) := by
  rintro ⟨-, -, -, h, -⟩; cases h

/-- A call out to another address does not match `f`. -/
theorem not_abiMatch_callOut_addr : ¬ AbiMatch X (.extCall "f" [] (outWitness (md 0 0 0 0x1008) 0x2000)) (.callOut 0x2004 (md 0 0 0 0x1008) 0x2000) := by
  rintro ⟨h, -⟩; cases h

/-- A call out whose arguments are not where the psABI puts them does not
match. -/
theorem not_abiMatch_callOut_args : ¬ AbiMatch X (.extCall "f" [.mk 64 5] (outWitness (md 0 0 0 0x1008) 0x2000)) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) := by
  rintro ⟨-, ⟨tys, htys, -, h⟩, -⟩
  cases htys
  have := (h 0 _ _ rfl rfl).2
  revert this; decide

/-- A call out with eight `long`s, the last two in the stack slots above
the return address, `%rsp + 8` aligned. -/
def eightB : List AbiVal := [.mk 64 5, .mk 64 7, .mk 64 3, .mk 64 4, .mk 64 6, .mk 64 8,
  .mk 64 0x1817161514131211, .mk 64 0x201F1E1D1C1B1A19]

def callMd : MachineData := { stkMd with regs := { stkMd.regs with rsp := 0x1008 } }

theorem abiMatch_callOut_stack : AbiMatch X (.extCall "f" eightB (outWitness callMd 0x1028)) (.callOut 0x2000 callMd 0x1028) := by
  refine ⟨rfl, ⟨_, rfl, by decide, ?_⟩, ⟨_, rfl, by decide, by decide⟩, rfl, by decide⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack8⟩
  | 7, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack9⟩
  | _ + 8, hv, _ => simp [eightB] at hv

/-- ... and not if a spilled argument's byte differs. -/
theorem not_abiMatch_callOut_stack_byte :
    ¬ AbiMatch X (.extCall "f" (eightB.set 7 (.mk 64 0x201F1E1D1C1B1A18)) (outWitness callMd 0x1028)) (.callOut 0x2000 callMd 0x1028) := by
  rintro ⟨-, ⟨tys, htys, -, h⟩, -⟩
  cases htys
  have := (h 7 _ _ rfl rfl).2
  change memBytes stk 0x1018 8 = _ at this
  rw [stack9] at this; revert this; decide

/-- A call out's stack window ends at its own `top`: the seventh `long`,
mapped correctly at `top`, is not an argument. -/
theorem not_abiMatch_callOut_top :
    ¬ AbiMatch X (.extCall "f" ((eightB.take 6) ++ [.mk 64 0x1817161514131211]) (outWitness callMd 0x1010)) (.callOut 0x2000 callMd 0x1010) := by
  rintro ⟨-, ⟨tys, htys, -, h⟩, -⟩
  cases htys
  have := (h 6 _ _ rfl rfl).1
  dsimp only [InWindow] at this; revert this; decide

/-- A call out passing a `double` in `%xmm0` with `%al = 1`. -/
theorem abiMatch_callOut_sse :
    AbiMatch X (.extCall "f" [.sse 64 0x4000000000000000] (outWitness (md 0 0 1 0x1008 0x4000000000000000) 0x2000)) (.callOut 0x2000 (md 0 0 1 0x1008 0x4000000000000000) 0x2000) := by
  refine ⟨rfl, ⟨_, rfl, by decide, ?_⟩, ⟨_, rfl, by decide, by decide⟩, rfl, by decide⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact ⟨trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

/-- A call out, `%rsp + 8` 16-byte aligned, spilling an `int` (its 4
bytes; the slot's padding is not read) then an `__int128` at the next
16-byte-aligned address, `0x1020`. -/
theorem abiMatch_callOut_int_int128 :
    AbiMatch X (.extCall "f" [.mk 64 5, .mk 64 7, .mk 64 3, .mk 64 4, .mk 64 6, .mk 64 8, .mk 32 0x14131211, .mk 128 i128c] (outWitness callMd 0x1030)) (.callOut 0x2000 callMd 0x1030) := by
  refine ⟨rfl, ⟨_, rfl, by decide, ?_⟩, ⟨_, rfl, by decide, by decide⟩, rfl, by decide⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact ⟨trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack4⟩
  | 7, hv, ha =>
    cases hv; cases ha
    exact ⟨by dsimp only [InWindow]; decide, stack16c⟩
  | _ + 8, hv, _ => simp at hv

/-- A call out passing a `double` with `%al = 0` does not match. -/
theorem not_abiMatch_callOut_al :
    ¬ AbiMatch X (.extCall "f" [.sse 64 0] (outWitness (md 0 0 0 0x1008) 0x2000)) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) := by
  rintro ⟨-, -, ⟨tys, htys, h, -⟩, -⟩
  cases htys; revert h; decide

/-- A call in at `fa` with its argument in `%rdi`. -/
theorem abiMatch_callIn : AbiMatch X (.callIn 0x2000 [.mk 64 5] [] 0 (inWitness (md 5 0 0 0x1000))) (.callIn 0x2000 (md 5 0 0 0x1000) 0 0x1008 []) := by
  refine ⟨rfl, rfl, ⟨_, rfl, by decide, ?_⟩, rfl, rfl⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

/-- An entry the environment's contract allows: `rsp = 0x1008`, `rsp + 8`
a multiple of 16, and the return slot `[0x1008, 0x1010)`, below `top =
0x1010`, holding `0x401000`, a candidate foreign return address
(canonical, below `2 ^ 47`; that it is the environment's code depends on
the image, which these tests of the relation alone do not fix). -/
def entryMem : DataMem :=
  fill (fun a => if a = 0x1009 then 0x10 else if a = 0x100A then 0x40 else 0) stk 0x1008 8

def entryMd : MachineData := { callMd with dmem := entryMem }

theorem entry_ra : memBytes entryMem 0x1008 8 = some (valBytes (.mk 64 0x401000)) ∧ 0x401000 < 2 ^ 47 := by
  have hb : ∀ b, X64.byte entryMem b = _ := byte_fill _ _ _ _ (by omega)
  refine ⟨?_, by decide⟩
  rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, hb]
  decide

theorem entry_aligned : (entryMd.regs.rsp.toNat + 8) % 16 = 0 := by decide

theorem entry8 : memBytes entryMem 0x1010 8 = some (valBytes (.mk 64 0x1817161514131211)) := by
  have hb : ∀ b, X64.byte entryMem b = _ := byte_fill _ _ _ _ (by omega)
  rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, hb, byte_stk]
  decide

theorem entry9 : memBytes entryMem 0x1018 8 = some (valBytes (.mk 64 0x201F1E1D1C1B1A19)) := by
  have hb : ∀ b, X64.byte entryMem b = _ := byte_fill _ _ _ _ (by omega)
  rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, hb, byte_stk]
  decide

/-- At such an entry the stack arguments start at `rsp + 8 = 0x1010`:
two spilled `long`s, at `0x1010` and `0x1018`, below `top = 0x1020`. -/
theorem abiMatch_callIn_aligned_stack :
    AbiMatch X (.callIn 0x2000 eightB [] 0 (inWitness entryMd)) (.callIn 0x2000 entryMd 0 0x1020 []) := by
  refine ⟨rfl, rfl, ⟨_, rfl, by decide, ?_⟩, rfl, rfl⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, entry8⟩⟩, entry8⟩
  | 7, hv, ha =>
    cases hv; cases ha
    exact .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, entry9⟩⟩, entry9⟩
  | _ + 8, hv, _ => simp [eightB] at hv

/-- ... and at such an entry. -/
theorem abiMatch_callIn_aligned :
    AbiMatch X (.callIn 0x2000 [.mk 64 5] [] 0 (inWitness entryMd)) (.callIn 0x2000 entryMd 0 0x1010 []) := by
  refine ⟨rfl, rfl, ⟨_, rfl, by decide, ?_⟩, rfl, rfl⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

/-- **A call in's layout witness** is its stack top, the caller's `%rsp`
before the call: the callee's `rsp + 8` (#645, PR B). -/
theorem inWitness_top : inWitness (md 5 0 0 0x1000) = 0x1008 := by decide

/-- A call in whose witness is the callee's `rsp` itself (the return
slot's start), not the caller's `%rsp`, does not match. -/
theorem not_abiMatch_callIn_witness :
    ¬ AbiMatch X (.callIn 0x2000 [.mk 64 5] [] 0 0x1000) (.callIn 0x2000 (md 5 0 0 0x1000) 0 0x1008 []) := by
  rintro ⟨-, -, -, -, h⟩; revert h; decide

/-- A call in whose witness gives another low end of the stack than the
machine's bottom (`X64Event.callIn`'s `lo`, `Image.stackLo`) does not
match, at the same stack top (#645, PR C). -/
theorem not_abiMatch_callIn_lo :
    ¬ AbiMatch X (.callIn 0x2000 [.mk 64 5] [] 0x100 (inWitness (md 5 0 0 0x1000)))
      (.callIn 0x2000 (md 5 0 0 0x1000) 0 0x1008 []) := by
  rintro ⟨-, -, -, h, -⟩; cases h

/-- ... nor with the two low ends the other way round: the source's
below the machine's. -/
theorem not_abiMatch_callIn_lo_below :
    ¬ AbiMatch X (.callIn 0x2000 [.mk 64 5] [] 0 (inWitness (md 5 0 0 0x1000)))
      (.callIn 0x2000 (md 5 0 0 0x1000) 0x100 0x1008 []) := by
  rintro ⟨-, -, -, h, -⟩; cases h

/-- ... and with the machine's bottom it matches. -/
theorem abiMatch_callIn_lo :
    AbiMatch X (.callIn 0x2000 [.mk 64 5] [] 0x100 (inWitness (md 5 0 0 0x1000)))
      (.callIn 0x2000 (md 5 0 0 0x1000) 0x100 0x1008 []) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  exact (abiMatch_callIn).2.2.1

theorem not_abiMatch_callIn_addr : ¬ AbiMatch X (.callIn 0x2000 [] [] 0 (inWitness (md 0 0 0 0x1000))) (.callIn 0x2004 (md 0 0 0 0x1000) 0 0x1008 []) := by
  rintro ⟨h, -⟩; cases h

theorem not_abiMatch_callIn_args : ¬ AbiMatch X (.callIn 0x2000 [.mk 64 5] [] 0 (inWitness (md 0 0 0 0x1000))) (.callIn 0x2000 (md 0 0 0 0x1000) 0 0x1008 []) := by
  rintro ⟨-, -, ⟨tys, htys, -, h⟩, -⟩
  cases htys
  rcases h 0 _ _ rfl rfl with ⟨h, -⟩ | ⟨-, -, h⟩
  · cases h
  · revert h; decide

/-- A return from the environment, or out of our code, has its result in
the psABI's registers. -/
theorem not_abiMatch_extRet : ¬ AbiMatch X (.extRet (some (.mk 64 1)) []) (.extRet { regs := { rdx := 1 } } []) := by
  rintro ⟨-, ty, hty, h⟩
  cases hty
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide] at h
  revert h; decide

theorem not_abiMatch_retOut (sn : C.Snapshot) :
    ¬ AbiMatch X (.retOut (some (.mk 64 1)) sn) (.retOut { regs := { rdx := 1 } }) := by
  rintro ⟨⟨ty, hty, h⟩, -⟩
  cases hty
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide] at h
  revert h; decide

/-- Both returns match a nonzero result in `%rax`. -/
theorem abiMatch_extRet : AbiMatch X (.extRet (some (.mk 64 1)) []) (.extRet { regs := { rax := 1 } } []) := by
  refine ⟨rfl, _, rfl, ?_⟩
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide]
  decide

/-- The machine data of a return of `1` in `%rax`, with no data memory. -/
def dRax1 : MachineData := { regs := { rax := 1 } }

/-- A return to the environment (`retOut`) carries the data memory
(#36's snapshot part): the C event's snapshot is the machine's bytes. -/
theorem abiMatch_retOut : AbiMatch X (.retOut (some (.mk 64 1)) (X64.byte dRax1.dmem)) (.retOut dRax1) := by
  refine ⟨⟨_, rfl, ?_⟩, rfl⟩
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide]
  decide

/-- A snapshot that holds a byte the machine's memory does not is no
match (for the scalar result `1` in `%rax`). -/
theorem not_abiMatch_retOut_snapshot :
    ¬ AbiMatch X (.retOut (some (.mk 64 1)) fun _ => some 0) (.retOut dRax1) := by
  rintro ⟨-, h⟩
  have h0 := congrFun h 0
  revert h0; decide +kernel

/-- A snapshot that differs from the machine's only by a byte at `2 ^ 64`,
past the address space (where `X64.byte` is `none`), is no match: the
whole snapshot is compared, not only its 64-bit addresses. -/
theorem not_abiMatch_retOut_past_space :
    ¬ AbiMatch X (.retOut (some (.mk 64 1)) fun a => if a = 2 ^ 64 then some 0 else X64.byte dRax1.dmem a)
      (.retOut dRax1) := by
  rintro ⟨-, h⟩
  have h0 := congrFun h (2 ^ 64)
  simp [X64.byte] at h0

/-- The machine data of a return of `1` in `%rax`, with `0x5A` at
address 16. -/
def dRax1m : MachineData := { regs := { rax := 1 }, dmem := (∅ : DataMem).insert (16 : BitVec 64) (0x5A : UInt8) }

theorem byte_dRax1m : X64.byte dRax1m.dmem 16 = some 0x5A := by
  simp [X64.byte, dRax1m]

/-- A mapped nonzero byte is in the matching snapshot. -/
theorem abiMatch_retOut_byte :
    AbiMatch X (.retOut (some (.mk 64 1)) (X64.byte dRax1m.dmem)) (.retOut dRax1m) ∧ X64.byte dRax1m.dmem 16 = some 0x5A := by
  refine ⟨⟨⟨_, rfl, ?_⟩, rfl⟩, byte_dRax1m⟩
  rw [show retLocOf (some (.scalar (.int .b8 false))) = .regs [⟨.gpr .rax, 0, 8⟩] from by decide]
  decide

/-- A snapshot with the same addresses mapped and one byte different is
no match. -/
theorem not_abiMatch_retOut_value :
    ¬ AbiMatch X (.retOut (some (.mk 64 1)) fun a => if a = 16 then some 0x5B else X64.byte dRax1m.dmem a)
      (.retOut dRax1m) := by
  rintro ⟨-, h⟩
  have h16 := congrFun h 16
  simp only [ite_true, byte_dRax1m] at h16
  revert h16; decide

/-- A snapshot that leaves a mapped byte out is no match. -/
theorem not_abiMatch_retOut_omits :
    ¬ AbiMatch X (.retOut (some (.mk 64 1)) fun a => if a = 16 then none else X64.byte dRax1m.dmem a)
      (.retOut dRax1m) := by
  rintro ⟨-, h⟩
  have h16 := congrFun h 16
  simp only [ite_true, byte_dRax1m] at h16
  cases h16

/-- A `void` function's return carries the snapshot too: the machine's
memory matches, a wrong byte does not. -/
theorem abiMatch_retOut_void : AbiMatch X (.retOut none (X64.byte dRax1m.dmem)) (.retOut dRax1m) :=
  ⟨trivial, rfl⟩

theorem not_abiMatch_retOut_void_value :
    ¬ AbiMatch X (.retOut none fun a => if a = 16 then some 0x5B else X64.byte dRax1m.dmem a) (.retOut dRax1m) := by
  rintro ⟨-, h⟩
  have h16 := congrFun h 16
  simp only [ite_true, byte_dRax1m] at h16
  revert h16; decide

/-- The environment's operations must be the same. -/
theorem not_abiMatch_callIn_ops :
    ¬ AbiMatch X (.callIn 0x2000 [] [.output 1 0x41] 0 (inWitness (md 0 0 0 0x1000))) (.callIn 0x2000 (md 0 0 0 0x1000) 0 0x1008 [.output 1 0x42]) := by
  rintro ⟨-, h, -⟩; simp at h

theorem not_abiMatch_extRet_ops : ¬ AbiMatch X (.extRet none [.output 1 0x41]) (.extRet {} []) := by
  rintro ⟨h, -⟩; simp at h

theorem not_abiMatch_envStep_ops : ¬ AbiMatch X (.envStep [.output 1 0x41]) (.envStep [.output 2 0x41]) := by
  intro h; simp [AbiMatch] at h

theorem not_abiMatch_exit_status : ¬ AbiMatch X (.exit 3 []) (.exit 4 []) := by
  rintro ⟨h, -⟩; simp at h

theorem not_abiMatch_exit_ops : ¬ AbiMatch X (.exit 3 [.output 1 0x41]) (.exit 3 []) := by
  rintro ⟨-, h⟩; simp at h

theorem not_abiMatch_abort_ops : ¬ AbiMatch X (.abort [.output 1 0x41]) (.abort []) := by
  intro h; simp [AbiMatch] at h

/-- ... and equal nonempty operations match. -/
theorem abiMatch_callIn_ops :
    AbiMatch X (.callIn 0x2000 [] [.output 1 0x41] 0 (inWitness (md 0 0 0 0x1000))) (.callIn 0x2000 (md 0 0 0 0x1000) 0 0x1008 [.output 1 0x41]) :=
  ⟨rfl, rfl, ⟨_, rfl, by decide, fun i _ _ hv => by simp at hv⟩, rfl, rfl⟩

theorem abiMatch_extRet_ops : AbiMatch X (.extRet none [.output 1 0x41]) (.extRet {} [.output 1 0x41]) := ⟨rfl, trivial⟩

/-- The operations are compared in order: a write then a read of a byte
is not the read then the write. -/
theorem not_abiMatch_callIn_ops_order :
    ¬ AbiMatch X (.callIn 0x2000 [] [.write 0x5000 1, .read 0x5000 1] 0 (inWitness (md 0 0 0 0x1000)))
      (.callIn 0x2000 (md 0 0 0 0x1000) 0 0x1008 [.read 0x5000 1, .write 0x5000 1]) := by
  rintro ⟨-, h, -⟩; simp at h

theorem abiMatch_envStep_ops : AbiMatch X (.envStep [.write 0x5000 1]) (.envStep [.write 0x5000 1]) := rfl

theorem abiMatch_exit_ops : AbiMatch X (.exit 3 [.output 1 0x41]) (.exit 3 [.output 1 0x41]) := ⟨rfl, rfl⟩

theorem abiMatch_abort_ops : AbiMatch X (.abort [.output 1 0x41]) (.abort [.output 1 0x41]) := rfl

/-- A call in reads a stack argument from the free stack: the window
ends at the event's `top` ... -/
theorem argsInAt_stack : ArgsInAt eight stkMd 0x1018 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, stack7⟩⟩, stack7⟩
  | 7, hv, ha =>
    cases hv; cases ha
    exact .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, stack8⟩⟩, stack8⟩
  | _ + 8, hv, _ => simp [eight] at hv

theorem abiMatch_callIn_stack : AbiMatch X (.callIn 0x2000 eight [] 0 (inWitness stkMd)) (.callIn 0x2000 stkMd 0 0x1018 []) :=
  ⟨rfl, rfl, argsInAt_stack, rfl, rfl⟩

/-- A call in with bundled operations still has its arguments checked:
a write and a readable seventh `long` (a synthetic event pair testing
the relation alone: `stkMd`'s `rsp` is not an aligned entry) ... -/
theorem abiMatch_callIn_ops_args :
    AbiMatch X (.callIn 0x2000 (eight.take 7) [.write 0x5000 1] 0 (inWitness stkMd)) (.callIn 0x2000 stkMd 0 0x1010 [.write 0x5000 1]) := by
  refine ⟨rfl, rfl, ⟨_, rfl, by decide, ?_⟩, rfl, rfl⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, stack7⟩⟩, stack7⟩
  | _ + 7, hv, _ => simp [eight] at hv

/-- A readable stack argument is checked for its bytes: the seventh
`long`, fully mapped and in the window, with one byte different. -/
theorem not_argsInAt_stack_byte :
    ¬ ArgsInAt (eight.take 6 ++ [.mk 64 0x100F0E0D0C0B0A08]) stkMd 0x1010 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨h, -⟩ | ⟨-, -, h⟩
  · cases h
  · change memBytes stk 0x1008 8 = _ at h
    rw [stack7] at h; revert h; decide

/-- ... including with bundled operations. -/
theorem not_abiMatch_callIn_ops_args :
    ¬ AbiMatch X (.callIn 0x2000 (eight.take 6 ++ [.mk 64 0x100F0E0D0C0B0A08]) [.write 0x5000 1] 0 (inWitness stkMd))
      (.callIn 0x2000 stkMd 0 0x1010 [.write 0x5000 1]) := by
  rintro ⟨-, -, h, -⟩; exact not_argsInAt_stack_byte h

/-- ... so the same mapped bytes do not match when the eighth reaches into
the suspended caller's frame above `top`. -/
theorem not_abiMatch_callIn_stack_top : ¬ AbiMatch X (.callIn 0x2000 eight [] 0 (inWitness stkMd)) (.callIn 0x2000 stkMd 0 0x1014 []) := by
  rintro ⟨-, -, ⟨tys, htys, -, h⟩, -⟩
  cases htys
  rcases h 7 _ _ rfl rfl with ⟨h, -⟩ | ⟨-, ⟨h, -⟩, -⟩
  · cases h
  · dsimp only [InWindow] at h; revert h; decide

/-! ## Arguments the environment did not pass (`AbiVal.unread`) -/

/-- Seven `long`s of which the environment passed six: the seventh's slot,
`[0x1008, 0x1010)`, reaches past the free stack's end `0x100C`. -/
def sevenU : List AbiVal := eight.take 6 ++ [.unread false 64]

/-- ... so the call in is matched with the seventh `unread` ... -/
theorem argsInAt_unread_top : ArgsInAt sevenU stkMd 0x100C := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inl ⟨rfl, fun ⟨h, _⟩ => by dsimp only [InWindow] at h; revert h; decide⟩
  | _ + 7, hv, _ => simp [sevenU, eight] at hv

/-- ... and not with the seventh the mapped bytes there ... -/
theorem not_argsInAt_unread_top_value :
    ¬ ArgsInAt (eight.take 7) stkMd 0x100C := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨h, -⟩ | ⟨-, ⟨h, -⟩, -⟩
  · cases h
  · dsimp only [InWindow] at h; revert h; decide

/-- ... and an `unread` seventh does not match a readable slot. -/
theorem not_argsInAt_unread_readable : ¬ ArgsInAt sevenU stkMd 0x1018 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨-, h⟩ | ⟨h, -⟩
  · exact h ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, stack7⟩⟩
  · cases h

/-- A slot with an unmapped byte is not readable, though it lies in the
free stack: the seventh is `unread` there. -/
theorem argsInAt_unread_hole :
    ArgsInAt (List.replicate 6 (.mk 64 0) ++ [.unread false 64]) { regs := { rsp := 0x1000 }, dmem := hole } 0x1028 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    refine .inl ⟨rfl, fun ⟨_, h⟩ => ?_⟩
    change (memBytes hole 0x1008 8).isSome = true at h
    rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
    simp only [List.mapM_cons, List.mapM_nil, byte_hole] at h
    revert h; decide
  | _ + 7, hv, _ => simp at hv

/-- Seven bytes of the seventh `long`'s slot mapped, its fourth,
`0x100B`, not: a slot with an interior hole is not readable either. -/
def hole2 : DataMem := fill (fun _ => 0) (fill (fun _ => 0) ∅ 0x1008 3) 0x100C 4

theorem byte_hole2 (a : Nat) :
    X64.byte hole2 a = if (0x1008 ≤ a ∧ a < 0x100B) ∨ (0x100C ≤ a ∧ a < 0x1010) then some 0 else none := by
  unfold hole2; rw [byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega)]
  have : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp
  rw [this]
  (repeat' split) <;> first | rfl | (exfalso; omega)

def holeMd : MachineData := { regs := { rsp := 0x1000 }, dmem := hole2 }

theorem not_readable_hole2 : ¬ (memBytes hole2 0x1008 8).isSome := by
  rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_hole2]
  decide

/-- An `unread` argument is never a call out's: not even a seventh one,
on the stack, in a slot that is not mapped (it has no bytes, and an
unmapped slot has none to compare either). -/
theorem not_argsAt_unread_stack :
    ¬ ArgsAt (List.replicate 6 (.mk 64 0) ++ [.unread false 64]) holeMd 0x1028 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  have := (h 6 _ _ rfl rfl).2
  change memBytes hole2 0x1008 8 = _ at this
  exact not_readable_hole2 (by rw [this]; rfl)

theorem argsInAt_unread_hole2 :
    ArgsInAt (List.replicate 6 (.mk 64 0) ++ [.unread false 64]) holeMd 0x1028 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inl ⟨rfl, fun ⟨_, h⟩ => not_readable_hole2 h⟩
  | _ + 7, hv, _ => simp at hv

/-- ... and a passed value does not match it, though the bytes it holds
are zero. -/
theorem not_argsInAt_hole2_value : ¬ ArgsInAt (List.replicate 7 (.mk 64 0)) holeMd 0x1028 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨h, -⟩ | ⟨-, ⟨-, h⟩, -⟩
  · cases h
  · exact not_readable_hole2 h

/-- The ninth `double`, after eight in `%xmm0`–`%xmm7`, in the slot
`[0x1008, 0x1010)` of which only the first four bytes are mapped: an
`unread` `double` there matches, as its slot is eight bytes (classified
as a `float`, its four bytes would be readable). -/
def half : DataMem := fill (fun _ => 0) ∅ 0x1008 4

theorem byte_half (a : Nat) : X64.byte half a = if 0x1008 ≤ a ∧ a < 0x1008 + 4 then some 0 else none := by
  unfold half; rw [byte_fill _ _ _ _ (by omega)]
  have : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp
  rw [this]

theorem argsInAt_unread_double_width :
    ArgsInAt (List.replicate 8 (.sse 64 0) ++ [.unread true 64])
      { regs := { rsp := 0x1000 }, dmem := half,
        zmms := { zmm0 := (0 : BitVec 64).setWidth 512, zmm1 := (0 : BitVec 64).setWidth 512,
                  zmm2 := (0 : BitVec 64).setWidth 512, zmm3 := (0 : BitVec 64).setWidth 512,
                  zmm4 := (0 : BitVec 64).setWidth 512, zmm5 := (0 : BitVec 64).setWidth 512,
                  zmm6 := (0 : BitVec 64).setWidth 512, zmm7 := (0 : BitVec 64).setWidth 512 } } 0x1028 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha | 6, hv, ha | 7, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 8, hv, ha =>
    cases hv; cases ha
    refine .inl ⟨rfl, fun ⟨_, h⟩ => ?_⟩
    change (memBytes half 0x1008 8).isSome = true at h
    rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
    simp only [List.mapM_cons, List.mapM_nil, byte_half] at h
    revert h; decide
  | _ + 9, hv, _ => simp at hv

/-- The ninth `float` in the same slot, with the window ending at its
four value bytes: they are mapped, so it is readable and matches its
value, though the slot is eight bytes ... -/
def halfMd : MachineData :=
  { regs := { rsp := 0x1000 }, dmem := half,
    zmms := { zmm0 := (0 : BitVec 64).setWidth 512, zmm1 := (0 : BitVec 64).setWidth 512,
              zmm2 := (0 : BitVec 64).setWidth 512, zmm3 := (0 : BitVec 64).setWidth 512,
              zmm4 := (0 : BitVec 64).setWidth 512, zmm5 := (0 : BitVec 64).setWidth 512,
              zmm6 := (0 : BitVec 64).setWidth 512, zmm7 := (0 : BitVec 64).setWidth 512 } }

theorem argsInAt_float_half :
    ArgsInAt (List.replicate 9 (.sse 32 0)) halfMd 0x100C := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha | 6, hv, ha | 7, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 8, hv, ha =>
    cases hv; cases ha
    have hb : memBytes half 0x1008 4 = some [0, 0, 0, 0] := by
      rw [memBytes, show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.mapM_cons, List.mapM_nil, byte_half]
      decide
    refine .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, ?_⟩, ?_⟩
    · change (memBytes half 0x1008 4).isSome = true; rw [hb]; rfl
    · change memBytes half 0x1008 4 = _; rw [hb]; decide
  | _ + 9, hv, _ => simp at hv

/-- ... so an `unread` `float` does not match there. -/
theorem not_argsInAt_unread_float_half :
    ¬ ArgsInAt (List.replicate 8 (.sse 32 0) ++ [.unread true 32]) halfMd 0x100C := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 8 _ _ rfl rfl with ⟨-, h⟩ | ⟨h, -⟩
  · refine h ⟨by dsimp only [InWindow]; decide, ?_⟩
    change (memBytes half 0x1008 4).isSome = true
    rw [memBytes, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.mapM_cons, List.mapM_nil, byte_half]
    decide
  · cases h

/-- An `unread` `__int128` with only `%r9` left goes on the stack whole,
in a slot `[0x1008, 0x1018)` that crosses `top = 0x1010` (unreadable
though its first half fits), and the next `long` is still in `%r9` ... -/
theorem argsInAt_unread_int128 :
    ArgsInAt [.mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .unread false 128, .mk 64 9]
      { regs := { rsp := 0x1000, r9 := 9 }, dmem := stk } 0x1010 := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 6, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 5, hv, ha =>
    cases hv; cases ha
    exact .inl ⟨rfl, fun ⟨h, _⟩ => by dsimp only [InWindow] at h; revert h; decide⟩
  | _ + 7, hv, _ => simp at hv

/-- ... where it is checked. -/
theorem not_argsInAt_unread_int128_r9 :
    ¬ ArgsInAt [.mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .mk 64 0, .unread false 128, .mk 64 9]
      { regs := { rsp := 0x1000, r9 := 8 }, dmem := stk } 0x1010 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨h, -⟩ | ⟨-, -, h⟩
  · cases h
  · revert h; decide

/-- The narrow INTEGER widths classify as `unread` too ... -/
theorem abiTy_unread_narrow :
    abiTy (.unread false 8) = some (.scalar (.int .b1 false)) ∧
      abiTy (.unread false 16) = some (.scalar (.int .b2 false)) ∧
      abiTy (.unread false 32) = some (.scalar (.int .b4 false)) := ⟨rfl, rfl, rfl⟩

/-- ... while an unsupported width does not, in either class: INTEGER
24 bits and SSE 128 bits (the supported widths are INTEGER 8, 16, 32,
64 and 128, SSE 32 and 64). -/
theorem abiTy_unread_unsupported : abiTy (.unread false 24) = none ∧ abiTy (.unread true 128) = none :=
  ⟨rfl, rfl⟩

/-- A spilled narrow `unread` argument is placed by its value bytes: with
only the highest four bytes `[0x100C, 0x1010)` of the seventh slot
mapped, which are padding for each of these types, an `unread`
`char`, `short` or `int` there matches ... -/
def pad : DataMem := fill (fun _ => 0) ∅ 0x100C 4

theorem byte_pad (a : Nat) : X64.byte pad a = if 0x100C ≤ a ∧ a < 0x100C + 4 then some 0 else none := by
  unfold pad; rw [byte_fill _ _ _ _ (by omega)]
  have : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp
  rw [this]

theorem not_readable_pad (n : Nat) (hn : 0 < n) : ¬ (memBytes pad 0x1008 n).isSome := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [memBytes, List.range_succ_eq_map, byte_pad]

theorem argsInAt_unread_narrow_pad (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32) :
    ArgsInAt (eight.take 6 ++ [.unread false w]) { stkMd with dmem := pad } 0x1028 := by
  rcases hw with rfl | rfl | rfl <;>
  · refine ⟨_, rfl, by decide, ?_⟩
    intro i v a hv ha
    match i, hv, ha with
    | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
      cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
    | 6, hv, ha =>
      cases hv; cases ha
      exact .inl ⟨rfl, fun ⟨_, h⟩ => not_readable_pad _ (by decide) h⟩
    | _ + 7, hv, _ => simp [eight] at hv

/-- ... while with only the value bytes `[0x1008, 0x100C)` mapped, an
`unread` `int` does not: its four bytes are readable. -/
theorem not_argsInAt_unread_int_half :
    ¬ ArgsInAt (eight.take 6 ++ [.unread false 32]) { stkMd with dmem := half } 0x1028 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨-, h⟩ | ⟨h, -⟩
  · refine h ⟨by dsimp only [InWindow]; decide, ?_⟩
    change (memBytes half 0x1008 4).isSome = true
    rw [memBytes, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.mapM_cons, List.mapM_nil, byte_half]
    decide
  · cases h

/-- An `unread` ninth `float` whose value bytes reach past `top` matches
(classified SSE and spilled, not given `%rdi`). -/
theorem argsInAt_unread_float_top :
    ArgsInAt (List.replicate 8 (.sse 32 0) ++ [.unread true 32]) halfMd 0x100B := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha | 6, hv, ha | 7, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 8, hv, ha =>
    cases hv; cases ha
    exact .inl ⟨rfl, fun ⟨h, _⟩ => by dsimp only [InWindow] at h; revert h; decide⟩
  | _ + 9, hv, _ => simp at hv

/-- An `unread` spill keeps its slot: after an `unread` seventh `long` in
the slot with a hole, the eighth is read from the next slot. -/
def hole3 : DataMem := fill (fun _ => 0x5A) hole2 0x1010 8

theorem argsInAt_after_unread_spill :
    ArgsInAt (List.replicate 6 (.mk 64 0) ++ [.unread false 64, .mk 64 0x5A5A5A5A5A5A5A5A])
      { regs := { rsp := 0x1000 }, dmem := hole3 } 0x1030 := by
  have hb : ∀ b, X64.byte hole3 b = _ := byte_fill _ _ _ _ (by omega)
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    refine .inl ⟨rfl, fun ⟨_, h⟩ => ?_⟩
    change (memBytes hole3 0x1008 8).isSome = true at h
    rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
    simp only [List.mapM_cons, List.mapM_nil, hb, byte_hole2] at h
    revert h; decide
  | 7, hv, ha =>
    cases hv; cases ha
    refine .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, ?_⟩, ?_⟩
    · change (memBytes hole3 0x1010 8).isSome = true
      rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
      simp only [List.mapM_cons, List.mapM_nil, hb]
      decide
    · change memBytes hole3 0x1010 8 = _
      rw [memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
      simp only [List.mapM_cons, List.mapM_nil, hb]
      decide
  | _ + 8, hv, _ => simp at hv

/-- A spilled `char` or `short` is readable when exactly its one or two
value bytes are mapped: the value matches, and `unread` does not. -/
def two7 : DataMem := fill (fun _ => 7) ∅ 0x1008 2

theorem byte_two7 (a : Nat) : X64.byte two7 a = if 0x1008 ≤ a ∧ a < 0x1008 + 2 then some 7 else none := by
  unfold two7; rw [byte_fill _ _ _ _ (by omega)]
  rw [byte_empty]

def one7 : DataMem := fill (fun _ => 7) ∅ 0x1008 1

theorem byte_one7 (a : Nat) : X64.byte one7 a = if 0x1008 ≤ a ∧ a < 0x1008 + 1 then some 7 else none := by
  unfold one7; rw [byte_fill _ _ _ _ (by omega)]
  rw [byte_empty]

theorem argsInAt_char_one :
    ArgsInAt (eight.take 6 ++ [.mk 8 7]) { stkMd with dmem := one7 } 0x1028 := by
  have hb : memBytes one7 0x1008 1 = some [7] := by
    rw [memBytes, show List.range 1 = [0] from rfl]; simp only [List.mapM_cons, List.mapM_nil, byte_one7]; decide
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, hb⟩⟩, hb⟩
  | _ + 7, hv, _ => simp [eight] at hv

theorem not_argsInAt_unread_char_one :
    ¬ ArgsInAt (eight.take 6 ++ [.unread false 8]) { stkMd with dmem := one7 } 0x1028 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨-, h⟩ | ⟨h, -⟩
  · refine h ⟨by dsimp only [InWindow]; decide, ?_⟩
    change (memBytes one7 0x1008 1).isSome = true
    rw [memBytes, show List.range 1 = [0] from rfl]; simp only [List.mapM_cons, List.mapM_nil, byte_one7]; decide
  · cases h

theorem argsInAt_short_two :
    ArgsInAt (eight.take 6 ++ [.mk 16 0x0707]) { stkMd with dmem := two7 } 0x1028 := by
  have hb : memBytes two7 0x1008 2 = some [7, 7] := by
    rw [memBytes, show List.range 2 = [0, 1] from rfl]; simp only [List.mapM_cons, List.mapM_nil, byte_two7]; decide
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inr ⟨rfl, ⟨by dsimp only [InWindow]; decide, Option.isSome_iff_exists.mpr ⟨_, hb⟩⟩, hb⟩
  | _ + 7, hv, _ => simp [eight] at hv

theorem not_argsInAt_unread_short_two :
    ¬ ArgsInAt (eight.take 6 ++ [.unread false 16]) { stkMd with dmem := two7 } 0x1028 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨-, h⟩ | ⟨h, -⟩
  · refine h ⟨by dsimp only [InWindow]; decide, ?_⟩
    change (memBytes two7 0x1008 2).isSome = true
    rw [memBytes, show List.range 2 = [0, 1] from rfl]; simp only [List.mapM_cons, List.mapM_nil, byte_two7]; decide
  · cases h

/-- A call in's argument must classify: an eight-byte aggregate does not,
even with `%rdi` holding its bytes. -/
theorem not_abiMatch_callIn_agg :
    ¬ AbiMatch X (.callIn 0x2000 [.agg [5, 0, 0, 0, 0, 0, 0, 0]] [] 0 (inWitness (md 5 0 0 0x1000))) (.callIn 0x2000 (md 5 0 0 0x1000) 0 0x1008 []) := by
  rintro ⟨-, -, ⟨tys, htys, -⟩, -⟩; cases htys

/-- The arguments after an `unread` one are still checked: seven
INTEGER arguments, the seventh `unread`, then a `double` in `%xmm0`. -/
def afterU (x : BitVec 64) : List AbiVal := eight.take 6 ++ [.unread false 64, .sse 64 x]

def afterMd : MachineData := { stkMd with zmms := { zmm0 := (0x4000000000000000 : BitVec 64).setWidth 512 } }

theorem argsInAt_after_unread : ArgsInAt (afterU 0x4000000000000000) afterMd 0x100C := by
  refine ⟨_, rfl, by decide, ?_⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inl ⟨rfl, fun ⟨h, _⟩ => by dsimp only [InWindow] at h; revert h; decide⟩
  | 7, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | _ + 8, hv, _ => simp [afterU, eight] at hv

theorem not_argsInAt_after_unread : ¬ ArgsInAt (afterU 0x3FF0000000000000) afterMd 0x100C := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 7 _ _ rfl rfl with ⟨h, -⟩ | ⟨-, -, h⟩
  · cases h
  · revert h; decide

/-- A register argument is always readable, so it is never `unread`:
neither an INTEGER one in `%rdi` ... -/
theorem not_argsInAt_unread_reg : ¬ ArgsInAt [.unread false 64] (md 0 0 0 0x1000) 0x1008 := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 0 _ _ rfl rfl with ⟨-, h⟩ | ⟨h, -⟩
  · exact h trivial
  · cases h

/-- ... nor an SSE one in `%xmm0`: its class keeps it out of the INTEGER
registers and the stack. -/
theorem not_argsInAt_unread_sse : ¬ ArgsInAt (eight.take 6 ++ [.unread true 64]) stkMd 0x100C := by
  rintro ⟨tys, htys, -, h⟩
  cases htys
  rcases h 6 _ _ rfl rfl with ⟨-, h⟩ | ⟨h, -⟩
  · exact h trivial
  · cases h

theorem abiMatch_callIn_unread : AbiMatch X (.callIn 0x2000 sevenU [] 0 (inWitness stkMd)) (.callIn 0x2000 stkMd 0 0x100C []) :=
  ⟨rfl, rfl, argsInAt_unread_top, rfl, rfl⟩

/-- ... and at an aligned entry, the return address mapped at `0x1008`
and the geometric stack window ending at `0x1010` (`Open.bound`), where
the seventh slot starts. -/
theorem abiMatch_callIn_unread_aligned : AbiMatch X (.callIn 0x2000 sevenU [] 0 (inWitness entryMd)) (.callIn 0x2000 entryMd 0 0x1010 []) := by
  refine ⟨rfl, rfl, ⟨_, rfl, by decide, ?_⟩, rfl, rfl⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha | 1, hv, ha | 2, hv, ha | 3, hv, ha | 4, hv, ha | 5, hv, ha =>
    cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | 6, hv, ha =>
    cases hv; cases ha
    exact .inl ⟨rfl, fun ⟨h, _⟩ => by dsimp only [InWindow] at h; revert h; decide⟩
  | _ + 7, hv, _ => simp [sevenU, eight] at hv

/-! ## Calls in to a definition the domain does not cover -/

/-- A call in to an uncovered definition matches the machine's call in at
its address with the same operations, whatever its registers hold. -/
theorem abiMatch_callInUncovered :
    AbiMatch X (.callInUncovered 0x2000 [.output 1 0x41]) (.callIn 0x2000 (md 1 2 3 0x1003) 0 0 [.output 1 0x41]) :=
  ⟨rfl, rfl⟩

/-- ... whatever the machine snapshot and stack bound. -/
theorem abiMatch_callInUncovered_any (fa lo top : Nat) (d : MachineData) (ops : List C.EnvOp) :
    AbiMatch X (.callInUncovered fa ops) (.callIn fa d lo top ops) := ⟨rfl, rfl⟩

/-- Against a machine call in, the uncovered case is exactly the address
and the ordered operations. -/
theorem abiMatch_callInUncovered_iff (fa pc lo top : Nat) (d : MachineData) (ops ops' : List C.EnvOp) :
    AbiMatch X (.callInUncovered fa ops) (.callIn pc d lo top ops') ↔ fa = pc ∧ ops = ops' := Iff.rfl

/-- ... including at an aligned entry. -/
theorem abiMatch_callInUncovered_aligned :
    AbiMatch X (.callInUncovered 0x2000 [.output 1 0x41]) (.callIn 0x2000 entryMd 0 0x1010 [.output 1 0x41]) :=
  ⟨rfl, rfl⟩

theorem not_abiMatch_callInUncovered_addr :
    ¬ AbiMatch X (.callInUncovered 0x2000 []) (.callIn 0x2004 (md 0 0 0 0x1000) 0 0x1008 []) := by
  rintro ⟨h, -⟩; cases h

theorem not_abiMatch_callInUncovered_ops :
    ¬ AbiMatch X (.callInUncovered 0x2000 [.output 1 0x41]) (.callIn 0x2000 (md 0 0 0 0x1000) 0 0x1008 [.output 1 0x42]) := by
  rintro ⟨-, h⟩; simp at h

/-- ... compared in order. -/
theorem not_abiMatch_callInUncovered_ops_order :
    ¬ AbiMatch X (.callInUncovered 0x2000 [.write 0x5000 1, .read 0x5000 1])
      (.callIn 0x2000 (md 0 0 0 0x1000) 0 0x1008 [.read 0x5000 1, .write 0x5000 1]) := by
  rintro ⟨-, h⟩; simp at h

/-- ... and no other machine event: neither a return ... -/
theorem not_abiMatch_callInUncovered_retOut : ¬ AbiMatch X (.callInUncovered 0x2000 []) (.retOut {}) := id

/-- ... nor a call out at the same address. -/
theorem not_abiMatch_callInUncovered_callOut :
    ¬ AbiMatch X (.callInUncovered 0x2000 []) (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) := id

/-- Near the top of the stack the window is cut there (`Open.envBound`):
the stack-argument call out `abiMatch_callOut_stack`, whose return slot
ends 24 bytes below the top, has the top as its witness, and the uncut
window's end does not match. -/
theorem outWitness_cut : outWitness callMd 0x1028 = 0x1028 := by decide

/-- The numeric witness paired with the argument-window checks of
`C.SemTestsStackOwn` (`window_ret_breach`, `window_cutoff`): machine data
with `%rsp` `0x7b78`, on a stack whose top is `0x8000`, gives the witness
`0x7c00`, the end of the argument window, not `0x7b80`, the end of the
return slot. -/
theorem outWitness_stackArg_fixture : outWitness (md 0 0 0 0x7b78) 0x8000 = 0x7c00 := by decide

theorem not_abiMatch_callOut_uncut : ¬ AbiMatch X (.extCall "f" eightB 0x1090) (.callOut 0x2000 callMd 0x1028) := by
  rintro ⟨-, -, -, -, -, h⟩; revert h; decide

/-- The closed machine's return from `main` carries no stack pointer: its
`exit` call matches with any witness. -/
theorem abiMatch_mainExit_any (w : Nat) : AbiMatch X (.extCall "exit" [.mk 32 3] w) (.mainExit 3) := ⟨rfl, rfl⟩

/-- The closed model's return from `main` is `exit(status)`. -/
theorem abiMatch_mainExit : AbiMatch X (.extCall "exit" [.mk 32 3] 0) (.mainExit 3) := ⟨rfl, rfl⟩

theorem not_abiMatch_mainExit_status : ¬ AbiMatch X (.extCall "exit" [.mk 32 3] 0) (.mainExit 4) := by
  rintro ⟨-, h⟩; simp at h

theorem not_abiMatch_mainExit_name : ¬ AbiMatch X (.extCall "f" [.mk 32 3] 0) (.mainExit 3) := by
  rintro ⟨h, -⟩; simp at h

/-! ## Volatile accesses -/

/-- A write of 4 bytes to the static volatile object is the source's
volatile write of that value. -/
theorem accsMatch_vol : AccsMatch X false [.write 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] :=
  .vol .nil rfl (by decide) (by decide)

/-- ... and not of another value. -/
theorem not_accsMatch_vol_value : ¬ AccsMatch X false [.write 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 2)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol _ _ _ hb => revert hb; decide

/-- An access matched by no source event must not touch the static
volatile object ... -/
theorem not_accsMatch_unmatched_vol : ¬ AccsMatch X false [.read 0x3002 1 (some [0])] [] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor straddle its start ... -/
theorem not_accsMatch_unmatched_straddle : ¬ AccsMatch X false [.read 0x2fff 2 (some [0, 0])] [] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... and a read is not a volatile write ... -/
theorem not_accsMatch_kind : ¬ AccsMatch X false [.read 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor has fewer bytes than the value's width ... -/
theorem not_accsMatch_vol_width : ¬ AccsMatch X false [.write 0x3000 1 (some [1])] [.vol true 0x3000 (.mk 9 0x101)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol _ _ hw _ => revert hw; decide

/-- ... and its declared width, not its byte list's length, is checked:
a two-byte write whose one byte is the value's. -/
theorem not_accsMatch_vol_width_decl : ¬ AccsMatch X false [.write 0x3000 2 (some [1])] [.vol true 0x3000 (.mk 8 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol _ _ hw _ => revert hw; decide

/-- An extra access to the static volatile object after the matched one
does not match. -/
theorem not_accsMatch_extra_vol :
    ¬ AccsMatch X false [.write 0x3000 4 (some [1, 0, 0, 0]), .read 0x3000 4 (some [0, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol h _ _ _ =>
    cases h with
    | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- A source access the machine does not make does not match. -/
theorem not_accsMatch_missing_vol :
    ¬ AccsMatch X false [.read 0x3000 4 (some [1, 0, 0, 0])] [.vol false 0x3000 (.mk 32 1), .vol true 0x3000 (.mk 32 2)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol h _ _ _ => cases h

/-- An empty access is no volatile event of an `unread` value of width 0,
though their byte lists agree (both empty): the `isUnread` premise
excludes the event, as only a call in's arguments may be `unread`. -/
theorem not_accsMatch_vol_unread : ¬ AccsMatch X false [.read 0x3000 0 (some [])] [.vol false 0x3000 (.unread false 0)] := by
  intro h
  cases h with
  | skip _ h => cases h
  | vol _ hu _ _ => cases hu

/-- An empty access touches nothing. -/
theorem accsMatch_empty : AccsMatch X false [.read 0x3002 0 (some [])] [] := by
  refine .skip ?_ .nil
  rintro ⟨r, -, -, h, -⟩
  revert h; decide

/-- ... but may touch anything else. -/
theorem accsMatch_unmatched_other : AccsMatch X false [.read 0x3004 1 (some [0])] [] := by
  refine .skip ?_ .nil
  rintro ⟨r, hr, -, -, h1, h2⟩
  simp [X] at hr; subst hr; simp [Access.addr] at h1 h2

/-- ... including the byte just below it: an access ending at the range's
start touches nothing ... -/
theorem accsMatch_unmatched_below : AccsMatch X false [.read 0x2fff 1 (some [0])] [] := by
  refine .skip ?_ .nil
  rintro ⟨r, hr, -, -, h1, h2⟩
  simp [X] at hr; subst hr; simp [Access.addr, Access.width] at h1 h2

/-- ... so it does not end its block with `forbidden`. -/
theorem not_accsMatch_forbidden_below : ¬ AccsMatch X false [.read 0x2fff 1 (some [0])] [.forbidden] := by
  intro h
  cases h with
  | skip _ h => cases h
  | forbidden ht =>
    obtain ⟨r, hr, -, -, h1, h2⟩ := ht
    simp [X] at hr; subst hr; simp [Access.addr, Access.width] at h1 h2

/-- A block of two volatile events is one instruction's read and write,
in order. -/
theorem evMatch_rmw :
    EvMatch X (.mem false [.read 0x3000 4 (some [1, 0, 0, 0]), .write 0x3000 4 (some [2, 0, 0, 0])])
      [.vol false 0x3000 (.mk 32 1), .vol true 0x3000 (.mk 32 2)] :=
  .mem (.vol (.vol .nil rfl (by decide) (by decide)) rfl (by decide) (by decide))

/-- ... and not in the other order ... -/
theorem not_evMatch_rmw_reordered :
    ¬ EvMatch X (.mem false [.read 0x3000 4 (some [1, 0, 0, 0]), .write 0x3000 4 (some [2, 0, 0, 0])])
      [.vol true 0x3000 (.mk 32 2), .vol false 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | mem h =>
    cases h with
    | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
    | xchg hx => cases hx

/-- ... nor at another address. -/
theorem not_evMatch_vol_addr :
    ¬ EvMatch X (.mem false [.write 0x3000 4 (some [1, 0, 0, 0])]) [.vol true 0x3004 (.mk 32 1)] := by
  intro h
  cases h with
  | one h => exact (h : False).elim
  | mem h =>
    cases h with
    | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- A machine event other than an access is one C event it matches. -/
theorem evMatch_callOut : EvMatch X (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) [.extCall "f" [] (outWitness (md 0 0 0 0x1008) 0x2000)] :=
  .one abiMatch_callOut

theorem not_evMatch_callOut_addr : ¬ EvMatch X (.callOut 0x2004 (md 0 0 0 0x1008) 0x2000) [.extCall "f" [] (outWitness (md 0 0 0 0x1008) 0x2000)] := by
  intro h
  cases h with
  | one h => exact not_abiMatch_callOut_addr h

/-- With no static volatile ranges (today's compiled units), every
ordinary access performs no event. -/
def X0 : Ctx := { X with volRanges := [] }

theorem evMatch_no_ranges :
    EvMatch X0 (.mem false [.read 0x3000 4 (some [1, 0, 0, 0]), .write 0x3000 4 (some [2, 0, 0, 0])]) [] :=
  .mem (.skip (by rintro ⟨r, hr, -⟩; cases hr) (.skip (by rintro ⟨r, hr, -⟩; cases hr) .nil))

/-- A volatile read outside the static volatile ranges (of an automatic
volatile object) is a volatile event. -/
theorem evMatch_vol_read_outside :
    EvMatch X (.mem false [.read 0x4000 4 (some [1, 0, 0, 0])]) [.vol false 0x4000 (.mk 32 1)] :=
  .mem (.vol .nil rfl (by decide) (by decide))

/-- One instruction may make an ordinary access, then a volatile one
outside the static volatile ranges (to an automatic volatile object). -/
theorem evMatch_skip_then_vol :
    EvMatch X (.mem false [.read 0x5000 1 (some [7]), .write 0x4000 4 (some [1, 0, 0, 0])]) [.vol true 0x4000 (.mk 32 1)] := by
  refine .mem (.skip ?_ (.vol .nil rfl (by decide) (by decide)))
  rintro ⟨r, hr, -, -, h1, h2⟩
  simp [X] at hr; subst hr; simp [Access.addr] at h1 h2

/-- An instruction's ordinary accesses are no C event; an observable
machine event is never none. -/
theorem evMatch_ordinary : EvMatch X (.mem false [.read 0x5000 1 (some [7])]) [] := by
  refine .mem (.skip ?_ .nil)
  rintro ⟨r, hr, -, -, h1, h2⟩
  simp [X] at hr; subst hr; simp [Access.addr] at h1 h2

theorem not_evMatch_callOut_empty : ¬ EvMatch X (.callOut 0x2000 (md 0 0 0 0x1008) 0x2000) [] := by
  intro h; cases h

/-! ## The domain -/

open LeanCFrontend.Ast in
/-- `int printf(const char *, ...)`. -/
def printfTy : LeanCFrontend.Ast.FunType :=
  .mk (.ofType (.int .int)) [.ofType (.pointer (.ofType (.int .char)))] true true

/-- A variadic call out is covered, and a call in through the same type is
not. -/
theorem sigCovered_printf_out : SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] #[] printfTy = true := by decide
theorem not_sigCovered_printf_in : SigCovered .inbound LeanCFrontend.Target.x86_64_linux #[] #[] printfTy = false := by decide

open LeanCFrontend.Ast in
/-- `int f(long double)` and `struct s f(void)` are not covered. -/
theorem not_sigCovered_longDouble :
    SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] #[]
      (.mk (.ofType (.int .int)) [.ofType (.float .longDouble)] false true) = false := by decide

open LeanCFrontend.Ast in
theorem not_sigCovered_struct_ret :
    SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] #[] (.mk (.ofType (.composite 0)) [] false true) = false := by
  decide

/-- The composites of a program declaring `__va_list_tag`. -/
def vaCs : Array LeanCFrontend.Ast.Composite :=
  #[{ tag := some "__va_list_tag", isUnion := false, members := #[], size := 24, align := 8, complete := true,
      hasFlexibleArray := false, packed := false }]

open LeanCFrontend.Ast in
/-- `void vf(va_list)`: a call out may pass a `va_list`, a call in may not. -/
def vfTy : FunType := .mk (.ofType .void) [.ofType (.pointer (.ofType (.composite 0)))] false true

/-- A program's own `struct __va_list_tag` (composite 1) is an ordinary
structure: a call in may take a pointer to it. -/
def ownCs : Array LeanCFrontend.Ast.Composite :=
  vaCs.push
    { tag := some "__va_list_tag", isUnion := false, members := #[], size := 4, align := 4, complete := true,
      hasFlexibleArray := false, packed := false }

open LeanCFrontend.Ast in
def ownTy : FunType := .mk (.ofType .void) [.ofType (.pointer (.ofType (.composite 1)))] false true

theorem sigCovered_own_tag_in : SigCovered .inbound LeanCFrontend.Target.x86_64_linux ownCs #[] ownTy = true := by decide
theorem not_sigCovered_builtin_in : SigCovered .inbound LeanCFrontend.Target.x86_64_linux ownCs #[] vfTy = false := by decide

theorem sigCovered_vaList_out : SigCovered .outbound LeanCFrontend.Target.x86_64_linux vaCs #[] vfTy = true := by decide
theorem not_sigCovered_vaList_in : SigCovered .inbound LeanCFrontend.Target.x86_64_linux vaCs #[] vfTy = false := by decide

open LeanCFrontend.Ast in
/-- A type without a prototype lists no parameters: a call in to such a
definition (`int f(ap) va_list ap; ...`) is not covered, nor is a call
out through such a declaration (`int f();`, which may pass a structure). -/
def knrTy : FunType := .mk (.ofType (.int .int)) [] false false

theorem not_sigCovered_knr_in : SigCovered .inbound LeanCFrontend.Target.x86_64_linux #[] #[] knrTy = false := by decide
theorem not_sigCovered_knr_out : SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] #[] knrTy = false := by decide

open LeanCFrontend.Ast in
/-- A bit-field width type is no parameter type of the slice. -/
theorem not_sigCovered_bits :
    SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] #[]
      (.mk (.ofType .void) [.ofType (.int (.bits false 40))] false true) = false := by decide

open LeanCFrontend.Ast in
/-- `double f(float)` is covered, both ways. -/
def fdTy : FunType := .mk (.ofType (.float .double)) [.ofType (.float .float)] false true

theorem sigCovered_float_out : SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] #[] fdTy = true := by decide
theorem sigCovered_float_in : SigCovered .inbound LeanCFrontend.Target.x86_64_linux #[] #[] fdTy = true := by decide

/-- An enum table: a complete `enum E` compatible with `int`, and an
incomplete one. -/
def es : Array LeanCFrontend.Ast.EnumInfo :=
  #[{ tag := some "E", compatible := .int, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true },
    { tag := some "P", compatible := .uint, fixedUnderlying := false, enumerators := #[], complete := false }]

open LeanCFrontend.Ast in
/-- `enum E get(void)` is covered, as its compatible integer type; an
incomplete enumeration is not. -/
theorem sigCovered_enum : SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] es
    (.mk (.ofType (.enum 0)) [] false true) = true := by decide

open LeanCFrontend.Ast in
theorem not_sigCovered_enum_incomplete : SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] es
    (.mk (.ofType (.enum 1)) [] false true) = false := by decide

open LeanCFrontend.Ast in
/-- `int cb(_Atomic int)` is covered, as its non-atomic type. -/
theorem sigCovered_atomic : SigCovered .inbound LeanCFrontend.Target.x86_64_linux #[] #[]
    (.mk (.ofType (.int .int)) [.ofType (.atomic (.int .int) 4 4)] false true) = true := by decide

open LeanCFrontend.Ast in
/-- `void cb(_Atomic enum E)`: a call out may pass an enumeration; a
definition binding one is not covered (`not_defCovered_enum_param`). -/
def enumParamTy : FunType := .mk (.ofType .void) [.ofType (.atomic (.enum 0) 4 4)] false true

theorem sigCovered_enum_param_out : SigCovered .outbound LeanCFrontend.Target.x86_64_linux #[] es enumParamTy = true := by
  decide


open LeanCFrontend.Ast in
/-- An atomic `va_list` pointer parameter is a `va_list` parameter too. -/
def atomicVfTy : FunType :=
  .mk (.ofType .void) [.ofType (.atomic (.pointer (.ofType (.composite 0))) 8 8)] false true

theorem sigCovered_atomic_vaList_out : SigCovered .outbound LeanCFrontend.Target.x86_64_linux vaCs #[] atomicVfTy = true := by
  decide
theorem not_sigCovered_atomic_vaList_in :
    SigCovered .inbound LeanCFrontend.Target.x86_64_linux vaCs #[] atomicVfTy = false := by decide

open LeanCFrontend.Ast in
/-- `long double` is excluded as a type, not only by its format: on the
target where it is binary64, it is still no scalar of the slice. -/
theorem not_sigCovered_longDouble64 :
    SigCovered .outbound LeanCFrontend.Target.x86_64_linux_ldbl64 #[] #[]
      (.mk (.ofType (.int .int)) [.ofType (.float .longDouble)] false true) = false := by decide

open LeanCFrontend.Ast in
/-- A parameter as the body binds it: declared with `t`, passed as `t`. -/
def param (t : CType) : Param :=
  let v : LocalVar := { (default : LocalVar) with name := "p", type := .ofType t, align := 4 }
  { (default : Param) with var := v, incoming := .ofType t }

open LeanCFrontend.Ast in
/-- A hand-built definition, not C (C17 6.7.6.3p4 requires a defined
function's parameter type to be complete): the type records `int`, as
`int cb(int);` would, and the body binds an `enum P`, `P` incomplete,
so a call in is not covered; with an `int` body it is. -/
def cbTy : FunType := .mk (.ofType (.int .int)) [.ofType (.int .int)] false true

open LeanCFrontend.Ast in
theorem not_defCovered_enum_body :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es cbTy { (default : FunctionBody) with params := #[param (.enum 1)] } =
      false := by decide

open LeanCFrontend.Ast in
theorem defCovered_int_body :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es cbTy { (default : FunctionBody) with params := #[param (.int .int)] } =
      true := by decide

open LeanCFrontend.Ast in
theorem not_defCovered_vaList_body :
    DefCovered LeanCFrontend.Target.x86_64_linux vaCs es cbTy
      { (default : FunctionBody) with params := #[param (.pointer (.ofType (.composite 0)))] } = false := by decide

open LeanCFrontend.Ast in
/-- A covered body does not cover a variadic type. -/
theorem not_defCovered_variadic :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es printfTy
      { (default : FunctionBody) with params := #[param (.pointer (.ofType (.int .char)))] } = false := by decide

open LeanCFrontend.Ast in
/-- `int cb(int);` then `int cb(x) int x; { ... }`: a K&R definition, its
parameter passed as its promoted type, is covered. -/
theorem defCovered_knr_body :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es cbTy
      { (default : FunctionBody) with params := #[param (.int .int)], knr := true } = true := by decide

open LeanCFrontend.Ast in
/-- A definition binding an `_Atomic enum E` parameter is not covered. -/
theorem not_defCovered_enum_param :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es enumParamTy
      { (default : FunctionBody) with params := #[param (.atomic (.enum 0) 4 4)] } = false := by decide

open LeanCFrontend.Ast in
/-- `int cb(enum E);` then `int cb(int x) { ... }` (`E` compatible with
the parameter's type): the type keeps the enumeration, but the body binds
an integer, so a call in is covered. -/
theorem defCovered_enum_type_int_body :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es (.mk (.ofType (.int .int)) [.ofType (.enum 0)] false true)
      { (default : FunctionBody) with params := #[param (.int .int)] } = true := by decide

open LeanCFrontend.Ast in
/-- An empty-list definition `int cb() { ... }` binds nothing: covered,
with or without a prototype. -/
theorem defCovered_empty_list :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es (.mk (.ofType (.int .int)) [] false false) default = true := by
  decide

open LeanCFrontend.Ast in
/-- A definition binding a structure, or returning one the table does
not hold (`#[]`), is not covered (a complete structure of more than 16
bytes returned satisfies `DefCovered`'s result check, `retInMem`; its
parameter and variadicity checks still apply). -/
theorem not_defCovered_struct_param :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es (.mk (.ofType .void) [.ofType (.composite 0)] false true)
      { (default : FunctionBody) with params := #[param (.composite 0)] } = false := by decide

open LeanCFrontend.Ast in
theorem not_defCovered_struct_ret :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es (.mk (.ofType (.composite 0)) [] false true) default = false := by
  decide

open LeanCFrontend.Ast in
/-- A K&R `float` parameter, passed as a `double`. -/
def knrFloat : Param := { param (.float .float) with incoming := .ofType (.float .double) }

open LeanCFrontend.Ast in
/-- `int cb(x) float x; { ... }` with no prototype: the caller passes a
`double`, which the body binds as a `float`; covered. -/
theorem defCovered_knr_float :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es (.mk (.ofType (.int .int)) [] false false)
      { (default : FunctionBody) with knr := true, params := #[knrFloat] } = true := by decide

open LeanCFrontend.Ast in
/-- `float cb(x) _Atomic float x; { ... }`: the pinned frontend records
`_Atomic float` as the passed type, not `double`, so it is not covered. -/
theorem not_defCovered_knr_atomic :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es (.mk (.ofType (.float .float)) [] false false)
      { (default : FunctionBody) with knr := true, params := #[param (.atomic (.float .float) 4 4)] } = false := by
  decide

open LeanCFrontend.Ast in
/-- `int cb(x) _Atomic int x; { ... }`: the promotions leave `_Atomic int`
alone, so it is covered. -/
theorem defCovered_knr_atomic_int :
    DefCovered LeanCFrontend.Target.x86_64_linux #[] es (.mk (.ofType (.int .int)) [] false false)
      { (default : FunctionBody) with knr := true, params := #[param (.atomic (.int .int) 4 4)] } = true := by
  decide

open LeanCFrontend.Ast in
/-- A definition binding an atomic `va_list` pointer is not covered. -/
theorem not_defCovered_atomic_vaList_body :
    DefCovered LeanCFrontend.Target.x86_64_linux vaCs es cbTy
      { (default : FunctionBody) with params := #[param (.atomic (.pointer (.ofType (.composite 0))) 8 8)] } = false := by
  decide

/-- An empty volatile range touches nothing. -/
def Xe : Ctx := { addr := fun _ => none, volRanges := [(0x3001, 0x3001)] }

theorem accsMatch_empty_range : AccsMatch Xe false [.read 0x3000 2 (some [0, 0])] [] := by
  refine .skip ?_ .nil
  rintro ⟨r, hr, h, -⟩
  simp [Xe] at hr; subst hr; revert h; decide

/-! ## Accesses whose bytes are not determined, `forbidden` and `xchg` -/

/-- A volatile event needs the access's bytes: a write whose bytes are
not determined performs none. -/
theorem not_accsMatch_vol_none : ¬ AccsMatch X false [.write 0x3000 4 none] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol _ _ _ hb => cases hb

/-- Whether an access touches a range is decided by its address and
width, not its bytes: an unmatched access of undetermined bytes to the
static volatile object does not match the empty block ... -/
theorem not_accsMatch_unmatched_none : ¬ AccsMatch X false [.read 0x3002 1 none] [] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor does one of two bytes from below the range, which overlaps
it by its declared width (a write granted before a fault) ... -/
theorem not_accsMatch_straddle_none : ¬ AccsMatch X false [.write 0x2fff 2 none] [] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

theorem accsMatch_forbidden_straddle_none : AccsMatch X false [.write 0x2fff 2 none] [.forbidden] :=
  .forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... whatever its bytes: a payload shorter than the width. -/
theorem touches_short_payload : Touches X.volRanges (.write 0x2fff 2 (some [0])) :=
  ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- A volatile read's bytes must be determined (a read of a byte that an
earlier write of an instruction that then faults wrote has none; a read
of bytes no earlier write touched stays determined, `lift_fault_other`). -/
theorem not_accsMatch_vol_read_none : ¬ AccsMatch X false [.read 0x3000 4 none] [.vol false 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol _ _ _ hb => cases hb

/-- An unmatched access of undetermined bytes outside the volatile range
does match the empty block. -/
theorem accsMatch_skip_none : AccsMatch X false [.write 0x3004 4 none] [] := by
  refine .skip ?_ .nil
  rintro ⟨r, hr, -, -, h1, h2⟩
  simp [X] at hr; subst hr; simp [Access.addr] at h1 h2

/-- An unmatched access to the static volatile object ends its block
with `forbidden` ... -/
theorem accsMatch_forbidden : AccsMatch X false [.read 0x3002 1 none] [.forbidden] :=
  .forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... as does an unmatched write to it ... -/
theorem evMatch_forbidden_write : EvMatch X (.mem false [.write 0x3000 4 (some [1, 0, 0, 0])]) [.forbidden] :=
  .mem (.forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩)

/-- ... and one that starts below it and reaches into it. -/
theorem evMatch_forbidden_straddle : EvMatch X (.mem false [.read 0x2fff 2 (some [0, 0])]) [.forbidden] :=
  .mem (.forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩)

/-- ... after an ordinary access skipped before it (a `movsb` from
ordinary memory into the object, with no source event) ... -/
theorem accsMatch_forbidden_skip :
    AccsMatch X false [.read 0x1000 1 (some [0]), .write 0x3000 1 (some [0])] [.forbidden] := by
  refine .skip ?_ (.forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩)
  rintro ⟨r, hr, -, -, h1, h2⟩
  simp [X] at hr; subst hr; simp [Access.addr, Access.width] at h1 h2

/-- ... with the tag set, whatever accesses touching the range follow
the cut ... -/
theorem accsMatch_forbidden_xchg :
    AccsMatch X true [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])] [.forbidden] :=
  .forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- An access to the second of two volatile ranges ends its block too,
and cannot be skipped. -/
def X2 : Ctx := { X with volRanges := [(0x3000, 0x3004), (0x4000, 0x4004)] }

theorem accsMatch_forbidden_second : AccsMatch X2 false [.read 0x4001 1 none] [.forbidden] :=
  .forbidden ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide, by decide, by decide, by decide⟩

theorem not_accsMatch_second_skip : ¬ AccsMatch X2 false [.read 0x4001 1 (some [0])] [] := by
  intro h
  cases h with
  | skip ht _ =>
    exact ht ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide, by decide, by decide, by decide⟩

/-- ... after the matched accesses before it ... -/
theorem accsMatch_forbidden_after :
    AccsMatch X false [.write 0x3000 4 (some [1, 0, 0, 0]), .read 0x3000 4 none] [.vol true 0x3000 (.mk 32 1), .forbidden] :=
  .vol (.forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩) rfl (by decide) (by decide)

/-- ... whatever its bytes, and whatever accesses follow it in the
instruction. -/
theorem accsMatch_forbidden_determined :
    AccsMatch X false [.write 0x3000 4 (some [1, 0, 0, 0]), .read 0x3000 4 (some [1, 0, 0, 0]), .read 0x3004 1 (some [0])]
      [.vol true 0x3000 (.mk 32 1), .forbidden] :=
  .vol (.forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩) rfl (by decide) (by decide)

/-- ... but not an access that touches no static volatile object. -/
theorem not_accsMatch_forbidden_other : ¬ AccsMatch X false [.read 0x3004 1 none] [.forbidden] := by
  intro h
  cases h with
  | skip _ h => cases h
  | forbidden ht =>
    obtain ⟨r, hr, -, -, h1, h2⟩ := ht
    simp [X] at hr; subst hr; simp [Access.addr] at h1 h2

/-- `forbidden` ends the block: nothing follows it. -/
theorem not_accsMatch_forbidden_more :
    ¬ AccsMatch X false [.read 0x3002 1 none, .write 0x3000 4 (some [1, 0, 0, 0])]
      [.forbidden, .vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- An `xchg`'s read and write of the object are one volatile write, of
the bytes written, whatever it read ... -/
theorem accsMatch_xchg :
    AccsMatch X true [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] :=
  .xchg rfl .nil rfl (by decide) (by decide)

/-- ... and with a determined old value other than the new one ... -/
theorem accsMatch_xchg_old :
    AccsMatch X true [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] :=
  .xchg rfl .nil rfl (by decide) (by decide)

/-- An `xchg` that touches no volatile range may perform no event: both
accesses may be skipped, tag or not, so it can match `[]` (it can also
match a volatile write there, of an automatic object) ... -/
theorem accsMatch_xchg_skip :
    AccsMatch X true [.read 0x4000 4 none, .write 0x4000 4 (some [1, 0, 0, 0])] [] := by
  refine .skip ?_ (.skip ?_ .nil) <;>
  · rintro ⟨r, hr, -, -, h1, h2⟩
    simp [X] at hr; subst hr; simp [Access.addr] at h1 h2

/-- A tagged access list matches the ordinary volatile events too: the
tag permits the joint match, it does not replace the ordinary one ... -/
theorem accsMatch_xchg_vol :
    AccsMatch X true [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 (some [1, 0, 0, 0])]
      [.vol false 0x3000 (.mk 32 7), .vol true 0x3000 (.mk 32 1)] :=
  .vol (.vol .nil rfl (by decide) (by decide)) rfl (by decide) (by decide)

/-- A tagged read alone (its write refused, read-only memory) is no
volatile write, even with the bytes of the value. -/
theorem not_accsMatch_xchg_no_write :
    ¬ AccsMatch X true [.read 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- The joint match is followed by the rest of the accesses: after the
pair, a read touching the range ends the block ... -/
theorem accsMatch_xchg_rest :
    AccsMatch X true [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0]), .read 0x3000 4 none]
      [.vol true 0x3000 (.mk 32 1), .forbidden] :=
  .xchg rfl (.forbidden ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩) rfl
    (by decide) (by decide)

/-- ... and is not dropped. -/
theorem not_accsMatch_xchg_rest :
    ¬ AccsMatch X true [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0]), .read 0x3000 4 none]
      [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | xchg _ h =>
    cases h with
    | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... but an `xchg` does not match one volatile write when the write's
bytes are not determined ... -/
theorem not_accsMatch_xchg_none :
    ¬ AccsMatch X true [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 none] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor of two spans of one width at different addresses ... -/
theorem not_accsMatch_xchg_start :
    ¬ AccsMatch X true [.read 0x3000 2 none, .write 0x3002 2 (some [1, 0])] [.vol true 0x3002 (.mk 16 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor at another address than the event's ... -/
theorem not_accsMatch_xchg_addr :
    ¬ AccsMatch X true [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3004 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor a write and then a read ... -/
theorem not_accsMatch_xchg_write_read :
    ¬ AccsMatch X true [.write 0x3000 4 (some [1, 0, 0, 0]), .read 0x3000 4 none] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol h _ _ _ =>
    cases h with
    | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-! ### Volatile read-modify-write events (`AccsMatch.rmw`, A5-1c)

A volatile atomic exchange, read-modify-write or compare-exchange is one
source event, `volRMW addr old new` (`C.AtomicVolStep`): one
instruction's read and then write of one span match it, of the bytes of
the old value and of the new, with or without the `xchg` tag (`lock
xadd`, a `lock`ed instruction, `lock cmpxchg`). -/

/-- A locked read-modify-write (`lock xadd`: no `xchg` tag) reading 7 and
writing 8 is one `volRMW 7 8` ... -/
theorem accsMatch_rmw :
    AccsMatch X false [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 (some [8, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] :=
  .rmw .nil rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- ... and so is an `xchg`'s (the tag allows the joint write match, it
does not stop this one) ... -/
theorem accsMatch_rmw_xchg :
    AccsMatch X true [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 (some [1, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 1)] :=
  .rmw .nil rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- ... and a failed `lock cmpxchg`, which writes back the bytes it read,
is the failed compare-exchange's `volRMW` with the value read as both. -/
theorem accsMatch_rmw_casFail :
    AccsMatch X false [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 (some [7, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 7)] :=
  .rmw .nil rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- A separate load is one instruction with one access: it matches no
`volRMW`, so a load and a store, two instructions, do not make one ... -/
theorem not_accsMatch_rmw_load :
    ¬ AccsMatch X false [.read 0x3000 4 (some [7, 0, 0, 0])] [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor does the store alone ... -/
theorem not_accsMatch_rmw_store :
    ¬ AccsMatch X false [.write 0x3000 4 (some [8, 0, 0, 0])] [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... and the read's bytes must be the old value's ... -/
theorem not_accsMatch_rmw_old :
    ¬ AccsMatch X false [.read 0x3000 4 (some [6, 0, 0, 0]), .write 0x3000 4 (some [8, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | rmw _ _ _ _ _ h₁ _ => exact absurd h₁ (by decide)

/-- ... and the write's the new value's ... -/
theorem not_accsMatch_rmw_new :
    ¬ AccsMatch X false [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 (some [9, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | rmw _ _ _ _ _ _ h₂ => exact absurd h₂ (by decide)

/-- ... with the bytes determined. -/
theorem not_accsMatch_rmw_none :
    ¬ AccsMatch X false [.read 0x3000 4 none, .write 0x3000 4 (some [8, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | rmw _ _ _ _ _ h₁ _ => cases h₁

/-- The read and the write must be of one address: a read at 0x3000 and
a write at 0x3004 are no `volRMW` ... -/
theorem not_accsMatch_rmw_addr :
    ¬ AccsMatch X false [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3004 4 (some [8, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... of one width: a 4-byte read and a 2-byte write are none ... -/
theorem not_accsMatch_rmw_width :
    ¬ AccsMatch X false [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 2 (some [8, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... and the read first: a write then a read is none. -/
theorem not_accsMatch_rmw_order :
    ¬ AccsMatch X false [.write 0x3000 4 (some [8, 0, 0, 0]), .read 0x3000 4 (some [7, 0, 0, 0])]
      [.volRMW 0x3000 (.mk 32 7) (.mk 32 8)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- The same tagless pair also matches two plain events (`v += 1` of a
non-atomic volatile object), by the existing `vol` rule: which one the
pair matches is the source trace's (`accsMatch_rmw` for one `volRMW`). -/
theorem accsMatch_rmw_two_events :
    AccsMatch X false [.read 0x3000 4 (some [7, 0, 0, 0]), .write 0x3000 4 (some [8, 0, 0, 0])]
      [.vol false 0x3000 (.mk 32 7), .vol true 0x3000 (.mk 32 8)] :=
  .vol (.vol .nil rfl (by decide) (by decide)) rfl (by decide) (by decide)

/-- The machine event's tag decides it: the same accesses are one
volatile write for an `xchg` ... -/
theorem evMatch_xchg :
    EvMatch X (.mem true [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])]) [.vol true 0x3000 (.mk 32 1)] :=
  .mem accsMatch_xchg

/-- ... and not that one volatile write for another instruction (with
this context they still match `[.forbidden]`, the first access touching
the volatile range). -/
theorem not_evMatch_xchg_plain :
    ¬ EvMatch X (.mem false [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])]) [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | one h => exact (h : False).elim
  | mem h =>
    cases h with
    | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
    | xchg hx => cases hx

/-- ... but no other instruction's ... -/
theorem not_accsMatch_xchg_plain :
    ¬ AccsMatch X false [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | xchg hx => cases hx

/-- ... nor of two different spans ... -/
theorem not_accsMatch_xchg_span :
    ¬ AccsMatch X true [.read 0x3000 2 none, .write 0x3000 4 (some [1, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-- ... nor of other bytes than the value's. -/
theorem not_accsMatch_xchg_value :
    ¬ AccsMatch X true [.read 0x3000 4 none, .write 0x3000 4 (some [2, 0, 0, 0])] [.vol true 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | xchg _ _ _ _ hb => revert hb; decide

/-- ... nor of fewer bytes than the value's width ... -/
theorem not_accsMatch_xchg_width :
    ¬ AccsMatch X true [.read 0x3000 1 none, .write 0x3000 1 (some [1])] [.vol true 0x3000 (.mk 9 0x101)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | xchg _ _ _ hw _ => revert hw; decide

/-- ... checking the spans' declared width, not the byte list's length. -/
theorem not_accsMatch_xchg_width_decl :
    ¬ AccsMatch X true [.read 0x3000 2 none, .write 0x3000 2 (some [1])] [.vol true 0x3000 (.mk 8 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | xchg _ _ _ hw _ => revert hw; decide

/-- ... nor a write of an `unread` value, which an empty `xchg` would
otherwise match. -/
theorem not_accsMatch_xchg_unread :
    ¬ AccsMatch X true [.read 0x3000 0 none, .write 0x3000 0 (some [])] [.vol true 0x3000 (.unread false 0)] := by
  intro h
  cases h with
  | skip _ h =>
    cases h with
    | skip _ h => cases h
    | vol _ hu => cases hu
  | xchg _ _ hu => cases hu

/-- An `xchg` whose write touches the volatile range does not match a
block of just a volatile read (outside `volRanges` its write could be
skipped; with both events it matches, `accsMatch_xchg_vol`). -/
theorem not_accsMatch_xchg_read :
    ¬ AccsMatch X true [.read 0x3000 4 (some [1, 0, 0, 0]), .write 0x3000 4 (some [1, 0, 0, 0])]
      [.vol false 0x3000 (.mk 32 1)] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
  | vol h _ _ _ =>
    cases h with
    | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩

/-! ## The bytes of a step's accesses (`liftAccesses`) -/

/-- The accesses of the tests: a read and a write of `[0x1000, 0x1001)`. -/
def rd : VerifiedCC.Target.DataAccess := .read ⟨⟨0x1000, by decide⟩, ⟨0x1001, by decide⟩⟩
def wr : VerifiedCC.Target.DataAccess := .write ⟨⟨0x1000, by decide⟩, ⟨0x1001, by decide⟩⟩

/-- The memory after a write of `0xAA` to `0x1000`. -/
def stkW : DataMem := fill (fun _ => 0xAA) stk 0x1000 1

theorem byte_stkW_1000 : X64.byte stkW 0x1000 = some 0xAA := by
  unfold stkW; rw [byte_fill _ _ _ _ (by omega)]; rfl

theorem byte_stk_1000 : X64.byte stk 0x1000 = some 1 := by rw [byte_stk]; rfl

/-- A read then a write: the read sees the memory before the step, the
write stores the byte after it. -/
theorem lift_read_write :
    liftAccesses stk (some stkW) [rd, wr] = [.read 0x1000 1 (some [1]), .write 0x1000 1 (some [0xAA])] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd, wr, DataAccess.span, byte_stk_1000, byte_stkW_1000]

/-- A write then a read of the same byte (as in a forward `rep movsb`,
the direction flag clear, of two bytes or more from `a` to `a + 1`):
the read sees the byte the write stored. -/
theorem lift_write_read :
    liftAccesses stk (some stkW) [wr, rd] = [.write 0x1000 1 (some [0xAA]), .read 0x1000 1 (some [0xAA])] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd, wr, DataAccess.span, byte_stkW_1000]

/-- A step that faults after a write: the write's bytes, and those of a
read of what it wrote, are not determined; a read before it still sees
the memory. -/
theorem lift_fault :
    liftAccesses stk none [rd, wr, rd] =
      [.read 0x1000 1 (some [1]), .write 0x1000 1 none, .read 0x1000 1 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd, wr, DataAccess.span, byte_stk_1000]

/-- A step that writes a byte twice: neither write's bytes are determined. -/
theorem lift_twice :
    liftAccesses stk (some stkW) [wr, wr] = [.write 0x1000 1 none, .write 0x1000 1 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, wr, DataAccess.span]

/-- A two-byte read between writes of its two bytes: each byte is decided
on its own, so it sees the first byte as the earlier write stored it and
the second as it was before the step, in address order. -/
def rd2 : DataAccess := .read ⟨⟨0x1000, by decide⟩, ⟨0x1002, by decide⟩⟩
def wr1 : DataAccess := .write ⟨⟨0x1001, by decide⟩, ⟨0x1002, by decide⟩⟩

def stkW2 : DataMem := fill (fun _ => 0xBB) (fill (fun _ => 0xAA) stk 0x1000 1) 0x1001 1

theorem byte_stkW2_1000 : X64.byte stkW2 0x1000 = some 0xAA := by
  unfold stkW2; rw [byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega)]; rfl

theorem byte_stkW2_1001 : X64.byte stkW2 0x1001 = some 0xBB := by
  unfold stkW2; rw [byte_fill _ _ _ _ (by omega)]; rfl

theorem byte_stk_1001 : X64.byte stk 0x1001 = some 2 := by rw [byte_stk]; rfl

theorem lift_bytes_apart :
    liftAccesses stk (some stkW2) [wr, rd2, wr1] =
      [.write 0x1000 1 (some [0xAA]), .read 0x1000 2 (some [0xAA, 2]), .write 0x1001 1 (some [0xBB])] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd2, wr, wr1, DataAccess.span,
    List.range_succ, byte_stkW2_1000, byte_stk_1001, byte_stkW2_1001]

/-- Reads around two writes of one byte: the read before them sees the
memory before the step; the reads after either are not determined. -/
theorem lift_reads_twice :
    liftAccesses stk (some stkW) [rd, wr, rd, wr, rd] =
      [.read 0x1000 1 (some [1]), .write 0x1000 1 none, .read 0x1000 1 none, .write 0x1000 1 none,
        .read 0x1000 1 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd, wr, DataAccess.span, byte_stk_1000]

/-- A two-byte read after two writes of its first byte: its second byte
is determined (mapped and untouched), its first is not, so the read's
bytes are not, and it keeps its width. -/
theorem lift_read_part :
    liftAccesses stk (some stkW) [wr, wr, rd2] =
      [.write 0x1000 1 none, .write 0x1000 1 none, .read 0x1000 2 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd2, wr, DataAccess.span,
    List.range_succ, byte_stk_1001]

/-- Undetermined bytes stay local: after writes of `[0x1000, 0x1002)`
and `[0x1001, 0x1002)`, a read of `0x1000` sees the byte stored once and
a read of `0x1001`, written twice, is not determined. -/
def wr2 : DataAccess := .write ⟨⟨0x1000, by decide⟩, ⟨0x1002, by decide⟩⟩
def rd1 : DataAccess := .read ⟨⟨0x1001, by decide⟩, ⟨0x1002, by decide⟩⟩

theorem lift_local :
    liftAccesses stk (some stkW2) [wr2, wr1, rd, rd1] =
      [.write 0x1000 2 none, .write 0x1001 1 none, .read 0x1000 1 (some [0xAA]), .read 0x1001 1 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, wr2, wr1, rd, rd1, DataAccess.span,
    List.range_succ, byte_stkW2_1000]

/-- A two-byte write stored once: its bytes in address order. -/
theorem lift_write2 : liftAccesses stk (some stkW2) [wr2] = [.write 0x1000 2 (some [0xAA, 0xBB])] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, wr2, DataAccess.span,
    List.range_succ, byte_stkW2_1000, byte_stkW2_1001]

/-- Each byte is looked up in the memory its rule selects: a byte mapped
only before the step is seen by a read before any write, but neither
stored nor seen after a write ... -/
theorem lift_mapped_before :
    liftAccesses stk (some ∅) [rd, wr, rd] = [.read 0x1000 1 (some [1]), .write 0x1000 1 none, .read 0x1000 1 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd, wr, DataAccess.span, byte_stk_1000, byte_empty]

/-- ... and a byte mapped only after it is stored, and seen after the
write, but not before it. -/
theorem lift_mapped_after :
    liftAccesses ∅ (some stkW) [rd, wr, rd] =
      [.read 0x1000 1 none, .write 0x1000 1 (some [0xAA]), .read 0x1000 1 (some [0xAA])] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rd, wr, DataAccess.span, byte_stkW_1000, byte_empty]

/-- A step that faults after a write of `0x1000`: a read of another byte
still sees the memory before the step. -/
theorem lift_fault_other :
    liftAccesses stk none [wr, rd1] = [.write 0x1000 1 none, .read 0x1001 1 (some [2])] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, wr, rd1, DataAccess.span, byte_stk_1001]

/-- A two-byte access whose second byte is unmapped: a read of
`[0x102F, 0x1031)` with nothing written, where the memory maps
`0x102F` but not `0x1030` ... -/
def rdEnd : DataAccess := .read ⟨⟨0x102F, by decide⟩, ⟨0x1031, by decide⟩⟩
def wrEnd : DataAccess := .write ⟨⟨0x102F, by decide⟩, ⟨0x1031, by decide⟩⟩

theorem lift_read_unmapped : liftAccesses stk (some stk) [rdEnd] = [.read 0x102F 2 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, rdEnd, DataAccess.span,
    List.range_succ, byte_stk]

/-- ... and a write of it, with the same hole in the memory after. -/
theorem lift_write_unmapped : liftAccesses stk (some stk) [wrEnd] = [.write 0x102F 2 none] := by
  simp [liftAccesses, liftFrom, liftAccess, accByte, writesAt, wrEnd, DataAccess.span,
    List.range_succ, byte_stk]

/-- A call out's witness is the bound of the stack bytes the environment
may change while the call is pending: `Open.envBound` of the control
stack that `Open.Step.callOut` pushes, for the event's machine data and
the end of the stack it carries. -/
theorem outWitness_envBound (I : VerifiedCC.Target.Open.Image) (d : MachineData)
    (ra : BitVec 64) (dest : VerifiedCC.Target.Open.Dest) (ctl : List VerifiedCC.Target.Open.Ctl) :
    VerifiedCC.Target.Open.envBound I (.ext (VerifiedCC.Target.X64.Saved.of d.regs) ra dest :: ctl) =
      outWitness d I.base.top := rfl

end VerifiedCC.Target.AbiTests
