/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsR1
import VerifiedCC.C.SemTestsFloat
import VerifiedCC.C.SemTestsR3
import VerifiedCC.C.VolChecks
import VerifiedCC.IR.Instr.LoadV

/-!
# Semantics tests of floating compound assignment and `++`/`--`

Definitions-only tests of `Red.fcompound` and `Red.fincDec`
(docs/C-SEMANTICS.md, *Floating compound assignment and `++`/`--`*),
like the earlier `SemTests*.lean`, whose fixtures they reuse. The object
is block 0 of `dObj`: 8 zero bytes, aligned to 8, so it reads as the
`double` `+0.0` or the `int` `0`. `SemTestsFltCompoundFrontend` checks
the frontend's nodes for the same expressions.

* steps: `fcompound_double_add` (`d += 1.5`), `fcompound_int_trunc`
  (`i += 1.5` is `1`: computed in `double`, truncated back),
  `fcompound_float_narrow` (`f += 1e300` is `+∞`, F.3),
  `fcompound_float_rounds` (`f += 16777217.0` rounds back to `float`),
  `fcompound_div` (`d = 1.0; d /= 0.0` is `+∞`), `fincDec_post`, `fincDec_pre_dec`,
  `fincDec_float`;
* undefined behaviour: `fcompound_int_range_ub` (`i += 3e9`, 6.3.1.4p1),
  `fcompound_int_inf_ub`, `fcompound_read_conflict_ub` (but
  `fcompound_after_call_ok`: a write a call settled does not conflict),
  `fcompound_clash_ub`, `fincDec_clash_ub`;
* the slice: `fcompound_inSlice`, `fincDec_inSlice` (so that no step is
  undefined), `fcompound_bool_step` (`_Bool b = 0; b += 0.5` stores `1`),
  and the nodes outside it: `fcompound_back_out`, `fcompound_tc_out`,
  `fcompound_rem_out`,
  `fcompound_volatile_out`, and a volatile node has no step
  (`fcompound_volatile_stuck`); `fcompound_int128_inSlice` (an
  `__int128` left operand, whose conversions the small constructs added);
* the kind decides the format: `fcompound_kind_mismatch`;
* rounding at the edges of `++`/`--`: `fincDec_edges`, `fincDec_dblMax`;
  a signalling NaN: `fincDec_snan`;
* the input conversion rounds: `fcompound_input_rounds`
  (`16777217` to `float`), the right operand is not narrowed early
  (`fcompound_no_early_narrow`), and the object is updated
  (`fcompound_int_trunc` reads it back);
* undefined choices: `fcompound_snan_ub` (`RedUB.fcompoundBack`: a sum
  that may be a NaN), `fcompound_back_out_no_ub` (not outside the slice),
  `fcompound_bool_back_total` (not when every result converts back),
  `fcompound_placement_ub` (`RedUB.placed`: a sum out of range for some
  placements; `memOf` objects hold given bytes).
* stores to qualified floating objects (#870): `const_double_store` (a
  declared-`const` `double` is read-only; a `double` is writable through
  any view).
-/

namespace VerifiedCC.C.SemTestsFltCompound

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

/-! ### Fixtures -/

def dQT : QualType := .mk (.float .double) {} none
def fQT : QualType := .mk (.float .float) {} none
def bQT : QualType := .mk (.int .bool) {} none
def i128QT : QualType := .mk (.int .int128) {} none
def vdQT : QualType := .mk (.float .double) { volatile := true } none

/-- The object designated, of type `q`. -/
def lvx (q : QualType) : Ast.Expr := .mk (.var (.local "x")) q .lvalue default
/-- The right operand, of type `q` (only its type matters). -/
def rvy (q : QualType) : Ast.Expr := .mk (.var (.local "y")) q .rvalue default

/-- `x op= y` with `x` of type `lq`, computed in `ct` by kind `k`. -/
def caN (o : ArithOp) (k : ArithKind) (lq ct : QualType) (tc : ConvKind := .usualArith)
    (fc : ConvKind := .assign) : ExprNode :=
  .compoundAssign o k (lvx lq) (rvy ct) ct tc fc false

/-- `++x`, `x++`, `--x`, `x--` on `x` of type `q`, in kind `k`. -/
def idN (pre inc : Bool) (k : ArithKind) (q : QualType) : ExprNode := .incDec pre inc (lvx q) k q false

/-- A determinate read at a chunk that is not a character one, as a
`Mem.LoadV` (`Mem.LoadV.other`: no byte is picked). -/
theorem ldv {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val} (hc : ∀ s, c ≠ .int 1 s)
    (h : Mem.Load m c al p b off m' v) (hm : ∀ bs, v ≠ .mixed bs := by simp [fltOfBytes]) : Mem.LoadV m c al p b off m' v :=
  Mem.LoadV.ofNonChar h hc hm

/-- 8 zero bytes, aligned to 8: `+0.0` as a `double`, `0` as an `int`. -/
def dObj : Mem := mem1 (blk0 (fixTy (.mk (.float .double) {} none)) 8 8 (.object true) .unit none false)

def onePt5d : BitVec 64 := 0x3FF8000000000000   -- 1.5
def three9 : BitVec 64 := 0x41E65A0BC0000000    -- 3e9
def negOne64' : BitVec 64 := 0xBFF0000000000000 -- -1.0
def one64 : BitVec 64 := 0x3FF0000000000000     -- 1.0
def oneF : BitVec 32 := 0x3F800000              -- 1.0f

theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

theorem exposeInts_det {m m' : Mem} : ∀ {l : List (BitVec 8)}, Mem.ExposeFrags m (l.map .int) m' → m' = m
  | [], h => by cases h; rfl
  | _ :: _, h => by
    cases h with
    | other _ h => exact exposeInts_det h

theorem intBytes_ints (m : Mem) : ∀ l : List (BitVec 8), Mem.intBytes m (l.map .int) = some l
  | [] => rfl
  | b :: l => by
    have := intBytes_ints m l
    simp only [Mem.intBytes, List.map_cons, List.mapM_cons] at this ⊢
    rw [this]; rfl

theorem noConflict_nil (f : Footprint) : NoConflict [f, []] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- A compound assignment whose right operand touched nothing passes its
conflict check. -/
theorem compoundNC_nil (f : Footprint) (t : Touch) : CompoundNoConflict f t [] :=
  ⟨noConflict_nil f, by rintro ⟨x, -, y, hy, -⟩; simp at hy⟩

theorem al8 : Mem.Aligned dObj (.blk 0 0 .whole) 8 := aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)
theorem al4 : Mem.Aligned dObj (.blk 0 0 .whole) 4 := aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4)

/-- The `double` read of the object: `+0.0`, the memory unchanged. -/
theorem load_d : dObj.Load (.flt .f64) 8 (.blk 0 0 .whole) 0 0 dObj (.f64 0) :=
  .mk (.blk rfl rfl rfl (by decide) al8) rfl (.flt (ints := [0, 0, 0, 0, 0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0, 0, 0, 0, 0]) rfl)

/-- The `int` read: `0`. -/
theorem load_i : dObj.Load (.int 4 true) 4 (.blk 0 0 .whole) 0 0 dObj (.int 0) :=
  .mk (.blk rfl rfl rfl (by decide) al4) rfl (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)

/-- Every `int` read of the object is that one. -/
theorem load_i_det {al b off m₁ x} (h : dObj.LoadV (.int 4 true) al (.blk 0 0 .whole) b off m₁ x) :
    b = 0 ∧ off = 0 ∧ m₁ = dObj ∧ x = .int 0 := by
  cases h with
  | wide _ _ _ hp _ =>
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨_, _, hu⟩ := hex
      simp only [dObj, mem1] at hb
      split at hb
      · cases hb; cases hu
      · cases hb
  | other _ h =>
  cases h with
  | mk hr hb hd =>
    cases hr with
    | blk hb₀ =>
      simp only [dObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      have e : Mem.getBytes (blk0 (fixTy (.mk (.float .double) {} none)) 8 8 (.object true) .unit none false) 0 (Chunk.int 4 true).size =
          ([0, 0, 0, 0] : List (BitVec 8)).map .int := rfl
      rw [e] at hd
      cases hd with
      | int he hi =>
        have := exposeInts_det he; subst this
        rw [intBytes_ints] at hi; cases hi
        exact ⟨rfl, rfl, rfl, rfl⟩
      | indet _ _ he hi =>
        have := exposeInts_det he; subst this
        rw [intBytes_ints] at hi; cases hi

/-- Every `double` read of the object is `+0.0`. -/
theorem load_d_det {al b off m₁ x} (h : dObj.LoadV (.flt .f64) al (.blk 0 0 .whole) b off m₁ x) :
    b = 0 ∧ off = 0 ∧ m₁ = dObj ∧ x = .f64 0 := by
  cases h with
  | wide _ _ _ hp _ =>
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨_, _, hu⟩ := hex
      simp only [dObj, mem1] at hb
      split at hb
      · cases hb; cases hu
      · cases hb
  | other _ h =>
  cases h with
  | mk hr hb hd =>
    cases hr with
    | blk hb₀ =>
      simp only [dObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      have e : Mem.getBytes (blk0 (fixTy (.mk (.float .double) {} none)) 8 8 (.object true) .unit none false) 0 (Chunk.flt .f64).size =
          ([0, 0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int := rfl
      rw [e] at hd
      cases hd with
      | flt he hi =>
        have := exposeInts_det he; subst this
        rw [intBytes_ints] at hi; cases hi
        exact ⟨rfl, rfl, rfl, rfl⟩
      | indet _ _ he hi =>
        have := exposeInts_det he; subst this
        rw [intBytes_ints] at hi; cases hi

theorem store_d (v : BitVec 64) : ∃ m', dObj.Store (.flt .f64) 8 (.blk 0 0 .whole) (.f64 v) 0 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide) al8) rfl (by writable_bytes) rfl⟩

theorem store_i (v : Int) : ∃ m', dObj.Store (.int 4 true) 4 (.blk 0 0 .whole) (.int v) 0 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide) al4) rfl (by writable_bytes) rfl⟩

theorem store_f (v : BitVec 32) : ∃ m', dObj.Store (.flt .f32) 4 (.blk 0 0 .whole) (.f32 v) 0 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide) al4) rfl (by writable_bytes) rfl⟩

theorem noClash (c : Nat) : ¬ WriteClash ([] ++ []) ⟨true, 0, 0, c, false, false, false, .plain⟩ := by
  rintro ⟨x, hx, -⟩; cases hx

theorem noClash' (c : Nat) : ¬ WriteClash [] ⟨true, 0, 0, c, false, false, false, .plain⟩ := by
  rintro ⟨x, hx, -⟩; cases hx

/-! ### Steps -/

/-- `d += 1.5` with `d` at `+0.0`: the value, and the stored value, is
`1.5` (6.5.16.2p3). -/
theorem fcompound_double_add :
    ∃ m', Red ctxA (.op (caN .add .double dQT dQT) dQT [.loc (.blk 0 0 .whole) [], .val (.f64 onePt5d) []]) dObj
      (.val (.f64 onePt5d) ([] ++ [] ++ [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' := by
  obtain ⟨m', hs⟩ := store_d onePt5d
  exact ⟨m', .fcompound (a := .f64 0) (z := .f64 onePt5d) rfl rfl (compoundNC_nil _ _) (ldv (by simp) load_d)
    (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _))) rfl (.f64 rfl (by decide +kernel))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _))) hs (noClash _)⟩

/-- `d += f(d = 0.0)` with `f` returning `1.5` (C17 6.5.2.2p10,
6.5.16.2p3): the argument's write comes before the call, and the
compound assignment after it, so the read does not conflict with the
write that the call settled (`CompoundNoConflict`); it stores `1.5`. -/
theorem fcompound_after_call_ok :
    ∃ m', Red ctxA (.op (caN .add .double dQT dQT) dQT [.loc (.blk 0 0 .whole) [], .val (.f64 onePt5d) [⟨true, 0, 0, 8, true, true, false, .plain⟩]])
      dObj (.val (.f64 onePt5d) ([] ++ [⟨true, 0, 0, 8, true, true, false, .plain⟩] ++
        [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' := by
  obtain ⟨m', hs⟩ := store_d onePt5d
  exact ⟨m', .fcompound (a := .f64 0) (z := .f64 onePt5d) rfl rfl
    ⟨by rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all,
      by unfold Conflict Touch.Same; decide⟩ (ldv (by simp) load_d)
    (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _))) rfl (.f64 rfl (by decide +kernel))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _))) hs
    (by unfold WriteClash Touch.Same; decide)⟩

/-- `i += 1.5` with `i` at `0`: computed in `double` (`0.0 + 1.5`), then
converted back to `int` by truncation (6.3.1.4p1): the value is `1`, and
the object then holds `1`. -/
theorem fcompound_int_trunc :
    ∃ m', Red ctxA (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 onePt5d) []]) dObj
      (.val (.int 1) ([] ++ [] ++ [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩])) m' ∧
      ∃ m'', m'.Load (.int 4 true) 4 (.blk 0 0 .whole) 0 0 m'' (.int 1) := by
  refine ⟨_, .fcompound (a := .f64 0) (z := .f64 onePt5d) rfl rfl (compoundNC_nil _ _) (ldv (by simp) load_i)
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) al4) rfl (by writable_bytes) rfl) (noClash _), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4))) rfl
    (.int (ints := [1, 0, 0, 0]) (exposeInts _ [1, 0, 0, 0]) rfl)⟩

def ucQT : QualType := .mk (.int .uchar) {} none
/-- A never-written `unsigned char`, not `register`-like (block 0). -/
def ucBlk : Block := blk0 (fixTy ucQT) 1 1 (.object true) .unit none false .undef
def ucObj : Mem := mem1 ucBlk

/-- **`c += 1.5` on a never-written `unsigned char c` steps from the
picked byte** (`Red.fcompound` reads by `Mem.LoadV`): picked as 0,
`0.0 + 1.5` converts back to 1 (C17 6.3.1.4p1), stored: `c`'s byte is 1
after it. -/
theorem fcompound_pick_ok :
    ∃ fp m', Red ctxA (.op (caN .add .double ucQT dQT) ucQT [.loc (.blk 0 0 .whole) [], .val (.f64 onePt5d) []]) ucObj
      (.val (.int 1) fp) m' ∧ (m'.blocks 0).map (·.contents 0) = some (.int 1) := by
  refine ⟨_, _, .fcompound (c := .int 1 false) (al := 1) (b := 0) (off := 0) (x := .int 0) (a := .f64 0) (z := .f64 onePt5d)
    rfl rfl (compoundNC_nil _ _)
    (.char (.pick (x := 0) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl rfl))
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))
    (.mk (blk := Mem.setBytes ucBlk 0 [.int 0]) (.blk (blk := Mem.setBytes ucBlk 0 [.int 0]) (by simp [Mem.update]) rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) (by simp [Mem.update]) (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide), ?_⟩
  simp [Mem.update, Mem.commit, Mem.setBytes, ucObj, mem1, ucBlk, blk0]
  decide

/-- A `float` read of the object: `+0.0f`. -/
theorem load_f : dObj.Load (.flt .f32) 4 (.blk 0 0 .whole) 0 0 dObj (.f32 0) :=
  .mk (.blk rfl rfl rfl (by decide) al4) rfl (.flt (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)

def e300d : BitVec 64 := 0x7E37E43C8800759C     -- 1e300
def inf32' : BitVec 32 := 0x7F800000
def two24p1 : BitVec 64 := 0x4170000010000000   -- 16777217.0
def two24f : BitVec 32 := 0x4B800000            -- 16777216.0f

/-- `f += 1e300` with `f` a `float` at `+0.0f`: computed in `double`
(`1e300`), then narrowed to `float`, which overflows to `+∞` (F.3:
not undefined, unlike the integer case). -/
theorem fcompound_float_narrow :
    ∃ m', Red ctxA (.op (caN .add .double fQT dQT) fQT [.loc (.blk 0 0 .whole) [], .val (.f64 e300d) []]) dObj
      (.val (.f32 inf32') ([] ++ [] ++ [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩])) m' := by
  obtain ⟨m', hs⟩ := store_f inf32'
  exact ⟨m', .fcompound (a := .f64 0) (z := .f64 e300d) rfl rfl (compoundNC_nil _ _) (ldv (by simp) load_f)
    (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f32f64 (by decide +kernel))) rfl (.f64 rfl (by decide +kernel))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f32 (by decide +kernel))) hs (noClash _)⟩

/-- `f += 16777217.0` with `f` a `float` at `+0.0f`: the `double` sum
`16777217.0` is exact, and the conversion back rounds it to the nearest
`float`, the even `16777216.0f` (6.3.1.5p1, F.3). -/
theorem fcompound_float_rounds :
    ∃ m', Red ctxA (.op (caN .add .double fQT dQT) fQT [.loc (.blk 0 0 .whole) [], .val (.f64 two24p1) []]) dObj
      (.val (.f32 two24f) ([] ++ [] ++ [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩])) m' := by
  obtain ⟨m', hs⟩ := store_f two24f
  exact ⟨m', .fcompound (a := .f64 0) (z := .f64 two24p1) rfl rfl (compoundNC_nil _ _) (ldv (by simp) load_f)
    (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f32f64 (by decide +kernel))) rfl (.f64 rfl (by decide +kernel))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f32 (by decide +kernel))) hs (noClash _)⟩

/-- `d++` with `d` at `+0.0`: the value is the old value, `+0.0`, and
the object then holds `1.0` (6.5.2.4p2). -/
theorem fincDec_post :
    ∃ m', Red ctxA (.op (idN false true .double dQT) dQT [.loc (.blk 0 0 .whole) []]) dObj
      (.val (.f64 0) ([] ++ [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' ∧
      ∃ m'', m'.Load (.flt .f64) 8 (.blk 0 0 .whole) 0 0 m'' (.f64 one64) := by
  refine ⟨_, .fincDec (r := .f64 one64) rfl rfl rfl (ldv (by simp) load_d) (.f64 rfl (by decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) al8) rfl (by writable_bytes) rfl) (noClash' _), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
    (.flt (ints := [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]) (exposeInts _ [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]) rfl)⟩

/-- `--d` with `d` at `+0.0`: the value is the new value, `-1.0`. -/
theorem fincDec_pre_dec :
    ∃ m', Red ctxA (.op (idN true false .double dQT) dQT [.loc (.blk 0 0 .whole) []]) dObj
      (.val (.f64 negOne64') ([] ++ [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' := by
  obtain ⟨m', hs⟩ := store_d negOne64'
  exact ⟨m', .fincDec (r := .f64 negOne64') rfl rfl rfl (ldv (by simp) load_d) (.f64 rfl (by decide +kernel)) hs (noClash' _)⟩

/-- `++f` on a `float` at `+0.0f`: `1.0f`, in binary32. -/
theorem fincDec_float :
    ∃ m', Red ctxA (.op (idN true true .float fQT) fQT [.loc (.blk 0 0 .whole) []]) dObj
      (.val (.f32 oneF) ([] ++ [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩])) m' := by
  obtain ⟨m', hs⟩ := store_f oneF
  exact ⟨m', .fincDec (r := .f32 oneF) rfl rfl rfl (ldv (by simp) load_f) (.f32 rfl (by decide +kernel)) hs (noClash' _)⟩

/-! ### The slice -/

theorem int64_int : IsInt64 T #[] (.int .int) := by show T.intWidth .int ≤ 64; decide
theorem flt_dbl : IsFlt T (.float .double) := by unfold IsFlt; decide

theorem conv_int_dbl : ConvInSlice T #[] .usualArith (.int .int) (.float .double) :=
  .inr (.inl ⟨.inl rfl, int64_int, flt_dbl⟩)

theorem conv_dbl_int : ConvInSlice T #[] .assign (.float .double) (.int .int) :=
  .inr (.inr (.inl ⟨.inl rfl, flt_dbl, int64_int, by decide⟩))

theorem conv_dbl_dbl (k : ConvKind) (hk : k = .usualArith ∨ k = .assign) :
    ConvInSlice T #[] k (.float .double) (.float .double) := by
  rcases hk with rfl | rfl
  · exact .inr (.inr (.inr (.inl ⟨.inl rfl, flt_dbl, flt_dbl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.inr (.inl rfl), flt_dbl, flt_dbl⟩)))

/-- `i += y` and `d /= y` with a `double` `y` are nodes of the slice, so a
redex of them with no step is undefined (`RedInSlice`). -/
theorem fcompound_inSlice :
    NodeInSlice T #[] (caN .add .double intTy dQT) intTy ∧ NodeInSlice T #[] (caN .div .double dQT dQT) dQT :=
  ⟨⟨rfl, rfl, .inr ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, conv_int_dbl, conv_dbl_int⟩⟩,
    ⟨rfl, rfl, .inr ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, conv_dbl_dbl _ (.inl rfl), conv_dbl_dbl _ (.inr rfl)⟩⟩⟩

/-- `++d` and `f--` are nodes of the slice. -/
theorem fincDec_inSlice :
    NodeInSlice T #[] (idN true true .double dQT) dQT ∧ NodeInSlice T #[] (idN false false .float fQT) fQT :=
  ⟨⟨rfl, rfl, .inr ⟨.double, .f64, rfl, rfl, rfl, rfl⟩⟩, ⟨rfl, rfl, .inr ⟨.float, .f32, rfl, rfl, rfl, rfl⟩⟩⟩

/-- A conversion back that is not one of the slice: `intPromotion`
from `double` (a tag the frontend never gives) has no floating meaning,
so the node is outside the slice. -/
theorem fcompound_back_out : ¬ NodeInSlice T #[] (caN .add .double intTy dQT .usualArith .intPromotion) intTy := by
  rintro ⟨-, -, ⟨-, -, kc, hkc⟩ | ⟨-, -, -, hfc⟩⟩
  · cases hkc
  · simp only [fltBack, caN, lvx, intTy, ConvInSlice] at hfc
    rcases hfc with ⟨⟨_, h⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · revert h; simp [intKindIn, dQT, lvx, intTy, QualType.ty]
    · rcases h with h | h | h <;> cases h
    · rcases h with h | h <;> cases h
    · rcases h with h | h | h | h <;> cases h
    · rcases h with h | h | h <;> cases h
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · cases h
    · revert h; decide
    · revert h; decide

/-- Nor is one whose conversion to the computation type is not one of the
slice (`intPromotion` from `int` to `double`), though its conversion back
is. -/
theorem fcompound_tc_out : ¬ NodeInSlice T #[] (caN .add .double intTy dQT .intPromotion .assign) intTy := by
  rintro ⟨-, -, ⟨-, -, kc, hkc⟩ | ⟨-, -, htc, -⟩⟩
  · cases hkc
  · simp only [ConvInSlice] at htc
    rcases htc with ⟨-, _, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · revert h; simp [intKindIn, dQT, QualType.ty]
    · rcases h with h | h | h <;> cases h
    · rcases h with h | h <;> cases h
    · rcases h with h | h | h | h <;> cases h
    · rcases h with h | h | h <;> cases h
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · cases h
    · revert h; decide
    · revert h; decide

/-- `_Bool b = 0; b += 0.5;`: the sum `0.5` converts back to `_Bool` by a
comparison with 0 (6.3.1.2, `fltBack`: the frontend tags it `assign`),
so `b` becomes `1`, not the truncation `0`; the node is in the slice. -/
theorem fcompound_bool_step :
    NodeInSlice T #[] (caN .add .double bQT dQT) bQT ∧
      ∃ m', Red ctxA (.op (caN .add .double bQT dQT) bQT [.loc (.blk 0 0 .whole) [], .val (.f64 0x3FE0000000000000) []]) dObj
        (.val (.int 1) ([] ++ [] ++ [⟨false, 0, 0, 1, false, false, false, .plain⟩, ⟨true, 0, 0, 1, false, false, false, .plain⟩])) m' := by
  have hb : IsInt64 T #[] (.int .bool) := by show T.intWidth .bool ≤ 64; decide
  have hs : ConvInSlice T #[] .toBool (.float .double) (.int .bool) := by
    exact .inl (by unfold IsScalar; decide)
  refine ⟨⟨rfl, rfl, .inr ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, .inr (.inl ⟨.inl rfl, hb, flt_dbl⟩), hs⟩⟩, ?_⟩
  exact ⟨_, .fcompound (a := .f64 0) (z := .f64 0x3FE0000000000000) rfl rfl (compoundNC_nil _ _)
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 1 rfl (by decide) (Nat.dvd_zero 1))) rfl
      (.bool (v := 0) (exposeInts _ [0]) rfl (by decide))) (by simp))
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (.toBool (t := true) (by simp only [truth]; decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 1 rfl (by decide) (Nat.dvd_zero 1))) rfl (by writable_bytes) rfl)
    (noClash _)⟩

/-- `__int128 x; x += 1.0` is in the slice: `__int128` converts to and
from the floating types (`Conv.wideToFlt`, `Conv.fltToWide`; *Small
constructs*), so such a node with no step is undefined. -/
theorem fcompound_int128_inSlice : NodeInSlice T #[] (caN .add .double i128QT dQT) i128QT := by
  have hw : IsWideInt T #[] (.int .int128) := by show 64 < T.intWidth .int128; decide
  exact ⟨rfl, rfl, .inr ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, hw, flt_dbl⟩)))),
    .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, flt_dbl, hw⟩)))))⟩⟩

/-- A floating `%=` is no node of the slice (6.5.5p2, a constraint). -/
theorem fcompound_rem_out : ¬ NodeInSlice T #[] (caN .rem .double dQT dQT) dQT := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [arithIntOf, fltBinOp] at h

/-- Nor are a volatile `d += y` and `d++` (*Volatile accesses*). -/
theorem fcompound_volatile_out :
    ¬ NodeInSlice T #[] (caN .add .double vdQT dQT) vdQT ∧ ¬ NodeInSlice T #[] (idN true true .double vdQT) vdQT :=
  ⟨fun ⟨h, _⟩ => Bool.noConfusion h, fun ⟨h, _⟩ => Bool.noConfusion h⟩

/-! ### Undefined behaviour -/

/-- What a step of `i += y` (`i` an `int` at `0`, `y` a `double`) is made
of: the `double` sum `0.0 + y`, converted back to `int`. -/
theorem fcompound_int_parts {y : BitVec 64} {r' : RExpr} {m' : Mem}
    (h : Red ctxA (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 y) []]) dObj r' m') :
    ∃ z m₃ z', FltArith .f64 .add (.f64 0) (.f64 y) z ∧ Conv T (ctxA.L.prog ctxA.act.unit) dObj .assign (.float .double) (.int .int) z m₃ z' := by
  obtain ⟨_, _, h, hnp⟩ := VerifiedCC.C.nonPend_of_imm (by simp [RExpr.done]) (by simp) h
  cases h with
  | defer => exact absurd rfl (hnp _ _)
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | fcompound _ hacc _ hl hc₁ hk ha hc₂ =>
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lvx intTy).ty = some (.int 4 true, 4) from rfl] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := load_i_det hl
    rw [show arithFltOf ctxA.L.target .double = some .f64 from rfl] at hk; cases hk
    cases hc₁ with
    | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
    | intToFlt _ hs _ hd hf hr =>
      cases hs; cases hd
      rw [show fltFmt ctxA.L.target .double = some .f64 from rfl] at hf; cases hf; subst hr
      rw [show intToFlt ctxA.L.target .int .f64 0 = .f64 0 by decide +kernel] at ha
      exact ⟨_, _, _, ha, hc₂⟩
    | int _ _ hd => cases hd
    | fltToFlt _ hs => cases hs
    | fltToInt hk' => rcases hk' with h | h <;> cases h
    | wideToFlt _ hs hw => cases hs; exact absurd hw (by decide)
    | fltToWide _ hs => cases hs
    | intToCplx _ _ _ h | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | wideToCplx _ _ _ h
      | cplxToWide _ h => cases h

/-- `i += 3e9` with `i` at `0`: the `double` sum `3e9` is out of the range
of `int`, so converting it back is undefined (6.3.1.4p1): the node is in
the slice and has no step. -/
theorem fcompound_int_range_ub :
    RedInSlice T #[] (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 three9) []]) ∧
      ¬ ∃ r' m', Red ctxA (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 three9) []]) dObj
        r' m' := by
  refine ⟨⟨fun k hk => ?_, fcompound_inSlice.1⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  rintro ⟨r', m', h⟩
  obtain ⟨z, m₃, z', ha, hc⟩ := fcompound_int_parts h
  have href : IEEEFloat.C.BinOp.ref .binary64 .add (0 : BitVec 64) three9 = three9 := BitVec.eq_of_toNat_eq (by decide +kernel)
  cases ha with
  | f64 hop hp =>
    simp only [fltBinOp, Option.some.injEq] at hop; subst hop
    rw [SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel), href] at hp
    subst hp
    cases hc with
    | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
    | fltToInt _ hs hf hd _ _ hr =>
      cases hs; cases hd
      rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
      rw [show fltToInt T .int .f64 (.f64 three9) = none by decide +kernel] at hr; cases hr
    | fltToFlt _ _ _ hd => cases hd
    | fltToWide _ _ _ hd hw => cases hd; revert hw; decide
    | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

def inf64' : BitVec 64 := 0x7FF0000000000000

/-- `i += INFINITY`: the sum is `+∞`, which has no `int` value
(6.3.1.4p1 defines the conversion of finite values only, C11 4p2). -/
theorem fcompound_int_inf_ub :
    ¬ ∃ r' m', Red ctxA (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 inf64') []]) dObj
      r' m' := by
  rintro ⟨r', m', h⟩
  obtain ⟨z, m₃, z', ha, hc⟩ := fcompound_int_parts h
  have href : IEEEFloat.C.BinOp.ref .binary64 .add (0 : BitVec 64) inf64' = inf64' := BitVec.eq_of_toNat_eq (by decide +kernel)
  cases ha with
  | f64 hop hp =>
    simp only [fltBinOp, Option.some.injEq] at hop; subst hop
    rw [SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel), href] at hp
    subst hp
    cases hc with
    | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
    | fltToInt _ hs hf hd _ _ hr =>
      cases hs; cases hd
      rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
      rw [show fltToInt T .int .f64 (.f64 inf64') = none by decide +kernel] at hr; cases hr
    | fltToFlt _ _ _ hd => cases hd
    | fltToWide _ _ _ hd hw => cases hd; revert hw; decide
    | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

/-- `d += (d = 3.0, 4.0)`: the right operand's write of `d` is settled by
its comma, but the read of `d` that `+=` makes is unsequenced with it
(C11 6.5p2, 6.5.16.2p3): no step. -/
theorem fcompound_read_conflict_ub (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op (caN .add .double dQT dQT) dQT [.loc (.blk 0 0 .whole) [], .val (.f64 one64) [⟨true, 0, 0, 8, true, false, false, .plain⟩]])
      dObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | fcompound _ hacc hnc hl =>
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lvx dQT).ty = some (.flt .f64, 8) from rfl] at hacc; cases hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_d_det hl
    exact hnc.2 (by unfold Conflict Touch.Same; decide)

/-- `a[(int)a[0]++] += 2.0` for a `double a[]` with `a[0]` at `0.0`: the
unsettled write of `a[0]` in the left operand is unsequenced with the
store to `a[0]` (6.5.16p3, 6.5p2): no step. -/
theorem fcompound_clash_ub (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op (caN .add .double dQT dQT) dQT [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 8, false, false, false, .plain⟩], .val (.f64 one64) []])
      dObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | fcompound _ hacc _ hl _ _ _ _ _ hcl =>
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lvx dQT).ty = some (.flt .f64, 8) from rfl] at hacc; cases hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_d_det hl
    exact hcl (by unfold WriteClash Touch.Same; decide)

/-- `a[(int)a[0]++]++` for a `double a[]` with `a[0]` at `0.0`: the
unsettled write of `a[0]` in the operand is unsequenced with the update
(6.5p2, 6.5.2.4p2): no step. -/
theorem fincDec_clash_ub (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op (idN false true .double dQT) dQT [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 8, false, false, false, .plain⟩]]) dObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | fincDec _ hacc _ hl _ _ hcl =>
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lvx dQT).ty = some (.flt .f64, 8) from rfl] at hacc; cases hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_d_det hl
    exact hcl (by unfold WriteClash Touch.Same; decide)
  | incDec _ _ _ hct => cases hct

/-- The format is the node's kind, not the operands': a `float` `+=` (a
node the frontend never makes with `double` operands) has no step on
binary64 values, as `fneg_mismatch` for unary minus. -/
theorem fcompound_kind_mismatch (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op (caN .add .float dQT dQT) dQT [.loc (.blk 0 0 .whole) [], .val (.f64 one64) []]) dObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | fcompound _ _ _ _ _ hk ha =>
    rw [show arithFltOf ctxA.L.target .float = some .f32 from rfl] at hk; cases hk
    cases ha

/-- A volatile `d += y` or `d++` has no step either (the rules ask a
non-volatile lvalue; volatile compound assignment has no semantics yet,
*Volatile accesses*): stuck, as it is outside the slice. -/
theorem fcompound_volatile_stuck (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op (caN .add .double vdQT dQT) vdQT [.loc (.blk 0 0 .whole) [], .val (.f64 one64) []]) dObj r' m' ∧
      ¬ Red ctxA (.op (idN true true .double vdQT) vdQT [.loc (.blk 0 0 .whole) []]) dObj r' m' := by
  refine ⟨VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _,
    VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _⟩
  · cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [RExpr.done] at hd
    | fcompound hv => exact Bool.noConfusion hv
  · cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | fincDec hv => exact Bool.noConfusion hv
    | incDec hv => exact Bool.noConfusion hv

def dblMax : BitVec 64 := 0x7FEFFFFFFFFFFFFF

/-- `++` near the top of the range rounds (F.3): `DBL_MAX + 1.0` is
`DBL_MAX`, and `+∞ - 1.0` is `+∞`; neither is undefined. -/
theorem fincDec_edges :
    FltArith .f64 .add (.f64 dblMax) (fltOne .f64) (.f64 dblMax) ∧
      FltArith .f64 .sub (.f64 inf64') (fltOne .f64) (.f64 inf64') :=
  ⟨.f64 rfl (by decide +kernel), .f64 rfl (by decide +kernel)⟩

/-! ### Objects with given bytes -/

/-- An object of 8 bytes, aligned to 8, holding `bs` (then zeros). -/
def memOf (bs : List (BitVec 8)) : Mem :=
  mem1 { blk0 (fixTy (.mk (.float .double) {} none)) 8 8 (.object true) .unit none false with contents := fun j => .int (bs.getD j 0) }

theorem alOf (bs : List (BitVec 8)) (al : Nat) (h : al ∣ 8) : Mem.Aligned (memOf bs) (.blk 0 0 .whole) al :=
  aligned_of _ _ _ 0 al rfl h (Nat.dvd_zero al)

def snanB : List (BitVec 8) := [1, 0, 0, 0, 0, 0, 0xF0, 0x7F]  -- 0x7FF0000000000001
def dblMaxB : List (BitVec 8) := [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xEF, 0x7F]
def snan64' : BitVec 64 := 0x7FF0000000000001
def qnan64' : BitVec 64 := 0x7FF8000000000000
def two24f' : BitVec 32 := 0x4B800000            -- 16777216.0f
def negTwo24f : BitVec 32 := 0xCB800000          -- -16777216.0f

/-- `int i = 16777217; i += -16777216.0f;`: the computation type is
`float`, and `16777217` is not representable there, so `i` is first
rounded to `16777216.0f` (6.3.1.4p2); the sum is `0`, not `1`. -/
theorem fcompound_input_rounds :
    ∃ m', Red ctxA (.op (caN .add .float intTy fQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f32 negTwo24f) []])
      (memOf [1, 0, 0, 1]) (.val (.int 0) ([] ++ [] ++ [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩])) m' := by
  exact ⟨_, .fcompound (a := .f32 two24f') (z := .f32 0) rfl rfl (compoundNC_nil _ _)
    (ldv (by simp) (.mk (.blk rfl rfl rfl (by decide) (alOf _ 4 (by decide))) rfl
      (.int (ints := [1, 0, 0, 1]) (exposeInts _ [1, 0, 0, 1]) rfl)))
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f32 rfl (by decide +kernel))
    (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) (alOf _ 4 (by decide))) rfl (by writable_bytes) rfl) (noClash _)⟩

/-- `++d` with `d` at `DBL_MAX`: `DBL_MAX + 1.0` rounds to `DBL_MAX`
(F.3), which is the value. -/
theorem fincDec_dblMax :
    ∃ m', Red ctxA (.op (idN true true .double dQT) dQT [.loc (.blk 0 0 .whole) []]) (memOf dblMaxB)
      (.val (.f64 dblMax) ([] ++ [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' :=
  ⟨_, .fincDec (c := .flt .f64) (al := 8) (f := .f64) (r := .f64 dblMax) rfl rfl rfl
    (ldv (by simp) (.mk (.blk rfl rfl rfl (by decide) (alOf _ 8 (Nat.dvd_refl 8))) rfl (.flt (ints := dblMaxB) (exposeInts _ dblMaxB) rfl)))
    (.f64 rfl (by decide +kernel)) (.mk (.blk rfl rfl rfl (by decide) (alOf _ 8 (Nat.dvd_refl 8))) rfl (by writable_bytes) rfl)
    (noClash' _)⟩

/-- `d++` with `d` a signalling NaN: the value is the old bits, the
signalling NaN, and the stored value may be anything the C view permits
for `sNaN + 1.0` (F.2.1), a number such as `0.0` included, or a quiet
NaN: both are steps. -/
theorem fincDec_snan :
    (∃ m', Red ctxA (.op (idN false true .double dQT) dQT [.loc (.blk 0 0 .whole) []]) (memOf snanB)
      (.val (.f64 snan64') ([] ++ [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' ∧
      ∃ m'', m'.Load (.flt .f64) 8 (.blk 0 0 .whole) 0 0 m'' (.f64 0)) ∧
    ∃ m', Red ctxA (.op (idN false true .double dQT) dQT [.loc (.blk 0 0 .whole) []]) (memOf snanB)
      (.val (.f64 snan64') ([] ++ [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' ∧
      ∃ m'', m'.Load (.flt .f64) 8 (.blk 0 0 .whole) 0 0 m'' (.f64 qnan64') := by
  have hl : (memOf snanB).Load (.flt .f64) 8 (.blk 0 0 .whole) 0 0 (memOf snanB) (.f64 snan64') :=
    .mk (.blk rfl rfl rfl (by decide) (alOf _ 8 (Nat.dvd_refl 8))) rfl (.flt (ints := snanB) (exposeInts _ snanB) rfl)
  refine ⟨⟨_, .fincDec (r := .f64 0) rfl rfl rfl (ldv (by simp) hl) (.f64 rfl (by decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) (alOf _ 8 (Nat.dvd_refl 8))) rfl (by writable_bytes) rfl) (noClash' _), ?_⟩,
    ⟨_, .fincDec (r := .f64 qnan64') rfl rfl rfl (ldv (by simp) hl) (.f64 rfl (by decide +kernel))
      (.mk (.blk rfl rfl rfl (by decide) (alOf _ 8 (Nat.dvd_refl 8))) rfl (by writable_bytes) rfl) (noClash' _), ?_⟩⟩
  · exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
      (.flt (ints := [0, 0, 0, 0, 0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0, 0, 0, 0, 0]) rfl)⟩
  · exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
      (.flt (ints := [0, 0, 0, 0, 0, 0, 0xF8, 0x7F]) (exposeInts _ [0, 0, 0, 0, 0, 0, 0xF8, 0x7F]) rfl)⟩

/-- `double d = 1.0; d /= 0.0;`: through the rule, the quotient is `+∞`
(F.3: not undefined), which is the value and is stored. -/
theorem fcompound_div :
    ∃ m', Red ctxA (.op (caN .div .double dQT dQT) dQT [.loc (.blk 0 0 .whole) [], .val (.f64 0) []])
      (memOf [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]) (.val (.f64 inf64') ([] ++ [] ++ [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩])) m' ∧
      ∃ m'', m'.Load (.flt .f64) 8 (.blk 0 0 .whole) 0 0 m'' (.f64 inf64') := by
  refine ⟨_, .fcompound (c := .flt .f64) (al := 8) (f := .f64) (a := .f64 one64) (z := .f64 inf64') rfl rfl
    (compoundNC_nil _ _)
    (ldv (by simp) (.mk (.blk rfl rfl rfl (by decide) (alOf _ 8 (Nat.dvd_refl 8))) rfl
      (.flt (ints := [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]) (exposeInts _ [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]) rfl)))
    (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _))) rfl (.f64 rfl (by decide +kernel))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f64 (IEEEFloat.C.convertPermitted_self _)))
    (.mk (.blk rfl rfl rfl (by decide) (alOf _ 8 (Nat.dvd_refl 8))) rfl (by writable_bytes) rfl) (noClash _), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
    (.flt (ints := [0, 0, 0, 0, 0, 0, 0xF0, 0x7F]) (exposeInts _ [0, 0, 0, 0, 0, 0, 0xF0, 0x7F]) rfl)⟩

/-! ### Undefined choices -/

/-- A quiet NaN has no `int` value: no conversion of it back. -/
theorem qnan_no_int (m m₃ : Mem) (z' : Val) :
    ¬ Conv T P m .assign (.float .double) (.int .int) (.f64 qnan64') m₃ z' := by
  intro hc
  cases hc with
  | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
  | fltToInt _ hs hf hd _ _ hr =>
    cases hs; cases hd
    rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
    rw [show fltToInt T .int .f64 (.f64 qnan64') = none by decide +kernel] at hr; cases hr
  | fltToFlt _ _ _ hd => cases hd
  | fltToWide _ _ _ hd hw => cases hd; revert hw; decide
  | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

/-- `int i = 0; i += x;` with `x` a signalling NaN: the sum may be `0.0`,
and the step converting it back exists, but it may also be a quiet NaN,
which has no `int` value, so the redex is undefined (`RedUB.fcompoundBack`;
the result of the operation is not angelic). -/
theorem fcompound_snan_ub :
    (∃ r' m', Red ctxA (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 snan64') []]) dObj
      r' m') ∧
      RedUB ctxA (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 snan64') []]) dObj := by
  obtain ⟨m', hs⟩ := store_i 0
  refine ⟨⟨_, m', .fcompound (a := .f64 0) (z := .f64 0) rfl rfl (compoundNC_nil _ _) (ldv (by intro _ h; cases h) load_i)
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel)) hs (noClash _)⟩, ?_⟩
  exact .fcompoundBack (a := .f64 0) (z := .f64 qnan64') ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, conv_int_dbl, conv_dbl_int⟩
    rfl rfl (ldv (by intro _ h; cases h) load_i) (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (fun ⟨m₃, z', hc⟩ => qnan_no_int _ _ _ hc)

theorem uchar_int64 : IsInt64 T #[] (.int .uchar) := by show T.intWidth .uchar ≤ 64; decide

theorem qnan_no_uchar (m m₃ : Mem) (z' : Val) :
    ¬ Conv T P m .assign (.float .double) (.int .uchar) (.f64 qnan64') m₃ z' := by
  intro hc
  cases hc with
  | fltToInt _ hs hf hd _ _ hr =>
    cases hs; cases hd
    rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
    rw [show fltToInt T .uchar .f64 (.f64 qnan64') = none by decide +kernel] at hr; cases hr
  | fltToFlt _ _ _ hd => cases hd
  | fltToWide _ _ _ hd hw => cases hd; exact absurd hw (by decide)
  | _ => simp_all

/-- **`c += x` on a never-written `unsigned char c`, `x` a signaling
NaN, is undefined** (`RedUB.fcompoundBack`, whose read is `Mem.LoadV`):
`c` picked as 0, the sum may be the quiet NaN, which has no `unsigned
char` value (C17 6.3.1.4p1), though the sum `0.0` it may also be
converts back: `RedUB.fcompoundBack` judges the redex from the byte its
read picks. -/
theorem fcompound_pick_snan_ub :
    RedUB ctxA (.op (caN .add .double ucQT dQT) ucQT [.loc (.blk 0 0 .whole) [], .val (.f64 snan64') []]) ucObj :=
  .fcompoundBack (a := .f64 0) (z := .f64 qnan64')
    ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, .inr (.inl ⟨.inl rfl, uchar_int64, flt_dbl⟩),
      .inr (.inr (.inl ⟨.inl rfl, flt_dbl, uchar_int64, by decide⟩))⟩
    rfl rfl
    (.char (.pick (x := 0) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl rfl))
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (fun ⟨m₃, z', hc⟩ => qnan_no_uchar _ _ _ hc)

/-- A node whose conversion back is not one of the slice is stuck, not
undefined: `RedUB.fcompoundBack` does not apply to it, although its
conversion back has no result (`fcompound_back_out`). -/
theorem fcompound_back_out_no_ub :
    ¬ RedUB ctxA (.op (caN .add .double intTy dQT .usualArith .intPromotion) intTy
      [.loc (.blk 0 0 .whole) [], .val (.f64 onePt5d) []]) dObj := by
  intro h
  cases h with
  | placed _ hin _ => exact fcompound_back_out hin.2
  | picked hrm hc hpk =>
    obtain ⟨_, _, _, _, ht, ha, -, -, hres⟩ := hc; cases ht; cases ha
    have hres' : Mem.Resolve _ (.blk 0 0 .whole) _ _ _ _ := hres
    cases hres'
    obtain ⟨-, _, -, hu⟩ := hrm.pickAt rfl hpk
    cases hu
  | fcompoundBack hs => exact fcompound_back_out ⟨rfl, rfl, .inr hs⟩
  | nullptrAccess h => exact h.elim
  | bitField _ hb _ => cases hb
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | volObj hacc _ _ _ _ hb ht =>
    simp only [accessed] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [dObj, mem1] at hb
    obtain ⟨-, rfl⟩ := hb
    have h0 : namedObj ctxA (lvx intTy) = none := by rfl
    simp only [VolTouch, Option.bind_some, h0] at ht
    exact absurd ht (Block.not_volBits_of_volFree (by decide) _ _ _)
  | earlyRead _ _ _ _ hd => simp [RExpr.done] at hd
  | earlyVolObj _ _ _ _ hd => simp [RExpr.done] at hd

/-- `x += 4.0` on `SemTestsR3`'s `int x` whose low byte is the low byte of
a pointer to block 1: the read exposes block 1, and in the executions
that place it at `0x7ffffffc` the `double` sum is `2^31`, out of `int`'s
range (6.3.1.4p1), so the step is undefined although other placements
give it a result (`RedUB.placed`, as `SemTestsR3.compound_placement_ub`
for `x += 4`). -/
theorem fcompound_placement_ub :
    RedUB ctxA (.op (caN .add .double intTy dQT) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 0x4010000000000000) []])
      SemTestsR3.fragMem := by
  open SemTestsR3 in
  refine .placed (.step (b := 1) (a := 0x7FFFFFFC) (.fresh (blk := tgtBlk) (by simp [fragMem]) rfl rfl
    ⟨by decide, by decide, by decide, fun b' blk' a' hne hb _ _ => ?_, _, fragMem_placement, rfl⟩) .refl)
    ⟨by simp [RExpr.done], fcompound_inSlice.1⟩ ?_
  · by_cases h0 : b' = 0
    · subst h0; simp [SemTestsR3.fragMem] at hb; subst hb; simp [SemTestsR3.fragBlk, blk0] at *
    · simp [SemTestsR3.fragMem, h0, hne] at hb
  · rintro ⟨_, _, h₀⟩
    refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
    cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [RExpr.done] at hd
    | fcompound _ hacc _ hl hc₁ hk ha hc₂ =>
      rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lvx intTy).ty = some (.int 4 true, 4) from rfl] at hacc; cases hacc
      rw [show arithFltOf ctxA.L.target .double = some .f64 from rfl] at hk; cases hk
      cases hl with
      | wide _ hl₁ _ hp _ =>
        cases hl₁ with
        | mk hr _ _ =>
          cases hr
          cases hp with
          | mk hb _ _ hex =>
            obtain ⟨i, -, hu⟩ := hex
            simp only [Mem.update] at hb
            simp [SemTestsR3.fragMem] at hb; subst hb
            simp only [SemTestsR3.fragBlk] at hu
            split at hu; · cases hu
            split at hu <;> cases hu
      | other _ hl =>
      cases hl with
      | mk hr hb hd =>
        cases hr with
        | blk hb₀ =>
          simp only [Mem.update] at hb hb₀
          simp [SemTestsR3.fragMem] at hb; subst hb
          change Mem.Decode SemTestsR3.fragMem₁ _ (Mem.getBytes SemTestsR3.fragBlk 0 4) _ _ at hd
          cases hd with
          | int he hi =>
            rw [SemTestsR3.frag_expose _ he] at hi
            have : Mem.intBytes SemTestsR3.fragMem₂ (Mem.getBytes SemTestsR3.fragBlk 0 4) =
                some [0xFC, 0xFF, 0xFF, 0x7F] := by
              rw [SemTestsR3.frag_bytes]; rfl
            rw [this] at hi; cases hi
            cases hc₁ with
            | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
            | intToFlt _ hs _ hd hf hr =>
              cases hs; cases hd
              rw [show fltFmt ctxA.L.target .double = some .f64 from rfl] at hf; cases hf; subst hr
              rw [show intToFlt ctxA.L.target .int .f64 (intOfBytes true [252, 255, 255, 127]) =
                .f64 0x41DFFFFFFF000000 by decide +kernel] at ha
              have href : IEEEFloat.C.BinOp.ref .binary64 .add (0x41DFFFFFFF000000 : BitVec 64) (0x4010000000000000 : BitVec 64) =
                  (0x41E0000000000000 : BitVec 64) := BitVec.eq_of_toNat_eq (by decide +kernel)
              cases ha with
              | f64 hop hp =>
                simp only [fltBinOp, Option.some.injEq] at hop; subst hop
                rw [SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel), href] at hp
                subst hp
                cases hc₂ with
                | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
                | fltToInt _ hs hf hd _ _ hr =>
                  cases hs; cases hd
                  rw [show fltFmt ctxA.L.target .double = some .f64 from rfl] at hf; cases hf
                  rw [show fltToInt ctxA.L.target .int .f64 (.f64 0x41E0000000000000) = none by decide +kernel] at hr
                  cases hr
                | fltToFlt _ _ _ hd => cases hd
                | fltToWide _ _ _ hd hw => cases hd; revert hw; decide
                | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
            | int _ _ hd => cases hd
            | wideToFlt _ hs hw => cases hs; exact absurd hw (by decide)
            | fltToWide _ hs => cases hs
            | fltToFlt _ hs => cases hs
            | fltToInt hk' => rcases hk' with h | h <;> cases h
            | intToCplx _ _ _ h | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | wideToCplx _ _ _ h
      | cplxToWide _ h => cases h
          | indet _ _ he hi =>
            rw [SemTestsR3.frag_expose _ he] at hi
            rw [SemTestsR3.frag_bytes] at hi; exact absurd hi (by decide)

/-! ### Round 3 additions -/

/-- `-16777217.0` -/
def negTwo24p1 : BitVec 64 := 0xC170000010000000
/-- `-1.0f` -/
def negOneF : BitVec 32 := 0xBF800000

/-- `float x = 0x1p24f; x += -16777217.0;`: the sum is computed in
`double`, exactly `-1.0`, and converted back to `-1.0f`. Narrowing the
right operand to `float` first would round it to `-16777216.0f` and give
`+0.0f` (6.5.16.2p3, 6.3.1.8). -/
theorem fcompound_no_early_narrow :
    ∃ m', Red ctxA (.op (caN .add .double fQT dQT) fQT [.loc (.blk 0 0 .whole) [], .val (.f64 negTwo24p1) []])
      (memOf [0, 0, 0x80, 0x4B]) (.val (.f32 negOneF) ([] ++ [] ++ [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩])) m' ∧
      ∃ m'', m'.Load (.flt .f32) 4 (.blk 0 0 .whole) 0 0 m'' (.f32 negOneF) := by
  refine ⟨_, .fcompound (c := .flt .f32) (al := 4) (f := .f64) (a := .f64 0x4170000000000000) (z := .f64 negOne64')
    rfl rfl (compoundNC_nil _ _)
    (ldv (by simp) (.mk (.blk rfl rfl rfl (by decide) (alOf _ 4 (by decide))) rfl
      (.flt (ints := [0, 0, 0x80, 0x4B]) (exposeInts _ [0, 0, 0x80, 0x4B]) rfl)))
    (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f32f64 (by decide +kernel))) rfl (.f64 rfl (by decide +kernel))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f32 (by decide +kernel)))
    (.mk (.blk rfl rfl rfl (by decide) (alOf _ 4 (by decide))) rfl (by writable_bytes) rfl) (noClash _), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (by decide) (Nat.dvd_zero 4))) rfl
    (.flt (ints := [0, 0, 0x80, 0xBF]) (exposeInts _ [0, 0, 0x80, 0xBF]) rfl)⟩

/-- `_Bool b = 0; b += x;` with `x` a signalling NaN: every permitted sum
converts back to `_Bool` (6.3.1.2: a comparison with 0, defined also for
NaNs), so `RedUB.fcompoundBack` does not apply; the redex can only be
undefined through a placement (`RedUB.placed`), and `dObj` holds no
pointer bytes. -/
theorem fcompound_bool_back_total
    (h : RedUB ctxA (.op (caN .add .double bQT dQT) bQT [.loc (.blk 0 0 .whole) [], .val (.f64 snan64') []]) dObj) :
    ∃ m₁, Mem.RevealMore dObj m₁ ∧ ¬ ∃ r' m', Red ctxA
      (.op (caN .add .double bQT dQT) bQT [.loc (.blk 0 0 .whole) [], .val (.f64 snan64') []]) m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, hpc, -⟩ := hc; cases ht; cases ha; cases hpc
  | nullptrAccess h => exact h.elim
  | bitField _ hb _ => cases hb
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | earlyRead _ _ _ _ hd => simp [RExpr.done] at hd
  | earlyVolObj _ _ _ _ hd => simp [RExpr.done] at hd
  | fcompoundBack _ _ _ _ _ _ ha hn =>
    cases ha with
    | f64 _ _ => exact absurd ⟨_, _, .toBool (t := X86Float.C.Double.ne _ (.ofBits 0)) rfl⟩ hn
  | volObj hacc _ _ _ _ hb ht =>
    simp only [accessed] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [dObj, mem1] at hb
    obtain ⟨-, rfl⟩ := hb
    have h0 : namedObj ctxA (lvx bQT) = none := by rfl
    simp only [VolTouch, Option.bind_some, h0] at ht
    exact absurd ht (Block.not_volBits_of_volFree (by decide) _ _ _)

/-! ### Stores to qualified floating objects (#870) -/

/-- `const double`. -/
def cdQT : QualType := .mk (.float .double) { const := true } none

/-- **A declared-`const` floating object is read-only** (#870; Codex
#1016 round 3; C17 6.7.3p6): an object of type `const double` has
every bit `const` by its declared type (`Block.ConstAt`), whatever its
block's kind, so a `double` store to it is undefined, through any
lvalue (a `(double *)` cast removing `const` included: `Mem.Store` sees
the block, not the lvalue's type). The same store to a `double` object
steps, however the pointer that reaches it was qualified on the way
(`const double *cw = w; ((double *)cw)[3] = -0.5`). -/
theorem const_double_store :
    (∀ v b off m', ¬ (mem1 (blk0 (fixTy cdQT) 8 8 (.object true) .unit none false)).Store (.flt .f64) 8 (.blk 0 0 .whole)
        (.f64 v) b off m') ∧
      (∀ v, ∃ m', (mem1 (blk0 (fixTy dQT) 8 8 (.object true) .unit none false)).Store (.flt .f64) 8 (.blk 0 0 .whole)
        (.f64 v) 0 0 m') := by
  refine ⟨fun v b off m' h => ?_, fun v => store_d v⟩
  cases h with
  | mk hr hb hw _ =>
    cases hr with
    | blk hb' =>
      simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      exact Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by decide) (by decide)
        (Block.constAt_scalar rfl (by intro c h; cases h) (by intro e l h; cases h) (s := 8) rfl rfl (by decide)
          (by decide) (by decide)) hw

end VerifiedCC.C.SemTestsFltCompound
