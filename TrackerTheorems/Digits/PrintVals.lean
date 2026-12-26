/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.PrintFacts
import VerifiedCCLogic.IncAsg
import TrackerTheorems.Logic.IncCall1

/-!
# `print_ulong`'s expressions

In `print_ulong`'s activation: the values of its tests and of `v`, and
`buf[len++]` and `buf[--len]` as `IncAsg`'s `*(O + I)` (`bufS`, with
`O` the decay of `buf` and `I` the change of `len`), whose premises
(`IAS.OK`) hold in a memory with the globals' cells (`bufS_ok`); the
calls `next_digit()` and `putchar(…)` (`gND`, `gPC`), and the read of
`buf[--len]` converted to `int` (`ldB`, `ldB_ok`).
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `buf`'s declaration. -/
def bufDef : GlobalVar := (program.globals.toList.find? (·.symbol == "buf")).get!

/-- **`*(buf + I)`** (module documentation): `I` the postfix increment
(`pre = false`, `inc = true`) or prefix decrement of `len` (`bL`), from
`x` to `r`, its value the offset `off` into `buf` (`bB`); the
assignment's right operand the constant `d`, the value written (its
place taken by the call in `IncAsgCall`). -/
abbrev bufS (pre inc : Bool) (l : List SrcPos) (loc : SrcPos) (bB bL : BlockId) (x r : Int) (off : Nat) (d : Int) :
    IAS :=
  { O := bufD l[0]! l[1]!, R := cI d l[0]!, lv := gv "len" tInt l[2]!, pre, inc, k := .signed 32, ct := tInt,
    fe := false, tyI := tInt, catI := .rvalue, locI := l[3]!, sz := 1, sub := false, tP := tPC, catP := .rvalue,
    locP := l[4]!, sb := true, tL := tChar, lL := l[5]!, ty := tChar, cat := .rvalue, loc, bx := bL, n := 4,
    s := true, al := 4, x, r, kl := .int, bo := bB, o0 := 0, off, c := .int 1 true, alA := 1, w := .int d,
    bs := (bytesOfInt 1 d).map VerifiedCC.C.AByte.int }

/-- The call `next_digit()`. -/
abbrev gND (t pT : QualType) (l : List SrcPos) (bn : BlockId) : GC :=
  { r := .global "next_digit" none, t, lv := l[0]!, pT, lf := l[1]!, fty := ndFty, gen := false, ty := tChar,
    cat := .rvalue, l := l[2]!, bf := bn }

/-- The call `putchar(…)`. -/
abbrev gPC (pcT : QualType) (l₁ : SrcPos) (pcP : QualType) (l₂ l₃ : SrcPos) (bc : BlockId) : GC :=
  { r := .global "putchar" none, t := pcT, lv := l₁, pT := pcP, lf := l₂, fty := pcFty, gen := false, ty := tInt,
    cat := .rvalue, l := l₃, bf := bc }

/-- The read of `buf[--len]`, converted to `int`. -/
abbrev ldB (l : List SrcPos) : LdC :=
  { cL := false, fL := false, rL := [], tC := tChar, catC := .rvalue, lC := l[6]!, cA := false, fA := false, rA := [],
    tA := tInt, catA := .rvalue, lA := l[7]! }

theorem storeD_eq (t pT : QualType) (l : List SrcPos) (bB bL : BlockId) (j : Nat) (d : Int) (bn : BlockId) :
    storeD t pT l = (bufS false true l l[9]! bB bL j (j + 1) j d).AC (gND t pT (l.drop 6) bn) := rfl

theorem pcCall_eq (pcT : QualType) (l₁ : SrcPos) (pcP : QualType) (l₂ : SrcPos) (l : List SrcPos) (l₃ : SrcPos)
    (bB bL : BlockId) (j : Nat) (d : Int) (bc : BlockId) :
    pcCall pcT l₁ pcP l₂ (argB l) l₃ = call1E (gPC pcT l₁ pcP l₂ l₃ bc).r (gPC pcT l₁ pcP l₂ l₃ bc).t
      (gPC pcT l₁ pcP l₂ l₃ bc).lv (gPC pcT l₁ pcP l₂ l₃ bc).pT (gPC pcT l₁ pcP l₂ l₃ bc).lf
      ((ldB l).Ac (bufS true false l l[5]! bB bL (j + 1) j j d)) pcFty false tInt .rvalue l₃ := rfl

/-! ### Values -/

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {b : BlockId} {M : Mem}
  (hL : DLink L E u bB bL bP bc bn bp)
include hL

theorem rb_buf : refBlock ⟨L, puAct u b⟩ (.global "buf" none) = some bB := hL.rBuf
theorem rb_len : refBlock ⟨L, puAct u b⟩ (.global "len" none) = some bL := hL.rLen
theorem rb_pend : refBlock ⟨L, puAct u b⟩ (.global "pending" none) = some bP := hL.rPend
theorem rb_nd : refBlock ⟨L, puAct u b⟩ (.global "next_digit" none) = some bn := hL.rNd
theorem rb_pc : refBlock ⟨L, puAct u b⟩ (.global "putchar" none) = some bc := hL.rPc

theorem dv_len : declVol ⟨L, puAct u b⟩ (.global "len" none) = false := declVol_global hL.unit rfl (by rfl)
theorem dv_pend : declVol ⟨L, puAct u b⟩ (.global "pending" none) = false := declVol_global hL.unit rfl (by rfl)

/-- `pending != 0`. -/
theorem pv_condP {p : Nat} (hc : cellVal M bP 8 false 8 = some (p : Int)) (l : List SrcPos) :
    pureVal ⟨L, puAct u b⟩ M (condP l) = some (if p ≠ 0 then 1 else 0) := by
  rw [pureVal, pv_rdG hL.unit rfl (by rfl) hL.rPend rfl (access_ulong hL.target) hc,
    pv_cUL hL.target 0 (by decide) (by decide)]
  simp [cmpNum, cmpIsInt, intTy_tULong, Ast.Expr.ty]

/-- `len > 0`. -/
theorem pv_condL {j : Nat} (hc : cellVal M bL 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal ⟨L, puAct u b⟩ M (condL l) = some (if 0 < j then 1 else 0) := by
  rw [pureVal, pv_rdG hL.unit rfl (by rfl) hL.rLen rfl (access_int hL.target) hc]
  simp [cmpNum, cmpIsInt, intTy_tInt, Ast.Expr.ty, pureVal]

/-- `v`. -/
theorem pv_v {v : Int} (hc : cellVal M b 8 false 8 = some v) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, puAct u b⟩ M (rdL "v" tULong l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (by rfl) (show refBlock ⟨L, puAct u b⟩ (.local "v") = some b by simp [refBlock, Act.bind])
    (access_ulong hL.target), hc]

/-- **`buf`, decayed**: the start of its block. -/
theorem ptrVal_bufD (hg : GCells bB bL bP M) (l₁ l₂ : SrcPos) :
    ptrVal ⟨L, puAct u b⟩ M (bufD l₁ l₂) = some (.blk bB 0 .whole) := by
  obtain ⟨blk, hb, hok, -⟩ := hg.buf
  refine ptrVal_decay rfl (rb_buf hL) hb ?_
  show DecayOK blk (decayExtent L (puAct u b) M _).1 (decayExtent L (puAct u b) M _).2
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog (puAct u b).unit) (k := .char) (q := {}) (an := none)
    (n := 32) (sz := 1) (al := 1) (by rw [hL.target]; rfl) (by rw [hL.target]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]
  obtain ⟨-, ha, hk, -, -, -, -⟩ := hok
  exact ⟨ha, by simp [Block.isObject, hk], by simp, .inl (Nat.one_dvd _)⟩

/-- **`buf[len++]` and `buf[--len]` meet `IncAsg`'s premises** in a
memory with the globals' cells, `len` holding `x`, the byte written or
read at `off < 32`. -/
theorem bufS_ok {pre inc : Bool} {l : List SrcPos} {loc : SrcPos} {x r : Int} {off : Nat} {d : Int}
    (hg : GCells bB bL bP M) (hx : cellVal M bL 4 true 4 = some x) (hx₀ : -2 ^ 31 ≤ x) (hx₁ : x < 2 ^ 31)
    (hr : intArith (if inc then .add else .sub) true 32 x 1 = some r)
    (hoff : incVal L.target pre .int x r = (off : Int)) (h32 : off < 32) :
    (bufS pre inc l loc bB bL x r off d).OK L (puAct u b) M where
  inc := ⟨⟨.global "len" none, tInt, l[2]!, rfl, rb_len hL, rfl, dv_len hL, access_int hL.target, rfl⟩, hx, .int, true,
    32, rfl, rfl, by rw [convInt_int hL.target hx₀ hx₁]; exact hr⟩
  ptr := ptrVal_bufD hL hg _ _
  add := by
    obtain ⟨blk, hb, ⟨-, ha, hk, hs, -, -, -, -⟩, -⟩ := hg.buf
    simp only [IAS.vI, hoff]
    simp [addPtr, hb, ha, Block.isObject, hk]
    omega
  ne := hg.ne.1
  vol := volFree_globalElem (X := ⟨L, puAct u b⟩) (g := bufDef) hL.unit rfl rfl rfl rfl
  acc := access_char hL.target
  slot := by
    show SlotAt M bB off 1 1
    obtain ⟨blk, hb, ⟨-, ha, hk, hs, -, -, hv, hc⟩, hw⟩ := hg.buf
    exact ⟨blk, hb, ⟨by decide, ha, by simp [Block.isObject, hk], by omega, .inl (Nat.one_dvd _), Nat.one_dvd _, by decide,
      hv⟩, writableBytes_of_blockConstFree hw hc off 1⟩
  enc := encode_int _ _ _
  val := .inl ⟨1, true, d, rfl, rfl, rfl, rfl⟩
  agO := allSub_conv (va_decay rfl (rb_buf hL) (storeMem_blocks_ne hg.ne.1)) (allSub_var va_var)
  agR := allSub_const va_const
  avO := loadsAvoid_of (allSub_conv (la_other fun _ _ _ _ _ _ _ h => by cases h)
    (allSub_var (la_other fun _ _ _ _ _ _ _ h => by cases h)))
  avR := loadsAvoid_of (allSub_const (la_other fun _ _ _ _ _ _ _ h => by cases h))
end

end TrackerTheorems.Digits
