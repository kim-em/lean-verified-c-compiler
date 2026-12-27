/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FltCpdCmp
import TrackerTheorems.VCG.MemberStatic
import TrackerTheorems.VCG.Examples.AssignFlt

/-!
# nauty.c:693, `MULTIPLY(stats->grpsize1, stats->grpsize2, index)`

nauty.h's `MULTIPLY(s1,s2,i)` is
`if ((s1 *= i) >= 1e10) {s1 /= 1e10; s2 += 10;}`. In `firstpathnode0` it
runs when control reaches the body's statement 28, after the target-cell
loop (statement 27); the earlier return of the `numcells == n` case skips
it.

* `stmt693_eq`: the statement in the frontend's tree of nauty.c
  (`TrackerTheorems.NautyCanonIO.nauty`, function 521, `firstpathnode0`;
  its body's statement 28) is `ite693 p` for some `p : P693`, the types of
  `stats` and `*stats`, its composite and the source positions. The tree is
  compared in full otherwise.
* `multiply693`: the statement over a frame of either mode. The members'
  locations come from `locVal_memberStatic` (`MemberStatic.lean`), from
  the caller's invariant that the static `stats` holds a block pointer to
  a live `statsblk`; the members' slots and values, `index`'s value, that
  `stats`'s block is not the structure's (`hbS`), that `grpsize1`'s 8 bytes
  end before `grpsize2` (`hdj`), and that `grpsize2 + 10` does not
  overflow (`hov`), are premises. For
  **every** result the floating arithmetic permits, the statement ends
  with `grpsize1` some double (one 8-byte unsigned cell holding its bits,
  the form of the downstream nauty proofs' `DoubleAt`) and `grpsize2`
  either unchanged or increased by exactly 10.
-/

namespace VerifiedCC.Logic.VCG.Examples.Multiply693Ex

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.AssignFltEx

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none

/-- The types, the composite and the source positions the tree leaves free. -/
structure P693 where
  tP : QualType
  tS : QualType
  c : CompositeId
  v₁ : SrcPos
  cv₁ : SrcPos
  d₁ : SrcPos
  i₁ : SrcPos
  i₂ : SrcPos
  i₃ : SrcPos
  mu : SrcPos
  t₁ : SrcPos
  cm : SrcPos
  v₂ : SrcPos
  cv₂ : SrcPos
  d₂ : SrcPos
  t₂ : SrcPos
  dv : SrcPos
  v₃ : SrcPos
  cv₃ : SrcPos
  d₃ : SrcPos
  ten : SrcPos
  ad : SrcPos

/-- `stats->f`, member `i` of type `t`. -/
abbrev sLv (tP tS : QualType) (c : CompositeId) (i : Nat) (t : QualType) (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global "stats" none)) tP .lvalue l₁) false false [])
    tP .rvalue l₂) false) tS .lvalue l₃) c i) t .lvalue l₃

/-- The read of `index`. -/
abbrev idxRd (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "index")) tI .lvalue l₁) false false []) tI .rvalue l₂

/-- `index` converted to `double` by the implicit usual arithmetic
conversion (`.usualArith`; an explicit `(double)index` would be a
`.cast`). -/
abbrev idx (l₁ l₂ l₃ : SrcPos) : Ast.Expr := .mk (.conv .usualArith (idxRd l₁ l₂) false false []) tD .rvalue l₃

/-- The bits of `1e10`. -/
abbrev bitsE10 : BitVec 64 := 0x4202a05f20000000#64

/-- `1e10`. -/
abbrev e10 (l : SrcPos) : Ast.Expr := .mk (.floatConst (.binary64 bitsE10)) tD .rvalue l

/-- `stats->grpsize1 *= index`. -/
abbrev mulA (p : P693) : Ast.Expr :=
  .mk (.compoundAssign .mul .double (sLv p.tP p.tS p.c 0 tD p.v₁ p.cv₁ p.d₁) (idx p.i₁ p.i₂ p.i₃) tD .usualArith
    .assign false) tD .rvalue p.mu

/-- `(stats->grpsize1 *= index) >= 1e10`. -/
abbrev cond693 (p : P693) : Ast.Expr := .mk (.cmp .ge .double (mulA p) (e10 p.t₁) false) tI .rvalue p.cm

/-- `stats->grpsize1 /= 1e10`. -/
abbrev divA (p : P693) : Ast.Expr :=
  .mk (.compoundAssign .div .double (sLv p.tP p.tS p.c 0 tD p.v₂ p.cv₂ p.d₂) (e10 p.t₂) tD .usualArith .assign
    false) tD .rvalue p.dv

/-- `stats->grpsize2 += 10`. -/
abbrev addA (p : P693) : Ast.Expr :=
  .mk (.compoundAssign .add (.signed 32) (sLv p.tP p.tS p.c 1 tI p.v₃ p.cv₃ p.d₃) (.mk (.intConst 10) tI .rvalue p.ten)
    tI .usualArith .assign false) tI .rvalue p.ad

/-- The statement. -/
abbrev ite693 (p : P693) : Stmt := .ite (cond693 p) (.block #[] #[.expr (divA p), .expr (addA p)]) .null

/-- `firstpathnode0`'s statement 28 in the frontend's tree of nauty.c
(module documentation). -/
def stmt693 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[521]? with
  | some d => if d.symbol = "firstpathnode0" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => ss[28]?
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
theorem stmt693_eq : ∃ p, stmt693 = some (ite693 p) := ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, rfl⟩

theorem liveAt_of_slotAt {m : Mem} {b : BlockId} {o n al : Nat} (h : SlotAt m b o n al) : LiveAt m b (o + n) al := by
  obtain ⟨blk, hb, hok, -⟩ := h
  exact ⟨blk, hb, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1⟩

theorem s32_of_cellValAt {m : Mem} {b : BlockId} {o al : Nat} {x : Int} (h : cellValAt m b o 4 true al = some x) :
    -2 ^ 31 ≤ x ∧ x < 2 ^ 31 := by
  obtain ⟨blk, ints, -, -, hi, rfl⟩ := cellValAt_some h
  have hl : ints.length = 4 := by rw [intsOf_length hi]; simp [Mem.getBytes]
  simp only [intOfBytes, ite_true]
  rw [hl]
  exact ⟨by simpa using BitVec.le_toInt (BitVec.ofNat (8 * 4) (natOfBytes ints)),
    by simpa using BitVec.toInt_lt (x := BitVec.ofNat (8 * 4) (natOfBytes ints))⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **nauty.c:693, `MULTIPLY(stats->grpsize1, stats->grpsize2, index)`**,
on the x86-64 Linux target (`hT`), over a frame of either mode, the linked
program `L` abstract (the members and the composite's size are premises
from its table): `stats` a static, in a block `bS` other than the
structure's (`hbS`), holding a block pointer to the `statsblk` at `off` in
`b`; `grpsize1` (member 0) a slot holding the double `x₁`, its 8 bytes
ending before `grpsize2` (`hdj`); `grpsize2` (member 1) a slot holding the
`int` `x₂`, with `x₂ + 10` representable (`hov`); `index` of value `v`;
`b` not protected (`hKb`) and any frame entries for `b` of layout `.obj`
(`hobj`). For every result the floating arithmetic permits, the statement
ends with `grpsize1` some double, as one 8-byte unsigned cell holding its
bits, and `grpsize2` either `x₂` or `x₂ + 10`. -/
theorem multiply693 (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) (p : P693)
    {bS b : BlockId} {off : Nat} {mb₁ mb₂ : Member} {sz : Nat}
    (hres : L.resolve A.unit "stats" = some bS) (ht : ptrTy p.tP = true)
    (hd : declVol ⟨L, A⟩ (.global "stats" none) = false)
    (hacc : accessOf L.target (L.enums A.unit) p.tP = some (.ptr, 8))
    (hc : ptrCellAt M bS 0 8 = some (.blk b off .whole)) (hbS : bS ≠ b)
    (hmb₁ : memberOf (L.comps A.unit) p.c 0 = some mb₁) (hmb₂ : memberOf (L.comps A.unit) p.c 1 = some mb₂)
    (hsz : compSize (L.comps A.unit) p.c = some sz) (hle₁ : mb₁.offset ≤ sz) (hle₂ : mb₂.offset ≤ sz)
    (hadd : (addPtr M (.blk b off .whole) sz).isSome) (hdj : mb₁.offset + 8 ≤ mb₂.offset)
    (hs₁ : SlotAt M b (off + mb₁.offset) 8 8) (hs₂ : SlotAt M b (off + mb₂.offset) 4 4)
    {x₁ : Val} (hx₁ : FltOf .f64 x₁) (hc₁ : cellValAt M b (off + mb₁.offset) 8 false 8 = some (fltBits x₁))
    {x₂ : Int} (hc₂ : cellValAt M b (off + mb₂.offset) 4 true 4 = some x₂) (hov : x₂ + 10 < 2 ^ 31)
    {v : Int} (hv : pureVal ⟨L, A⟩ M (idxRd p.i₁ p.i₂) = some v)
    (hobj : ∀ s ∈ flat Sc, s.b = b → ∃ n al, s.lay = .obj n al) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (ite693 p) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A Sc M' → (∀ b', K b' → b' < m₀'.next) →
      (∃ z, FltOf .f64 z ∧ CellsAt M' b (off + mb₁.offset) 8 false [fltBits z]) →
      (cellValAt M' b (off + mb₂.offset) 4 true 4 = some x₂ ∨
        cellValAt M' b (off + mb₂.offset) 4 true 4 = some (x₂ + 10)) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (ite693 p) k A stk M, log) := by
  have hloc : ∀ (m : Mem) (i : Nat) (mb : Member) (t : QualType) (l₁ l₂ l₃ : SrcPos),
      memberOf (L.comps A.unit) p.c i = some mb → mb.offset ≤ sz →
      ptrCellAt m bS 0 8 = some (.blk b off .whole) → (addPtr m (.blk b off .whole) sz).isSome →
      locVal ⟨L, A⟩ m (sLv p.tP p.tS p.c i t l₁ l₂ l₃) = some (.blk b (off + mb.offset) .whole) :=
    fun _ _ _ _ _ _ _ hmb hle hc' hadd' => locVal_memberStatic hres ht hd hacc hc' hmb hsz hle hadd'
  have hfmt : fltFmt L.target .double = some .f64 := by rw [hT]; rfl
  have hkind : arithFltOf L.target .double = some .f64 := by rw [hT]; rfl
  have hcst : ∀ l : SrcPos, FltCst ⟨L, A⟩ (e10 l) .f64 (.f64 bitsE10) :=
    fun _ => ⟨_, _, _, _, .double, rfl, rfl, hfmt, rfl⟩
  have hl₁ : ∀ z, FltOf .f64 z → (fltBytes .f64 z).length = 8 := fun z hz => by
    rw [fltBytes_length_of hz]; rfl
  refine reach_vcg_iteFCpdAt (S := ⟨sLv p.tP p.tS p.c 0 tD p.v₁ p.cv₁ p.d₁, idx p.i₁ p.i₂ p.i₃, .mul, .double, tD, .usualArith, .assign,
      false, tD, .rvalue, p.mu, .ge, .double, e10 p.t₁, false, tI, .rvalue, p.cm, b, off + mb₁.offset, .f64, 8, x₁,
      intToFlt L.target .int .f64 v, .f64 bitsE10⟩)
    (tS := .block #[] #[.expr (divA p), .expr (addA p)]) (eS := .null) hIK hF
    ⟨⟨hloc M 0 mb₁ tD _ _ _ hmb₁ hle₁ hc hadd, volFree_memberDerefVar _, ⟨.double, rfl, rfl, hfmt⟩, rfl,
      access_tD hT _, hs₁, hx₁, hc₁, hkind, rfl, ⟨rfl, rfl⟩,
      Or.inr ⟨_, _, _, _, _, _, _, .int, .double, v, rfl, rfl, by rw [hT]; decide, rfl, hfmt, hv, rfl⟩⟩,
      by rw [hT]; rfl, hcst _⟩
    hobj hKb hK hI fun z₁ hz₁ hF₁ hK₁ hc₁' hI₁ => ?_
  have hz₁f := hz₁.fltOf
  have hc₁'' : cellValAt (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) b (off + mb₁.offset)
      8 false 8 = some (fltBits z₁) := hc₁'
  have hc₂₁ : cellValAt (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) b (off + mb₂.offset)
      4 true 4 = some x₂ := by
    rw [cellValAt_setMem_disjoint (Or.inr (by rw [hl₁ z₁ hz₁f]; omega))]; exact hc₂
  by_cases hr : fltCmpRes .f64 .ge z₁ (.f64 bitsE10) ≠ 0
  · rw [ite_eq_left hr] at hI₁ ⊢
    refine reach_block_nil hIK hI₁ fun hI₂ => ?_
    refine reach_nullSeq hIK hI₂ fun hI₃ => ?_
    have hcM₁ : ptrCellAt (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) bS 0 8 =
        some (.blk b off .whole) := by rw [ptrCellAt_setMem_ne hbS]; exact hc
    have haM₁ : (addPtr (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) (.blk b off .whole)
        sz).isSome := by rw [addPtr_setMem]; exact hadd
    refine reach_vcg_fcompoundAt hIK hF₁
      ⟨hloc _ 0 mb₁ tD _ _ _ hmb₁ hle₁ hcM₁ haM₁, volFree_memberDerefVar _, ⟨.double, rfl, rfl, hfmt⟩, rfl,
        access_tD hT _, slotAt_setMem hs₁, hz₁f, hc₁'', hkind, rfl, ⟨rfl, rfl⟩, Or.inl (hcst _)⟩
      hobj hKb hK₁ hI₃ fun z₂ hz₂ hF₂ hK₂ hc₁₂ hI₄ => ?_
    have hz₂f := hz₂.fltOf
    refine reach_nullSeq hIK hI₄ fun hI₅ => ?_
    have hr₂ := s32_of_cellValAt hc₂
    have hcv : convInt L.target .int x₂ = x₂ := by
      have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
      exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using hr₂.1)
        (by rw [hw]; simpa using hr₂.2)
    have hcvz : convInt L.target .int (x₂ + 10) = x₂ + 10 := by
      have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
      exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simp; omega)
        (by rw [hw]; simpa using hov)
    have hcM₂ : ptrCellAt (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) b
      (off + mb₁.offset) (fltBytes .f64 z₂)) bS 0 8 = some (.blk b off .whole) := by
      rw [ptrCellAt_setMem_ne hbS]; exact hcM₁
    have haM₂ : (addPtr (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) b
      (off + mb₁.offset) (fltBytes .f64 z₂)) (.blk b off .whole) sz).isSome := by rw [addPtr_setMem]; exact haM₁
    have hc₂₂ : cellValAt (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) b
      (off + mb₁.offset) (fltBytes .f64 z₂)) b (off + mb₂.offset) 4 true 4 = some x₂ := by
      rw [cellValAt_setMem_disjoint (Or.inr (by rw [hl₁ z₂ hz₂f]; omega))]; exact hc₂₁
    have hs₂₂ : SlotAt (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M b (off + mb₁.offset) (fltBytes .f64 z₁)) b
      (off + mb₁.offset) (fltBytes .f64 z₂)) b (off + mb₂.offset) 4 4 := slotAt_setMem (slotAt_setMem hs₂)
    refine reach_vcg_compoundAt (x' := x₂) (y' := 10) (z' := x₂ + 10) hIK hF₂
      ⟨hloc _ 1 mb₂ tI _ _ _ hmb₂ hle₂ hcM₂ haM₂, volFree_memberDerefVar _, rfl, rfl, by rw [hT]; rfl, hs₂₂,
        hc₂₂, by simp [pureVal], ⟨rfl, rfl⟩,
        ⟨.int, true, 32, rfl, rfl, by rw [hcv]; simp [intArith, checkS, FitsSigned]; omega⟩⟩
      hobj hKb hK₂ hI₅ fun hF₃ hK₃ hI₆ => ?_
    refine reach_nullSeqEnd hIK hI₆ fun hI₇ => ?_
    refine reach_nullEnd hIK hI₇ fun hI₈ => ?_
    rw [hcvz] at hF₃ hK₃ hI₈ ⊢
    refine h _ _ hF₃ hK₃ ⟨z₂, hz₂f, (liveAt_of_slotAt hs₁).setMem.setMem.setMem, fun i hi => ?_⟩
      (Or.inr ?_) hI₈
    · obtain rfl : i = 0 := by simpa using hi
      change cellValAt (VerifiedCC.Logic.setMem _ b (off + mb₂.offset) (cpdLBytes 4 (x₂ + 10))) b _ 8 false 8 = _
      rw [cellValAt_setMem_disjoint (Or.inl (by omega))]
      exact hc₁₂
    · change cellValAt (VerifiedCC.Logic.setMem _ b (off + mb₂.offset) ((bytesOfInt 4 (x₂ + 10)).map AByte.int))
        b _ 4 true 4 = _
      rw [cellValAt_setMem_self hs₂₂.readAt]
      have hw := wrapS_of_fits (w := 32) (x := x₂ + 10) (by decide) (by simp; omega) (by simpa using hov)
      simpa [wrapInt, wrapS] using hw
  · rw [ite_eq_right hr] at hI₁ ⊢
    exact h _ _ hF₁ hK₁ ⟨z₁, hz₁f, ⟨(liveAt_of_slotAt hs₁).setMem, fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      simpa using hc₁''⟩⟩ (Or.inl hc₂₁) hI₁

end

end VerifiedCC.Logic.VCG.Examples.Multiply693Ex
