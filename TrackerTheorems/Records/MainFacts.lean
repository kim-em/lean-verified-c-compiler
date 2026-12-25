/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.CkCall
import TrackerTheorems.Logic.HexLoop
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.InitAgg

/-!
# Facts of `main`'s body

`main`'s locals `recs`, `s` and `i`, their blocks `b`, `b + 1` and
`b + 2` in the activation `mA u b`: `recs` an automatic array of 6
`struct rec`, 48 bytes aligned to 16 (`LocalObj`), `s` an `unsigned`,
`i` an `int`. Its declaration `struct rec recs[6] = {0};` leaves its 48
bytes zero (the explicit `0` reaches `recs[0].key` by brace elision, C17
6.7.9p20, the rest implicitly, p10, p21; all 48 bytes zero is the
result for this layout, which has no padding, and `Step.initAgg`'s
prefill; `exec_initRecs`). The values of the fill
loop's expressions: its test `i < 6` (`pureVal_ltC`), the locations of
`recs[i].key` and `recs[i].val`, `8 i` and `8 i + 4` bytes into
`recs`'s block (C17 6.5.2.1p2, 6.3.2.1p3, 6.5.6p8, 6.5.2.3p3;
`locVal_elemM`), and the values stored there, `key i` and `val i` (C17
6.3.1.3p1 for the in-range conversions of `i + 1` and `i`, 6.2.5p9 for
the wrapping multiplication, 6.5.11; `pureVal_keyE`, `pureVal_valE`);
and `recs`
converted to `const struct rec *`, the start of its block, for the call
of `checksum` (C17 6.3.2.3p2; `ptrVal_recsArg`).
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `recs` in the block `b`, `s` in `b + 1`, `i` in
`b + 2`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["recs", "s", "i"] b

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x = "recs" ∨ x = "s" ∨ x = "i") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mLV_recs_type : (mLV "recs").type = tRecs := rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x = "recs" ∨ x = "s" ∨ x = "i") :
    (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mA_recs (u : Nat) (b : BlockId) : (mA u b).locals "recs" = some b :=
  bindFrom_locals (xs := ["recs", "s", "i"]) b 0 (by decide) (by decide)

theorem mA_s (u : Nat) (b : BlockId) : (mA u b).locals "s" = some (b + 1) :=
  bindFrom_locals (xs := ["recs", "s", "i"]) b 1 (by decide) (by decide)

theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some (b + 2) :=
  bindFrom_locals (xs := ["recs", "s", "i"]) b 2 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem declVol_mA {x : String} (hx : x = "recs" ∨ x = "s" ∨ x = "i") :
    declVol ⟨L, mA u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mLV_recs_obj (hT : L.target = Target.x86_64_linux) (hC : L.comps u = program.composites) :
    LocalObj L.target (L.comps u) (L.enums u) (mLV "recs") 48 16 := by
  rw [hT, hC]; exact ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide, by decide, .inr (by decide), by decide⟩

theorem mLV_s_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "s") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_i_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "i") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

/-- `main`'s locals, automatic objects. -/
theorem mainLocals (hT : L.target = Target.x86_64_linux) (hC : L.comps u = program.composites) :
    ∀ x ∈ ["recs", "s", "i"], ∃ lv n al, (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) (L.enums (Act.start u mainDecl mainBody).unit) lv n al := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨_, 48, 16, mLV_eq u (.inl rfl), mLV_recs_obj hT hC⟩
  · exact ⟨_, 4, 4, mLV_eq u (.inr (.inl rfl)), (mLV_s_int hT).obj.local _ _⟩
  · exact ⟨_, 4, 4, mLV_eq u (.inr (.inr rfl)), (mLV_i_int hT).obj.local _ _⟩

/-- The hexadecimal loop's variables: `s`, the value, and `i`, the
counter. -/
theorem hexVars_mA : HexVars L (mA u b) "s" "i" (b + 1) (b + 2) where
  bi := mA_i u b
  bv := mA_s u b
  voli := declVol_mA (.inr (.inr rfl))
  volv := declVol_mA (.inr (.inl rfl))

theorem access_mU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tU = some (.int 4 false, 4) := by
  rw [hT]; rfl
theorem access_mI {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl
end

/-! ### `recs`'s block -/

/-- **An `unsigned` member of `recs`**, at an offset that is a multiple
of 4 within its 48 bytes, is a slot of 4 bytes aligned to 4. -/
theorem slotAt_mem {M : Mem} {b : BlockId} (h : CellAt M b 48 16) {off : Nat} (h4 : 4 ∣ off)
    (hoff : off + 4 ≤ 48) : SlotAt M b off 4 4 := by
  obtain ⟨blk, hb, h0, hal, hkd, hsz, hdv, -, hvol, hcf⟩ := h
  exact ⟨blk, hb, ⟨by decide, hal, by simp [Block.isObject, hkd], by omega,
    .inl (Nat.dvd_trans (by decide) hdv), h4, by decide, hvol⟩,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, hkd]) hcf _ _⟩

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {b : BlockId}
  (hT : L.target = Target.x86_64_linux) (hC : L.comps u = program.composites)
include hT hC

/-- **`struct rec recs[6] = {0};`** leaves `recs`'s 48 bytes zero
(`exec_initZeroAgg`): its steps are a store of `0` into `recs[0].key`
and zero steps for `recs[0].val` and `recs[1]` to `recs[5]`. -/
theorem exec_initRecs {k : Cont} {stk : List Frame} {M : Mem} (hc : CellAt M b 48 16) (l₀ l₁ : SrcPos)
    (h : Exec L E log Q (.stmt .null k (mA u b) stk (zeroMem M b 48))) :
    Exec L E log Q (.stmt (.init "recs" (recsSteps l₀ l₁)) k (mA u b) stk M) := by
  obtain ⟨blk, hb, h0, hal, hkd, hsz, hdv, -, hvol, -⟩ := hc
  have hcs : L.comps (mA u b).unit = program.composites := hC
  have hz : ∀ s ∈ [InitStep.zero #[.element 0, .member 10 1], .zero #[.element 1], .zero #[.element 2],
      .zero #[.element 3], .zero #[.element 4], .zero #[.element 5]], ZeroStepOK L (mA u b) tRecs 48 s := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    unfold ZeroStepOK
    rw [hcs, hT]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, 4, tU, 4, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · exact ⟨_, 8, tR, 8, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · exact ⟨_, 16, tR, 8, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · exact ⟨_, 24, tR, 8, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · exact ⟨_, 32, tR, 8, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · exact ⟨_, 40, tR, 8, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
  have hv : pureVal ⟨L, mA u b⟩ (zeroMem M b 48) (zeroU l₀ l₁) = some 0 := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) only [↓reduceIte]
    have hw : L.target.intWidth .uint = 32 := by rw [hT]; rfl
    rw [convInt_unsigned (by decide) (by rw [hT]; rfl) (by decide) (by rw [hw]; decide)]
  exact exec_initZeroAgg (lv := mLV "recs") (off := 0) (sty := tU) (kk := 4) (sg := false) (al := 4) (mA_recs u b)
    (mA_localVar u b (.inl rfl)) rfl rfl rfl (by rw [hcs, hT]; rfl) hb hal hsz (by rw [hcs, hT]; rfl)
    (by rw [hcs, hT]; rfl) rfl (access_mU hT)
    ⟨by decide, hal, by simp [Block.isObject, hkd], by omega, .inl (Nat.dvd_trans (by decide) hdv), Nat.dvd_zero _,
      by decide, hvol⟩ (by decide) (by rw [hcs]; rfl) hv hz h
end

/-! ### The values -/

/-- `recs[i].j` names no `volatile` object. -/
theorem volFree_elemM {L : Linked} {u : Nat} {b : BlockId} (hC : L.comps u = program.composites) {j : Nat}
    {mb : Member} (hmb : memberOf program.composites 10 j = some mb) (hvm : mb.type.quals.volatile = false)
    (l : List SrcPos) : volFree ⟨L, mA u b⟩ (elemM j l) = true := by
  refine volFree_member ?_ fun mb' h => ?_
  · simp [volFree, namedObj, ptrObj, pendAcc, subscriptObj, mLV_eq u (.inl rfl), mLV_recs_type]
    constructor <;> rfl
  · have hcs : L.comps (mA u b).unit = program.composites := hC
    rw [hcs, hmb] at h; cases h; exact hvm

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pureVal_rdI {j : Int} (hi : cellVal M (b + 2) 4 true 4 = some j) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (rdV "i" tI l₁ l₂) = some j :=
  pureVal_rdInt rfl (declVol_mA (.inr (.inr rfl))) (mA_i u b) (access_mI hT) hi

/-- **`i < 6`**, in `main`'s fill loop. -/
theorem pureVal_ltC {j : Nat} (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (lc : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (ltI (cI 6 lc[3]!) lc) = some (if (j : Int) < 6 then 1 else 0) := by
  rw [pureVal, pureVal_rdI hT hi, show pureVal ⟨L, mA u b⟩ M (cI 6 lc[3]!) = some 6 by simp [pureVal]]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]

/-- The extent the decay of `recs` checks: no bytes, at
`struct rec`'s alignment. -/
theorem decayExtent_recs (hP : L.prog u = program) (l : SrcPos) :
    decayExtent L (mA u b) M (.mk (.var (.local "recs")) tRecs .lvalue l) = (0, 4) := by
  rw [decayExtent_arrayVar rfl]
  have hp : L.prog (mA u b).unit = program := hP
  rw [hp, hT]; rfl

/-- **`recs`, decayed**: the start of its block. -/
theorem ptrVal_recsD (hP : L.prog u = program) (hD : CellAt M b 48 16) {f₁ f₂ : Bool} {rp} {pt : QualType}
    {cat : ValueCat} (l l' : SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (.mk (.conv .arrayDecay (lvV "recs" tRecs l) f₁ f₂ rp) pt cat l') = some (.blk b 0 .whole) := by
  obtain ⟨blk, hb, h0, hal, hkd, -, hdv, -, -⟩ := hD
  refine ptrVal_decay rfl (mA_recs u b) hb ?_
  show DecayOK blk (decayExtent L (mA u b) M _).1 (decayExtent L (mA u b) M _).2
  rw [decayExtent_recs hT hP]
  exact ⟨hal, by simp [Block.isObject, hkd], Nat.zero_le _, Nat.dvd_trans (by decide) hdv⟩

/-- **`recs[i]`**, `i = j < 6`: `8 j` bytes into `recs`'s block. -/
theorem locVal_elemR (hP : L.prog u = program) (hD : CellAt M b 48 16) {j : Nat} (hj : j < 6)
    (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    locVal ⟨L, mA u b⟩ M (elemR l) = some (.blk b (8 * j) .whole) := by
  have hD' := hD
  obtain ⟨blk, hb, h0, hal, hkd, hsz, -, -, -⟩ := hD'
  rw [locVal_deref, ptrVal_ptrAdd (ptrVal_recsD hT hP hD _ _) (pureVal_rdI hT hi _ _) hb hal
    (by simp [Block.isObject, hkd]) (Nat.zero_le _) (by omega) (by omega)]
  congr 2; omega

/-- **`recs[i].j`**, `i = i' < 6`, for member `j` of `struct rec` at
offset `o`: `8 i' + o` bytes into `recs`'s block. -/
theorem locVal_elemM (hP : L.prog u = program) (hC : L.comps u = program.composites) (hD : CellAt M b 48 16)
    {i : Nat} (hi6 : i < 6) (hi : cellVal M (b + 2) 4 true 4 = some (i : Int)) {j : Nat} {mb : Member}
    (hmb : memberOf program.composites 10 j = some mb) (hle : mb.offset ≤ 8) (l : List SrcPos) :
    locVal ⟨L, mA u b⟩ M (elemM j l) = some (.blk b (8 * i + mb.offset) .whole) := by
  have hD' := hD
  obtain ⟨blk, hb, h0, hal, hkd, hsz, -, -, -⟩ := hD'
  have hcs : L.comps (mA u b).unit = program.composites := hC
  rw [locVal_member, locVal_elemR hT hP hD hi6 hi]
  exact memberPtr_blk (X := ⟨L, mA u b⟩) (by rw [hcs]; exact hmb) (by rw [hcs]; exact compSize_rec) hle hb hal
    (by simp [Block.isObject, hkd]) (by omega)

/-- `(unsigned)(i + 1)`, `i = j < 6`. -/
theorem pureVal_castI1 {j : Nat} (hj : j < 6) (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (.mk (.conv .cast (.mk (.arith .add (.signed 32) (rdV "i" tI l[1]! l[2]!) (cI 1 l[3]!) false)
      tI .rvalue l[4]!) true false []) tU .rvalue l[5]!) = some ((j : Int) + 1) := by
  have hadd : pureVal ⟨L, mA u b⟩ M (.mk (.arith .add (.signed 32) (rdV "i" tI l[1]! l[2]!) (cI 1 l[3]!) false) tI
      .rvalue l[4]!) = some ((j : Int) + 1) := by
    rw [pureVal, pureVal_rdI hT hi]
    simp only [pureVal, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf]
    simp (config := { decide := true }) only [↓reduceIte]
    exact intArith_add_signed ⟨by omega, by omega⟩
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at hadd ⊢
  rw [hadd]
  simp (config := { decide := true }) only [↓reduceIte, Option.map_some]
  rw [convInt_uint hT (by omega) (by omega)]

/-- **`0x9e3779b9u * (unsigned)(i + 1)`**, `i = j < 6`: `key j`. -/
theorem pureVal_keyE {j : Nat} (hj : j < 6) (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (keyE l) = some (key j : Int) := by
  rw [pureVal_opU (show pureVal ⟨L, mA u b⟩ M (cU 2654435769 l[0]!) = some 2654435769 by simp [pureVal])
    (pureVal_castI1 hT hj hi l) rfl rfl, intArith_mul_unsigned, key_val hj]

/-- **`0x85ebca6bu ^ (unsigned)i`**, `i = j < 6`: `val j`. -/
theorem pureVal_valE {j : Nat} (hj : j < 6) (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (valE l) = some (val j : Int) := by
  have hcast : pureVal ⟨L, mA u b⟩ M (.mk (.conv .cast (rdV "i" tI l[1]! l[2]!) true false []) tU .rvalue l[3]!) =
      some ((j : Nat) : Int) := by
    have hr := pureVal_rdI (u := u) hT hi l[1]! l[2]!
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at hr ⊢
    rw [hr]
    simp (config := { decide := true }) only [↓reduceIte, Option.map_some]
    rw [convInt_uint hT (by omega) (by omega)]
  rw [pureVal_opU (show pureVal ⟨L, mA u b⟩ M (cU 2246822507 l[0]!) = some ((2246822507 : Nat) : Int) by
    simp [pureVal]) hcast rfl rfl, intArith_bitXor_u32 (by decide) (by omega)]
  rfl

/-- **`(const struct rec *)recs`**: the start of `recs`'s block. -/
theorem ptrVal_recsArg (hP : L.prog u = program) (hD : CellAt M b 48 16) (l : List SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (recsArg l) = some (.blk b 0 .whole) := by
  have hD' := hD
  obtain ⟨blk, hb, h0, hal, hkd, hsz, hdv, -, -⟩ := hD'
  rw [recsArg, ptrVal_pconv (ptrVal_recsD hT hP hD l[0]! l[1]!)]
  simp only [Ast.Expr.ty]
  exact castPtr_aligned hb hal (Nat.dvd_zero _) (show ptrAlign L.target (L.prog u) tcR ∣ blk.align by
    rw [ptrAlign_tcR hT hP]; exact Nat.dvd_trans (by decide) hdv)

/-- **The arguments of `checksum(recs, 6)`**: the start of `recs`'s block
and `6`. -/
theorem argVals_ckArgs (hP : L.prog u = program) (hD : CellAt M b 48 16) (l : List SrcPos) :
    argVals ⟨L, mA u b⟩ M [recsArg l, cI 6 l[5]!] = some [.ptr (.blk b 0 .whole), .int 6] := by
  have hpv : pureVal ⟨L, mA u b⟩ M (recsArg l) = none := by simp [pureVal, intConvKind]
  have h6 : pureVal ⟨L, mA u b⟩ M (cI 6 l[5]!) = some 6 := by simp [pureVal]
  simp only [argVals, argVal, hpv, ptrVal_recsArg hT hP hD l, h6, Option.map_some]
end

/-- The blocks `main`'s variables name: its locals' and the globals'. -/
theorem refBlock_mA {L : Linked} {u : Nat} {b : BlockId} {x : VarRef} {b' : BlockId}
    (h : refBlock ⟨L, mA u b⟩ x = some b') : b' = b ∨ b' = b + 1 ∨ b' = b + 2 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases hd : y = "recs"
    · subst hd; rw [mA_recs] at h; cases h; exact .inl rfl
    by_cases hs : y = "s"
    · subst hs; rw [mA_s] at h; cases h; exact .inr (.inl rfl)
    by_cases hi : y = "i"
    · subst hi; rw [mA_i] at h; cases h; exact .inr (.inr (.inl rfl))
    rw [bindFrom_locals_not _ (by simp [hd, hs, hi])] at h
    simp [Act.start] at h
  | .global s none => exact .inr (.inr (.inr ⟨s, h⟩))
  | .global _ (some _) => simp [refBlock] at h

end TrackerTheorems.Records
