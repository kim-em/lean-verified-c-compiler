/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Words.CkCall
import TrackerTheorems.Logic.HexLoop
import VerifiedCCLogic.AssignLv

/-!
# Facts of `main`'s body

`main`'s locals `data`, `s` and `i`, their blocks `b`, `b + 1` and
`b + 2` in the activation `mA u b`: `data` an automatic array of 32
bytes aligned to 16 (`LocalObj`), `s` an `unsigned`, `i` an `int`. The
values of the fill loop's expressions: its test `i < 8`
(`pureVal_ltC`), the location of `data[i]`, `4 i` bytes into `data`'s
block (C17 6.5.2.1p2, 6.3.2.1p3, 6.5.6p8; `locVal_elemD`), and the value
stored there, `word i` (C17 6.3.1.3p1 for the conversion of `i + 1`,
in range; 6.2.5p9 for the wrapping multiplication; `pureVal_fillR`); and
`data` converted to `const unsigned *`, the start of its block, for the
call of `checksum` (C17 6.3.2.3p2; `ptrVal_dataArg`).
-/

namespace TrackerTheorems.Words

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `data` in the block `b`, `s` in `b + 1`, `i` in
`b + 2`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["data", "s", "i"] b

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x = "data" ∨ x = "s" ∨ x = "i") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mLV_data_type : (mLV "data").type = tData := rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x = "data" ∨ x = "s" ∨ x = "i") :
    (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mA_data (u : Nat) (b : BlockId) : (mA u b).locals "data" = some b :=
  bindFrom_locals (xs := ["data", "s", "i"]) b 0 (by decide) (by decide)

theorem mA_s (u : Nat) (b : BlockId) : (mA u b).locals "s" = some (b + 1) :=
  bindFrom_locals (xs := ["data", "s", "i"]) b 1 (by decide) (by decide)

theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some (b + 2) :=
  bindFrom_locals (xs := ["data", "s", "i"]) b 2 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem declVol_mA {x : String} (hx : x = "data" ∨ x = "s" ∨ x = "i") :
    declVol ⟨L, mA u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mLV_data_obj (hT : L.target = Target.x86_64_linux) {es : Array LeanCFrontend.Ast.EnumInfo} (cs : Array Composite) :
    LocalObj L.target cs es (mLV "data") 32 16 := by
  rw [hT]; exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, .inr (by decide), by decide⟩

theorem mLV_s_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "s") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_i_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "i") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

/-- `main`'s locals, automatic objects. -/
theorem mainLocals (hT : L.target = Target.x86_64_linux) : ∀ x ∈ ["data", "s", "i"], ∃ lv n al,
    (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) (L.enums (Act.start u mainDecl mainBody).unit) lv n al := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨_, 32, 16, mLV_eq u (.inl rfl), mLV_data_obj hT _⟩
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

/-! ### `data`'s block -/

/-- **Element `j < 8` of `data`** is a slot of 4 bytes aligned to 4, in a
block of at least 32 bytes aligned to a multiple of 16. -/
theorem slotAt_elem {M : Mem} {b : BlockId} (h : CellAt M b 32 16) {j : Nat} (hj : j < 8) :
    SlotAt M b (4 * j) 4 4 := by
  obtain ⟨blk, hb, h0, hal, hkd, hsz, hdv, -, hvol, hcf⟩ := h
  exact ⟨blk, hb, ⟨by decide, hal, by simp [Block.isObject, hkd], by omega,
    .inl (Nat.dvd_trans (by decide) hdv), Nat.dvd_mul_right 4 j, by decide, hvol⟩,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, hkd]) hcf _ _⟩

/-! ### The values -/

/-- `data[i]` names no `volatile` object. -/
theorem volFree_elemD {L : Linked} {u : Nat} {b : BlockId} (l : List SrcPos) :
    volFree ⟨L, mA u b⟩ (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (lvV "data" tData l[0]!) false false [])
      tPU .rvalue l[1]!) (rdV "i" tI l[2]! l[3]!) 4 false) tPU .rvalue l[4]!) true) tU .lvalue l[5]!) = true := by
  simp [volFree, namedObj, ptrObj, pendAcc, subscriptObj, mLV_eq u (.inl rfl), mLV_data_type]
  constructor <;> rfl

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pureVal_rdI {j : Int} (hi : cellVal M (b + 2) 4 true 4 = some j) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (rdV "i" tI l₁ l₂) = some j :=
  pureVal_rdInt rfl (declVol_mA (.inr (.inr rfl))) (mA_i u b) (access_mI hT) hi

/-- **`i < 8`**, in `main`'s fill loop. -/
theorem pureVal_ltC {j : Nat} (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (lc : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (ltI (cI 8 lc[3]!) lc) = some (if (j : Int) < 8 then 1 else 0) := by
  rw [pureVal, pureVal_rdI hT hi, show pureVal ⟨L, mA u b⟩ M (cI 8 lc[3]!) = some 8 by simp [pureVal]]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]

/-- The extent the decay of `data` checks: no bytes, at `unsigned`'s
alignment. -/
theorem decayExtent_data (a : Act) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.local "data")) tData .lvalue l) = (0, 4) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .uint) (q := {}) (an := none)
    (n := 8) (sz := 4) (al := 4) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **`data`, decayed**: the start of its block. -/
theorem ptrVal_dataD (hD : CellAt M b 32 16) {f₁ f₂ : Bool} {rp} {pt : QualType} {cat : ValueCat} (l l' : SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (.mk (.conv .arrayDecay (lvV "data" tData l) f₁ f₂ rp) pt cat l') = some (.blk b 0 .whole) := by
  obtain ⟨blk, hb, h0, hal, hkd, -, hdv, -, -⟩ := hD
  refine ptrVal_decay rfl (mA_data u b) hb ?_
  show DecayOK blk (decayExtent L (mA u b) M _).1 (decayExtent L (mA u b) M _).2
  rw [decayExtent_data hT]
  exact ⟨hal, by simp [Block.isObject, hkd], Nat.zero_le _, Nat.dvd_trans (by decide) hdv⟩

/-- **`data[i]`**, `i = j < 8`: `4 j` bytes into `data`'s block. -/
theorem locVal_elemD (hD : CellAt M b 32 16) {j : Nat} (hj : j < 8)
    (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    locVal ⟨L, mA u b⟩ M (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (lvV "data" tData l[0]!) false false [])
      tPU .rvalue l[1]!) (rdV "i" tI l[2]! l[3]!) 4 false) tPU .rvalue l[4]!) true) tU .lvalue l[5]!) =
      some (.blk b (4 * j) .whole) := by
  have hD' := hD
  obtain ⟨blk, hb, h0, hal, hkd, hsz, -, -, -⟩ := hD'
  rw [locVal_deref, ptrVal_ptrAdd (ptrVal_dataD hT hD _ _) (pureVal_rdI hT hi _ _) hb hal
    (by simp [Block.isObject, hkd]) (Nat.zero_le _) (by omega) (by omega)]
  congr 2; omega

/-- **`0x9e3779b9u * (unsigned)(i + 1)`**, `i = j < 8`: `word j`. -/
theorem pureVal_fillR {j : Nat} (hj : j < 8) (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (opU .mul (.mk (.intConst 2654435769) tU .rvalue l[6]!)
      (.mk (.conv .cast (.mk (.arith .add (.signed 32) (rdV "i" tI l[7]! l[8]!) (cI 1 l[9]!) false) tI .rvalue l[10]!)
        true false []) tU .rvalue l[11]!) l[12]!) = some (word j : Int) := by
  have hadd : pureVal ⟨L, mA u b⟩ M (.mk (.arith .add (.signed 32) (rdV "i" tI l[7]! l[8]!) (cI 1 l[9]!) false) tI
      .rvalue l[10]!) = some ((j : Int) + 1) := by
    rw [pureVal, pureVal_rdI hT hi]
    simp only [pureVal, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf]
    simp (config := { decide := true }) only [↓reduceIte]
    exact intArith_add_signed ⟨by omega, by omega⟩
  have hcast : pureVal ⟨L, mA u b⟩ M (.mk (.conv .cast (.mk (.arith .add (.signed 32) (rdV "i" tI l[7]! l[8]!)
      (cI 1 l[9]!) false) tI .rvalue l[10]!) true false []) tU .rvalue l[11]!) = some ((j : Int) + 1) := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at hadd ⊢
    rw [hadd]
    simp (config := { decide := true }) only [↓reduceIte, Option.map_some]
    rw [convInt_uint hT (by omega) (by omega)]
  rw [pureVal_opU (show pureVal ⟨L, mA u b⟩ M (.mk (.intConst 2654435769) tU .rvalue l[6]!) = some 2654435769 by
    simp [pureVal]) hcast rfl rfl, intArith_mul_unsigned, word_val hj]

/-- **`(const unsigned *)data`**: the start of `data`'s block. -/
theorem ptrVal_dataArg (hD : CellAt M b 32 16) (l : List SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (dataArg l) = some (.blk b 0 .whole) := by
  have hD' := hD
  obtain ⟨blk, hb, h0, hal, hkd, hsz, hdv, -, -⟩ := hD'
  rw [dataArg, ptrVal_pconv (ptrVal_dataD hT hD l[0]! l[1]!)]
  simp only [Ast.Expr.ty]
  have ha : ptrAlign L.target (L.prog u) tcU = 4 := by rw [hT]; rfl
  exact castPtr_aligned hb hal (Nat.dvd_zero _) (show ptrAlign L.target (L.prog u) tcU ∣ blk.align by
    rw [ha]; exact Nat.dvd_trans (by decide) hdv)

/-- **The arguments of `checksum(data, 8)`**: the start of `data`'s block
and `8`. -/
theorem argVals_ckArgs (hD : CellAt M b 32 16) (l : List SrcPos) :
    argVals ⟨L, mA u b⟩ M [dataArg l, cI 8 l[5]!] = some [.ptr (.blk b 0 .whole), .int 8] := by
  have hpv : pureVal ⟨L, mA u b⟩ M (dataArg l) = none := by simp [pureVal, intConvKind]
  have h8 : pureVal ⟨L, mA u b⟩ M (cI 8 l[5]!) = some 8 := by simp [pureVal]
  simp only [argVals, argVal, hpv, ptrVal_dataArg hT hD l, h8, Option.map_some]
end

/-- The blocks `main`'s variables name: its locals' and the globals'. -/
theorem refBlock_mA {L : Linked} {u : Nat} {b : BlockId} {x : VarRef} {b' : BlockId}
    (h : refBlock ⟨L, mA u b⟩ x = some b') : b' = b ∨ b' = b + 1 ∨ b' = b + 2 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases hd : y = "data"
    · subst hd; rw [mA_data] at h; cases h; exact .inl rfl
    by_cases hs : y = "s"
    · subst hs; rw [mA_s] at h; cases h; exact .inr (.inl rfl)
    by_cases hi : y = "i"
    · subst hi; rw [mA_i] at h; cases h; exact .inr (.inr (.inl rfl))
    rw [bindFrom_locals_not _ (by simp [hd, hs, hi])] at h
    simp [Act.start] at h
  | .global s none => exact .inr (.inr (.inr ⟨s, h⟩))
  | .global _ (some _) => simp [refBlock] at h

end TrackerTheorems.Words
