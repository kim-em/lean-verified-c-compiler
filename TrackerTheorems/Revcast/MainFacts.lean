/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.RvCall
import TrackerTheorems.Logic.PutcharCall
import VerifiedCCLogic.Arrays

/-!
# Facts of `main`'s body

What the proof of `main` assumes of the link (`MLink`: `text`'s,
`putchar`'s and `reverse`'s blocks 0, 1 and 2, `reverse`'s link facts,
`putchar`'s contract and a definition the environment may fix); `main`'s
locals `i` and `start`, `int`s in the blocks `b` and `b + 1` of the
activation `mA u b`; and the values of its expressions: the locals'
(`pv_mrd`), `text` decayed, the start of its block (C17 6.3.2.1p3;
`ptrVal_txDecay`), `text + x`, byte `x`'s address (C17 6.5.6p8;
`ptrVal_txAdd`), `text[i]`, the byte `i` read as a `char` (C17
6.5.2.1p2; `pv_txAt`), the comparisons of it, promoted to `int` (C17
6.3.1.1p2; `pv_txCmp`), the separator test `text[i] == ' ' || text[i] ==
'\0'` (C17 6.5.14p3–4; `condVal_sep`), and the arguments of
`reverse(text + start, i - start)` (`argVals_rv`).
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **What the proof of `main` assumes of the link and environment**, for
the unit `u` (module documentation). -/
structure MLink (L : Linked) (E : EnvSpec) (u : Nat) : Prop where
  rv : RvLink L u
  txUnit : ∃ P g, L.units[u]? = some P ∧ P.globals.toList.find? (·.symbol == "text") = some g ∧ g.type = tText
  resolveTx : L.resolve u "text" = some 0
  resolvePc : L.resolve u "putchar" = some 1
  resolveRv : L.resolve u "reverse" = some 2
  contract : E.contract "putchar" = Libc.putchar
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true
  d₀ : ∃ d, PutDef L E u pcFty d
  pre : E.PreTrue

theorem MLink.target {L : Linked} {E : EnvSpec} {u : Nat} (h : MLink L E u) : L.target = Target.x86_64_linux :=
  h.rv.target

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `i` in the block `b`, `start` in `b + 1`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["i", "start"] b

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x = "i" ∨ x = "start") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x = "i" ∨ x = "start") :
    (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some b :=
  bindFrom_locals (xs := ["i", "start"]) b 0 (by decide) (by decide)

theorem mA_start (u : Nat) (b : BlockId) : (mA u b).locals "start" = some (b + 1) :=
  bindFrom_locals (xs := ["i", "start"]) b 1 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem declVol_mA {x : String} (hx : x = "i" ∨ x = "start") : declVol ⟨L, mA u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl <;> rfl

theorem mLV_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : x = "i" ∨ x = "start") :
    IntVar L.target (mLV x) 4 true := by
  rw [hT]; rcases hx with rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

/-- `main`'s locals, automatic objects. -/
theorem mainLocals (hT : L.target = Target.x86_64_linux) : ∀ x ∈ ["i", "start"], ∃ lv n al,
    (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) (L.enums (Act.start u mainDecl mainBody).unit) lv n al := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  exact ⟨_, 4, 4, mLV_eq u hx, (mLV_int hT hx).obj.local _ _⟩
end

/-! ### The values -/

section
variable {X : Ctx} {m : Mem}

theorem pv_const {v : Int} {t : QualType} {cat : ValueCat} {l : SrcPos} :
    pureVal X m (.mk (.intConst v) t cat l) = some v := by
  simp [pureVal]

theorem pv_arith {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {s : Bool} {w : Nat} {x y : Int} (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hk : arithIntOf k = some (s, w)) (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.arith o k a b fe) ty cat l) = intArith o s w x y := by
  simp [pureVal, ha, hb, hk, hx, hy]

theorem pv_cmp {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {x y : Int} (hk : cmpIsInt k = true) (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.cmp o k a b fe) ty cat l) = some (if cmpNum o x y then 1 else 0) := by
  simp [pureVal, hk, ha, hb, hx, hy]

theorem pv_conv {k : ConvKind} {e : Ast.Expr} {cst fe : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {k₂ : IntKind} {x : Int} (hk : intConvKind k = true) (he : intTy e.ty = true) (hty : ty.ty = .int k₂)
    (hk' : k ≠ .lvalue) (hx : pureVal X m e = some x) :
    pureVal X m (.mk (.conv k e cst fe []) ty cat l) = some (convInt X.L.target k₂ x) := by
  cases k <;> simp_all [pureVal, intConvKind]
end

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- An `int` local's value. -/
theorem pv_mrd {x : String} (hx : x = "i" ∨ x = "start") {c : BlockId} (hc : (mA u b).locals x = some c)
    {v : Int} (hv : cellVal M c 4 true 4 = some v) (l₁ l₂ : SrcPos) : pureVal ⟨L, mA u b⟩ M (rdL x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_mA hx) (by simpa [refBlock] using hc) (access_int hT), hv]

/-- The extent the decay of `text` checks: no bytes, at `char`'s
alignment. -/
theorem decayExtent_text (a : Act) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "text" none)) tText .lvalue l) = (0, 1) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .char) (q := {}) (an := none)
    (n := 31) (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **`text`, decayed**: the start of its block. -/
theorem ptrVal_txDecay (hr : L.resolve u "text" = some 0) (hD : TxBlk M) (l₁ l₂ : SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (txDecay l₁ l₂) = some (.blk 0 0 .whole) := by
  obtain ⟨blk, hb, ha, hk, hs, -, -⟩ := hD
  refine ptrVal_decay rfl (show refBlock ⟨L, mA u b⟩ (.global "text" none) = some 0 from hr) hb ?_
  show DecayOK blk (decayExtent L (mA u b) M _).1 (decayExtent L (mA u b) M _).2
  rw [decayExtent_text hT]
  exact ⟨ha, by simp [Block.isObject, hk], by omega, .inl (Nat.one_dvd _)⟩

/-- **`text + x`**, `x` an `int` local holding `j ≤ 31`: byte `j`'s
address in `text`'s block. -/
theorem ptrVal_txAdd (hr : L.resolve u "text" = some 0) (hD : TxBlk M) {x : String} (hx : x = "i" ∨ x = "start")
    {c : BlockId} (hc : (mA u b).locals x = some c) {j : Nat} (hj : j ≤ 31)
    (hv : cellVal M c 4 true 4 = some (j : Int)) (l : List SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (txAdd x l) = some (.blk 0 j .whole) := by
  have hD' := hD
  obtain ⟨blk, hb, ha, hk, hs, -, -⟩ := hD'
  rw [txAdd, ptrVal_ptrAdd (ptrVal_txDecay hT hr hD _ _) (pv_mrd hT hx hc hv _ _) hb ha
    (by simp [Block.isObject, hk]) (Nat.zero_le _) (by omega) (by omega)]
  congr 2; omega

/-- **`text[i]`**, `i = j < 31`: byte `j` of `text`'s block, read as a
`char`. -/
theorem pv_txAt {E : EnvSpec} (hL : MLink L E u) (hD : TxBlk M) {j : Nat} (hj : j < 31) (hi : cellVal M b 4 true 4 = some (j : Int))
    (l : List SrcPos) : pureVal ⟨L, mA u b⟩ M (txAt l) = cellValAt M 0 j 1 true 1 := by
  obtain ⟨P, g, hu, hg, hgt⟩ := hL.txUnit
  rw [txAt, pureVal_derefInt rfl (volFree_globalElem (X := ⟨L, mA u b⟩) hu hg hgt rfl rfl)
    (ptrVal_txAdd hT hL.resolveTx hD (.inl rfl) (mA_i u b) (by omega) hi _) (by rw [hT]; rfl)]
  rfl

/-- **`text[i] o c`**, `text[i]` promoted to `int` (C17 6.3.1.1p2), `i =
j < 31`, `text`'s bytes the `char`s of `g`. -/
theorem pv_txCmp {E : EnvSpec} (hL : MLink L E u) (hD : TxBlk M) {g : Nat → Int} (hg : TxHas M g) (hc : Chars g) {j : Nat}
    (hj : j < 31) (hi : cellVal M b 4 true 4 = some (j : Int)) (o : CmpOp) (k : Int) (l : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (txCmp o k l) = some (if cmpNum o (g j) k then 1 else 0) := by
  have hat : pureVal ⟨L, mA u b⟩ M (txAt [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!]) = some (g j) := by
    rw [pv_txAt hT hL hD hj hi, hg j hj]
  have hpr := pv_conv (X := ⟨L, mA u b⟩) (m := M) (k := .intPromotion) (cst := false) (fe := false) (ty := tInt)
    (cat := .rvalue) (l := l[7]!) (k₂ := .int) rfl rfl rfl (by decide) hat
  rw [convInt_int hT (by have := hc j; omega) (by have := hc j; omega)] at hpr
  exact pv_cmp rfl rfl rfl hpr pv_const

/-- **The separator test** `text[i] == ' ' || text[i] == '\0'` (C17
6.5.14p3–4). -/
theorem condVal_sep {E : EnvSpec} (hL : MLink L E u) (hD : TxBlk M) {g : Nat → Int} (hg : TxHas M g) (hc : Chars g) {j : Nat}
    (hj : j < 31) (hi : cellVal M b 4 true 4 = some (j : Int)) (l₁ l₂ : List SrcPos) (lo : SrcPos) :
    condVal ⟨L, mA u b⟩ M (.mk (.logOr (txCmp .eq 32 l₁) (txCmp .eq 0 l₂)) tInt .rvalue lo) =
      some (if g j = 32 ∨ g j = 0 then 1 else 0) := by
  rw [condVal.eq_4, condVal_of_pureVal (pv_txCmp hT hL hD hg hc hj hi .eq 32 l₁),
    condVal_of_pureVal (pv_txCmp hT hL hD hg hc hj hi .eq 0 l₂)]
  by_cases h1 : g j = 32 <;> by_cases h2 : g j = 0 <;> simp [cmpNum, h1, h2]

/-- **The arguments of `reverse(text + start, i - start)`**, `i` holding
`j ≤ 31` and `start` holding `s ≤ j`: byte `s`'s address and `j - s`. -/
theorem argVals_rv {E : EnvSpec} (hL : MLink L E u) (hD : TxBlk M) {j s : Nat} (hj : j ≤ 31) (hs : s ≤ j)
    (hi : cellVal M b 4 true 4 = some (j : Int)) (hst : cellVal M (b + 1) 4 true 4 = some (s : Int))
    (la ld : List SrcPos) :
    argVals ⟨L, mA u b⟩ M [txAdd "start" la, .mk (.arith .sub (.signed 32) (rdL "i" ld[0]! ld[1]!)
      (rdL "start" ld[2]! ld[3]!) false) tInt .rvalue ld[4]!] = some [.ptr (.blk 0 s .whole), .int ((j - s : Nat) : Int)] := by
  have hpv : pureVal ⟨L, mA u b⟩ M (txAdd "start" la) = none := by simp [pureVal]
  have hsub : pureVal ⟨L, mA u b⟩ M (.mk (.arith .sub (.signed 32) (rdL "i" ld[0]! ld[1]!)
      (rdL "start" ld[2]! ld[3]!) false) tInt .rvalue ld[4]!) = some ((j - s : Nat) : Int) := by
    rw [pv_arith rfl rfl rfl (pv_mrd hT (.inl rfl) (mA_i u b) hi _ _) (pv_mrd hT (.inr rfl) (mA_start u b) hst _ _),
      intArith_sub_signed ⟨by simp; omega, by simp; omega⟩]
    congr 1; omega
  simp only [argVals, argVal, hpv, ptrVal_txAdd hT hL.resolveTx hD (.inr rfl) (mA_start u b) (by omega) hst,
    hsub, Option.map_some]
end

end TrackerTheorems.Revcast
