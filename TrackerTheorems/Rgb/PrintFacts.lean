/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.PrintBody
import TrackerTheorems.Logic.PushedE
import VerifiedCCLogic.Arrays

/-!
# Facts about `print_rgb`'s body

Its local `i` and the block the body allocates for it, the activation
of the body, the values of the loop's condition and of the argument of
its call of `putchar` (`pureVal_digitR`: the read of `hex[d]`, for
`d = (v >> i) & 15u`, is the code of `hexDigit d`), and the digits the
loop prints in its first `j` passes (`hexPre`).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The local `i` and the activation -/

/-- `print_rgb`'s local `i`. -/
def prLV : LocalVar := ((Act.start 0 prDecl prBody).localVar "i").get!

theorem prLV_eq (u : Nat) (b : BlockId) : (prAct u b).localVar "i" = some prLV := by rfl

theorem prLV_type : prLV.type = tI := by rfl

/-- The activation of `print_rgb`'s body: `v` in the block `b`, `i` in
`b + 1`. -/
abbrev prBodyAct (u : Nat) (b : BlockId) : Act := (prAct u b).bind "i" (b + 1)

/-- Its context. -/
abbrev prCtx (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, prBodyAct u b⟩

theorem prBodyAct_fn (u : Nat) (b : BlockId) : (prBodyAct u b).fn = prDecl := by rfl
theorem prBodyAct_unit (u : Nat) (b : BlockId) : (prBodyAct u b).unit = u := by rfl
theorem prBodyAct_localVar (u : Nat) (b : BlockId) : (prBodyAct u b).localVar "i" = some prLV := by rfl
theorem prBodyAct_i (u : Nat) (b : BlockId) : (prBodyAct u b).locals "i" = some (b + 1) := by
  simp [Act.bind]
theorem prBodyAct_v (u : Nat) (b : BlockId) : (prBodyAct u b).locals "v" = some b := by
  simp [Act.bind, bindFrom]

/-- `i`'s block, allocated in `M`. -/
abbrev iAlloc (L : Linked) (u : Nat) (M : Mem) : Mem × BlockId :=
  M.alloc 4 (localAlign L.target (L.comps u) (L.enums u) prLV) (L.declTy u prLV.type)
    (.object true) .unit (regLikeIn prBody prLV)

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem iAlloc_eq (M : Mem) : iAlloc L u M = M.alloc 4 4 (L.declTy u prLV.type) (.object true) .unit (regLikeIn prBody prLV) := by
  simp only [iAlloc, prLV_type]
  rw [hT]; rfl

theorem allocLocals_pr {b : BlockId} {M : Mem} (hpl : ∃ pl, Consistent (iAlloc L u M).1 pl) :
    AllocLocals L (prAct u b) M ["i"] ((prAct u b).bind "i" M.next) (iAlloc L u M).1 [M.next] := by
  have h : AllocLocals L (prAct u b) M ["i"] ((prAct u b).bind "i" (iAlloc L u M).2) (iAlloc L u M).1
      [(iAlloc L u M).2] :=
    AllocLocals.cons (prLV_eq u b) (by rw [prLV_type, hT]; rfl) hpl .nil
  have e : (iAlloc L u M).2 = M.next := by simp [Mem.alloc]
  rwa [e] at h

theorem iAlloc_cellAt (M : Mem) : CellAt (iAlloc L u M).1 M.next 4 4 := by
  rw [iAlloc_eq hT]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)

theorem access_tI {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tI = some (.int 4 true, 4) := by rw [hT]; rfl
theorem access_tU {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tU = some (.int 4 false, 4) := by rw [hT]; rfl
theorem access_tCC {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tCC = some (.int 1 true, 1) := by rw [hT]; rfl

theorem width_tI : L.target.intWidth .int = 32 := by rw [hT]; rfl

theorem convInt_tI {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x :=
  convInt_signed (by decide) (by rw [hT]; rfl) (by rw [width_tI hT]; decide) (by rw [width_tI hT]; simpa using h0)
    (by rw [width_tI hT]; simpa using h1)
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem}

theorem pureVal_rdI (hT : L.target = Target.x86_64_linux) {x : Int} (hc : cellVal M (b + 1) 4 true 4 = some x)
    (l₁ l₂ : SrcPos) : pureVal (prCtx L u b) M (rdI l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl rfl (show refBlock (prCtx L u b) (.local "i") = some (b + 1) from prBodyAct_i u b)
    (access_tI hT), hc]

theorem pureVal_rdV (hT : L.target = Target.x86_64_linux) {v : Nat} (hc : cellVal M b 4 false 4 = some (v : Int))
    (l₁ l₂ : SrcPos) : pureVal (prCtx L u b) M (rdU "v" l₁ l₂) = some (v : Int) := by
  simp only [pureVal]
  rw [readVal_eq rfl rfl (show refBlock (prCtx L u b) (.local "v") = some b from prBodyAct_v u b)
    (access_tU hT), hc]

theorem pureVal_condR (hT : L.target = Target.x86_64_linux) {x : Int} (hc : cellVal M (b + 1) 4 true 4 = some x)
    (l : List SrcPos) : pureVal (prCtx L u b) M (condR l) = some (if 0 ≤ x then 1 else 0) := by
  rw [pureVal, pureVal_rdI hT hc]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, pureVal, QualType.ty, QualType.quals]

/-- The low four bits of `x`, through `unsigned` arithmetic. -/
theorem bitAnd15 (x : Nat) : (BitVec.ofInt 32 (x : Int) &&& BitVec.ofInt 32 15).toNat = x &&& 15 := by
  have e : BitVec.ofInt 32 (x : Int) = BitVec.ofNat 32 x := by simp
  rw [e, BitVec.toNat_and, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hj : j < 32
  · simp [hj]
  · have : (15 : Nat) < 2 ^ j := Nat.lt_of_lt_of_le (by decide : (15 : Nat) < 2 ^ 32) (Nat.pow_le_pow_right (by decide)
      (by omega))
    simp [hj, Nat.testBit_lt_two_pow this]

theorem pureVal_idxR (hT : L.target = Target.x86_64_linux) {v i : Nat} (hv : cellVal M b 4 false 4 = some (v : Int))
    (hi : cellVal M (b + 1) 4 true 4 = some (i : Int)) (hi32 : i < 32) (l : List SrcPos) :
    pureVal (prCtx L u b) M (idxR l) = some (((v >>> i) &&& 15 : Nat) : Int) := by
  have hshr : pureVal (prCtx L u b) M (opU .shr (rdU "v" l[0]! l[1]!) (rdI l[2]! l[3]!) l[4]!) =
      some ((v >>> i : Nat) : Int) := by
    rw [pureVal, pureVal_rdV hT hv, pureVal_rdI hT hi]
    simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf, intArith]
    have : ¬ ((i : Int) < 0 ∨ (32 : Int) ≤ i) := by omega
    simp (config := { decide := true }) [this, Nat.shiftRight_eq_div_pow]
  rw [pureVal, hshr]
  simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf, pureVal]
  simp (config := { decide := true }) only [intArith, ↓reduceIte, bitAnd15]
end

/-! ### `hex` -/

/-- The unit's declaration of `hex`, as `namedObj` finds it. -/
def hexG : GlobalVar := (program.globals.toList.find? (·.symbol == "hex")).get!

theorem find_hex : program.globals.toList.find? (·.symbol == "hex") = some hexG := by rfl

theorem hexG_type : hexG.type = tHex := by rfl

/-- The table's digits, as bytes. -/
theorem hexBytes_digit : ∀ d, d < 16 →
    hexBytes.getD d .undef = .int (BitVec.ofNat 8 (hexDigit d).toNat) ∧
      intOfBytes true [BitVec.ofNat 8 (hexDigit d).toNat] = ((hexDigit d).toNat : Int) ∧
      (hexDigit d).toNat < 128 ∧ BitVec.ofInt 32 ((hexDigit d).toNat : Int) = Common.charArg (hexDigit d) := by
  decide

/-- `hex`'s block, as `HexBlock` gives it, passes the decay's check. -/
theorem HexBlock.decayOK {bh : BlockId} {M : Mem} (h : HexBlock bh M) :
    ∃ blk, M.blocks bh = some blk ∧ DecayOK blk 17 1 ∧ VerifiedCC.Logic.blockVolFree blk = true ∧
      ∀ d, d < 16 → blk.contents d = .int (BitVec.ofNat 8 (hexDigit d).toNat) := by
  obtain ⟨blk, hb, hi, -, hk, ha, -⟩ := h
  refine ⟨blk, hb, ⟨hi.alive, by simp [Block.isObject, hk], by rw [hi.size]; exact Nat.le_refl _, .inl (by simp)⟩, hi.vol,
    fun d hd => ?_⟩
  rw [hi.contents]; exact (hexBytes_digit d hd).1

theorem decayExtent_hex {L : Linked} (hT : L.target = Target.x86_64_linux) (a : Act) (M : Mem) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "hex" none)) tHex .lvalue l) = (0, 1) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .char) (q := { const := true }) (an := none)
    (n := 17) (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **The argument of the loop's call**: `hex[(v >> i) & 15u]`, as an
`int`, is the code of the digit `hexDigit ((v >>> i) &&& 15)`. -/
theorem pureVal_digitR {L : Linked} {u : Nat} {b bh : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[u]? = some program) (hres : L.resolve u "hex" = some bh) (hh : HexBlock bh M) {v i : Nat}
    (hv : cellVal M b 4 false 4 = some (v : Int)) (hi : cellVal M (b + 1) 4 true 4 = some (i : Int)) (hi32 : i < 32)
    (l : List SrcPos) :
    pureVal (prCtx L u b) M (digitR l) = some ((hexDigit ((v >>> i) &&& 15)).toNat : Int) := by
  obtain ⟨blk, hb, hok, hvol, hc⟩ := hh.decayOK
  have hd : (v >>> i) &&& 15 < 16 := Nat.lt_succ_of_le (Nat.and_le_right)
  obtain ⟨-, hint, hlt, -⟩ := hexBytes_digit _ hd
  have hsz := hok.2.2.1
  have hrd := pureVal_globalElem (X := prCtx L u b) (m := M) (sz := 1) (sb := true) (el := tCC) (t := tHex)
    (pt := tPCC) (pt' := tPCC) (ty := tC) (cat := .rvalue) (f₁ := false) (f₂ := false) (f₃ := false) (f₄ := false) (rp := []) (rp₂ := [])
    (l := l[0]!) (l₁ := l[1]!) (l₂ := l[2]!) (l₃ := l[3]!) (l₄ := l[4]!)
    hu find_hex hexG_type rfl rfl rfl hres hb (by rw [decayExtent_hex hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩)
    (pureVal_idxR hT hv hi hi32 (l.drop 6)) (by omega) (by omega) rfl (access_tCC hT)
  have hcell := cellValAt_oneByte (s := true) hb hok.1 hok.2.1 (k := (v >>> i) &&& 15) (by omega) hvol (hc _ hd)
  have e : ((((v >>> i) &&& 15 : Nat) : Int) * (1 : Nat)).toNat = (v >>> i) &&& 15 := by omega
  rw [e, hcell, hint] at hrd
  rw [pureVal]
  · rw [hrd]
    simp only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) [convInt_tI hT (x := ((hexDigit ((v >>> i) &&& 15)).toNat : Int)) (by omega)
      (by omega)]
  · intro _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h
end TrackerTheorems.Rgb
