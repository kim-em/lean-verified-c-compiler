/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.Sum
import TrackerTheorems.Logic.HexLoop
import TrackerTheorems.Logic.CompoundCallN
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.InitAgg

/-!
# Facts of `main`'s body

`main`'s locals `w`, `total`, `i` and `k`, their blocks `b` to `b + 3`
in the activation `mA u b`: `w` a `union word` of 8 bytes aligned to 8
(`LocalObj`), `total` an `unsigned`, `i` and `k` `int`s. The values of
the body's expressions: `w.n`'s location, the start of `w`'s block
(C17 6.5.2.3p3, the union's members at offset 0, 6.7.2.1p16;
`locVal_wn`), the decay of `w.b`, the same pointer (6.3.2.1p3;
`ptrVal_wb`), byte `k` of `w` after a store to `w.n`, the byte of the
stored value (`cellValAt_setMem_byte`: x86-64 stores low byte first),
`w.b[k]` (`pureVal_wByte`), `hex[d]` for an index of value `d < 16`
(`pureVal_hexArg`), and the arguments of `sum_bytes(w.b, 8)`
(`argVals_sbArgs`, the pointer converted to `const unsigned char *`,
6.3.2.3p2).
-/

namespace TrackerTheorems.Endian

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### Types and expressions -/

/-- `union word`. -/
abbrev tW : QualType := .mk (.composite 10) {} none
/-- `unsigned char`. -/
abbrev tUC : QualType := .mk (.int .uchar) {} none
/-- `unsigned char[8]`, `w.b`'s type. -/
abbrev tB8 : QualType := .mk (.array tUC (.fixed 8)) {} none
/-- `unsigned char *`. -/
abbrev tPUC : QualType := .mk (.pointer tUC) {} none

/-- The rvalue of the local `x` of type `t`. -/
abbrev rdV (x : String) (t : QualType) (l : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `w.b`, decayed. -/
abbrev wB (lw lb : SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.member (.mk (.var (.local "w")) tW .lvalue lw) 10 1) tB8 .lvalue lb) false false [])
    tPUC .rvalue lb

/-- `w.b[k]`, read. -/
abbrev wByte (lw lb lk lp : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (wB lw lb) (rdV "k" tI lk) 1 false) tPUC .rvalue lp) true) tUC
    .lvalue lp) false false []) tUC .rvalue lp

/-- `w.b[k]`, promoted to `int`. -/
abbrev wByteI (lw lb lk lp : SrcPos) : Expr :=
  .mk (.conv .intPromotion (wByte lw lb lk lp) false false []) tI .rvalue lp

/-- `hex[idx]`, converted to `int`. -/
abbrev hexArg (idx : Expr) (lh lq : SrcPos) : Expr :=
  .mk (.conv .assign
    (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (hxDecay lh lh) idx 1 false) hxPCC .rvalue lq) true) hxCC
      .lvalue lq) false false []) hxC .rvalue lq) false false []) hxI .rvalue lq

/-- `(const unsigned char *)w.b`. -/
abbrev wArg (lw lb : SrcPos) : Expr := .mk (.conv .pointerToPointer (wB lw lb) false false []) tPcUC .rvalue lb

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `w`, `total`, `i`, `k` in the blocks `b` to `b + 3`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["w", "total", "i", "k"] b

/-- The names of `main`'s locals. -/
abbrev mNames (x : String) : Prop := x = "w" ∨ x = "total" ∨ x = "i" ∨ x = "k"

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : mNames x) : (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : mNames x) : (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem mA_w (u : Nat) (b : BlockId) : (mA u b).locals "w" = some b :=
  bindFrom_locals (xs := ["w", "total", "i", "k"]) b 0 (by decide) (by decide)
theorem mA_total (u : Nat) (b : BlockId) : (mA u b).locals "total" = some (b + 1) :=
  bindFrom_locals (xs := ["w", "total", "i", "k"]) b 1 (by decide) (by decide)
theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some (b + 2) :=
  bindFrom_locals (xs := ["w", "total", "i", "k"]) b 2 (by decide) (by decide)
theorem mA_k (u : Nat) (b : BlockId) : (mA u b).locals "k" = some (b + 3) :=
  bindFrom_locals (xs := ["w", "total", "i", "k"]) b 3 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem declVol_mA {x : String} (hx : mNames x) : declVol ⟨L, mA u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem mLV_w_obj (hT : L.target = Target.x86_64_linux) (hC : L.comps u = program.composites) :
    LocalObj L.target (L.comps u) (L.enums u) (mLV "w") 8 8 := by
  rw [hT, hC]; exact ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide, by decide, .inl (by decide), by decide⟩

theorem mLV_total_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "total") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem mLV_i_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "i") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem mLV_k_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "k") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

/-- `main`'s locals, automatic objects. -/
theorem mainLocals (hT : L.target = Target.x86_64_linux) (hC : L.comps u = program.composites) :
    ∀ x ∈ ["w", "total", "i", "k"], ∃ lv n al, (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) (L.enums (Act.start u mainDecl mainBody).unit) lv n al := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨_, 8, 8, mLV_eq u (.inl rfl), mLV_w_obj hT hC⟩
  · exact ⟨_, 4, 4, mLV_eq u (.inr (.inl rfl)), (mLV_total_int hT).obj.local _ _⟩
  · exact ⟨_, 4, 4, mLV_eq u (.inr (.inr (.inl rfl))), (mLV_i_int hT).obj.local _ _⟩
  · exact ⟨_, 4, 4, mLV_eq u (.inr (.inr (.inr rfl))), (mLV_k_int hT).obj.local _ _⟩

/-- The hexadecimal loop's variables: `total`, the value, and `k`, the counter. -/
theorem hexVars_mA : HexVars L (mA u b) "total" "k" (b + 1) (b + 3) where
  bi := mA_k u b
  bv := mA_total u b
  voli := declVol_mA (.inr (.inr (.inr rfl)))
  volv := declVol_mA (.inr (.inl rfl))

theorem access_tUL {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tUL = some (.int 8 false, 8) := by
  rw [hT]; rfl
end

/-! ### `w`'s block -/

/-- **Byte `k` of `w` after the store of `x` to `w.n`**: byte `k` of `x`,
low byte first. -/
theorem cellValAt_setMem_byte {M : Mem} {b : BlockId} (hc : CellAt M b 8 8) {x : Nat} (hx : x < 2 ^ 64) {k : Nat}
    (hk : k < 8) :
    cellValAt (setMem M b 0 ((bytesOfInt 8 (x : Int)).map VerifiedCC.C.AByte.int)) b k 1 false 1 =
      some (byteAt x k : Int) := by
  obtain ⟨blk, hb, hok⟩ := hc
  have hct : (Mem.setBytes blk 0 ((bytesOfInt 8 (x : Int)).map VerifiedCC.C.AByte.int)).contents k =
      .int ((BitVec.ofInt (8 * 8) (x : Int)).extractLsb' (8 * k) 8) := by
    simp [Mem.setBytes, bytesOfInt, hk]
  rw [cellValAt_oneByte (setMem_blocks_self hb) (by simpa [Mem.setBytes] using hok.2.1)
    (by simp [Mem.setBytes, Block.isObject, hok.2.2.1]) (by simp [Mem.setBytes]; have := hok.2.2.2.1; omega)
    (by simpa [Mem.setBytes, blockVolFree] using hok.2.2.2.2.2.2.1) hct]
  congr 1
  simp only [intOfBytes, Bool.false_eq_true, ↓reduceIte, natOfBytes, Nat.mul_zero, Nat.add_zero, byteAt]
  rw [BitVec.extractLsb'_toNat]
  have e : BitVec.ofInt (8 * 8) (x : Int) = BitVec.ofNat 64 x := by simp
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow]

/-- `w`'s 8 bytes hold those of `x`. -/
def WBytes (M : Mem) (b : BlockId) (x : Nat) : Prop := ∀ k, k < 8 → cellValAt M b k 1 false 1 = some (byteAt x k : Int)

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hC : L.comps u = program.composites)
include hT hC

theorem memberPtr_w {i : Nat} (hi : i = 0 ∨ i = 1) (hD : CellAt M b 8 8) :
    memberPtr ⟨L, mA u b⟩ M 10 i (.blk b 0 .whole) = some (.blk b 0 .whole) := by
  obtain ⟨blk, hb, hok⟩ := hD
  have hcs : L.comps (mA u b).unit = program.composites := hC
  have hmb : ∃ mb, memberOf (L.comps (mA u b).unit) 10 i = some mb ∧ mb.offset = 0 := by
    rw [hcs]; rcases hi with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨mb, hmb, hoff⟩ := hmb
  have := memberPtr_blk (X := ⟨L, mA u b⟩) (m := M) (off := 0) (sz := 8) hmb (by rw [hcs]; rfl) (by rw [hoff]; decide) hb
    hok.2.1 (by simp [Block.isObject, hok.2.2.1]) (by have := hok.2.2.2.1; omega)
  rw [this, hoff]

/-- **`w.n`'s location**: the start of `w`'s block. -/
theorem locVal_wn (hD : CellAt M b 8 8) (lw ln : SrcPos) :
    locVal ⟨L, mA u b⟩ M (.mk (.member (.mk (.var (.local "w")) tW .lvalue lw) 10 0) tUL .lvalue ln) =
      some (.blk b 0 .whole) := by
  rw [locVal_member, locVal_var (b := b) (by simp [refBlock, mA_w])]
  exact memberPtr_w hT hC (.inl rfl) hD

theorem volFree_wn (lw ln : SrcPos) :
    volFree ⟨L, mA u b⟩ (.mk (.member (.mk (.var (.local "w")) tW .lvalue lw) 10 0) tUL .lvalue ln) = true := by
  refine volFree_member ?_ fun mb h => ?_
  · simp [volFree, namedObj, ptrObj, pendAcc, subscriptObj, mLV_eq u (.inl rfl)]
    constructor <;> rfl
  · have hcs : L.comps (mA u b).unit = program.composites := hC
    rw [hcs] at h; cases h; rfl

/-- **The decay of `w.b`**: the start of `w`'s block. -/
theorem ptrVal_wb (hD : CellAt M b 8 8) (lw lb : SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (wB lw lb) = some (.blk b 0 .whole) := by
  have hmp := memberPtr_w (u := u) hT hC (.inr rfl) hD
  obtain ⟨blk, hb, hok⟩ := hD
  have hde : decayExtent L (mA u b) M (.mk (.member (.mk (.var (.local "w")) tW .lvalue lw) 10 1) tB8 .lvalue lb) =
      (0, 1) := by
    have e := arrayExtent_int (T := L.target) (P := L.prog (mA u b).unit) (k := .uchar) (q := {}) (an := none)
      (n := 8) (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)
    simp only [decayExtent, Ast.Expr.ty, Ast.Expr.node, QualType.ty, QualType.quals, e]
    rfl
  simp only [ptrVal, decayPtr]
  simp [show runtimeArray tB8.ty = false from rfl, hde, refBlock, mA_w, hb, hmp, DecayOK, hok.2.1, Block.isObject, hok.2.2.1, BlkAligned]

/-- **`w.b[k]`**, for `w`'s bytes those of `x` and `k` holding `j < 8`:
byte `j` of `x`. -/
theorem pureVal_wByte {x j : Nat} (hD : CellAt M b 8 8) (hw : WBytes M b x)
    (hk : cellVal M (b + 3) 4 true 4 = some (j : Int)) (hj : j < 8) (lw lb lk lp : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (wByte lw lb lk lp) = some (byteAt x j : Int) := by
  have hpw := ptrVal_wb (u := u) hT hC hD lw lb
  obtain ⟨blk, hb, hok⟩ := hD
  have hrk : pureVal ⟨L, mA u b⟩ M (rdV "k" tI lk) = some (j : Int) :=
    pureVal_rdInt rfl (declVol_mA (.inr (.inr (.inr rfl)))) (by simp [refBlock, mA_k]) (access_tI hT) hk
  have hpa := ptrVal_ptrAdd (sz := 1) (pt := tPUC) (cat := .rvalue) (l := lp) hpw hrk hb hok.2.1
    (by simp [Block.isObject, hok.2.2.1]) (Nat.zero_le _) (by omega) (by have := hok.2.2.2.1; omega)
  have hpa' : ptrVal ⟨L, mA u b⟩ M (.mk (.ptrAdd (wB lw lb) (rdV "k" tI lk) 1 false) tPUC .rvalue lp) =
      some (.blk b j .whole) := by
    rw [hpa]; congr 2; omega
  have hcs' : L.comps (Act.start u mainDecl mainBody).unit = program.composites := hC
  obtain ⟨d, hd, mb, hmb, hmt⟩ : ∃ d, program.composites[10]? = some d ∧ ∃ mb, d.members[1]? = some mb ∧
      mb.type = tB8 := ⟨_, rfl, _, rfl, rfl⟩
  have hv : volFree ⟨L, mA u b⟩ (.mk (.deref (.mk (.ptrAdd (wB lw lb) (rdV "k" tI lk) 1 false) tPUC .rvalue lp) true)
      tUC .lvalue lp) = true := by
    simp [volFree, namedObj, ptrObj, pendAcc, constOff, constVal, natIdx, subscriptObj, mLV_eq u (.inl rfl), hcs',
      hd, hmb, hmt, show (mLV "w").type = tW from rfl]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  rw [pureVal_derefInt rfl hv hpa' (by rw [hT]; rfl)]
  exact hw j hj

/-- **`w.b[k]`, promoted to `int`**. -/
theorem pureVal_wByteI {x j : Nat} (hD : CellAt M b 8 8) (hw : WBytes M b x)
    (hk : cellVal M (b + 3) 4 true 4 = some (j : Int)) (hj : j < 8) (lw lb lk lp : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (wByteI lw lb lk lp) = some (byteAt x j : Int) := by
  have h := pureVal_wByte hT hC hD hw hk hj lw lb lk lp
  have hb256 := byteAt_lt x j
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at h ⊢
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, Option.map_some]
  rw [convInt_int hT (by omega) (by omega)]

/-- **The arguments of `sum_bytes(w.b, 8)`**: the start of `w`'s block and `8`. -/
theorem argVals_sbArgs (hD : CellAt M b 8 8) (lw lb l8 : SrcPos) :
    argVals ⟨L, mA u b⟩ M [wArg lw lb, .mk (.intConst 8) tI .rvalue l8] = some [.ptr (.blk b 0 .whole), .int 8] := by
  have hpv : pureVal ⟨L, mA u b⟩ M (wArg lw lb) = none := by simp [pureVal, intConvKind]
  have hpp : ptrVal ⟨L, mA u b⟩ M (wArg lw lb) = some (.blk b 0 .whole) := by
    rw [ptrVal_pconv (ptrVal_wb hT hC hD lw lb)]
    exact castPtr_addsQuals (by decide)
  have h8 : pureVal ⟨L, mA u b⟩ M (.mk (.intConst 8) tI .rvalue l8) = some 8 := by simp [pureVal]
  simp only [argVals, argVal, hpv, hpp, h8, Option.map_some]
end

/-! ### `hex[d]` -/

section
variable {L : Linked} {a : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- **`hex[idx]`, as an `int`**, for `idx` of value `d < 16`: the code
of the digit `hexDigit d`. -/
theorem pureVal_hexArg {P : Ast.Program} {g : GlobalVar} {bh : BlockId} (hu : L.units[a.unit]? = some P)
    (hg : P.globals.toList.find? (·.symbol == "hex") = some g) (hgt : g.type = hxHex)
    (hres : L.resolve a.unit "hex" = some bh) (hh : hxTable bh M) {idx : Expr} {d : Nat} (hd : d < 16)
    (hi : pureVal ⟨L, a⟩ M idx = some (d : Int)) (lh lq : SrcPos) :
    pureVal ⟨L, a⟩ M (hexArg idx lh lq) = some ((hexDigit d).toNat : Int) := by
  obtain ⟨blk, hb, hok, hvol, hc⟩ := hh
  obtain ⟨-, hint, hlt, -⟩ := hxBytes_digit _ hd
  have hsz := hok.2.2.1
  have hrd := pureVal_globalElem (X := ⟨L, a⟩) (m := M) (sz := 1) (sb := true) (el := hxCC) (t := hxHex)
    (pt := hxPCC) (pt' := hxPCC) (ty := hxC) (cat := .rvalue) (f₁ := false) (f₂ := false) (f₃ := false) (f₄ := false)
    (rp := []) (rp₂ := []) (n := 1) (sg := true) (al := 1) (l := lh) (l₁ := lh) (l₂ := lq) (l₃ := lq) (l₄ := lq)
    hu hg hgt rfl rfl rfl hres hb (by rw [decayExtent_hxHex hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩) hi (by omega) (by omega) rfl
    (by rw [hT]; rfl)
  have hcell := cellValAt_oneByte (s := true) hb hok.1 hok.2.1 (k := d) (by omega) hvol (hc _ hd)
  have e : (((d : Nat) : Int) * (1 : Nat)).toNat = d := by omega
  rw [e, hcell, hint] at hrd
  rw [pureVal]
  · rw [hrd]
    simp only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
    simp (config := { decide := true }) [convInt_signed (T := L.target) (k := .int)
      (x := ((hexDigit d).toNat : Int)) (by decide) (by rw [hT]; rfl) (by rw [hw]; decide)
      (by rw [hw]; simp) (by rw [hw]; simp; omega)]
  · intro _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h
end

/-- `c >> 4`, for a byte `c`, in `int` arithmetic: `c / 16`. -/
theorem intArith_shr4 {c : Nat} : intArith .shr true 32 (c : Int) 4 = some ((c / 16 : Nat) : Int) := by
  simp [intArith]

/-- `c & 15`, for a byte `c`, in `int` arithmetic: `c % 16`. -/
theorem intArith_and15 {c : Nat} (hc : c < 256) : intArith .bitAnd true 32 (c : Int) 15 = some ((c % 16 : Nat) : Int) := by
  simp only [intArith, ↓reduceIte, Option.some.injEq]
  have e1 : BitVec.ofInt 32 (c : Int) = BitVec.ofNat 32 c := by simp
  have e2 : BitVec.ofInt 32 15 = BitVec.ofNat 32 15 := rfl
  rw [e1, e2]
  have h : (BitVec.ofNat 32 c &&& BitVec.ofNat 32 15).toNat = c % 16 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod c 4
  rw [BitVec.toInt_eq_toNat_cond, h]
  have : 2 * (c % 16) < 2 ^ 32 := by omega
  simp only [this, ↓reduceIte]

end TrackerTheorems.Endian
