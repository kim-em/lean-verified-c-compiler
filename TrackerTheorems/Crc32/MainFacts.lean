/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Crc
import TrackerTheorems.Crc32.Print

/-!
# The values of `main`'s expressions

`main`'s activation, its local `i` (`unsigned long`) in the block `b`
(`mA`), and the values of its expressions:

* the arguments of the two calls of `crc32`: `(const unsigned char *)check`
  and `buf`, converted to `const unsigned char *` (C17 6.3.2.3p7, the
  pointer kept: `castPtr_aligned`), are the starts of their blocks, after
  the decay of the arrays (6.3.2.1p3); `9` and `sizeof buf` (6.5.3.4p2,
  folded by the frontend to 65536) are `checkBytes.length` and
  `bufBytes.length` (`argVals_ck`, `argVals_buf`);
* the fill loop's test `i < sizeof buf` (6.5.8p6, on `unsigned long`s)
  and its store `buf[i] = (unsigned char)(i * 7 + (i >> 8));` (6.5.16.1p2,
  6.5.2.1p2; the cast reduces modulo 256, 6.3.1.3p2), which writes
  `bufByte j` at byte `j` of `buf`'s block for `i` holding `j`
  (`asgL_buf`).
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The activation -/

/-- `main`'s activation, its local `i` in the block `b`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["i"] b

/-- `main`'s local `i`. -/
def mLVi : LocalVar := ((Act.start 0 mainDecl mainBody).localVar "i").get!

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mPA_i : (Act.start u mainDecl mainBody).localVar "i" = some mLVi := rfl
theorem mA_lvi : (mA u b).localVar "i" = some mLVi := rfl
theorem mA_i : (mA u b).locals "i" = some b := by simp [Act.bind, bindFrom]
theorem mA_declVol : declVol ⟨L, mA u b⟩ (.local "i") = false := rfl
theorem mLVi_int (hT : L.target = Target.x86_64_linux) : IntVar L.target mLVi 8 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem refBlock_mI : refBlock ⟨L, mA u b⟩ (.local "i") = some b := by simp [refBlock, Act.bind, bindFrom]

/-- The read of `i`, holding `v`. -/
theorem pv_mI (hT : L.target = Target.x86_64_linux) {M : Mem} {v : Int} (hc : cellVal M b 8 false 8 = some v)
    (l₁ l₂ : SrcPos) : pureVal ⟨L, mA u b⟩ M (rdV "i" tUL l₁ l₂) = some v :=
  pv_rd rfl mA_declVol mA_i (access_tUL hT) hc
end

/-! ### The arguments of the calls of `crc32` -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- The extent the decay of `check` checks: no bytes, at `char`'s
alignment. -/
theorem decayExtent_chk (a : Act) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "check" none)) tChk .lvalue l) = (0, 1) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .char) (q := { const := true }) (an := none)
    (n := 10) (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- The extent the decay of `buf` checks: no bytes, at `unsigned char`'s
alignment. -/
theorem decayExtent_buf (a : Act) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "buf" none)) tBuf .lvalue l) = (0, 1) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .uchar) (q := {}) (an := none)
    (n := 65536) (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **The arguments of `crc32((const unsigned char *)check, 9)`**: the
start of `check`'s block and `checkBytes.length`. -/
theorem argVals_ck {bc : BlockId} (hres : L.resolve u "check" = some bc)
    (hck : ∃ blk, M.blocks bc = some blk ∧ DecayOK blk 10 1) (lk : List SrcPos) (g₁ g₂ : Bool) (l₉ : List SrcPos) :
    argVals ⟨L, mA u b⟩ M (#[ckArg lk g₁ g₂, cAs tUL 9 l₉[0]! l₉[1]!] : Array Ast.Expr).toList =
      some [.ptr (.blk bc 0 .whole), .int (checkBytes.length : Int)] := by
  obtain ⟨blk, hb, hok⟩ := hck
  have hd : ptrVal ⟨L, mA u b⟩ M (decayG "check" tChk tPCC lk[0]! lk[1]!) = some (.blk bc 0 .whole) :=
    ptrVal_decay rfl hres hb (by rw [decayExtent_chk hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩)
  have hp : ptrVal ⟨L, mA u b⟩ M (ckArg lk g₁ g₂) = some (.blk bc 0 .whole) := by
    rw [ptrVal_pconv hd]
    exact castPtr_aligned hb hok.1 (by rw [hT]; exact Nat.dvd_zero _) (.inl (by rw [hT]; exact Nat.one_dvd _))
  simp only [argVals, argVal_of_ptrVal hp, argVal_of_pureVal (pv_cAsUL (X := ⟨L, mA u b⟩) (M := M) hT (v := 9) (by decide) (by decide) _ _),
    checkBytes_length]
  rfl

/-- **The arguments of `crc32(buf, sizeof buf)`**: the start of `buf`'s
block and `bufBytes.length`. -/
theorem argVals_buf {bb : BlockId} (hres : L.resolve u "buf" = some bb) (hA : ArrBlk bb 65536 M)
    (lb : List SrcPos) (h₁ h₂ vm : Bool) (ls : SrcPos) :
    argVals ⟨L, mA u b⟩ M (#[bufArg lb h₁ h₂, sizeBuf vm ls] : Array Ast.Expr).toList =
      some [.ptr (.blk bb 0 .whole), .int (bufBytes.length : Int)] := by
  obtain ⟨blk, hb, hok, -⟩ := hA.decay (n' := 65536) (al := 1) (Nat.le_refl _) (Nat.one_dvd _)
  have hd : ptrVal ⟨L, mA u b⟩ M (decayG "buf" tBuf tPUC lb[0]! lb[1]!) = some (.blk bb 0 .whole) :=
    ptrVal_decay rfl hres hb (by rw [decayExtent_buf hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩)
  have hp : ptrVal ⟨L, mA u b⟩ M (bufArg lb h₁ h₂) = some (.blk bb 0 .whole) := by
    rw [ptrVal_pconv hd]
    exact castPtr_aligned hb hok.1 (by rw [hT]; exact Nat.dvd_zero _) (.inl (by rw [hT]; exact Nat.one_dvd _))
  simp only [argVals, argVal_of_ptrVal hp, argVal_of_pureVal pureVal_sizeofType, bufBytes_length]

/-! ### The fill loop -/

/-- **`i < sizeof t`**, for `i` holding `j` and `sizeof t` folded to `N`
(stated for a variable `N`, so that its instance at 65536 has nothing to
evaluate). -/
theorem pv_ltSizeof {j N : Nat} (hc : cellVal M b 8 false 8 = some (j : Int)) (t : QualType) (vm : Bool)
    (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (.mk (.cmp .lt (.unsigned 64) (rdV "i" tUL l₁ l₂) (.mk (.sizeofType t N vm) tUL .rvalue l₃)
      false) tI .rvalue l₄) = some (if j < N then 1 else 0) := by
  rw [pv_ltU (pv_mI hT hc _ _) pureVal_sizeofType rfl rfl]
  congr 1
  exact ite_congr (propext Int.ofNat_lt) (fun _ => rfl) (fun _ => rfl)

/-- **`i < sizeof buf`**, for `i` holding `j`. -/
theorem pv_fillCond {j : Nat} (hc : cellVal M b 8 false 8 = some (j : Int)) (lc : List SrcPos) (vm : Bool) :
    pureVal ⟨L, mA u b⟩ M (.mk (.cmp .lt (.unsigned 64) (rdV "i" tUL lc[0]! lc[1]!) (sizeBuf vm lc[2]!) false) tI
      .rvalue lc[3]!) = some (if j < 65536 then 1 else 0) :=
  pv_ltSizeof hT hc tBuf vm _ _ _ _

/-- **`(unsigned char)(i * 7 + (i >> 8))`**, for `i` holding `j`:
`bufByte j`. -/
theorem pv_fillVal {j : Nat} (hc : cellVal M b 8 false 8 = some (j : Int)) (lf : List SrcPos)
    (f₁ f₂ : Bool) :
    pureVal ⟨L, mA u b⟩ M (.mk (.conv .cast (opUL .add (opUL .mul (rdV "i" tUL lf[6]! lf[7]!) (cUA tUL 7 lf[8]! lf[9]!)
      lf[10]!) (opUL .shr (rdV "i" tUL lf[11]! lf[12]!) (cI 8 lf[13]!) lf[14]!) lf[15]!) f₁ f₂ []) tUC .rvalue lf[16]!) =
      some (bufByte j : Int) := by
  have hi := pv_mI (u := u) hT hc
  have h7 := pv_cUAUL (X := ⟨L, mA u b⟩) (M := M) hT (v := 7) (by decide) (by decide) lf[8]! lf[9]!
  have h8 : pureVal ⟨L, mA u b⟩ M (cI 8 lf[13]!) = some ((8 : Nat) : Int) := by simp [pureVal]
  have hm := pv_opUL (o := .mul) (l := lf[10]!) (hi lf[6]! lf[7]!) h7 rfl rfl
  rw [intArith_mul_unsigned] at hm
  have hs := pv_opUL (o := .shr) (l := lf[14]!) (hi lf[11]! lf[12]!) h8 rfl rfl
  rw [intArith_shr_u64 j (by decide)] at hs
  have ha := pv_opUL (o := .add) (l := lf[15]!) hm hs rfl rfl
  rw [intArith_add_unsigned] at ha
  rw [pv_conv (.inr (.inr rfl)) rfl rfl ha, convInt_uchar hT, bufByte]
  congr 1
  have hsh : j >>> 8 ≤ j := Nat.shiftRight_le j 8
  omega

/-- **The store `buf[i] = (unsigned char)(i * 7 + (i >> 8));`**, for `i`
holding `j < 65536`: the byte `bufByte j`, at byte `j` of `buf`'s
block. -/
theorem asgL_buf (hu : L.units[u]? = some program) {bb : BlockId} (hres : L.resolve u "buf" = some bb)
    (hA : ArrBlk bb 65536 M) {j : Nat} (hc : cellVal M b 8 false 8 = some (j : Int)) (hj : j < 65536)
    (lf : List SrcPos) (f₁ f₂ : Bool) :
    AsgL ⟨L, mA u b⟩ M
      (.mk (.deref (.mk (.ptrAdd (decayG "buf" tBuf tPUC lf[0]! lf[1]!) (rdV "i" tUL lf[2]! lf[3]!) 1 false) tPUC
        .rvalue lf[4]!) true) tUC .lvalue lf[5]!)
      (.mk (.conv .cast (opUL .add (opUL .mul (rdV "i" tUL lf[6]! lf[7]!) (cUA tUL 7 lf[8]! lf[9]!) lf[10]!)
        (opUL .shr (rdV "i" tUL lf[11]! lf[12]!) (cI 8 lf[13]!) lf[14]!) lf[15]!) f₁ f₂ []) tUC .rvalue lf[16]!)
      bb j (.int 1 false) 1 (.int (bufByte j : Int)) ((bytesOfInt 1 (bufByte j : Int)).map VerifiedCC.C.AByte.int) := by
  refine asgL_int ?_ (volFree_globalElem (g := staticDef "buf") hu rfl rfl rfl rfl) rfl (access_tUC hT)
    (hA.slot (by decide) (by omega) (Nat.one_dvd _) (Nat.one_dvd _) (by decide)) (pv_fillVal hT hc lf f₁ f₂)
  rw [locVal_deref]
  obtain ⟨blk, hb, hok, hs⟩ := hA.decay (n' := 65536) (al := 1) (Nat.le_refl _) (Nat.one_dvd _)
  have hd : ptrVal ⟨L, mA u b⟩ M (decayG "buf" tBuf tPUC lf[0]! lf[1]!) = some (.blk bb 0 .whole) :=
    ptrVal_decay rfl hres hb (by rw [decayExtent_buf hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩)
  rw [ptrVal_ptrAdd hd (pv_mI hT hc _ _) hb hok.1 hok.2.1 (Nat.zero_le _) (by omega) (by rw [hs]; omega)]
  congr 2; omega
end

end TrackerTheorems.Crc32
