/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.MainBody
import TrackerTheorems.Roman.RmCall
import TrackerTheorems.Roman.Put
import TrackerTheorems.Logic.CallValR
import VerifiedCCLogic.AssignC

/-!
# Facts of `main`'s body

`main`'s locals `buf`, `sum`, `n`, `i`, `len` and `shown`, their blocks
`b` to `b + 5` in the activation `mA u b`: `buf` an automatic array of
16 `char`s (`LocalObj`), `sum` an `unsigned long`, the others `int`s.
The values of `main`'s expressions from their cells: the `int` locals'
(`pv_mrd`), `buf` decayed, the start of its block (C17 6.3.2.1p3;
`ptrVal_bufArg`), so `roman`'s arguments (`argVals_rm`), `buf[i]`, the
byte `i` of `buf`'s block (C17 6.5.2.1p2, 6.5.6p8; `pv_bufAt`), the
checksum's step (`pv_sumE`: `sum * 31u` and the added code are below
`2 ^ 64`, so no wrapping, C17 6.2.5p9, and the mask keeps the low 32
bits), and `shown`'s condition (`condVal_shownE`, C17 6.5.14p3–4).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `buf`, `sum`, `n`, `i`, `len` and `shown` in the
blocks `b` to `b + 5`. -/
abbrev mA (u : Nat) (b : BlockId) : Act :=
  bindFrom (Act.start u mainDecl mainBody) ["buf", "sum", "n", "i", "len", "shown"] b

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x ∈ ["buf", "sum", "n", "i", "len", "shown"]) :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x ∈ ["buf", "sum", "n", "i", "len", "shown"]) :
    (mA u b).localVar x = some (mLV x) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mA_buf (u : Nat) (b : BlockId) : (mA u b).locals "buf" = some b :=
  bindFrom_locals (xs := ["buf", "sum", "n", "i", "len", "shown"]) b 0 (by decide) (by decide)
theorem mA_sum (u : Nat) (b : BlockId) : (mA u b).locals "sum" = some (b + 1) :=
  bindFrom_locals (xs := ["buf", "sum", "n", "i", "len", "shown"]) b 1 (by decide) (by decide)
theorem mA_n (u : Nat) (b : BlockId) : (mA u b).locals "n" = some (b + 2) :=
  bindFrom_locals (xs := ["buf", "sum", "n", "i", "len", "shown"]) b 2 (by decide) (by decide)
theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some (b + 3) :=
  bindFrom_locals (xs := ["buf", "sum", "n", "i", "len", "shown"]) b 3 (by decide) (by decide)
theorem mA_len (u : Nat) (b : BlockId) : (mA u b).locals "len" = some (b + 4) :=
  bindFrom_locals (xs := ["buf", "sum", "n", "i", "len", "shown"]) b 4 (by decide) (by decide)
theorem mA_shown (u : Nat) (b : BlockId) : (mA u b).locals "shown" = some (b + 5) :=
  bindFrom_locals (xs := ["buf", "sum", "n", "i", "len", "shown"]) b 5 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem declVol_mA {x : String} (hx : x ∈ ["buf", "sum", "n", "i", "len", "shown"]) :
    declVol ⟨L, mA u b⟩ (.local x) = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mLV_buf_type : (mLV "buf").type = tBuf := rfl

theorem mLV_buf_obj (hT : L.target = Target.x86_64_linux) {es : Array LeanCFrontend.Ast.EnumInfo} (cs : Array Composite) :
    LocalObj L.target cs es (mLV "buf") 16 16 := by
  rw [hT]; exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, .inr (by decide), by decide⟩

theorem mLV_sum_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "sum") 8 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : x ∈ ["n", "i", "len", "shown"]) :
    IntVar L.target (mLV x) 4 true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [hT]; rcases hx with rfl | rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

/-- `main`'s locals, automatic objects. -/
theorem mainLocals (hT : L.target = Target.x86_64_linux) : ∀ x ∈ ["buf", "sum", "n", "i", "len", "shown"],
    ∃ lv n al, (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) (L.enums (Act.start u mainDecl mainBody).unit) lv n al := by
  intro x hx
  have hx' := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
  rcases hx' with rfl | rfl | h
  · exact ⟨_, 16, 16, mLV_eq u hx, mLV_buf_obj hT _⟩
  · exact ⟨_, 8, 8, mLV_eq u hx, (mLV_sum_int hT).obj.local _ _⟩
  · exact ⟨_, 4, 4, mLV_eq u hx, (mLV_int hT (by simpa using h)).obj.local _ _⟩
end

/-! ### The values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- An `int` local's value. -/
theorem pv_mrd {x : String} (hx : x ∈ ["n", "i", "len", "shown"]) {c : BlockId} (hc : (mA u b).locals x = some c)
    {v : Int} (hv : cellVal M c 4 true 4 = some v) (l₁ l₂ : SrcPos) : pureVal ⟨L, mA u b⟩ M (rdL x l₁ l₂) = some v := by
  simp only [pureVal]
  have hx' : x ∈ ["buf", "sum", "n", "i", "len", "shown"] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h | h <;> simp [h]
  rw [readVal_eq rfl (declVol_mA hx') (by simpa [refBlock] using hc) (access_int hT), hv]

/-- `sum`'s value. -/
theorem pv_rdSum {s : Int} (hv : cellVal M (b + 1) 8 false 8 = some s) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (rdSum l₁ l₂) = some s := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_mA (by simp)) (show refBlock ⟨L, mA u b⟩ (.local "sum") = some (b + 1) from mA_sum u b)
    (access_ulong hT), hv]

/-- The extent the decay of `buf` checks: no bytes, at `char`'s
alignment. -/
theorem decayExtent_buf (a : Act) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.local "buf")) tBuf .lvalue l) = (0, 1) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .char) (q := {}) (an := none)
    (n := 16) (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **`buf`, decayed**: the start of its block. -/
theorem ptrVal_bufArg (hD : BufBlk b M) (l : List SrcPos) :
    ptrVal ⟨L, mA u b⟩ M (bufArg l) = some (.blk b 0 .whole) := by
  obtain ⟨blk, hb, ha, hk, -, -, -⟩ := hD
  refine ptrVal_decay rfl (mA_buf u b) hb ?_
  show DecayOK blk (decayExtent L (mA u b) M _).1 (decayExtent L (mA u b) M _).2
  rw [decayExtent_buf hT]
  exact ⟨ha, by simp [Block.isObject, hk], Nat.zero_le _, .inl (Nat.one_dvd _)⟩

/-- **The arguments of `roman(n, buf)`**: `n` and the start of `buf`'s
block. -/
theorem argVals_rm (hD : BufBlk b M) {v : Int} (hn : cellVal M (b + 2) 4 true 4 = some v) (l : List SrcPos) :
    argVals ⟨L, mA u b⟩ M (#[rdL "n" l[2]! l[3]!, bufArg [l[4]!, l[5]!]] : Array Ast.Expr).toList =
      some [.int v, .ptr (.blk b 0 .whole)] := by
  have hpv : pureVal ⟨L, mA u b⟩ M (bufArg [l[4]!, l[5]!]) = none := by simp [pureVal, intConvKind]
  simp only [argVals, argVal, pv_mrd hT (by simp) (mA_n u b) hn, hpv,
    ptrVal_bufArg hT hD, Option.map_some]

omit hT in
/-- `buf[i]` names no `volatile` object. -/
theorem volFree_bufAt (l : List SrcPos) :
    volFree ⟨L, mA u b⟩ (.mk (.deref (.mk (.ptrAdd (bufArg [l[0]!, l[1]!]) (rdL "i" l[2]! l[3]!) 1 false) tPC .rvalue
      l[4]!) true) tChar .lvalue l[5]!) = true := by
  simp [volFree, namedObj, ptrObj, pendAcc, subscriptObj, mLV_eq u (x := "buf") (by simp), mLV_buf_type]
  constructor <;> rfl

/-- **`buf[i]`**, `i = j < 16`: byte `j` of `buf`'s block, read as a
`char`. -/
theorem pv_bufAt (hD : BufBlk b M) {j : Nat} (hj : j < 16) (hi : cellVal M (b + 3) 4 true 4 = some (j : Int))
    (l : List SrcPos) : pureVal ⟨L, mA u b⟩ M (bufAt l) = cellValAt M b j 1 true 1 := by
  have hD' := hD
  obtain ⟨blk, hb, ha, hk, hs, -, -⟩ := hD'
  rw [bufAt, pureVal_derefInt rfl (volFree_bufAt l)
    (ptrVal_ptrAdd (ptrVal_bufArg hT hD _) (pv_mrd hT (by simp) (mA_i u b) hi _ _) hb ha
      (by simp [Block.isObject, hk]) (Nat.zero_le _) (by omega) (by omega)) (by rw [hT]; rfl)]
  simp
  rfl
end

/-- The checksum's mask: `x & 0xffffffff` of an `unsigned long` `x` is
`x` modulo `2 ^ 32`. -/
theorem intArith_mask {x : Nat} (hx : x < 2 ^ 64) :
    intArith .bitAnd false 64 (x : Int) 4294967295 = some ((x % 2 ^ 32 : Nat) : Int) := by
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have e₁ : BitVec.ofInt 64 (x : Int) = BitVec.ofNat 64 x := by rw [BitVec.ofInt_natCast]
  have e₂ : BitVec.ofInt 64 4294967295 = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [e₁, e₂, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]

/-- The value of an integer conversion other than an lvalue conversion. -/
theorem pv_conv {X : Ctx} {M : Mem} {k : ConvKind} {e : Ast.Expr} {f₁ f₂ : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {k₂ : IntKind} {x : Int} (hnl : k ≠ .lvalue) (hk : intConvKind k = true) (he : intTy e.ty = true)
    (ht : ty.ty = .int k₂) (hv : pureVal X M e = some x) :
    pureVal X M (.mk (.conv k e f₁ f₂ []) ty cat l) = some (convInt X.L.target k₂ x) := by
  cases k <;> first | exact absurd rfl hnl | simp [pureVal, hk, he, ht, hv]

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem convInt_uchar {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 8) : convInt L.target .uchar x = x :=
  convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hT]; exact h1)

/-- **The checksum's step**, `(sum * 31u + (unsigned char)buf[i]) &
0xffffffffUL`, `sum` holding `s < 2 ^ 32` and `buf[i]` the code `c`
below 256 (module documentation). -/
theorem pv_sumE {s c : Nat} (hs : s < 2 ^ 32) (hc : c < 256) (hsv : cellVal M (b + 1) 8 false 8 = some (s : Int))
    (l lb : List SrcPos) (hb : pureVal ⟨L, mA u b⟩ M (bufAt lb) = some (c : Int)) :
    pureVal ⟨L, mA u b⟩ M (sumE l lb) = some (((s * 31 + c) % 2 ^ 32 : Nat) : Int) := by
  have h31 : pureVal ⟨L, mA u b⟩ M (.mk (.conv .usualArith (.mk (.intConst 31) tUInt .rvalue l[2]!) false false [])
      tULong .rvalue l[3]!) = some 31 := by
    rw [pv_conv (by decide) rfl rfl rfl rfl, convInt_ulong hT (by decide) (by decide)]
  have hmul : pureVal ⟨L, mA u b⟩ M (.mk (.arith .mul (.unsigned 64) (rdSum l[0]! l[1]!)
      (.mk (.conv .usualArith (.mk (.intConst 31) tUInt .rvalue l[2]!) false false []) tULong .rvalue l[3]!) false)
      tULong .rvalue l[4]!) = some ((s * 31 : Nat) : Int) := by
    rw [pureVal]
    simp only [Ast.Expr.ty, intTy_tULong, Bool.and_self, ↓reduceIte, arithIntOf, pv_rdSum hT hsv, h31,
      intArith_mul_unsigned]
    congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : pureVal ⟨L, mA u b⟩ M (.mk (.conv .usualArith (.mk (.conv .intPromotion (.mk (.conv .cast (bufAt lb)
      true false []) tUChar .rvalue l[5]!) false false []) tInt .rvalue l[6]!) false false []) tULong .rvalue l[7]!) =
      some (c : Int) := by
    rw [pv_conv (by decide) rfl rfl rfl (pv_conv (by decide) rfl rfl rfl (pv_conv (by decide) rfl rfl rfl hb)),
      convInt_uchar hT (by omega) (by omega), convInt_int hT (by omega) (by omega),
      convInt_ulong hT (by omega) (by omega)]
  have hadd : pureVal ⟨L, mA u b⟩ M (.mk (.arith .add (.unsigned 64)
      (.mk (.arith .mul (.unsigned 64) (rdSum l[0]! l[1]!)
        (.mk (.conv .usualArith (.mk (.intConst 31) tUInt .rvalue l[2]!) false false []) tULong .rvalue l[3]!) false)
        tULong .rvalue l[4]!)
      (.mk (.conv .usualArith (.mk (.conv .intPromotion (.mk (.conv .cast (bufAt lb) true false []) tUChar .rvalue l[5]!)
        false false []) tInt .rvalue l[6]!) false false []) tULong .rvalue l[7]!) false) tULong .rvalue l[8]!) =
      some ((s * 31 + c : Nat) : Int) := by
    rw [pureVal]
    simp only [Ast.Expr.ty, intTy_tULong, Bool.and_self, ↓reduceIte, arithIntOf, hmul, hcast, intArith_add_unsigned]
    congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [sumE, pureVal]
  simp only [Ast.Expr.ty, intTy_tULong, Bool.and_self, ↓reduceIte, arithIntOf, hadd,
    show pureVal ⟨L, mA u b⟩ M (.mk (.intConst 4294967295) tULong .rvalue l[9]!) = some 4294967295 from rfl]
  exact intArith_mask (by omega)

/-- **`putchar`'s argument `buf[i]`**, converted to `int`: the code `c`
below 256 the byte holds. -/
theorem pv_pcArg {c : Nat} (hc : c < 256) (lpb : List SrcPos) (l : SrcPos)
    (hb : pureVal ⟨L, mA u b⟩ M (bufAt lpb) = some (c : Int)) :
    pureVal ⟨L, mA u b⟩ M (.mk (.conv .assign (bufAt lpb) false false []) tInt .rvalue l) = some (c : Int) := by
  rw [pv_conv (by decide) rfl rfl rfl hb, convInt_int hT (by omega) (by omega)]

/-- **`shown`'s condition**, `n <= 50 || n % 500 == 0 || n == 3999`, `n`
holding `k` (C17 6.5.14p3–4). -/
theorem condVal_shownE {k : Nat} (hk : k < 2 ^ 31) (hn : cellVal M (b + 2) 4 true 4 = some (k : Int)) (l : List SrcPos) :
    condVal ⟨L, mA u b⟩ M (shownE l) = some (if shown k then 1 else 0) := by
  have hr : ∀ l₁ l₂, pureVal ⟨L, mA u b⟩ M (rdL "n" l₁ l₂) = some (k : Int) :=
    fun _ _ => pv_mrd hT (by simp) (mA_n u b) hn _ _
  have h1 := pv_cmpK (o := .le) (hr l[0]! l[1]!) rfl 50 [l[2]!, l[3]!]
  have hrem : pureVal ⟨L, mA u b⟩ M (.mk (.arith .rem (.signed 32) (rdL "n" l[4]! l[5]!) (cK 500 l[6]!) false) tInt
      .rvalue l[7]!) = some ((k % 500 : Nat) : Int) := by
    rw [pv_arith (hr _ _) (pv_cK 500 _) rfl rfl, intArith_rem_signed (by decide) (by simp [FitsSigned]; omega)]
    rw [Int.tmod_eq_emod_of_nonneg (by omega : (0 : Int) ≤ k)]; congr 1
  have h2 := pv_cmpK (o := .eq) hrem rfl 0 [l[8]!, l[9]!]
  have h3 := pv_cmpK (o := .eq) (hr l[11]! l[12]!) rfl 3999 [l[13]!, l[14]!]
  simp only [condVal, h1, h2, h3]
  simp only [cmpNum, decide_eq_true_eq]
  by_cases a : (50 : Int) < k <;> by_cases c : (k : Int) % 500 = 0 <;> by_cases d : (k : Int) = 3999 <;>
    simp [shown, a, c, d] <;> omega
end

end TrackerTheorems.Roman
