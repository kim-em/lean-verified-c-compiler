/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.Body
import TrackerTheorems.Bytes.Model
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Observed
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.Bits
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.Rules
import VerifiedCCLogic.IncDec

/-!
# Facts about `fnv1a`'s body

The activation of the body (`key` in block `b`, `h` and `i` in `b + 1`
and `b + 2`), the memory at its entry for the call `fnv1a(key)`
(`fnEntry`: a cell of 8 bytes, C17 6.9.1p10), its binding, and the values
of the body's expressions: `i < 8`, the byte
`((const unsigned char *)&key)[i]` (C17 6.3.2.3p7, 6.5.6p8: the cell's
byte `i`, its little-endian representation, `byteAt key i`), and the
`unsigned` arithmetic of `h ^= …` and `h *= 16777619u` (6.2.5p9).
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem fnBody_params : ∃ p, fnBody.params.toList = [p] ∧ IntParam Target.x86_64_linux p 8 false :=
  ⟨_, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩
/-- `fnv1a`'s parameter `key`. -/
def fnParam : Param := fnBody.params[0]!
theorem fnBody_params' : fnBody.params.toList = [fnParam] := by rfl
theorem fnParam_align : fnParam.var.align = 8 := by rfl
theorem fnBody_names : fnBody.params.toList.map (·.var.name) = ["key"] := by rfl
theorem fnBody_incoming : fnBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .ulong] := by rfl

/-! ### The activation -/

/-- `fnv1a`'s activation at entry, `key` in block `b`. -/
abbrev fAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u fnDecl fnBody) ["key"] b

/-- The activation of `fnv1a`'s block: `h` and `i` in `b + 1` and `b + 2`. -/
abbrev fBAct (u : Nat) (b : BlockId) : Act := bindFrom (fAct u b) ["h", "i"] (b + 1)

/-- `fnv1a`'s local `x`. -/
def fLV (x : String) : LocalVar := ((Act.start 0 fnDecl fnBody).localVar x).get!

/-- The memory at `fnv1a`'s entry from the caller's `m`, for `fnv1a(key)`. -/
abbrev fnEntry (L : Linked) (u : Nat) (m : Mem) (key : Nat) : Mem :=
  pushArgs (L.declTy u) m fnBody.params.toList [.int (key : Int)]

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem fB_key : (fBAct u b).locals "key" = some b := by simp [Act.bind, bindFrom]
theorem fB_h : (fBAct u b).locals "h" = some (b + 1) := by simp [Act.bind, bindFrom]
theorem fB_i : (fBAct u b).locals "i" = some (b + 2) := by simp [Act.bind, bindFrom]

theorem fB_lv {x : String} (hx : x = "key" ∨ x = "h" ∨ x = "i") : (fBAct u b).localVar x = some (fLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem fB_declVol {x : String} (hx : x = "key" ∨ x = "h" ∨ x = "i") :
    VerifiedCC.Logic.declVol ⟨L, fBAct u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem fLV_h_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (fLV "h") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem fLV_i_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (fLV "i") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem access_tI {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl
theorem access_tU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tU = some (.int 4 false, 4) := by
  rw [hT]; rfl
theorem access_tUL {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tUL = some (.int 8 false, 8) := by
  rw [hT]; rfl
theorem access_tcUC {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tcUC = some (.int 1 false, 1) := by
  rw [hT]; rfl

theorem convInt_uint (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    convInt L.target .uint x = x := by
  have hw : L.target.intWidth .uint = 32 := by rw [hT]; rfl
  exact convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hw]; exact h1)

theorem convInt_int (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)
end

/-! ### The entry -/

section
variable {L : Linked} {u : Nat} {key : Nat} (hT : L.target = Target.x86_64_linux) (hk : key < 2 ^ 64)
include hT hk

theorem fArgs_fit : ArgsFit L.target fnBody.params.toList [.int (key : Int)] := by
  obtain ⟨p, he, hp⟩ := fnBody_params
  rw [he, hT]; exact .int hp (fits_unsigned (n := 8) hk) .nil

/-- The facts of `fnv1a`'s entry memory the proof uses. -/
theorem fnEntry_facts (m : Mem) :
    Pushed m (fnEntry L u m key) 1 ∧ (fnEntry L u m key).next = m.next + 1 ∧
      cellVal (fnEntry L u m key) m.next 8 false 8 = some (key : Int) := by
  have hf := fArgs_fit hT hk
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_⟩
  obtain ⟨p, he, hp⟩ := fnBody_params
  have hf' : ArgsFit L.target [p] [.int (key : Int)] := he ▸ hf
  have hp' : IntParam L.target p 8 false := hT ▸ hp
  have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := key) rfl (n := 8) (sg := false) hp'
  simp only [fnEntry, he]
  simpa using this

/-- **`fnv1a`'s parameter bound**: an `unsigned long` cell at the next block. -/
theorem bindParams_fn {m : Mem} {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u fnDecl fnBody) m fnBody.params.toList [.int (key : Int)] (fAct u m.next)
      (fnEntry L u m key) (List.range' m.next 1) := by
  have := bindParams_args (fArgs_fit hT hk) (a := Act.start u fnDecl fnBody) hs
  rwa [fnBody_names] at this

/-- The only binding of `fnv1a`'s parameter is `bindParams_fn`'s. -/
theorem bindParams_fn_inv {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L (Act.start u fnDecl fnBody) m fnBody.params.toList [.int (key : Int)] a' m' bs) :
    bs = List.range' m.next 1 ∧ a' = fAct u m.next ∧ m' = fnEntry L u m key := by
  have := bindParams_args_inv (fArgs_fit hT hk) h
  rwa [fnBody_names] at this
end

/-! ### The bytes of the key -/

/-- **Byte `i` of a stored `unsigned long`**: after a store of `v` into an
8-byte cell, its byte `i < 8` reads as `byteAt v i` (little-endian). -/
theorem cellValAt_storeMem_byte {m : Mem} {b : BlockId} {al : Nat} (hc : CellAt m b 8 al) {v i : Nat}
    (hv : v < 2 ^ 64) (hi : i < 8) : cellValAt (storeMem m b 8 v) b i 1 false 1 = some (byteAt v i : Int) := by
  obtain ⟨blk, hb, hok⟩ := hc
  have hbs : (storeMem m b 8 v).blocks b = some (storeBlk blk 8 v) := by
    rw [storeMem_blocks]; simp [hb]
  have hx : (storeBlk blk 8 v).contents i =
      .int ((BitVec.ofInt (8 * 8) (v : Int)).extractLsb' (8 * i) 8) := by
    simp [Mem.setBytes, bytesOfInt, hi, List.getD_eq_getElem?_getD]
  rw [cellValAt_oneByte hbs (by simp [Mem.setBytes, hok.2.1])
    (by simp [Mem.setBytes, Block.isObject, hok.2.2.1]) (by simp [Mem.setBytes]; have := hok.2.2.2.1; omega)
    (by simpa [Mem.setBytes, blockVolFree] using hok.2.2.2.2.2.2.1) hx]
  simp only [intOfBytes, Bool.false_eq_true, ↓reduceIte, natOfBytes, BitVec.extractLsb'_toNat, byteAt]
  have : (BitVec.ofInt (8 * 8) (v : Int)).toNat = v := by
    rw [BitVec.toNat_ofInt]; omega
  rw [this]; simp

/-! ### Values -/

/-- An integer conversion other than an lvalue conversion. -/
theorem pv_convInt {X : Ctx} {m : Mem} {k : ConvKind} {e : Ast.Expr} {f₁ f₂ : Bool} {rp} {ty : QualType}
    {cat : ValueCat} {l : SrcPos} {kd : IntKind} {x : Int} (hk : k ≠ .lvalue) (hik : intConvKind k = true)
    (he : intTy e.ty = true) (hty : ty.ty = .int kd) (hx : pureVal X m e = some x) :
    pureVal X m (.mk (.conv k e f₁ f₂ rp) ty cat l) = some (convInt X.L.target kd x) := by
  cases k <;> first | exact absurd rfl hk | (simp only [pureVal]; simp [hik, he, hty, hx])

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

omit hT in
theorem pv_rdI {x : String} (hx : x = "key" ∨ x = "h" ∨ x = "i") {c : BlockId} (hc : (fBAct u b).locals x = some c)
    {t : QualType} (ht : intTy t = true) {n : Nat} {s : Bool} {al : Nat} (ha : accessOf L.target (L.enums (fBAct u b).unit) t = some (.int n s, al))
    {v : Int} (hv : cellVal M c n s al = some v) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, fBAct u b⟩ M (rdV x t l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq ht (fB_declVol hx) (by simpa [refBlock] using hc) ha, hv]

/-- **`i < 8`**, `i` holding `j`. -/
theorem pv_ltI8 {j : Nat} (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal ⟨L, fBAct u b⟩ M (ltI8 l) = some (if (j : Int) < 8 then 1 else 0) := by
  rw [pureVal, pv_rdI (.inr (.inr rfl)) fB_i rfl (access_tI hT) hi]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, pureVal]

omit hT in
/-- The byte read `((const unsigned char *)&key)[i]` is not of a
`volatile` object (`key` is an `unsigned long`). -/
theorem volFree_byte (l : List SrcPos) :
    volFree ⟨L, fBAct u b⟩ (.mk (.deref (.mk (.ptrAdd
      (.mk (.conv .pointerToPointer (.mk (.addrOf (lvV "key" tUL l[0]!)) tPUL .rvalue l[1]!) true false []) tPcUC
        .rvalue l[2]!)
      (rdV "i" tI l[3]! l[4]!) 1 false) tPcUC .rvalue l[5]!) true) tcUC .lvalue l[6]!) = true := by
  simp [volFree, namedObj, ptrObj, pendAcc, convAcc, constOff, constVal, natIdx, subscriptObj, samePointee,
    signPointee, isPtrTy, ptrToChar, ptrToVoid, sameObjTy, signPair, fB_lv (.inl rfl), arrUnqual, CType.same]
  rfl

/-- **`((const unsigned char *)&key)[i]`**, promoted and converted to
`unsigned`, `i` holding `j < 8`: the byte `j` of `key`'s cell. -/
theorem pv_byteE {j : Nat} {w : Nat} (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (hj : j < 8)
    (hc : CellAt M b 8 8) (hw : cellValAt M b j 1 false 1 = some (w : Int)) (hw8 : w < 256) (l : List SrcPos) :
    pureVal ⟨L, fBAct u b⟩ M (byteE l) = some (w : Int) := by
  obtain ⟨blk, hb, hok⟩ := hc
  have hkey : ptrVal ⟨L, fBAct u b⟩ M (.mk (.addrOf (lvV "key" tUL l[0]!)) tPUL .rvalue l[1]!) = some (.blk b 0 .whole) := by
    rw [ptrVal_addrOf, locVal_var (by simpa [refBlock] using fB_key)]
  have hcast : ptrVal ⟨L, fBAct u b⟩ M (.mk (.conv .pointerToPointer (.mk (.addrOf (lvV "key" tUL l[0]!)) tPUL .rvalue
      l[1]!) true false []) tPcUC .rvalue l[2]!) = some (.blk b 0 .whole) := by
    have ha1 : ptrAlign L.target (L.prog u) tcUC = 1 := by rw [hT]; rfl
    rw [ptrVal_pconv hkey]
    simp [castPtr, hb, hok.2.1, Ast.Expr.ty, QualType.ty, addsQuals, ha1, Act.bind, bindFrom, Act.start, BlkAligned]
  have hri := pv_rdI (M := M) (u := u) (b := b) (.inr (.inr rfl)) fB_i rfl (access_tI hT) hi l[3]! l[4]!
  have hadd := ptrVal_ptrAdd (sz := 1) (pt := tPcUC) (cat := .rvalue) (l := l[5]!) hcast hri hb hok.2.1
    (by simp [Block.isObject, hok.2.2.1]) (Nat.zero_le _) (by omega) (by have := hok.2.2.2.1; omega)
  have hrd : pureVal ⟨L, fBAct u b⟩ M (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
      (.mk (.conv .pointerToPointer (.mk (.addrOf (lvV "key" tUL l[0]!)) tPUL .rvalue l[1]!) true false []) tPcUC
        .rvalue l[2]!)
      (rdV "i" tI l[3]! l[4]!) 1 false) tPcUC .rvalue l[5]!) true) tcUC .lvalue l[6]!) false false []) tUC .rvalue
      l[7]!) = some (w : Int) := by
    rw [pureVal_derefInt rfl (volFree_byte l) hadd (access_tcUC hT)]
    simpa using hw
  rw [pv_convInt (by decide) rfl rfl rfl (pv_convInt (by decide) rfl rfl rfl hrd), convInt_int hT (by omega) (by omega),
    convInt_uint hT (by omega) (by omega)]
end

end TrackerTheorems.Bytes
