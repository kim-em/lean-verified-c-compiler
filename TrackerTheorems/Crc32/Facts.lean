/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Body
import TrackerTheorems.Logic.Bits
import TrackerTheorems.Logic.CastCall
import TrackerTheorems.Logic.MemOK
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.Rules
import VerifiedCCLogic.IncDec

/-!
# crc32: what the proofs assume, and the values they share

* `Ids`: the blocks of the unit's symbols, and `CLink`, what the proofs
  assume of the link and the environment: the unit is the program, it
  defines `make_table`, `crc32` and `print_hex`, its symbols resolve to
  those blocks, and `putchar` has its contract (with which the
  hexadecimal loop's `HexLink` holds, `CLink.hex`).
* `ArrBlk b n`: block `b` a live, writable, private object of `n` bytes
  aligned to 16 with no volatile bytes, as `table` and `buf` are at
  startup (`init_table`, `init_buf`); a write to any block keeps it
  (`ArrBlk.setMem`), and it has the slots and passes the decay's checks
  the accesses `table[i]` and `buf[i]` make.
* The x86-64 layout of the types the bodies use (`unsigned`, `int`,
  `unsigned long`, `unsigned char`, the pointers), and the values of the
  operations on them that the bodies compute (C17 6.5.5 to 6.5.12, the
  unsigned arithmetic modulo `2 ^ w`, 6.2.5p9): reads of locals, `&`,
  `^`, `>>`, `<`, the conversions of `int` constants.
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The link -/

/-- The blocks of the unit's symbols: `table`, `check`, `hex`, `buf`,
`putchar`, `make_table`, `crc32`, `print_hex`, and a bound `n` on every
block the unit's names resolve to. -/
structure Ids where
  tbl : Nat
  chk : Nat
  hex : Nat
  buf : Nat
  pc : Nat
  mt : Nat
  cr : Nat
  ph : Nat
  n : Nat

/-- `putchar`'s type, `int (int)`. -/
abbrev pcFty : FunType := hxPcFty

/-- **What the proofs assume of the link and the environment**: the
target; unit `u` is the program (so its declarations of `table`, `buf`
and `hex`, which the accesses consult for `volatile`, are the source's)
and defines `make_table`, `crc32` and `print_hex` with types compatible
with the calls'; its names resolve to the blocks `I`, all below `I.n`,
`buf`'s and `table`'s distinct from the others the proofs use;
`putchar` has its contract, is never declared `noreturn`, and some
definition of it agrees with the calls; every contract's precondition
holds. -/
structure CLink (L : Linked) (E : EnvSpec) (u : Nat) (I : Ids) : Prop where
  target : L.target = Target.x86_64_linux
  unit : L.units[u]? = some program
  defnMt : L.funDefIn u "make_table" = some (mtDecl, mtBody)
  defnCr : L.funDefIn u "crc32" = some (crcDecl, crcBody)
  defnPh : L.funDefIn u "print_hex" = some (phDecl, phBody)
  compatMt : L.CompatTy u u (.function mtDecl.type) (.function mtFty)
  compatCr : L.CompatTy u u (.function crcDecl.type) (.function crcFty)
  compatPh : L.CompatTy u u (.function phDecl.type) (.function phFty)
  argP : L.CompatTy u u tPcUC.ty tPcUC.ty
  argUL : L.CompatTy u u (.int .ulong) (.int .ulong)
  argU : L.CompatTy u u (.int .uint) (.int .uint)
  rTbl : L.resolve u "table" = some I.tbl
  rChk : L.resolve u "check" = some I.chk
  rHex : L.resolve u "hex" = some I.hex
  rBuf : L.resolve u "buf" = some I.buf
  rPc : L.resolve u "putchar" = some I.pc
  rMt : L.resolve u "make_table" = some I.mt
  rCr : L.resolve u "crc32" = some I.cr
  rPh : L.resolve u "print_hex" = some I.ph
  globals : ∀ s b, L.resolve u s = some b → b < I.n
  bufNe : ∀ c ∈ [I.pc, I.ph, I.cr, I.hex, I.tbl, I.chk], c ≠ I.buf
  tblNe : ∀ c ∈ [I.pc, I.ph, I.cr, I.hex, I.chk], c ≠ I.tbl
  contract : E.contract "putchar" = Libc.putchar
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true
  d₀ : ∃ d, PutDef L E u pcFty d
  pre : E.PreTrue

/-- The hexadecimal loop's link, from `CLink`. -/
theorem CLink.hex {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids} (h : CLink L E u I) : HexLink L E u I.pc I.hex where
  target := h.target
  hex := ⟨program, _, h.unit, rfl, rfl⟩
  resolvePc := h.rPc
  resolveHex := h.rHex
  contract := h.contract
  noret := h.noret
  d₀ := h.d₀
  pre := h.pre

/-! ### The writable arrays -/

/-- **A writable array's block** (module documentation). -/
def ArrBlk (b : BlockId) (n : Nat) (m : Mem) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧ blk.size = n ∧ blk.align = 16 ∧
    blockVolFree blk = true ∧ blk.shared = false ∧ blockConstFree blk = true

section
variable {b : BlockId} {n : Nat} {m m' : Mem}

theorem ArrBlk.of_blocks (h : ArrBlk b n m) (he : m'.blocks b = m.blocks b) : ArrBlk b n m' := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, he.trans hb, hr⟩

/-- A write to any block keeps `ArrBlk`: it changes contents only. -/
theorem ArrBlk.setMem (h : ArrBlk b n m) (b' : BlockId) (off : Nat) (bs : List AByte) :
    ArrBlk b n (setMem m b' off bs) := by
  obtain ⟨blk, hb, ha, hk, hs, hal, hv, hsh, hcf⟩ := h
  by_cases e : b = b'
  · subst e
    exact ⟨_, setMem_blocks_self hb, ha, hk, hs, hal, by simpa [Mem.setBytes, blockVolFree] using hv, hsh,
      by simpa [Mem.setBytes, blockConstFree] using hcf⟩
  · exact ⟨blk, by rw [setMem_blocks_ne e, hb], ha, hk, hs, hal, hv, hsh, hcf⟩

theorem ArrBlk.shared (h : ArrBlk b n m) : ∀ blk, m.blocks b = some blk → blk.shared = false := by
  obtain ⟨blk, hb, -, -, -, -, -, hsh, -⟩ := h
  intro blk' hb'; rw [hb] at hb'; cases hb'; exact hsh

/-- The slot of `k` bytes at `off`, aligned to `al`, within the array. -/
theorem ArrBlk.slot (h : ArrBlk b n m) {off k al : Nat} (hk : 0 < k) (hn : off + k ≤ n) (hal : al ∣ 16)
    (hoff : al ∣ off) (hal0 : 0 < al) : SlotAt m b off k al := by
  obtain ⟨blk, hb, ha, hkd, hs, hal', hv, -, hcf⟩ := h
  refine ⟨blk, hb, ⟨hk, ha, by simp [Block.isObject, hkd], by omega, .inl (by rw [hal']; exact hal), hoff, hal0, hv⟩,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, hkd]) hcf _ _⟩

/-- The decay's check of an extent of `n' ≤ n` bytes at an alignment
dividing 16. -/
theorem ArrBlk.decay (h : ArrBlk b n m) {n' al : Nat} (hn : n' ≤ n) (hal : al ∣ 16) :
    ∃ blk, m.blocks b = some blk ∧ DecayOK blk n' al ∧ blk.size = n := by
  obtain ⟨blk, hb, ha, hkd, hs, hal', -, -, -⟩ := h
  exact ⟨blk, hb, ⟨ha, by simp [Block.isObject, hkd], by omega, .inl (by rw [hal']; exact hal)⟩, hs⟩

end

/-! ### The x86-64 layout -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_tU {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tU = some (.int 4 false, 4) := by rw [hT]; rfl
theorem access_tI {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tI = some (.int 4 true, 4) := by rw [hT]; rfl
theorem access_tUL {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tUL = some (.int 8 false, 8) := by rw [hT]; rfl
theorem access_tUC {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tUC = some (.int 1 false, 1) := by rw [hT]; rfl
theorem access_tcUC {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tcUC = some (.int 1 false, 1) := by rw [hT]; rfl
theorem access_tPcUC {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tPcUC = some (.ptr, 8) := by rw [hT]; rfl

theorem convInt_uint {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : convInt L.target .uint x = x :=
  convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hT]; exact h1)

theorem convInt_ulong {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ulong x = x :=
  convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hT]; exact h1)

theorem convInt_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)

/-- The conversion to `unsigned char`: modulo 256 (C17 6.3.1.3p2). -/
theorem convInt_uchar (x : Int) : convInt L.target .uchar x = x % 256 := by
  rw [hT]; rfl
end


/-! ### Values -/

section
variable {X : Ctx} {M : Mem}

/-- The read of the local `x` of integer type `t`, its cell holding `v`. -/
theorem pv_rd {x : String} {t : QualType} {l₁ l₂ : SrcPos} {bx : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (ht : intTy t = true) (hd : declVol X (.local x) = false) (hb : X.act.locals x = some bx)
    (ha : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)) (hc : cellVal M bx n s al = some v) :
    pureVal X M (rdV x t l₁ l₂) = some v := by
  simp only [pureVal]; rw [readVal_eq ht hd hb ha, hc]

theorem pv_opU {o : ArithOp} {a b : Ast.Expr} {l : SrcPos} {x y : Int} (ha : pureVal X M a = some x)
    (hb : pureVal X M b = some y) (hta : intTy a.ty = true) (htb : intTy b.ty = true) :
    pureVal X M (opU o a b l) = intArith o false 32 x y := by
  rw [pureVal]; simp [ha, hb, hta, htb, arithIntOf]

theorem pv_opUL {o : ArithOp} {a b : Ast.Expr} {l : SrcPos} {x y : Int} (ha : pureVal X M a = some x)
    (hb : pureVal X M b = some y) (hta : intTy a.ty = true) (htb : intTy b.ty = true) :
    pureVal X M (opUL o a b l) = intArith o false 64 x y := by
  rw [pureVal]; simp [ha, hb, hta, htb, arithIntOf]

/-- An `int` constant converted to `unsigned`, as if by assignment. -/
theorem pv_cAsU (hT : X.L.target = Target.x86_64_linux) {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal X M (cAs tU v l₁ l₂) = some v := by
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [convInt_uint hT h0 (by omega)]

/-- An `int` constant converted to `unsigned long`, as if by assignment. -/
theorem pv_cAsUL (hT : X.L.target = Target.x86_64_linux) {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal X M (cAs tUL v l₁ l₂) = some v := by
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [convInt_ulong hT h0 (by omega)]

/-- An `int` constant converted to `unsigned` by the usual arithmetic
conversions. -/
theorem pv_cUAU (hT : X.L.target = Target.x86_64_linux) {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal X M (cUA tU v l₁ l₂) = some v := by
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [convInt_uint hT h0 (by omega)]

/-- An `int` constant converted to `unsigned long` by the usual
arithmetic conversions. -/
theorem pv_cUAUL (hT : X.L.target = Target.x86_64_linux) {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal X M (cUA tUL v l₁ l₂) = some v := by
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [convInt_ulong hT h0 (by omega)]

/-- An unsigned comparison `a < b` of width `w`. -/
theorem pv_ltU {w : Nat} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos} {x y : Int}
    (ha : pureVal X M a = some x) (hb : pureVal X M b = some y) (hta : intTy a.ty = true) (htb : intTy b.ty = true) :
    pureVal X M (.mk (.cmp .lt (.unsigned w) a b false) ty cat l) = some (if x < y then 1 else 0) := by
  rw [pureVal]
  simp only [cmpIsInt, hta, htb, Bool.and_self, ↓reduceIte, ha, hb, Option.some.injEq]
  by_cases h : x < y <;> simp [cmpNum, h]
end

/-! ### Bits -/

theorem bitAnd_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofInt 32 (a : Int) &&& BitVec.ofInt 32 (b : Int)).toNat = a &&& b := by
  have e1 : BitVec.ofInt 32 (a : Int) = BitVec.ofNat 32 a := by simp
  have e2 : BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 b := by simp
  rw [e1, e2, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- **`s & t`** for `unsigned` operands below `2 ^ 32`. -/
theorem intArith_bitAnd_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    intArith .bitAnd false 32 (a : Int) (b : Int) = some ((a &&& b : Nat) : Int) := by
  simp only [intArith]; rw [bitAnd_nat ha hb]; rfl

/-- **`s >> r`**, `unsigned long`, `r` below the width: `s / 2 ^ r`. -/
theorem intArith_shr_u64 (s : Nat) {r : Nat} (hr : r < 64) :
    intArith .shr false 64 (s : Int) (r : Int) = some ((s >>> r : Nat) : Int) := by
  simp only [intArith]
  split
  · omega
  rw [Int.toNat_natCast, Nat.shiftRight_eq_div_pow]
  push_cast
  rfl

end TrackerTheorems.Crc32
