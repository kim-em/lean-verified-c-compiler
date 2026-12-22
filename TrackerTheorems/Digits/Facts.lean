/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Body
import TrackerTheorems.Digits.Model
import TrackerTheorems.Logic.Params
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Common
import TrackerTheorems.Logic.PutcharCall

/-!
# Facts about `digits`' definitions

What the proofs assume of the link (`DLink`), the x86-64 layout of
`char`, `int` and `unsigned long`, the globals' cells (`GCells`: `buf`,
`len` and `pending`, private), and a store into a cell of the value it
holds, which leaves the memory as it is (`storeMem_self`).
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### A store of the value held -/

theorem intsOf_eq {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    bs = ints.map VerifiedCC.Spike.AByte.int := by
  induction bs generalizing ints with
  | nil => simp [intsOf] at h; subst h; rfl
  | cons b bs ih =>
    cases b <;> simp [intsOf] at h
    obtain ⟨ints', h', rfl⟩ := h
    simp [ih h']

theorem natOfBytes_lt : ∀ (l : List (BitVec 8)), natOfBytes l < 2 ^ (8 * l.length)
  | [] => by simp [natOfBytes]
  | b :: l => by
    have := natOfBytes_lt l
    have := b.isLt
    simp only [natOfBytes, List.length_cons, pow_bytes_succ]
    have : 256 * natOfBytes l ≤ 256 * (2 ^ (8 * l.length) - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one] at this
    have h2 : 0 < 2 ^ (8 * l.length) := Nat.two_pow_pos _
    rw [Nat.mul_comm (2 ^ _) 256]; omega

theorem natOfBytes_inj : ∀ {l l' : List (BitVec 8)}, l.length = l'.length → natOfBytes l = natOfBytes l' → l = l'
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hl, h => by
    simp only [natOfBytes] at h
    have := b.isLt; have := b'.isLt
    have hb : b.toNat = b'.toNat := by omega
    have hr : natOfBytes l = natOfBytes l' := by omega
    rw [BitVec.eq_of_toNat_eq hb, natOfBytes_inj (by simpa using hl) hr]

theorem bytesOfInt_intOfBytes (s : Bool) (ints : List (BitVec 8)) :
    bytesOfInt ints.length (intOfBytes s ints) = ints := by
  refine natOfBytes_inj (by simp [bytesOfInt]) ?_
  rw [bytesOfInt, natOfBytes_ofBV]
  have hlt := natOfBytes_lt ints
  cases s
  · simp only [intOfBytes, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hlt]; simp
  · simp only [intOfBytes, ↓reduceIte, BitVec.ofInt_toInt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt

/-- **A store into a cell of the value it holds** leaves the memory as it
is. -/
theorem storeMem_self {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m b n s al = some v) : storeMem m b n v = m := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellVal_some h
  have hl : ints.length = n := by
    rw [intsOf_length hi]; simp [Mem.getBytes]
  have hg := intsOf_eq hi
  unfold storeMem
  rw [hb]
  simp only
  rw [← hl, bytesOfInt_intOfBytes, ← hg]
  exact update_setBytes_getBytes hb n

/-! ### The link -/

/-- **What the proofs assume of the link** (unit `u`), in the environment
`E`: its target, its three definitions, their types compatible with
themselves, the symbols' blocks (`bB`, `bL`, `bP` the globals', `bc`
`putchar`'s, `bn`, `bp` `next_digit`'s and `print_ulong`'s), `putchar`'s
contract, and every contract's precondition trivial. -/
structure DLink (L : Linked) (E : EnvSpec) (u bB bL bP bc bn bp : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  unit : L.units[u]? = some program
  defNd : L.funDefIn u "next_digit" = some (ndDecl, ndBody)
  defPu : L.funDefIn u "print_ulong" = some (puDecl, puBody)
  compatNd : L.CompatTy u u (.function ndDecl.type) (.function ndFty)
  compatPu : L.CompatTy u u (.function puDecl.type) (.function puFty)
  argCompat : L.CompatTy u u (.int .ulong) (.int .ulong)
  rBuf : L.resolve u "buf" = some bB
  rLen : L.resolve u "len" = some bL
  rPend : L.resolve u "pending" = some bP
  rPc : L.resolve u "putchar" = some bc
  rNd : L.resolve u "next_digit" = some bn
  rPu : L.resolve u "print_ulong" = some bp
  contract : E.contract "putchar" = Libc.putchar
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true
  d₀ : ∃ d, PutDef L E u pcFty d
  pre : E.PreTrue

theorem ndDecl_variadic : ndDecl.type.variadic = false := by rfl
theorem ndBody_hasVolParam : hasVolParam ndBody = false := by rfl
theorem ndBody_params : ndBody.params.toList = [] := by rfl
theorem ndDecl_noreturn (L : Linked) : ¬ L.NoreturnFn ndDecl := by
  intro h; rcases h with h | ⟨h, -⟩ <;> simp [show ndDecl.noreturn = false by rfl, show ndDecl.linkage = .internal by rfl] at h
theorem puDecl_variadic : puDecl.type.variadic = false := by rfl
theorem puBody_hasVolParam : hasVolParam puBody = false := by rfl
theorem puDecl_noreturn (L : Linked) : ¬ L.NoreturnFn puDecl := by
  intro h; rcases h with h | ⟨h, -⟩ <;> simp [show puDecl.noreturn = false by rfl, show puDecl.linkage = .internal by rfl] at h

/-- `print_ulong`'s parameter `v`. -/
def puParam : Param := puBody.params[0]!
theorem puBody_params : puBody.params.toList = [puParam] := by rfl
theorem puParam_name : puParam.var.name = "v" := by rfl
theorem puParam_type : puParam.var.type = tULong := by rfl
theorem puParam_incoming : puParam.incoming = tULong := by rfl
theorem puParam_align : puParam.var.align = 8 := by rfl

/-! ### Layout -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_int {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tInt = some (.int 4 true, 4) := by rw [hT]; rfl
theorem access_char {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tChar = some (.int 1 true, 1) := by rw [hT]; rfl
theorem access_ulong {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tULong = some (.int 8 false, 8) := by rw [hT]; rfl
theorem size_ulong {es : Array LeanCFrontend.Ast.EnumInfo} : C.sizeOf L.target es (.int .ulong) = some 8 := by rw [hT]; rfl
theorem scalar_int {es : Array LeanCFrontend.Ast.EnumInfo} : scalarSize L.target es (.int .int) = some 4 := by rw [hT]; rfl
theorem signed_int : L.target.isSigned .int = true := by rw [hT]; rfl
theorem volRanges_ulong {es : Array LeanCFrontend.Ast.EnumInfo} (cs : Array Composite) : volRanges L.target cs es 8 tULong = [] := by rw [hT]; rfl

theorem convInt_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)

theorem convInt_char {x : Int} (h0 : -2 ^ 7 ≤ x) (h1 : x < 2 ^ 7) : convInt L.target .char x = x := by
  have hw : L.target.intWidth .char = 8 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)

theorem convInt_ulong {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ulong x = x := by
  have hw : L.target.intWidth .ulong = 64 := by rw [hT]; rfl
  exact convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hw]; exact h1)
end

/-! ### The globals -/

/-- **The globals' cells**: `len` an `int` cell (4 bytes, aligned to 4),
`pending` an `unsigned long` cell (8 bytes, aligned to 8), `buf` a
writable block of 32 bytes, all three private (not shared with the
environment). -/
structure GCells (bB bL bP : BlockId) (m : Mem) : Prop where
  len : CellAt m bL 4 4
  pend : CellAt m bP 8 8
  buf : ∃ blk, m.blocks bB = some blk ∧ CellOK blk 32 1 ∧ blk.isWritable = true
  priv : ∀ b ∈ [bB, bL, bP], ∃ blk, m.blocks b = some blk ∧ blk.shared = false
  ne : bB ≠ bL ∧ bB ≠ bP ∧ bL ≠ bP

theorem GCells.of_blocks {bB bL bP : BlockId} {m m' : Mem} (h : GCells bB bL bP m)
    (hB : m'.blocks bB = m.blocks bB) (hL : m'.blocks bL = m.blocks bL) (hP : m'.blocks bP = m.blocks bP) :
    GCells bB bL bP m' := by
  obtain ⟨⟨bl, hbl, hl⟩, ⟨bp, hbp, hp⟩, ⟨bb, hbb, hb, hw⟩, hpr, hne⟩ := h
  refine ⟨⟨bl, hL.trans hbl, hl⟩, ⟨bp, hP.trans hbp, hp⟩, ⟨bb, hB.trans hbb, hb, hw⟩, ?_, hne⟩
  intro b hb'
  obtain ⟨blk, h1, h2⟩ := hpr b hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl
  · exact ⟨blk, hB.trans h1, h2⟩
  · exact ⟨blk, hL.trans h1, h2⟩
  · exact ⟨blk, hP.trans h1, h2⟩

end TrackerTheorems.Digits
