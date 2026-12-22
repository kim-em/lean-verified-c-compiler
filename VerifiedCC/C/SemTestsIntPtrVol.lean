/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsVolCases
import VerifiedCC.C.SemTestsVolRMW

/-!
# An access through an integer is judged by the bytes it touches

`*(int *)((uintptr_t)&x + sizeof x)`, for a non-volatile `int x` whose
block is followed by a volatile `int v`'s: the integer is both one past
`x` and `v`'s address (`Mem.IntToPtr.two`, an ambiguous pointer), and
the access resolves to `v` (`Mem.Resolve.amb`). The lvalue names no
object (`namedObj`: `ptrObj` stops at the integer-to-pointer
conversion), so the access is judged by the bits it touches, `v`'s, and
is undefined (`RedUB.volObj`), not judged by `x`'s designation (c-2a-ii
settled items 17, 19).

`*(int *)(uintptr_t)&x`, with a volatile `w` just before `x`: the
integer is one past `w` and `x`'s address, ambiguous too, and the access
resolves to `x`, whose bits are not volatile, so it touches nothing:
both sides of `IntToPtr.two` are pinned.

`(_Bool)&v` for a volatile `v` reads no byte: it is no access
(`accessed`, `readTarget`), it steps to `1` with the memory unchanged,
and it is not undefined. `rootP` stops at a `toBool` conversion, whose
value is an integer whatever its node's type (c-2a-ii settled item 20).
-/

namespace VerifiedCC.C.SemTestsIntPtrVol

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTestsVolatile (T L intTy vintTy zeros ptrTy)

def ulongTy : QualType := .mk (.int .ulong) {} none

/-- `x`, `&x`, `(uintptr_t)&x`, `(uintptr_t)&x + sizeof x`. -/
def xE : Ast.Expr := .mk (.var (.global "x")) intTy .lvalue default
def addrX : Ast.Expr := .mk (.addrOf xE) ptrTy .rvalue default
def intX : Ast.Expr := .mk (.conv .pointerToInt addrX true false []) ulongTy .rvalue default
def intXEnd : Ast.Expr :=
  .mk (.arith .add (.unsigned 64) intX (.mk (.intConst 4) ulongTy .rvalue default) false) ulongTy .rvalue default

/-- `*(int *)i`. -/
def derefInt (i : Ast.Expr) : Ast.Expr :=
  .mk (.deref (.mk (.conv .intToPointer i true false []) ptrTy .rvalue default) false) intTy .lvalue default

/-- An exposed live object of 4 bytes at address `a`, of declared type `t`. -/
def oBlk (a : Nat) (t : QualType) : Block :=
  { size := 4, align := 4, contents := zeros, alive := true, addr := some a, exposed := true, born := 0,
    died := none, shared := false, kind := .object true, owner := .unit, ty := SemTests.fixTy t }

/-- `volatile int w` at 12, `int x` at 16, `volatile int v` at 20. -/
def m3 : Mem :=
  { blocks := fun b => if b = 0 then some (oBlk 12 vintTy) else if b = 1 then some (oBlk 16 intTy)
      else if b = 2 then some (oBlk 20 vintTy) else none,
    next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id,
    vaLive := fun _ _ => false }

theorem cand0 : Mem.Cand m3 16 0 (oBlk 12 vintTy) 12 := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
theorem cand1 {v : Nat} (h1 : 16 ≤ v) (h2 : v ≤ 20) : Mem.Cand m3 v 1 (oBlk 16 intTy) 16 := ⟨rfl, rfl, rfl, rfl, rfl, h1, h2⟩
theorem cand2 : Mem.Cand m3 20 2 (oBlk 20 vintTy) 20 := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- **`(uintptr_t)&x + sizeof x` converts to the ambiguous pointer past
`x` and at `v`**, and `(uintptr_t)&x` to the one past `w` and at `x`
(`IntToPtr.two`). -/
theorem int_to_ptr_two :
    Mem.IntToPtr m3 (20 : BitVec 64) (.amb 1 2 m3.ambNext .whole) ∧ Mem.IntToPtr m3 (16 : BitVec 64) (.amb 0 1 m3.ambNext .whole) :=
  ⟨.two (by decide) (cand1 (by decide) (by decide)) cand2 rfl rfl,
    .two (by decide) cand0 (cand1 (by decide) (by decide)) rfl rfl⟩

/-- **The conversion step itself**: `(int *)` of the integer 20, the
value of `(uintptr_t)&x + sizeof x`, steps (`Red.conv`,
`Conv.intToPtr`) to the ambiguous pointer of `int_to_ptr_two`, past `x`
and at `v`, with no footprint. -/
theorem int_end_to_amb (a : Act) :
    Red ⟨L, a⟩ (.op (.conv .intToPointer intXEnd true false []) ptrTy [.val (.int 20) []]) m3
      (.val (.ptr (.amb 1 2 m3.ambNext .whole)) []) m3.bumpAmb :=
  .conv (.intToPtr rfl (fun _ h => by cases h) int_to_ptr_two.1)

theorem aligned {b a : Nat} {t : QualType} (hb : m3.blocks b = some (oBlk a t)) (ha : a % 4 = 0) :
    m3.Aligned (.blk b 0 .whole) 4 := fun pl hc => by
  simp only [Mem.locOf, Ptr.loc, SemTestsVolatile.placed hb rfl hc.1]; simpa using ha

/-- With no recorded pick and both blocks alive, the access through the
ambiguous pointer resolves to the upper block, at its start, and only
there. -/
theorem resolve_up {b₁ b₂ : BlockId} {t : QualType} {a : Nat} (hn : m3.norm (.amb b₁ b₂ 0 .whole) = .amb b₁ b₂ 0 .whole)
    (hb : m3.blocks b₂ = some (oBlk a t)) (ha : a % 4 = 0) :
    m3.Resolve (m3.norm (.amb b₁ b₂ 0 .whole)) 4 4 b₂ 0 ∧
      ∀ b off, m3.Resolve (m3.norm (.amb b₁ b₂ 0 .whole)) 4 4 b off → b = b₂ ∧ off = 0 := by
  rw [hn]
  exact ⟨.amb hb rfl rfl (by simp [oBlk]) (aligned hb ha), fun b off h => by cases h; exact ⟨rfl, rfl⟩⟩

theorem resolve_v : m3.Resolve (m3.norm (.amb 1 2 0 .whole)) 4 4 2 0 ∧
    ∀ b off, m3.Resolve (m3.norm (.amb 1 2 0 .whole)) 4 4 b off → b = 2 ∧ off = 0 :=
  resolve_up (t := vintTy) rfl rfl (by decide)
theorem resolve_x : m3.Resolve (m3.norm (.amb 0 1 0 .whole)) 4 4 1 0 ∧
    ∀ b off, m3.Resolve (m3.norm (.amb 0 1 0 .whole)) 4 4 b off → b = 1 ∧ off = 0 :=
  resolve_up (t := intTy) rfl rfl (by decide)

/-- Neither lvalue names an object: the designation stops at the
integer-to-pointer conversion. -/
theorem not_named (X : Ctx) : namedObj X (derefInt intXEnd) = none ∧ namedObj X (derefInt intX) = none := by
  simp [derefInt, namedObj, ptrObj, intX, intXEnd, addrX, xE, pendAcc, convAcc, samePointee,
    signPointee, ptrToVoid, ptrToChar, ulongTy, ptrTy, isPtrTy]


def loadAt (e : Ast.Expr) (p : Ptr) : RExpr := .op (.conv .lvalue e false false []) intTy [.loc p []]

/-- **`*(int *)((uintptr_t)&x + sizeof x)` reads `v`, and is undefined**
(`RedUB.volObj`, by the bits of `v`'s block). -/
theorem past_x_vol_ub (a : Act) : RedUB ⟨L, a⟩ (loadAt (derefInt intXEnd) (.amb 1 2 0 .whole)) m3 :=
  .volObj rfl rfl (fun h => h) rfl resolve_v.1 rfl
    (by
      show VolTouch ⟨L, a⟩ (some (derefInt intXEnd)) (oBlk 20 vintTy) 0 4 (fun _ => 255)
      simp only [VolTouch, Option.bind_some, (not_named ⟨L, a⟩).1]
      exact Block.volBits_255 0 (Nat.le_refl _) (by decide) (by decide +kernel))
    (by vslice)

/-- **`*(int *)(uintptr_t)&x` reads `x`, and touches no volatile object**,
though the integer is also one past the volatile `w`. -/
theorem at_x_defined (a : Act) :
    ∀ b off, m3.Resolve (m3.norm (.amb 0 1 0 .whole)) 4 4 b off →
      ∀ blk, m3.blocks b = some blk → ¬ VolTouch ⟨L, a⟩ (some (derefInt intX)) blk off 4 (fun _ => 255) := by
  intro b off hr blk hb
  obtain ⟨rfl, rfl⟩ := resolve_x.2 b off hr
  cases hb
  simp only [VolTouch, Option.bind_some, (not_named ⟨L, a⟩).2]
  exact Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- **`*(int *)(uintptr_t)&x` loads `x`** (`Red.load`): the read
resolves to `x`'s block and steps, so `at_x_defined`'s verdict is that of
a read that happens. -/
theorem at_x_loads (a : Act) : ∃ v m', Red ⟨L, a⟩ (loadAt (derefInt intX) (.amb 0 1 0 .whole)) m3 v m' := by
  have hd := Mem.Decode.int (m := m3.commit (.amb 0 1 0 .whole) true) (n := 4) (s := true)
    (SemTestsAsm.exposeInts _ [0, 0, 0, 0]) rfl
  exact ⟨_, _, .load (c := .int 4 true) (al := 4) (b := 1) (off := 0) rfl rfl
    (.ofLoad (.mk resolve_x.1 rfl hd) (by simp)) (by simp [WriteClash])⟩

/-! ### `(_Bool)&v` reads no byte (c-2a-ii settled item 20) -/

def boolTy : QualType := .mk (.int .bool) {} none
def addrV : Ast.Expr := .mk (.addrOf (SemTestsVolatile.lv vintTy)) ptrTy .rvalue default

/-- `(_Bool)&v`, its operand evaluated to `v`'s address (block 0). -/
def boolOfAddr : RExpr := .op (.conv .toBool addrV false false []) boolTy [.val (.ptr (.blk 0 0 .whole)) []]

/-- `v`: a `volatile int` at block 0. -/
def mv : Mem := SemTestsVolatile.mem 4 zeros (SemTests.fixTy vintTy)

/-- **Evaluating `&v` reads nothing**: the operand `&v`, at `v`'s
designator, steps (`Red.addrOf`) to its address with the memory
unchanged and no footprint, and is no access. -/
theorem addr_v_steps (a : Act) :
    Red ⟨L, a⟩ (.op (.addrOf (SemTestsVolatile.lv vintTy)) ptrTy [.loc (.blk 0 0 .whole) []]) mv (.val (.ptr (.blk 0 0 .whole)) []) mv ∧
      accessed (.op (.addrOf (SemTestsVolatile.lv vintTy)) ptrTy [.loc (.blk 0 0 .whole) []]) = none :=
  ⟨.addrOf, rfl⟩

theorem bool_addr_no_access : accessed boolOfAddr = none ∧ readTarget boolOfAddr = none := ⟨rfl, rfl⟩

theorem bool_addr_steps (a : Act) : Red ⟨L, a⟩ boolOfAddr mv (.val (.int 1) []) mv :=
  .conv (.toBool (t := true) (by decide +kernel))

theorem bool_addr_not_ub (a : Act) : ¬ RedUB ⟨L, a⟩ boolOfAddr mv := by
  have hf : ∀ {m₁}, Mem.RevealMore mv m₁ → m₁ = mv :=
    SemTestsVolRMW.revealMore_fixed (fun b blk hb => by
      simp only [mv, SemTestsVolatile.mem] at hb; split at hb <;> cases hb; rfl)
  intro h
  cases h with
  | placed hm _ hn => cases hf hm; exact hn ⟨_, _, bool_addr_steps a⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, -⟩ := hc; cases ht
  | _ => (try cases ‹BFRedex _ _ _›) <;> simp_all [NullptrRedex, vaAccessed, accessed, boolOfAddr]

end VerifiedCC.C.SemTestsIntPtrVol
