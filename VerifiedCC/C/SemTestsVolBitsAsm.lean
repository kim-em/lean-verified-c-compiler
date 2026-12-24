/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsVolBits
import VerifiedCC.C.SemTestsAsm

/-!
# Volatility per bit: an `asm` register output's store

`Step.asmRetVolUB` judges the store of a register output after the
block, whose designation is lost, by the volatile bits of the block it
reaches (`VolTouch` with no lvalue, so `Block.VolBits`):

* `asm_ret_vol_int_ub`: `asm ("" : "=r"(*(int *)&x))` for `volatile
  int x` is undefined at the block's end;
* `asm_ret_union_defined`: for `x` a `union { volatile int v; int i; }`
  it stores, and is not undefined: each bit of `v` is also `i`'s, not
  volatile.
-/

namespace VerifiedCC.C.SemTestsVolBitsAsm

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `x`'s declared type, of `SemTestsVolBits`' table. -/
def xDecl (t : QualType) : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := SemTestsVolBits.comps, enums := #[], type := t }

/-- `x` (block 0, at 16) of the declared type `t`. -/
def xMem (t : QualType) : Mem :=
  { blocks := fun b => if b = 0 then some (SemTestsAsm.blkAt 16 (SemTestsAsm.intBytes 7) (ty := xDecl t)) else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem x_resolve (t : QualType) : (xMem t).Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (Nat.le_refl _) (SemTestsAsm.aligned rfl rfl (by decide))

/-- The block's end, with the register output `1`, stored to `x`. -/
def waitX (t : QualType) (k : Cont) (a : Act) : State :=
  .wait [.asm SemTestsAsm.outInfo [none] [] [] [(.blk 0 0 .whole, SemTestsAsm.intTy)] k a] (xMem t)

/-- **For `volatile int x` the store is undefined**, at the block's end
(`Step.asmRetVolUB`): its bits are volatile. -/
theorem asm_ret_vol_int_ub (log : List Event) (k : Cont) (a : Act) :
    Step SemTestsAsm.L .any log (waitX SemTestsVolBits.vintT k a) (some (.asmRet [.mk 32 1] [] none)) .wrong :=
  .asmRetVolUB trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil) (List.mem_singleton_self _) rfl
    (x_resolve _) rfl (Block.volBits_255 0 (by decide) (by decide) (by decide +kernel))

/-- **For `union { volatile int v; int i; } x` the store is defined**:
the block's end stores the output, whose four bytes `x` then holds (1),
and no step goes wrong, as `Step.asmRetVolUB` finds no volatile bit. -/
theorem asm_ret_union_defined (log : List Event) (k : Cont) (a : Act) :
    (∃ m', Step SemTestsAsm.L .any log (waitX (SemTestsVolBits.compT 0) k a) (some (.asmRet [.mk 32 1] [] none))
      (.stmt .null k a [] m') ∧
      (m'.blocks 0).map (fun b => Mem.getBytes b 0 4) = some (([1, 0, 0, 0] : List (BitVec 8)).map .int)) ∧
    ¬ Step SemTestsAsm.L .any log (waitX (SemTestsVolBits.compT 0) k a) (some (.asmRet [.mk 32 1] [] none)) .wrong := by
  refine ⟨⟨_, .asmRet trivial .nil (.cons (OfAbi.int (n := 4) (by decide) rfl rfl) .nil)
    (.cons rfl (.mk (x_resolve _) rfl (by writable_bytes) rfl) .nil), by decide⟩, fun h => ?_⟩
  cases h with
  | envPlaceUB h => cases h
  | asmStoreUB _ hops hof hno =>
    cases hops
    cases hof with
    | cons h1 h2 =>
      cases h2
      generalize hav : AbiVal.mk 32 1 = av at h1
      cases h1 with
      | int _ _ hsz =>
        rw [show ∀ es, scalarSize SemTestsAsm.L.target es (.int .int) = some 4 from fun _ => rfl] at hsz; cases hsz; cases hav
        exact hno ⟨_, .cons rfl (.mk (x_resolve _) rfl (by writable_bytes) rfl) .nil⟩
  | asmRetVolUB _ hops hof hp hacc hr hb hv =>
    cases hops
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [show ∀ es, accessOf SemTestsAsm.L.target es SemTestsAsm.intTy = some (.int 4 true, 4) from fun _ => rfl] at hacc
    cases hacc
    cases hof with
    | cons h1 h2 =>
      cases h2
      generalize hav : AbiVal.mk 32 1 = av at h1
      cases h1 with
      | int =>
        cases hr with
        | blk hb' =>
          simp only [xMem, ↓reduceIte, Option.some.injEq] at hb hb'
          subst hb hb'
          exact Block.not_volBits_of_noVolBitsB (by decide +kernel) hv

end VerifiedCC.C.SemTestsVolBitsAsm
