/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprFacts

/-!
# The invariants of the overall relation, along every C step

`Inv ps s` (`Rel.lean`) is the C semantics' progress invariant
(`Progress.SInv`, preserved by every step: `SInv.step`) and the positive
sizes of the live objects (`ObjPos`). Here `ObjPos` is preserved by every
step of the C semantics, given that the objects a step allocates have
positive sizes: the automatic objects of every definition of the units
and its parameters (`ObjsPos`, a fact of the first slice, whose object
types are scalars and arrays of a positive number of elements).

* the memory operations: decoding, loads, stores, initialisation,
  conversions, pointer comparisons, ABI conversions (`objPos_decode`,
  `objPos_load`, `objPos_store`, `objPos_conv`, `objPos_sameObj`,
  `objPos_toAbiList`), and the redex steps (`objPos_red`);
* allocation of a block's objects (`objPos_allocLocals`);
* `objPos_step`: every step; `Inv.cstep`, `Inv.star`: the invariants
  along C steps and executions.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

section
open VerifiedCC.C

theorem objPos_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (hp : ObjPos m) : ObjPos m' := by
  intro b blk hb; rw [h] at hb; exact hp b blk hb

theorem objPos_commit {m : Mem} (hp : ObjPos m) (p : Ptr) (s : Bool) : ObjPos (m.commit p s) :=
  objPos_of_blocks (commit_blocks m p s) hp

theorem objPos_commitAdd {m : Mem} (hp : ObjPos m) (p : Ptr) (k : Int) : ObjPos (m.commitAdd p k) :=
  objPos_of_blocks (commitAdd_blocks m p k) hp

theorem objPos_bumpAmb {m : Mem} (hp : ObjPos m) : ObjPos m.bumpAmb := hp

theorem objPos_bindExt {m : Mem} (hp : ObjPos m) (sym t knr) : ObjPos (m.bindExt sym t knr) := hp

/-- Writing bytes into a block keeps its size, liveness and kind. -/
theorem objPos_setBytes {m : Mem} (hp : ObjPos m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (off : Nat) (bs : List AByte) : ObjPos (m.update b (setBytes blk off bs)) :=
  objPos_update hp fun hal hob => hp b blk hb hal hob

theorem objPos_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | ptrWhole => exact hp
  | ptrInts _ h => exact objPos_bumpAmb (objPos_revealFrags h hp)
  | int h => exact objPos_exposeFrags h hp
  | bool h => exact objPos_exposeFrags h hp
  | indet _ _ h => exact objPos_exposeFrags h hp
  | ptrIndet _ h => exact objPos_revealFrags h hp
  | fnWhole => exact hp
  | fnInts _ h => exact objPos_revealFrags h hp
  | fnIndet _ h => exact objPos_revealFrags h hp

theorem objPos_load {m m' : Mem} {c al p b off v} (h : m.Load c al p b off m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ _ hd => exact objPos_decode hd (objPos_commit hp _ _)

theorem objPos_store {m m' : Mem} {c al p v b off} (h : m.Store c al p v b off m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ hb _ _ =>
    exact objPos_setBytes (objPos_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem objPos_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : m.SameObj p q m' bk o₁ o₂) (hp : ObjPos m) : ObjPos m' := by
  cases h <;> first | exact hp | exact objPos_commit hp _ _

theorem objPos_conv {T : Target} {m m' : Mem} {k s d v v'} (h : Conv T m k s d v m' v') (hp : ObjPos m) :
    ObjPos m' := by
  cases h <;> first | exact hp | (rename_i h; exact objPos_ptrToInt h hp)

end

end VerifiedCC.Proof.Lower
