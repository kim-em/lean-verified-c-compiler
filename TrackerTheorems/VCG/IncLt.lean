/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncLv
import TrackerTheorems.VCG.CompoundLt
import TrackerTheorems.VCG.ReachStore

/-!
# `++` and `--` through an lvalue, outside the frame

`++lhs;` (or `--lhs;`, `lhs++;`, `lhs--;`) with `lhs` designating an integer object outside the
frame's slots (`++bucket[v1]` in naugraph.c's `bestcell`, `bucket` a static pointer to a block
of the environment's heap that `DYNALLOC1` allocates): `exec_incLStmt` (`IncLv.lean`) with the frame moved on.

* `reach_incL`, `reach_incLStmt`: the `Reach` twins of `exec_incL` and `exec_incLStmt`
  (`CompoundLt.lean`'s pattern: the store is into a block not protected, `¬ K b`). They carry
  no frame.
* `vcg_incLt`, `reach_vcg_incLt`: into a block below the frame's entry memory's `next`
  (`FrB.setMemS_lt`).
* `vcg_incLAt`, `reach_vcg_incLAt`: into any block that is no slot of the frame but an object
  slot's (`FrB.setMemAt`), however recently allocated; `vcg_incLHeap`, `reach_vcg_incLHeap`:
  into a block of the environment's heap (`HeapBlock`, `FrB.heap_notSlot`), such as one
  `malloc` returned after the frame's entry.

The location is a literal block pointer (`.blk b off`), as for the heap store rules
(`ReachStore.lean`). An increment whose evaluation must resolve an ambiguous malloc result
(`.amb` with no choice recorded) has no view-lift twin here (one already committed to its upper
block can reach a literal location through `addPtr`, as `++p[1]`): the view-lift twin `reach_vcg_assignHHeapInt` (`HeapAssign.lean`) covers a plain assignment only. At nauty's site the pointer is the static `bucket`; its read is DYNALLOC
PR A's `ptrv_static` (`TrackerTheorems/VCG/FreeFrame.lean`, branch vcg-dynalloc), which this
file does not import: the site combines the two.

The stored bytes are an integer's, so any block takes them (`StoreOK.ints`). Each continuation
runs at the written memory itself, so a proof reads the stored value back from it
(`cellValAt_setMem_self`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {lhs : Ast.Expr} {inc : Bool} {kd : ArithKind} {ct : QualType} {b off n : Nat} {s : Bool}
  {al : Nat} {x r : Int} {kl : IntKind} {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`++`/`--` through an lvalue** evaluates silently to its value, the new value's bytes
written (`exec_incL`). -/
theorem reach_incL (hIK : IKeep I K) {a : Act} {m : Mem}
    (ha : IncL ⟨L, a⟩ m lhs inc kd ct b off n s al x r kl) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (incVal L.target pre kl x r)) fp) ec k a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (incVal L.target pre kl x r)) fp) ec k a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) ec k a stk m)
    rfl (ISL ⟨L, a⟩ m pre inc lhs kd ct fe ty cat loc b off n (incVal L.target pre kl x r) (convInt L.target kl r))
    (incW lhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _
  · intro r m' h hd; exact step_ISL_exists ha h hd
  · intro r m' h hd l st hs; exact step_ISL ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement `++lhs;` through an lvalue** (`exec_incLStmt`). -/
theorem reach_incLStmt (hIK : IKeep I K) {a : Act} {m : Mem}
    (ha : IncL ⟨L, a⟩ m lhs inc kd ct b off n s al x r kl) {k : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem m b off (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem m b off (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_incL hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

variable {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`++lhs;` into a block below the frame's entry memory's `next`**, shared or not: the
frame, in either mode, holds after the store, made on both sides (`FrB.setMemS_lt`), and the
continuation runs at the written memory itself. -/
theorem vcg_incLt (hF : FrB heap L m₀ A S M) (ha : IncL ⟨L, A⟩ M lhs inc kd ct b off n s al x r kl)
    (hb : b < m₀.next) {Q' : State → Prop}
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))) A S
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))) →
      Exec L E log Q' (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))))) :
    Exec L E log Q' (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M) :=
  exec_incLStmt ha (h (hF.setMemS_lt hb StoreOK.ints _))

/-- **The `Reach` twin of `vcg_incLt`**, the block not protected (`¬ K b`), in
`reach_vcg_compoundLt`'s premise order. -/
theorem reach_vcg_incLt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (ha : IncL ⟨L, A⟩ M lhs inc kd ct b off n s al x r kl) (hb : b < m₀.next)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))) A S
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M, log) :=
  reach_incLStmt hIK ha hKb hI (h (hF.setMemS_lt hb StoreOK.ints _) (by simpa using hK))

/-- **`++lhs;` into a block that is no slot of the frame but an object slot's**, wherever it
is: the frame holds after the store, made on both sides, at the written memory
(`FrB.setMemAt`). -/
theorem vcg_incLAt (hF : FrB heap L m₀ A S M) (ha : IncL ⟨L, A⟩ M lhs inc kd ct b off n s al x r kl)
    (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al) {Q' : State → Prop}
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))) A S
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))) →
      Exec L E log Q' (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))))) :
    Exec L E log Q' (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M) :=
  exec_incLStmt ha (h (hF.setMemAt StoreOK.ints hs off))

/-- **The `Reach` twin of `vcg_incLAt`**. -/
theorem reach_vcg_incLAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (ha : IncL ⟨L, A⟩ M lhs inc kd ct b off n s al x r kl)
    (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))) A S
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M, log) :=
  reach_incLStmt hIK ha hKb hI (h (hF.setMemAt StoreOK.ints hs off) (by simpa using hK))

/-- **`++lhs;` into a block of the environment's heap** (`++bucket[v1];`, `bucket` from
`malloc`), the block allocated before or after the frame's entry (`vcg_incLAt`). -/
theorem vcg_incLHeap (hF : FrB heap L m₀ A S M) (ha : IncL ⟨L, A⟩ M lhs inc kd ct b off n s al x r kl)
    (hh : HeapBlock M b) {Q' : State → Prop}
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))) A S
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))) →
      Exec L E log Q' (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))))) :
    Exec L E log Q' (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M) :=
  vcg_incLAt hF ha (hF.heap_notSlot hh) h

/-- **The `Reach` twin of `vcg_incLHeap`** (`reach_vcg_assignHeap`'s premise order). -/
theorem reach_vcg_incLHeap (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (ha : IncL ⟨L, A⟩ M lhs inc kd ct b off n s al x r kl) (hh : HeapBlock M b)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))) A S
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl r))).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k A stk M, log) :=
  reach_vcg_incLAt hIK hF ha (hF.heap_notSlot hh) hKb hK hI h

end

end VerifiedCC.Logic.VCG
