/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr
import VerifiedCC.C.SemTestsVolatile

/-!
# Tests of the bit-field designators of the progress invariant (BF-4b-ii-b)

At `bf := true` the expression invariant (`GEAt`, `GRAt`) admits a
bit-field designator `s.b` as the operand of its access (`BfKids`) and
nowhere else; at `bf := false` (`GE`, `GR`) not at all. The designator
unfolds (`Red.unfold`) and its operand's pending store lifts through it
(`Red.pendLift`) keeping the invariant (`red_GR`). Once its operand is a
designator (`BfSettled`) and its access's other operands are evaluated,
the access is a `BFRedex` (`bfRedex_of`), which steps or is undefined
(`bf_step`: `Step.exprStep`, or `Step.exprUBSome` with
`RedUB.bitField`).
-/

namespace VerifiedCC.Proof.Progress.BfProgressTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsVolatile (T intTy)

/-- `s`, a structure lvalue. -/
def s : Ast.Expr := .mk (.var (.local "s")) (.mk (.composite 0) {} none) .lvalue default

/-- `s.b`, a bit-field designator of `int` type. -/
def sb : Ast.Expr := .mk (.bitField s 0 1) intTy .lvalue default

/-- The lvalue conversion of `s.b`. -/
def load : ExprNode := .conv .lvalue sb false false []

/-- `s.b = 5`. -/
def five : Ast.Expr := .mk (.intConst 5) intTy .rvalue default
def assign : ExprNode := .assign sb five

/-- `s.b`'s designator with `s` evaluated to `p`. -/
def dsb (p : Ptr) : RExpr := .op (.bitField s 0 1) intTy [.loc p []]

theorem intTy_bfDOK : BfDOK intTy := ⟨rfl, _, rfl⟩

theorem dsb_settled (p : Ptr) : BfSettled (dsb p) := ⟨_, _, _, _, _, _, rfl⟩

variable {L : Linked} {a : Act}

/-! ### Admitted as the operand of its access -/

/-- The settled load, at `bf := true`, given the load's `NodeOK`. -/
theorem load_gr (p : Ptr) (hn : NodeOK L.target (L.comps a.unit) (L.enums a.unit) load intTy) :
    GRAt L a true (.op load intTy [dsb p]) :=
  .op hn (by simp [load, seqRest]) (by
      intro k hk; simp only [List.mem_singleton] at hk; subst hk
      exact .bfd rfl intTy_bfDOK .loc .loc)
    (by simp [load]) (fun hv => absurd hv.1 (by decide))
    (hat := fun h => by simp [AtomOK, load] at h) (hvm := fun _ h => by simp [vmStride, load] at h)
    (hho := fun h => by simp [compoundLhs, load] at h)
    (hbk := fun _ => ⟨⟨fun _ => ⟨trivial, trivial⟩, by simp⟩, by simp [BfSeq, load, seqRest]⟩)

/-- It is a `BFRedex`, so it steps or is undefined. -/
theorem load_bfRedex (p : Ptr) : BFRedex T #[] (.op load intTy [dsb p]) :=
  bfRedex_of (n := load) trivial trivial intTy_bfDOK (by simp)

theorem load_step {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont} {stk : List Frame} {m : Mem} (p : Ptr)
    (hT : L.target = T) (hes : L.enums a.unit = #[]) (hx : ¬ ExprConflict (.op load intTy [dsb p])) :
    ∃ l s', Step L E log (.expr (.op load intTy [dsb p]) c k a stk m) l s' :=
  bf_step hx (fun _ => ⟨_, .here⟩) (by rw [hT, hes]; exact load_bfRedex p)

/-- The assignment with its right operand evaluated is a `BFRedex`; with
it still a source expression it is no redex (`BfShape` holds, not all
operands are evaluated). -/
theorem assign_bfRedex (p : Ptr) : BFRedex T #[] (.op assign intTy [dsb p, .val (.int 5) []]) :=
  bfRedex_of (n := assign) trivial (show NotLv (.val (.int 5) []) from trivial) intTy_bfDOK (by simp [RExpr.done])

theorem assign_kids (p : Ptr) : BfKids T #[] assign [dsb p, .src five] :=
  ⟨fun _ => ⟨trivial, show NotLv (.src five) from trivial⟩, by simp [five]; exact fun h => h⟩

/-- `s.b` unfolds (`Red.unfold`), keeping the invariant: its operand
evaluates only to a designator (`IsLv`). -/
theorem sb_unfold {m : Mem} (hs : (a.locals "s").isSome) :
    GRAt L a true (.op (.bitField s 0 1) intTy [.src s]) :=
  red_GR (r := .src sb) (m := m) (m' := m) (.unfold (es := [s]) rfl) (.src (.bitField rfl intTy_bfDOK .var (.localVar hs)))

/-- A pending store of the designator's operand lifts through it
(`Red.pendLift`), keeping the invariant. -/
theorem sb_pendLift {m : Mem} (st) (p : Ptr) :
    GRAt L a true (.pend st (dsb p)) :=
  red_GR (m := m) (m' := m) (.pendLift (i := 0) rfl rfl) (.bfd rfl intTy_bfDOK (.pend .loc) (.pend .loc))

/-! ### Not admitted elsewhere -/

/-- Not as the operand of a node that is no access (`BfAcc`): `!s.b`. -/
theorem not_logNot (p : Ptr) : ¬ GRAt L a true (.op (.logNot sb) intTy [dsb p]) := by
  intro h
  cases h with
  | op _ _ _ _ _ _ _ _ hbk => exact absurd ((hbk rfl).1.1 trivial).1 (by simp [BfAcc])

/-- Not as an assignment's right operand. -/
theorem not_assign_right (p q : Ptr) : ¬ BfKids T #[] assign [.loc q [], dsb p] :=
  fun h => h.2 (dsb p) (by simp) trivial

/-- Not as a sequenced operand. -/
theorem not_seqd (p : Ptr) {n ty fp} : ¬ GRAt L a true (.seqd n ty fp (dsb p)) := by
  intro h
  cases h with
  | seqd _ _ hbs => exact hbs rfl trivial

/-- At `bf := false`, no designator at all. -/
theorem not_false (p : Ptr) : ¬ GR L a (dsb p) := by
  intro h
  cases h with
  | op hn => exact not_nodeOK_bitField hn
  | bfd h => cases h

theorem not_false_src : ¬ GE L a sb := by
  intro h
  cases h with
  | node hk hn => exact not_nodeOK_bitField hn
  | bitField h => cases h
  | vm hk => simp [vmKids] at hk

end VerifiedCC.Proof.Progress.BfProgressTests
