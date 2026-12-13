/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.Step

/-!
# The C-side fact the combined load-and-compute steps need

`Red.compound`, `Red.ptrCompound`, `Red.incDec` and `Red.ptrIncDec` load
and compute in one step, choosing the load's reveal existentially; the
lowered code loads first, choosing the placement then, and computes
afterwards. `Lower.correct` needs: if *some* result of the load leaves
the rest of the step impossible, the redex is undefined
(`docs/design/COMPILER-ARCH.md`, *Open points*). The PR 10 round-3 C
semantics adds `RedUB` cases with that effect; until it lands, the
fact is the explicit hypothesis `CombinedLoadUB`, a premise of the step
lemmas for these redexes, to be discharged from the new `RedUB` cases.

`…Tail` is the part of each rule after its `Load`, as in `C/Expr.lean`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The rest of `Red.compound` after the load of `x` into `m₁`. -/
def CompoundTail (X : Ctx) (o : ArithOp) (k : ArithKind) (l : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (p : Ptr) (y : Int)
    (f₁ f₂ : Footprint) (c : Chunk) (al b off : Nat) (m₁ : Mem) (x : Val) : Prop :=
  ∃ m₂ a s w z m₃ z' m₄, Conv X.L.target m₁ tc l.ty.ty ct.ty x m₂ (.int a) ∧ arithIntOf k = some (s, w) ∧
    intArith o s w a y = some z ∧ Conv X.L.target m₂ fc ct.ty l.ty.ty (.int z) m₃ z' ∧
    m₃.Store c al p z' b off m₄ ∧ ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false⟩

/-- The rest of `Red.ptrCompound` after the load of `x` into `m₁`. -/
def PtrCompoundTail (sz : Nat) (sub : Bool) (p : Ptr) (n : Int) (f₁ f₂ : Footprint) (al b off : Nat) (m₁ : Mem)
    (x : Val) : Prop :=
  ∃ q q' m₂, x = .ptr q ∧ m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q' ∧
    (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂ ∧
    ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false⟩

/-- The rest of `Red.incDec` after the load of `x` into `m₁`. -/
def IncDecTail (X : Ctx) (inc : Bool) (l : Ast.Expr) (k : ArithKind) (ct : QualType) (p : Ptr) (fp : Footprint)
    (c : Chunk) (al b off : Nat) (m₁ : Mem) (x : Val) : Prop :=
  ∃ kl kc s w xi r m₂, l.ty.ty = .int kl ∧ ct.ty = .int kc ∧ arithIntOf k = some (s, w) ∧ x = .int xi ∧
    intArith (if inc then .add else .sub) s w (convInt X.L.target kc xi) 1 = some r ∧
    m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂ ∧ ¬ WriteClash fp ⟨true, b, off, c.size, false⟩

/-- The rest of `Red.ptrIncDec` after the load of `x` into `m₁`. -/
def PtrIncDecTail (inc : Bool) (sz : Nat) (p : Ptr) (fp : Footprint) (al b off : Nat) (m₁ : Mem) (x : Val) : Prop :=
  ∃ q q' m₂, x = .ptr q ∧ m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q' ∧
    (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₂ ∧
    ¬ WriteClash fp ⟨true, b, off, 8, false⟩

/-- **The hypothesis for combined steps**: each combined load-and-compute
redex whose other premises hold is undefined if some result of its load
has no completion. To be discharged from the round-3 `RedUB` cases. -/
structure CombinedLoadUB (X : Ctx) : Prop where
  compound {o k l r ct tc fc ty p y f₁ f₂ m c al b off m₁ x} : l.ty.quals.volatile = false →
    accessOf X.L.target l.ty = some (c, al) → NoConflict [f₁ ++ [⟨false, b, off, c.size, false⟩], f₂] →
    m.Load c al p b off m₁ x → ¬ CompoundTail X o k l ct tc fc p y f₁ f₂ c al b off m₁ x →
    RedWrong X (.op (.compoundAssign o k l r ct tc fc) ty [.loc p f₁, .val (.int y) f₂]) m
  ptrCompound {l i sz sub ty p n f₁ f₂ m al b off m₁ x} : l.ty.quals.volatile = false →
    accessOf X.L.target l.ty = some (.ptr, al) → NoConflict [f₁ ++ [⟨false, b, off, 8, false⟩], f₂] →
    m.Load .ptr al p b off m₁ x → ¬ PtrCompoundTail sz sub p n f₁ f₂ al b off m₁ x →
    RedWrong X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m
  incDec {pre inc l k ct ty p fp m c al b off m₁ x} : l.ty.quals.volatile = false →
    accessOf X.L.target l.ty = some (c, al) → m.Load c al p b off m₁ x →
    ¬ IncDecTail X inc l k ct p fp c al b off m₁ x →
    RedWrong X (.op (.incDec pre inc l k ct) ty [.loc p fp]) m
  ptrIncDec {pre inc l sz ty p fp m al b off m₁ x} : l.ty.quals.volatile = false →
    accessOf X.L.target l.ty = some (.ptr, al) → m.Load .ptr al p b off m₁ x →
    ¬ PtrIncDecTail inc sz p fp al b off m₁ x →
    RedWrong X (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m

end VerifiedCC.Proof.CStep
