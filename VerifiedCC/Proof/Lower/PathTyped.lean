/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.MemberRoots

/-!
# Typed member paths (`PathTyped`, c-2a-ii settled item 26)

The roots of named lvalues and pointers (`rootL`, `rootP`), and the fact
the root-volatility lemma needs at every member access `.member e c i`
whose operand is rooted at a global with a volatile part: `namedObj`
gives `e` a structure or union type (`MemberTyped`). The trusted typing
does not give it (`Typed.lvalue`'s member case checks only `memberOk`,
#1208). Only members rooted at a used global whose declaration in the
unit has a volatile part are constrained: with a root of no volatile
part `NInv` needs no member typing, and no parameter or automatic object
has one (`Admit.objs`).

`exprMems` and its companions list the operands of the member accesses
of an expression or statement, with the traversal of `exprRefs`
(initialisers and statement expressions' bodies included). They and the
roots are the slice's (`VerifiedCCSpec.Frontend.MemberRoots`), whose
`checkVolMembers` refuses every member access `MemberTyped` constrains.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

export VerifiedCC.Frontend.Slice (rootL rootP exprMems nodeMems exprArrMems exprListMems optMems
  stepArrMems stepListMems stmtMems stmtArrMems stmtListMems)

/-- **A member access's operand is typed when its root is volatile**: for
`e` rooted at a global `s` that unit `u` uses, whose declaration there
(the one `namedObj` reads) has a volatile part, every object `namedObj`
finds for `e` in an activation of `u` is of a structure or union type. -/
def MemberTyped (L : C.Linked) (u : Nat) (e : Ast.Expr) : Prop :=
  ∀ s o P g, rootL e = some (.global s o) → L.units[u]? = some P → (usedSyms P).contains s = true →
    P.globals.toList.find? (·.symbol == s) = some g → hasVolatile g.type = true →
    ∀ a : C.Act, a.unit = u → ∀ ob, namedObj ⟨L, a⟩ e = some ob → ∃ c, ob.1.ty = .composite c

end VerifiedCC.Proof.Lower
