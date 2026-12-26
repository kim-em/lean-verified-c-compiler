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
#1208). Among global roots, only members rooted at a used global whose
declaration in the unit has a volatile part are constrained: with a
root of no volatile part `NInv` needs no member typing. A member operand
rooted at a local of the body is constrained separately: the local's
declared type passes `C.hasVolatile = false` (`LocalMembersOK`; since
the third volatile flip admits parameters and automatic objects with a
volatile part, `checkVolMembers` refuses a member access rooted at one,
per function, `Admit.localPaths`).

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

/-- **A member operand rooted at a local has a non-volatile root**
(c-2a-iii-2d-2b-2): for `e` rooted at the parameter or automatic object
`x` of the body `b`, `x`'s declared type passes `C.hasVolatile = false`
(the shallow qualifier-and-array test), so where the root's block has a
volatile bit (an `AutoVolTy` object, with `C.hasVolatile`) no such `e`
exists, and the root lemma's member typing (`MemsC`) is vacuous. Syntactic,
per body; the third flip makes it hold by `checkVolMembers` for
locals. -/
def LocalMembersOK (b : FunctionBody) (e : Ast.Expr) : Prop :=
  ∀ x, rootL e = some (.local x) → ∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList, v.name = x →
    hasVolatile v.type = false

end VerifiedCC.Proof.Lower
