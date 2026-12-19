/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Regression tests of the C semantics: calls through function pointers (fn-ptr F3a)

Since fn-ptr F3a the slice has function pointers, so a pointer the
environment supplies (stored in an object it shares with the units) to
a function the units neither declare nor were given can be called. It
has no block: an address with empty provenance (`Ptr.addr`), which
`Mem.norm` leaves as it is. Every call step resolves its callee to the
start of a block (`CallStep`: `m.norm p = .blk b 0`), so such a call
has none, and it is undefined (`Step.callUB`; docs/C-SEMANTICS.md,
`c17-151`, *A call to an anonymous function of the environment*, not
yet kept out until milestone 14's callback registration, #236):

* `callStep_blk`: every call step's callee is the start of a block;
* `anon_call_ub`: a call through `.addr a`, its operands evaluated, has
  no call step.
-/

namespace VerifiedCC.C.SemTestsFnPtr

open LeanCFrontend LeanCFrontend.Ast

/-- Every call step calls through a pointer to the start of a block. -/
theorem callStep_blk {L : Linked} {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (h : CallStep L E log e c k a stk m l s) :
    ∃ fn args fty gen ty kids r' e' p vs fps b, Plug e (.op (.call fn args fty gen) ty kids) r' e' ∧
      valsOf kids = some (.ptr p :: vs, fps) ∧ m.norm p = .blk b 0 := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›⟩

/-- **A call through a function pointer with empty provenance** (`.addr
a`: no block, as for an address the environment supplied of a function
the units neither declare nor were given), its operand evaluated, has
no call step: `Step.callUB` makes it undefined. -/
theorem anon_call_ub {L : Linked} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont}
    {act : Act} {stk : List Frame} {m : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen}
    {ty : QualType} {a fp} :
    ¬ ∃ l s, CallStep L E log (.op (.call fn args fty gen) ty [.val (.ptr (.addr a)) fp]) c k act stk m l s := by
  rintro ⟨l, s, h⟩
  obtain ⟨_, _, _, _, _, kids, _, _, p, vs, fps, b, hp, hv, hn⟩ := callStep_blk h
  cases hp with
  | here =>
    simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn
  | kid hi hk =>
    have hm := List.mem_of_getElem? hi
    simp only [List.mem_singleton] at hm
    subst hm
    cases hk

end VerifiedCC.C.SemTestsFnPtr
