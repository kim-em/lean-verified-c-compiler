/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolFree
import VerifiedCC.Proof.Lower.SliceFactsCheck
import VerifiedCC.Proof.Lower.PathTyped

/-!
# The admission predicate of the volatility proofs

`Admit p` lists the facts about a unit `p` that the lowering's
volatility proofs use. It is weaker than the intake (`admit_of_intake`),
so that the proofs do not change when the intake later admits volatile
objects of static storage duration:

* no parameter or automatic object of a definition has a volatile part
  (`objs`: no volatile bit, `TyNoVol`), so a block of a scope never has a
  volatile byte;
* a global the unit defines, or declares and uses, has a type with no
  volatile part in its composite closure (`WellTyped.Good`: its structures
  and unions complete and with no volatile member, to any depth), or
  its type has a volatile part (`C.hasVolatile`: a volatile-qualified type
  or an array of volatile elements), so it is volatile throughout
  (`VolWhole.sub_volatile`): no global has volatile members beside
  non-volatile ones;
* no incomplete entry of the composite table lists members (`inc`), so
  that compatible declarations across units agree on the volatile bits
  (`VolFree.noVolTy_compat`);
* every member access of a definition's body whose operand is rooted at
  a used global with a volatile part has an operand of a structure or
  union type (`paths`, `MemberTyped`; c-2a-ii settled item 26).

Today's intake refuses every volatile global, so `admit_of_intake` gives
each one the first case, and `paths` holds as no used global has a
volatile part.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- **The admission predicate**: the facts of a unit the volatility
proofs use (see the module docstring). -/
structure Admit (p : Program) : Prop where
  /-- No parameter or automatic object of a definition has a volatile bit. -/
  objs : ∀ d ∈ p.functions.toList, ∀ b, d.body = some b →
    ∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList, TyNoVol p.composites v.type
  /-- A kept global has a `Good` type (so no volatile bit, also through a
  compatible declaration of another unit, `VolFree.noVolTy_compat`), or
  is volatile throughout. -/
  globals : ∀ g ∈ p.globals.toList, (g.status != .declaration || (usedSyms p).contains g.symbol) = true →
    WellTyped.Good p.composites p.enums g.type ∨ hasVolatile g.type = true
  /-- No incomplete entry of the table lists members. -/
  inc : ∀ e ∈ p.composites.toList, e.complete = false → e.members = #[]
  /-- The member paths of the bodies are typed where the root is
  volatile (`MemberTyped`), in every linked program with `p` as unit `u`. -/
  paths : ∀ (L : C.Linked) (u : Nat), L.units[u]? = some p → ∀ d ∈ p.functions.toList, ∀ b,
    d.body = some b → ∀ e ∈ stmtMems b.body, MemberTyped L u e

open VolFree in
/-- **The intake admits**: a unit of the slice, at either flag, satisfies
`Admit`. -/
theorem admit_of_intake {fl : Bool} {p : Program} (h : Frontend.Slice.InSliceAt fl p) : Admit p where
  objs _ hd _ hb v hv := noVolTy_good (def_vars_good h hd hb v hv)
  globals _ hg hk := .inl (global_good h hg hk)
  inc := SliceCheck.check_incompleteAt h
  paths L u hL _ _ _ _ _ _ s _ P g _ hP hu hg hv := by
    rw [hL] at hP; cases hP
    have hs : (g.symbol == s) = true := List.find?_some (p := fun x : GlobalVar => x.symbol == s) hg
    have hm := List.mem_of_find?_eq_some hg
    have := (global_good h hm (by simp_all)).1
    rw [this] at hv; cases hv

end VerifiedCC.Proof.Lower
