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
  union type (`paths`, `MemberTyped`; c-2a-ii settled item 26);
* every member access of a definition's body whose operand is rooted at
  one of its parameters or automatic objects has a root with no volatile
  part (`localPaths`, `LocalMembersOK`).

Since c-2c the intake admits volatile globals of integer types and
arrays of them, which `admit_of_intake` gives the second case, and
refuses every member access rooted at a global with a volatile part
(`Slice.checkVolMembers`), so `paths` holds. Since the third volatile
flip it admits volatile parameters and automatic objects of those types,
and refuses every member access rooted at one (`Slice.volMemberRoot`'s
local clause), so `localPaths` holds.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- **The admission predicate**: the facts of a unit the volatility
proofs use (see the module docstring). -/
structure Admit (p : Program) : Prop where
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
  /-- The member operands of a body rooted at one of its parameters or
  automatic objects have a root whose declared type passes
  `C.hasVolatile v.type = false` (`LocalMembersOK`, the shallow
  qualifier-and-array test; `Slice.volMemberRoot`'s local clause). -/
  localPaths : ∀ d ∈ p.functions.toList, ∀ b, d.body = some b →
    ∀ e ∈ stmtMems b.body, LocalMembersOK b e

open VolFree in
/-- **The intake admits**: a unit of the slice, at either flag, satisfies
`Admit`. -/
theorem admit_of_intake {fl : Bool} {p : Program} (h : Frontend.Slice.InSliceAt fl p) : Admit p where
  globals _ hg hk := global_good h hg hk
  inc := SliceCheck.check_incompleteAt h
  paths L u hL _ hd _ hb _ he s _ P g hr hP _ hg hv := by
    rw [hL] at hP; cases hP
    have hc := SliceCheck.check_volMembersAt h hd hb he
    simp only [Frontend.Slice.volMemberRoot, hr, hg, hv, ↓reduceIte] at hc
    exact absurd hc (by simp [SliceCheck.reject_ne])
  localPaths _ hd b hb e he x hr v hv hn := by
    have hc := SliceCheck.check_volMembersAt h hd hb he
    simp only [Frontend.Slice.volMemberRoot, hr] at hc
    cases hvv : hasVolatile v.type
    · rfl
    · cases hf : (b.params.toList.map (·.var) ++ b.locals.toList).find?
          (fun v => v.name == x && hasVolatile v.type) with
      | none => exact absurd hv (fun hv => by simpa [hn, hvv] using List.find?_eq_none.1 hf v hv)
      | some w =>
        rw [hf] at hc
        exact absurd hc (by simp [SliceCheck.reject_ne])

end VerifiedCC.Proof.Lower
