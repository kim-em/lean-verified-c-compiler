/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Seq
import VerifiedCC.Target.Open

/-!
# The linked names of symbols

A symbol of linked C units is a `C.Sym`: `⟨none, name⟩` for external
linkage, `⟨some u, name⟩` for a symbol of unit `u` (internal or no
linkage). Its linked name (the label emission gives it, and the label by
which `Open`'s interface finds it) is its plain name in the first case and
`Open.localLabel tag name` in the second, `tag` being unit `u`'s tag.

`symLabel` (Backend/X64/Seq.lean) is this translation for one unit, whose
symbols are `IR.SymRef`s: `symLabel_eq_linkName` says it agrees with
`linkName` on the `C.Sym` of the reference, and `symLabel_external` /
`symLabel_internal` that it is the plain name and `Open.localLabel`.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Target VerifiedCC.Compile

/-- The linked name of the symbol `s`, the units being tagged by `tag`. -/
def linkName (tag : Nat → String) (s : C.Sym) : String :=
  match s.unit with
  | none => s.name
  | some u => Open.localLabel (tag u) s.name

/-- The `C.Sym` of the reference `g` in unit `u`. -/
def symOfRef (u : Nat) (g : SymRef) : C.Sym :=
  if g.internal then ⟨some u, g.name⟩ else ⟨none, g.name⟩

theorem linkName_external (tag : Nat → String) (n : String) : linkName tag ⟨none, n⟩ = n := rfl

theorem linkName_internal (tag : Nat → String) (u : Nat) (n : String) :
    linkName tag ⟨some u, n⟩ = Open.localLabel (tag u) n := rfl

theorem symLabel_external (o : Opts) (n : String) : symLabel o { name := n, internal := false } = n := rfl

theorem symLabel_internal (o : Opts) (n : String) :
    symLabel o { name := n, internal := true } = Open.localLabel o.unitTag n := rfl

/-- `symLabel` is `linkName` of the reference's symbol, when unit `u` is
tagged with the unit's tag. -/
theorem symLabel_eq_linkName (o : Opts) (tag : Nat → String) (u : Nat) (hu : tag u = o.unitTag)
    (g : SymRef) : symLabel o g = linkName tag (symOfRef u g) := by
  obtain ⟨n, i⟩ := g
  cases i <;> simp [symLabel, symOfRef, linkName, Open.localLabel, hu]

end VerifiedCC.Proof.Emit
