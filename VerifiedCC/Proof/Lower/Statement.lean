/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Syms
import VerifiedCC.Proof.Lower.VolFree
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCC.Proof.Progress.Pres

/-!
# The statement of `Lower.correct`

`docs/design/COMPILER-ARCH.md`, section 3.1: the linked lowered units,
run in an environment `E` from a startup memory of their C sources,
refine the C sources (`Sem.Refines`: every behaviour of `Lc` is a
behaviour of C, or C reaches undefined behaviour or an environment
contract violation after a prefix of its trace).

The premises (see `CorrectStatement`) are those `Chain.refines` uses,
through `Main.lower_correct_proved` (`Main/Compose.lean`): the units lower (`lower`
decides the intake, `sourceCheck`; `LowersAt`, each unit retaining what
`Profiles.retained` says, which is nothing for the composition's units
for now), the retained declarations have `RetainedOK`'s facts (a `Good`
type, or a volatile part and a size: the startup memory's volatile facts
take them, and for a declaration kept solely by retention neither the
intake's `Good` facts nor `Linked.WF.objTypes`' size check apply), each unit is `Typed` and `Scoped`
(the intake checks both, and the pipeline again after lowering), the units link
(`Linked.WF`), and `m₀` is a startup memory of the C sources up to
recorded placement facts (`Proof.Progress.InitMemUpTo`: the statements'
initial memory records the image's placement, `Main.pin`). Whether the
static initialisers are defined (`C.StartupOK`) is not needed: the
composition asks it only to choose between this and undefined behaviour
from startup. Both semantics carry the trace so far, which the contracts
see; the initial states are the environment in control of the startup
memory, with the empty trace. `chain_form` is the statement for the
units as elaborated (units with their options, `srcOf .x86_64_linux units = srcL
(units.map (·.2))`); `Main.lower_correct_proved` uses its form at the
source the link resolves, `chain_form_at` (`Proof/Lower/CommonsAt.lean`).

This file states it as a `Prop`, so that the statement is fixed and
checked against the composition; `Lower.correct` (`Proof/Lower/Final.lean`)
proves it.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem

variable {bf : Bool}

/-- **`Lower.correct`**, the statement. -/
def CorrectStatement : Prop :=
  ∀ (ps : List Program) [Profiles ps] (lcs : List Lc.Unit) (E : C.EnvSpec) (m₀ : C.Mem),
    LowersAt ⟨true, true, false, false, false⟩ (Profiles.retained ps) ps lcs false → RetainedOK (srcL ps) →
    (∀ p ∈ ps, Frontend.Typed p ∧ Proof.Progress.Scoped p) →
    (srcL ps).WF → Proof.Progress.InitMemUpTo (srcL ps) m₀ →
    Refines (Lc.lts lcs E) (.wait [] m₀, []) (C.openLTS (srcL ps) E) (.wait [] m₀, [])

theorem mapM_map' {α β γ ε : Type} (f : α → β) (g : β → Except ε γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM (fun a => g (f a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, mapM_map' f g l]

/-- The profiles of the programs of `units`, their options' (`srcOf`'s,
`Opts.profile`): what the composition instantiates `Lower.correct` at. -/
instance profilesOfUnits (units : List (Opts × Program)) : Profiles (units.map (·.2)) :=
  { profile := fun u => (units[u]?.map (·.1.profile)).getD C.Profile.base }

/-- The statement for the units as elaborated (`srcOf .x86_64_linux units`
is `srcL (units.map (·.2))`, and `lcInit m₀` is `(.wait [] m₀, [])`).
`Main.lower_correct_proved` uses `chain_form_at`, at `srcAt`. -/
theorem chain_form (h : CorrectStatement) :
    ∀ (units : List (Opts × Program)) (lcs : List Lc.Unit) (E : C.EnvSpec) (m₀ : C.Mem),
      units.mapM (fun u => lower u.2) = .ok lcs →
      (∀ u ∈ units, Frontend.Typed u.2 ∧ Proof.Progress.Scoped u.2) → (srcL (units.map (·.2))).WF →
      Proof.Progress.InitMemUpTo (srcL (units.map (·.2))) m₀ →
      Refines (Lc.lts lcs E) (.wait [] m₀, []) (C.openLTS (srcL (units.map (·.2))) E) (.wait [] m₀, []) :=
  fun units lcs E m₀ hl ht hwf hm => h _ lcs E m₀
    (lowersFrom_of_mapM (fun _ => rfl) (by rw [mapM_map']; exact hl)) (RetainedOK.of_nil rfl)
    (fun p hp => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp; exact ht u hu) hwf hm

end VerifiedCC.Proof.Lower
