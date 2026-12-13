/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Syms

/-!
# The statement of `Lower.correct`

`docs/design/COMPILER-ARCH.md`, section 3.1: the linked lowered units,
run in an environment `E` from a startup memory of their C sources,
refine the C sources (`Sem.Refines`: every behaviour of `Lc` is a
behaviour of C, or C reaches undefined behaviour or an environment
contract violation after a prefix of its trace).

The premises are those of lane G's `Chain.lower_correct`
(`Main/Compose.lean` on m3-laneG): the units lower (`lower` decides the
source predicates `InSlice1` and `Bounds1`, and checks `Typed1`, so a
successful lowering carries all three), link (`Linked.WF`), and `m₀` is a
startup memory of the C sources. The initial `Lc` state is the
environment in control of the startup memory, as for C. `chain_form` is
the statement in the shape of lane G's field (units with their options,
`srcOf units = srcL (units.map (·.2))`).

The proof is in progress; this file states it as a `Prop`, so that the
statement is fixed and checked against the composition.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem

/-- **`Lower.correct`**, the statement. -/
def CorrectStatement : Prop :=
  ∀ (ps : List Program) (lcs : List Lc.Unit) (E : C.EnvSpec) (m₀ : C.Mem),
    ps.mapM lower = .ok lcs → (srcL ps).WF → C.InitMem (srcL ps) m₀ →
    Refines (Lc.lts lcs E) (.wait [] m₀) (C.openLTS (srcL ps) E) (.wait [] m₀)

theorem mapM_map' {α β γ ε : Type} (f : α → β) (g : β → Except ε γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM (fun a => g (f a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, mapM_map' f g l]

/-- The statement in the shape of lane G's `Chain.lower_correct`
(`srcOf units` is `srcL (units.map (·.2))`, and `lcInit m₀` is
`.wait [] m₀`). -/
theorem chain_form (h : CorrectStatement) :
    ∀ (units : List (Opts × Program)) (lcs : List Lc.Unit) (E : C.EnvSpec) (m₀ : C.Mem),
      units.mapM (fun u => lower u.2) = .ok lcs → (srcL (units.map (·.2))).WF →
      C.InitMem (srcL (units.map (·.2))) m₀ →
      Refines (Lc.lts lcs E) (.wait [] m₀) (C.openLTS (srcL (units.map (·.2))) E) (.wait [] m₀) :=
  fun units lcs E m₀ hl hwf hm => h _ lcs E m₀ (by rw [mapM_map']; exact hl) hwf hm

end VerifiedCC.Proof.Lower
