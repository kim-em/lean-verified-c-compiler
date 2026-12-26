/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-! Regression: `return 7;` on `Reach` to an open specification's return
continuation (`OpenSpec`'s shape, with the unit): `c_vcg` takes the
`return` by `reach_ret`, and `c_reach_ret` hands the `.ret` state to the
continuation by `reach_retSpec`, the function and unit from the
activation's start; then over an abstract activation and continuation
(`SameFn` either way, facts as hypotheses) and over the heap mode's
frame. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K)
    {u : Nat} {d : FunctionDecl} {b : FunctionBody} {xs : List String} {c n : Nat} {σ : List Slot}
    {m₀ M : Mem} (hF : Fr L m₀ (bindFrom (Act.start u d b) xs c) [⟨c, n, σ⟩] M) {stk : List Frame}
    {log : List Event} {l : SrcPos}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log))
    (hI : I (.stmt (.ret (some (.mk (.intConst 7) (.mk (.int .int) {} none) .rvalue l)))
      (.endBlock (List.range' c n) .stop) (bindFrom (Act.start u d b) xs c) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some (.mk (.intConst 7) (.mk (.int .int) {} none) .rvalue l)))
      (.endBlock (List.range' c n) .stop) (bindFrom (Act.start u d b) xs c) stk M, log) := by
  c_vcg
  c_reach_ret hk
  rfl

/-- The `.ret` state over an abstract activation `A` of the function, as a
loop invariant supplies it (`SameFn (Act.start u d b) A`), and an abstract
continuation whose scopes are the frame's (`hsc`): the function and unit
across `SameFn`, the scopes by assumption. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    {u : Nat} {d : FunctionDecl} {b : FunctionBody} {A : Act} (hA : SameFn (Act.start u d b) A)
    {S : List Scope} {m₀ M : Mem} (hF : Fr L m₀ A S M) {k : Cont} (hsc : k.scopes = scopes S)
    {stk : List Frame} {log : List Event}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log))
    (hI : I (.ret (.int 7) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.ret (.int 7) k A stk M, log) := by
  c_reach_ret hk
  rfl

/-- The same with `SameFn` written the other way (`SameFn A (Act.start ..)`). -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    {u : Nat} {d : FunctionDecl} {b : FunctionBody} {A : Act} (hA : SameFn A (Act.start u d b))
    {S : List Scope} {m₀ M : Mem} (hF : Fr L m₀ A S M) {k : Cont} (hsc : k.scopes = scopes S)
    {stk : List Frame} {log : List Event}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log))
    (hI : I (.ret (.int 7) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.ret (.int 7) k A stk M, log) := by
  c_reach_ret hk
  rfl

/-- The function and unit facts given as hypotheses (`hfn`, `hu`), and a
start activation whose unit is named apart (`hu₀ : u₀ = u`). -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    {u : Nat} {d : FunctionDecl} {A : Act} (hfn : A.fn = d) (hu : A.unit = u)
    {S : List Scope} {m₀ M : Mem} (hF : Fr L m₀ A S M) {k : Cont} (hsc : k.scopes = scopes S)
    {stk : List Frame} {log : List Event}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log))
    (hI : I (.ret (.int 7) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.ret (.int 7) k A stk M, log) := by
  c_reach_ret hk
  rfl

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    {u u₀ : Nat} (hu₀ : u₀ = u) {d : FunctionDecl} {b : FunctionBody}
    {S : List Scope} {m₀ M : Mem} (hF : Fr L m₀ (Act.start u₀ d b) S M) {k : Cont} (hsc : k.scopes = scopes S)
    {stk : List Frame} {log : List Event}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log))
    (hI : I (.ret (.int 7) k (Act.start u₀ d b) stk M, log)) :
    Reach (openLTS L E) I W Q (.ret (.int 7) k (Act.start u₀ d b) stk M, log) := by
  c_reach_ret hk
  rfl

/-- The heap mode's frame (`FrB true`, as after `reach_vcg_entryH` and a
`malloc`): the continuation is given `KeepsH`. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    {u : Nat} {d : FunctionDecl} {b : FunctionBody} {A : Act} (hA : SameFn (Act.start u d b) A)
    {S : List Scope} {m₀ M : Mem} (hF : FrB true L m₀ A S M) {k : Cont} (hsc : k.scopes = scopes S)
    {stk : List Frame} {log : List Event}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      KeepsH m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log))
    (hI : I (.ret (.int 7) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.ret (.int 7) k A stk M, log) := by
  c_reach_ret hk
  rfl

/-- The implication from the invariant (as `reach_ret`'s continuation is),
the activation under `bindFrom`, and a newer `SameFn` about other
activations before the one that relates it to the start: both the
function and the unit are found past it. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    {u : Nat} {d : FunctionDecl} {b : FunctionBody} {A A₁ A₂ : Act} {xs : List String} {c : BlockId}
    (hA : SameFn (Act.start u d b) A) (_hX : SameFn A₁ A₂)
    {S : List Scope} {m₀ M : Mem} (hF : Fr L m₀ (bindFrom A xs c) S M) {k : Cont} (hsc : k.scopes = scopes S)
    {stk : List Frame} {log : List Event}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log)) :
    I (.ret (.int 7) k (bindFrom A xs c) stk M, log) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k (bindFrom A xs c) stk M, log) := by
  c_reach_ret hk
  rfl

end VerifiedCC.Logic.VCG.Examples
