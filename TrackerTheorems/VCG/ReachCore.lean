/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapKeep

/-!
# The core of the Reach statement rules

The rules of `VerifiedCCLogic` prove `Exec`: every step on the way
exists, is silent, and each of its successors is covered, but `Exec`
carries no supplied invariant of those intermediate states; a derivation
of `Reach` under a state invariant `I` must show `I` at each of them.
The expression engines' proofs follow one pattern (one-step rules such as
`reach_nullSeq` use `Only.reachSame` instead): a predicate `P` of the
states on the way (`AS`, `IS`, `CS`, ..., with the memory each has); each
state of `P` not an end has a silent step, and every step from it is
silent and goes to another state of `P` with a smaller measure (the step
that enters an end included: the ends are the states of `P ∧ R`).
`reach_cutK` is that pattern for `Reach`: when every state of `P` has a
memory that keeps the protected blocks `K` of the memory of a reference
state `s₀` where `I` holds (`Kept`), `I` holds at each of them (`IKeep`),
and the continuation gets `I` at the end. The heap invariant's condition
of `IKeep` is carried along the segment (`HeapFrom`): each step is
silent, so it keeps the heap invariant (`heapOK_step`, HeapKeep.lean).

* `reach_cutK`, from the states of a predicate; `reach_stepsK`, from one
  state.
* `Only.reachI`: a step to the only successor, the continuation given `I`.
* `reach_cut`: the cut-point rule of loops, for any `Reach`.
* The stores of the rules keep the blocks they do not write (`Kept.zeroMem`,
  `Kept.storePtrMem`, with `Kept.setMem` and `Kept.storeMem`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace Kept
variable {K : BlockId → Prop}

/-- Zero bytes written into a block not protected (`zeroMem`). -/
theorem zeroMem {m : Mem} {b : BlockId} (hk : ¬ K b) (n : Nat) : Kept K m (VerifiedCC.Logic.zeroMem m b n) :=
  setMem hk _ _

/-- A pointer stored into a block not protected (`storePtrMem`). -/
theorem storePtrMem {m : Mem} {b : BlockId} (hk : ¬ K b) (off : Nat) (p : Ptr) :
    Kept K m (VerifiedCC.Logic.storePtrMem m b off p) :=
  setMem hk _ _

end Kept

namespace IKeep
variable {I : State × List Event → Prop} {K : BlockId → Prop}

/-- `I` at a state whose memory keeps `K` of the memory of a state where it holds,
and to which that memory's heap invariant transfers (`hh`). -/
theorem of_kept (h : IKeep I K) {s s' : State} {log : List Event} {m m' : Mem} (hs : memOf s = some m)
    (hI : I (s, log)) (hs' : memOf s' = some m') (hk : Kept K m m') (hh : HeapOK m log → HeapOK m' log) :
    I (s', log) :=
  h s s' log m m' hs hs' hk hI hh

end IKeep

/-! ### Silent segments -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- The memory of `s` keeps `K` of `m₀`. -/
def KeptAt (K : BlockId → Prop) (m₀ : Mem) (s : State) : Prop := ∃ m, memOf s = some m ∧ Kept K m₀ m

/-- The heap invariant at `m₀` gives it at the memory of `s`. -/
def HeapFrom (m₀ : Mem) (log : List Event) (s : State) : Prop :=
  ∀ m, memOf s = some m → HeapOK m₀ log → HeapOK m log

/-- **A silent segment under `I`**: each state of `P` is at its end
(`R`), or has a silent step (`hex`) and every step from it is silent and
goes to a state of `P` with a smaller measure `μ` (`hstep`); the states of `P` have memories that keep `K` of
`m₀`, the memory of a state `s₀` where `I` holds. Then from each state of
`P` whose memory has the heap invariant if `m₀` has it (`HeapFrom`)
every execution reaches an end, through states meeting `I`, and the
continuation `hk` gets `I` there. -/
theorem reach_cutK (hIK : IKeep I K) {s₀ : State} {m₀ : Mem} (hm₀ : memOf s₀ = some m₀) (hI : I (s₀, log))
    (P R : State → Prop) (μ : State → Nat) (hP : ∀ s, P s → KeptAt K m₀ s)
    (hex : ∀ s, P s → ¬ R s → ∃ s', Step L E log s none s')
    (hstep : ∀ s, P s → ¬ R s → ∀ l s', Step L E log s l s' → l = none ∧ P s' ∧ μ s' < μ s)
    (hk : ∀ s, P s → R s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    ∀ s, P s → HeapFrom m₀ log s → Reach (openLTS L E) I W Q (s, log) := by
  intro s
  induction hμ : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro hs hH
    obtain ⟨m, hm, hkm⟩ := hP s hs
    have hIs : I (s, log) := hIK.of_kept hm₀ hI hm hkm (hH m hm)
    by_cases hr : R s
    · exact hk s hs hr hIs
    refine reach_silent hIs (hex s hs hr) (fun l s' h => (hstep s hs hr l s' h).1) fun s' h => ?_
    obtain ⟨-, hp, hlt⟩ := hstep s hs hr none s' h
    exact ih _ (hμ ▸ hlt) s' rfl hp fun m' hm' h₀ => heapOK_step h (fun _ h => nomatch h) hm hm' (hH m hm h₀)

/-- **A silent segment from `s₀`** (`reach_cutK` with `s₀` in `P`). -/
theorem reach_stepsK (hIK : IKeep I K) {s₀ : State} {m₀ : Mem} (hm₀ : memOf s₀ = some m₀) (P R : State → Prop)
    (μ : State → Nat) (h₀ : P s₀) (hP : ∀ s, P s → KeptAt K m₀ s)
    (hex : ∀ s, P s → ¬ R s → ∃ s', Step L E log s none s')
    (hstep : ∀ s, P s → ¬ R s → ∀ l s', Step L E log s l s' → l = none ∧ P s' ∧ μ s' < μ s)
    (hI : I (s₀, log)) (hk : ∀ s, P s → R s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    Reach (openLTS L E) I W Q (s₀, log) :=
  reach_cutK hIK hm₀ hI P R μ hP hex hstep hk s₀ h₀ fun m hm => by rw [hm₀] at hm; cases hm; exact id

/-- **A step to the only successor**, whose memory keeps `K` of the
first's: the continuation gets `I`. -/
theorem Only.reachI (hIK : IKeep I K) {s s' : State} (h : Only L E log s s') {m m' : Mem} (hm : memOf s = some m)
    (hm' : memOf s' = some m') (hkm : Kept K m m') (hI : I (s, log))
    (hk : I (s', log) → Reach (openLTS L E) I W Q (s', log)) : Reach (openLTS L E) I W Q (s, log) :=
  Only.reachK h hI (hk (hIK.of_kept hm hI hm' hkm (heapOK_step h.1 (fun _ h => nomatch h) hm hm')))

/-- **A step to the only successor, in the same memory.** -/
theorem Only.reachSame (hIK : IKeep I K) {s s' : State} (h : Only L E log s s') {m : Mem} (hm : memOf s = some m)
    (hm' : memOf s' = some m) (hI : I (s, log))
    (hk : I (s', log) → Reach (openLTS L E) I W Q (s', log)) : Reach (openLTS L E) I W Q (s, log) :=
  Only.reachI hIK h hm hm' (Kept.refl m) hI hk
end

/-! ### Loops -/

section
variable {σ ε : Type} {S : LTS σ ε} {I W Q : σ → Prop}

/-- **The cut-point rule** (loops), for any `Reach`: `Reach` derivations
from each state of `P` (a loop head with its invariant, which may include
`I`) to `Q` or another state of `P` with a smaller measure compose into
one to `Q` from each state of `P`. It keeps `Reach`'s meaning: a waiting
state may wait forever and an environment that breaks its contract may
end the run before `Q`. -/
theorem reach_cut (P : σ → Prop) (μ : σ → Nat)
    (h : ∀ c, P c → Reach S I W (fun c' => Q c' ∨ (P c' ∧ μ c' < μ c)) c) : ∀ c, P c → Reach S I W Q c := by
  intro c
  induction hμ : μ c using Nat.strongRecOn generalizing c with
  | _ n ih =>
    intro hP
    refine (h c hP).bind fun c' hc' => ?_
    rcases hc' with hq | ⟨hP', hlt⟩
    · exact .done hq
    · exact ih _ (hμ ▸ hlt) c' rfl hP'
end

end VerifiedCC.Logic.VCG
