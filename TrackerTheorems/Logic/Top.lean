/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.Open

/-!
# The top level of a whole program

What the proofs of the sample theorems need of the environment's turns
at the top level, where nothing is pending: its operations that read
nothing (`Libc.NoReads`, as `Libc.hostedTop` asks) keep the units'
blocks they may not write (the functions', not writable) and that are
not on its heap, never fall back to a placement failure of a read
(`Mem.EnvPlaceFail`, `not_envPlaceFail`; an allocation over a placed
block is still the environment's violation, `EnvBadOps.allocBad`), and keep the
definitions external calls fixed (`envOps_keep`); and of the executions
of the open semantics, that each step adds its event to the trace
(`star_log`), so a step back to the same state is silent
(`self_step_silent`), and an execution that stays at a state from some
step on has a trace that stops growing there (`traceUpTo_const`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem TrackerTheorems.Run

/-- **The environment's operations that read nothing have no placement
failure of a read** (`Mem.EnvPlaceFail`, which only a read has; an
allocation's own checks are `EnvBadOps.allocBad`'s). -/
theorem not_envPlaceFail {A : Nat → Prop} {m : Mem} {ops : List EnvOp} (hr : Libc.NoReads ops) :
    ¬ m.EnvPlaceFail A ops := by
  intro h
  induction h with
  | readExpose => exact hr _ List.mem_cons_self _ _ rfl
  | readClosure => exact hr _ List.mem_cons_self _ _ rfl
  | read => exact hr _ List.mem_cons_self _ _ rfl
  | write _ _ _ ih => exact ih fun op hop => hr op (by simp [hop])
  | alloc _ _ _ _ _ _ ih => exact ih fun op hop => hr op (by simp [hop])
  | free _ _ _ _ _ ih => exact ih fun op hop => hr op (by simp [hop])
  | output _ ih => exact ih fun op hop => hr op (by simp [hop])
  | input _ ih => exact ih fun op hop => hr op (by simp [hop])
  | loaderWrite _ _ _ _ _ _ _ ih => exact ih fun op hop => hr op (by simp [hop])
  | handoff _ _ _ ih => exact ih fun op hop => hr op (by simp [hop])

/-- **The environment's operations that read nothing keep the units'
blocks** that are not writable (the functions' blocks) or not shared (a
unit's private statics) and no loader data object (`Block.loaderData`,
which a loader write may change), and not on its heap, the next block id or a later one, and the definitions external
calls fixed. -/
theorem envOps_keep {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (he : m.EnvOps A ops m')
    (hr : Libc.NoReads ops) (hw : MInv m) :
    (∀ b blk, m.blocks b = some blk → (blk.isWritable = false ∨ (blk.shared = false ∧ blk.loaderData = none)) → blk.owner ≠ .envHeap →
      m'.blocks b = some blk) ∧
      m.next ≤ m'.next ∧ m'.extCalls = m.extCalls := by
  induction he with
  | nil => exact ⟨fun _ _ h _ _ => h, Nat.le_refl _, rfl⟩
  | read => exact absurd rfl (hr _ List.mem_cons_self _ _)
  | @write m₀ _ a v ops b blk base hs hwr hrest ih =>
    have h₁ : EnvOps A m₀ [.write a v] (m₀.update b (setBytes blk (a - base) [.int v])) := .write hs hwr .nil
    obtain ⟨hk, hn, hx⟩ := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1
    refine ⟨fun b' blk' hb' hw' ho' => hk b' blk' ?_ hw' ho', hn, hx⟩
    have hne : b' ≠ b := fun e => by
      subst e; rw [hs.1] at hb'; cases hb'
      rcases hw' with hw' | hw'
      · exact absurd hwr.1.1 (by simp [hw'])
      · have := hs.2.2.2.1; rw [hw'.1] at this; cases this
    simp [Mem.update, hne, hb']
  | @alloc m₀ _ a n ops blk hn ha hb hv hkb hrest ih =>
    have h₁ : EnvOps A m₀ [.alloc a n] ((m₀.alloc n 1 .unknown (.object true) .envHeap false).1.update m₀.next
        { blk with addr := some a, exposed := true, shared := true }) := .alloc hn ha hb hv hkb .nil
    obtain ⟨hk, hnx, hx⟩ := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1
    refine ⟨fun b' blk' hb' hw' ho' => hk b' blk' ?_ hw' ho', ?_, by rw [hx]; simp [Mem.alloc, Mem.update]⟩
    · have hne : b' ≠ m₀.next := fun e => by subst e; rw [hw.bounded _ (Nat.le_refl _)] at hb'; cases hb'
      simp [Mem.alloc, Mem.update, hne, hb']
    · have : (m₀.alloc n 1 .unknown (.object true) .envHeap false).1.next = m₀.next + 1 := by simp [Mem.alloc]
      have h2 : ∀ (m : Mem) b blk, (m.update b blk).next = m.next := fun _ _ _ => rfl
      rw [h2, this] at hnx; bomega
  | @free m₀ _ a ops b blk hb hal hown ha hrest ih =>
    have h₁ : EnvOps A m₀ [.free a] (m₀.free b blk) := .free hb hal hown ha .nil
    obtain ⟨hk, hnx, hx⟩ := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1
    refine ⟨fun b' blk' hb' hw' ho' => hk b' blk' ?_ hw' ho', by simpa [Mem.free, Mem.update] using hnx,
      by rw [hx]; simp [Mem.free, Mem.update]⟩
    have hne : b' ≠ b := fun e => by subst e; rw [hb] at hb'; cases hb'; exact ho' hown
    simp [Mem.free, Mem.update, hne, hb']
  | output _ ih => exact ih (fun op hop => hr op (by simp [hop])) hw
  | input _ ih => exact ih (fun op hop => hr op (by simp [hop])) hw
  | @loaderWrite m₀ _ s off v ops b blk h0 hb hd hal ho hwr hrest ih =>
    have h₁ : EnvOps A m₀ [.loaderWrite s off v] (m₀.update b (setBytes blk off [.int v])) :=
      .loaderWrite h0 hb hd hal ho hwr .nil
    obtain ⟨hk, hn, hx⟩ := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1
    refine ⟨fun b' blk' hb' hw' ho' => hk b' blk' ?_ hw' ho', hn, hx⟩
    have hne : b' ≠ b := fun e => by
      subst e; rw [hb] at hb'; cases hb'
      rcases hw' with hw' | hw'
      · exact absurd hwr.1 (by simp [hw'])
      · rw [hw'.2] at hd; cases hd
    simp [Mem.update, hne, hb']
  | handoff _ _ _ ih =>
    obtain ⟨hk, hn, hx⟩ := ih (fun op hop => hr op (by simp [hop])) ⟨hw.bounded, hw.died, hw.consistent⟩
    exact ⟨hk, hn, hx⟩

/-- **A function's block after the environment's operations that read
nothing** was there before, of the same kind and sharing: the operations
write only writable blocks (objects), allocate objects, and free a block
keeping its kind and sharing. -/
theorem envOps_fnBlock {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (he : m.EnvOps A ops m')
    (hr : Libc.NoReads ops) :
    ∀ b blk', m'.blocks b = some blk' → blk'.isObject = false →
      ∃ blk, m.blocks b = some blk ∧ blk.kind = blk'.kind ∧ blk.shared = blk'.shared := by
  induction he with
  | nil => intro b blk' hb _; exact ⟨blk', hb, rfl, rfl⟩
  | read => exact absurd rfl (hr _ List.mem_cons_self _ _)
  | @write m₀ _ a v ops b blk base hs hwr hrest ih =>
    intro b' blk' hb' hf
    obtain ⟨blk₁, hb₁, hk, hsh⟩ := ih (fun op hop => hr op (by simp [hop])) b' blk' hb' hf
    by_cases e : b' = b
    · subst e
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb₁
      subst hb₁
      exfalso
      have hk' : blk.kind = blk'.kind := by simpa [Mem.setBytes] using hk
      have hw : blk.isWritable = true := hwr.1.1
      revert hw hf
      simp only [Block.isWritable, Block.isObject, hk']
      split <;> simp
    · exact ⟨blk₁, by simpa [Mem.update, e] using hb₁, hk, hsh⟩
  | @alloc m₀ _ a n ops blk hn ha hb hv hkb hrest ih =>
    intro b' blk' hb' hf
    obtain ⟨blk₁, hb₁, hk, hsh⟩ := ih (fun op hop => hr op (by simp [hop])) b' blk' hb' hf
    by_cases e : b' = m₀.next
    · subst e
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb₁
      subst hb₁
      simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      exfalso
      revert hf; simp [Block.isObject, ← hk]
    · exact ⟨blk₁, by simpa [Mem.alloc, Mem.update, e] using hb₁, hk, hsh⟩
  | @free m₀ _ a ops b blk hb hal hown ha hrest ih =>
    intro b' blk' hb' hf
    obtain ⟨blk₁, hb₁, hk, hsh⟩ := ih (fun op hop => hr op (by simp [hop])) b' blk' hb' hf
    by_cases e : b' = b
    · subst e
      simp only [Mem.free, Mem.update, ↓reduceIte, Option.some.injEq] at hb₁
      subst hb₁
      exact ⟨blk, hb, hk, hsh⟩
    · exact ⟨blk₁, by simpa [Mem.free, Mem.update, e] using hb₁, hk, hsh⟩
  | output _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | input _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | @loaderWrite m₀ _ sy off v ops b blk _ _ _ _ _ hwr hrest ih =>
    intro b' blk' hb' hf
    obtain ⟨blk₁, hb₁, hk, hsh⟩ := ih (fun op hop => hr op (by simp [hop])) b' blk' hb' hf
    by_cases e : b' = b
    · subst e
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb₁
      subst hb₁
      exfalso
      have hk' : blk.kind = blk'.kind := by simpa [Mem.setBytes] using hk
      have hw : blk.isWritable = true := hwr.1
      revert hw hf
      simp only [Block.isWritable, Block.isObject, hk']
      split <;> simp
    · exact ⟨blk₁, by simpa [Mem.update, e] using hb₁, hk, hsh⟩
  | handoff _ _ _ ih => exact ih (fun op hop => hr op (by simp [hop]))

section
variable {L : Linked} {E : EnvSpec}

/-- **Each step adds its event to the trace.** -/
theorem star_log {c c' : State × List Event} {tr : List Event} (h : Star (openLTS L E) c tr c') :
    c'.2 = c.2 ++ tr := by
  induction h with
  | refl => simp
  | step hs _ ih => rw [ih, hs.2]; simp

/-- A step back to the same state is silent. -/
theorem self_step_silent {c : State × List Event} {l : Option Event} (h : (openLTS L E).step c l c) : l = none := by
  have := h.2
  cases l with
  | none => rfl
  | some e => simp at this

/-- An execution that stays at a state from step `n` on has the trace
of its first `n` steps from then on. -/
theorem traceUpTo_const {c₀ : State × List Event} (x : InfExec (openLTS L E) c₀) {n : Nat}
    (hc : ∀ k, x.st (n + k) = x.st n) (k : Nat) : x.traceUpTo (n + k) = x.traceUpTo n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := x.steps (n + k)
    rw [hc k, show n + k + 1 = n + (k + 1) by omega, hc (k + 1)] at hs
    rw [show n + (k + 1) = n + k + 1 by omega, InfExec.traceUpTo_succ, ih, self_step_silent hs]
    simp

end

end VerifiedCC.Logic
