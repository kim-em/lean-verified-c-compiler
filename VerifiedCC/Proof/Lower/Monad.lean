/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower

/-!
# Reasoning about the lowering monad

`Succ x P`: the lowering action `x` succeeds from every state, with a
result satisfying `P`. The lowering's internal errors (`Lower.fail`) are
the only way it fails, so totality is `Succ` of each part.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- `x` succeeds from every state, with a result satisfying `P`. -/
def Succ {α : Type} (x : LM α) (P : α → Prop) : Prop := ∀ s, ∃ a s', x.run s = .ok (a, s') ∧ P a

variable {α β : Type}

theorem Succ.pure {a : α} {P : α → Prop} (h : P a) : Succ (Pure.pure a : LM α) P :=
  fun s => ⟨a, s, rfl, h⟩

theorem Succ.mono {x : LM α} {P Q : α → Prop} (h : Succ x P) (hPQ : ∀ a, P a → Q a) : Succ x Q := by
  intro s; obtain ⟨a, s', h1, h2⟩ := h s; exact ⟨a, s', h1, hPQ a h2⟩

theorem Succ.bind {x : LM α} {f : α → LM β} {Q : α → Prop} {P : β → Prop} (hx : Succ x Q)
    (hf : ∀ a, Q a → Succ (f a) P) : Succ (x >>= f) P := by
  intro s
  obtain ⟨a, s', h1, h2⟩ := hx s
  obtain ⟨b, s'', h3, h4⟩ := hf a h2 s'
  refine ⟨b, s'', ?_, h4⟩
  show (x.run s >>= fun p => (f p.1).run p.2) = _
  rw [h1]; exact h3

theorem Succ.map {x : LM α} {f : α → β} {Q : α → Prop} {P : β → Prop} (hx : Succ x Q)
    (hf : ∀ a, Q a → P (f a)) : Succ (f <$> x) P := by
  intro s
  obtain ⟨a, s', h1, h2⟩ := hx s
  refine ⟨f a, s', ?_, hf a h2⟩
  show (x.run s >>= fun p => Pure.pure (f p.1, p.2)) = _
  rw [h1]; rfl

theorem Succ.seqRight {x : LM α} {y : LM β} {Q : α → Prop} {P : β → Prop} (hx : Succ x Q) (hy : Succ y P) :
    Succ (x *> y) P := by
  intro s
  obtain ⟨a, s', h1, -⟩ := hx s
  obtain ⟨b, s'', h3, h4⟩ := hy s'
  refine ⟨b, s'', ?_, h4⟩
  show (x.run s >>= fun p => y.run p.2) = _
  rw [h1]; exact h3

theorem succ_fresh (t : IR.Sty) : Succ (fresh t) (fun _ => True) := fun s => ⟨⟨s.next⟩, _, rfl, trivial⟩

theorem succ_emit (st : IR.Lc.Stmt) : Succ (emit st) (fun _ => True) := fun s => ⟨(), _, rfl, trivial⟩

theorem succ_emitI (i : IR.Instr) : Succ (emitI i) (fun _ => True) := succ_emit _

theorem succ_get : Succ (get : LM LState) (fun _ => True) := fun s => ⟨s, s, rfl, trivial⟩

theorem succ_modify (f : LState → LState) : Succ (modify f : LM PUnit) (fun _ => True) :=
  fun s => ⟨⟨⟩, f s, rfl, trivial⟩

theorem succ_sub {x : LM α} {P : α → Prop} (h : Succ x P) : Succ (sub x) (fun r => P r.2) := by
  unfold sub
  refine Succ.bind succ_get fun _ _ => ?_
  refine Succ.bind (succ_modify _) fun _ _ => ?_
  refine Succ.bind h fun a ha => ?_
  refine Succ.bind succ_get fun _ _ => ?_
  refine Succ.bind (succ_modify _) fun _ _ => ?_
  exact Succ.pure ha

end VerifiedCC.Proof.Lower
