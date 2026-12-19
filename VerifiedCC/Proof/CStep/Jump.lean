/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Facts about the C semantics' jumps

The scopes of the continuations that `goto` and `switch` build
(`C.keptPart`, `C.Enter`, `C.Cont.base`): what `keptPart` keeps is among
the blocks it may keep or those of the continuation it starts from, and
`Enter` puts its new blocks on top of the scopes it starts from.
-/

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y₀, h₀, ys', h', rfl⟩ := h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., h₀⟩
    · obtain ⟨x', hx', he⟩ := mapM_some_mem h' y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', he⟩

theorem keptOf_mem {a : Act} {keep : List BlockId} {xs : List String} {bs : List BlockId}
    (h : keptOf a keep xs = some bs) : ∀ b ∈ bs, b ∈ keep := by
  intro b hb
  obtain ⟨x, -, hx⟩ := mapM_some_mem h b hb
  revert hx
  cases a.locals x with
  | none => simp
  | some b₀ => by_cases h : b₀ ∈ keep <;> simp [h]; intro he; subst he; exact h

/-- The scopes `keptPart` builds are blocks it may keep, or those of the
continuation it starts from. -/
theorem keptPart_scopes (a : Act) (keep : List BlockId) :
    ∀ (fs : List PathFrame) (k : Cont), ∀ b ∈ (keptPart a keep fs k).1.scopes, b ∈ keep ∨ b ∈ k.scopes
  | [], k, b, h => .inr h
  | .seq rest :: fs, k, b, h => by
    rcases keptPart_scopes a keep fs _ b h with h | h
    · exact .inl h
    · exact .inr (by simpa [Cont.scopes] using h)
  | .loopWhile c bd :: fs, k, b, h => by
    rcases keptPart_scopes a keep fs _ b h with h | h
    · exact .inl h
    · exact .inr (by simpa [Cont.scopes] using h)
  | .loopDo bd c :: fs, k, b, h => by
    rcases keptPart_scopes a keep fs _ b h with h | h
    · exact .inl h
    · exact .inr (by simpa [Cont.scopes] using h)
  | .loopFor c st bd _ :: fs, k, b, h => by
    rcases keptPart_scopes a keep fs _ b h with h | h
    · exact .inl h
    · exact .inr (by simpa [Cont.scopes] using h)
  | .endSwitch :: fs, k, b, h => by
    rcases keptPart_scopes a keep fs _ b h with h | h
    · exact .inl h
    · exact .inr (by simpa [Cont.scopes] using h)
  | .block xs :: fs, k, b, h => by
    simp only [keptPart] at h
    cases hk : keptOf a keep xs with
    | none => rw [hk] at h; exact .inr h
    | some bs =>
      rw [hk] at h
      rcases keptPart_scopes a keep fs _ b h with h | h
      · exact .inl h
      · simp only [Cont.scopes, List.mem_append] at h
        rcases h with h | h
        · exact .inl (keptOf_mem hk b h)
        · exact .inr h

/-- The base of a continuation is the end of the function body, below
everything else: its scopes are among the continuation's. -/
theorem base_scopes : ∀ (k : Cont), ∀ b ∈ k.base.scopes, b ∈ k.scopes
  | .stop, b, h => h
  | .endBlock bs .stop, b, h => h
  | .seq _ k, b, h => by simpa [Cont.base, Cont.scopes] using base_scopes k b (by simpa [Cont.base] using h)
  | .loopWhile _ _ k, b, h => by simpa [Cont.base, Cont.scopes] using base_scopes k b (by simpa [Cont.base] using h)
  | .loopDo _ _ k, b, h => by simpa [Cont.base, Cont.scopes] using base_scopes k b (by simpa [Cont.base] using h)
  | .loopFor _ _ _ _ k, b, h => by simpa [Cont.base, Cont.scopes] using base_scopes k b (by simpa [Cont.base] using h)
  | .initRest _ _ _ k, b, h | .initSlots _ _ _ k, b, h => by simpa [Cont.base, Cont.scopes] using base_scopes k b (by simpa [Cont.base] using h)
  | .endSwitch k, b, h => by simpa [Cont.base, Cont.scopes] using base_scopes k b (by simpa [Cont.base] using h)
  | .stmtExpr bs v body e c k, b, h => by
    have := base_scopes k b (by simpa [Cont.base] using h)
    simp only [Cont.scopes, List.mem_append]; exact .inr this
  | .endBlock bs (.seq r k), b, h => by
    have := base_scopes (.seq r k) b (by simpa [Cont.base] using h)
    simp [Cont.scopes] at this ⊢; exact .inr this
  | .endBlock bs (.endBlock bs' k), b, h => by
    have := base_scopes (.endBlock bs' k) b (by simpa [Cont.base] using h)
    simp only [Cont.scopes, List.mem_append] at this ⊢; exact .inr this
  | .endBlock bs (.loopWhile c x k), b, h => by
    have := base_scopes (.loopWhile c x k) b (by simpa [Cont.base] using h)
    simp [Cont.scopes] at this ⊢; exact .inr this
  | .endBlock bs (.loopDo c x k), b, h => by
    have := base_scopes (.loopDo c x k) b (by simpa [Cont.base] using h)
    simp [Cont.scopes] at this ⊢; exact .inr this
  | .endBlock bs (.loopFor c x y i k), b, h => by
    have := base_scopes (.loopFor c x y i k) b (by simpa [Cont.base] using h)
    simp [Cont.scopes] at this ⊢; exact .inr this
  | .endBlock bs (.initRest c x y k), b, h => by
    have := base_scopes (.initRest c x y k) b (by simpa [Cont.base] using h)
    simp [Cont.scopes] at this ⊢; exact .inr this
  | .endBlock bs (.initSlots c x y k), b, h => by
    have := base_scopes (.initSlots c x y k) b (by simpa [Cont.base] using h)
    simp [Cont.scopes] at this ⊢; exact .inr this
  | .endBlock bs (.endSwitch k), b, h => by
    have := base_scopes (.endSwitch k) b (by simpa [Cont.base] using h)
    simp [Cont.scopes] at this ⊢; exact .inr this
  | .endBlock bs (.stmtExpr bs' v body e c k), b, h => by
    have := base_scopes (.stmtExpr bs' v body e c k) b (by simpa [Cont.base] using h)
    simp only [Cont.scopes, List.mem_append] at this ⊢; exact .inr this

/-- The scopes a `goto` keeps are among those it starts in. -/
theorem goto_kept {a : Act} {k : Cont} {fs : List PathFrame} {k₁ : Cont} {rest : List PathFrame}
    (h : keptPart a k.scopes fs k.base = (k₁, rest)) : ∀ b ∈ k₁.scopes, b ∈ k.scopes := by
  intro b hb
  have := keptPart_scopes a k.scopes fs k.base b (by rw [h]; exact hb)
  rcases this with h | h
  · exact h
  · exact base_scopes k b h

/-- The frame of a statement expression that a `goto` inside it finds
its label in (`Cont.seekIn`) is below the continuation: its scopes are
among the continuation's. -/
theorem seekIn_scopes {l : String} : ∀ {k : Cont} {fs : List PathFrame} {t : Stmt} {f : Cont},
    k.seekIn l = some (fs, t, f) → ∀ b ∈ f.scopes, b ∈ k.scopes
  | .stop, _, _, _, h => by simp [Cont.seekIn] at h
  | .seq _ k, _, _, _, h | .loopWhile _ _ k, _, _, _, h | .loopDo _ _ k, _, _, _, h
  | .loopFor _ _ _ _ k, _, _, _, h | .initRest _ _ _ k, _, _, _, h | .initSlots _ _ _ k, _, _, _, h | .endSwitch k, _, _, _, h =>
    fun b hb => by simp only [Cont.scopes]; exact seekIn_scopes (k := k) h b hb
  | .endBlock _ k, _, _, _, h => fun b hb => List.mem_append_right _ (seekIn_scopes (k := k) h b hb)
  | .stmtExpr bs v body e c k, _, _, _, h => by
    simp only [Cont.seekIn] at h
    split at h
    · cases h; exact fun b hb => hb
    · exact fun b hb => List.mem_append_right _ (seekIn_scopes (k := k) h b hb)

/-- The scopes a `goto` inside a statement expression keeps are among
those it starts in. -/
theorem gotoIn_kept {a : Act} {l : String} {k : Cont} {fs : List PathFrame} {t : Stmt} {f k₁ : Cont}
    {rest : List PathFrame} (hf : k.seekIn l = some (fs, t, f)) (h : keptPart a k.scopes fs f = (k₁, rest)) :
    ∀ b ∈ k₁.scopes, b ∈ k.scopes := by
  intro b hb
  have := keptPart_scopes a k.scopes fs f b (by rw [h]; exact hb)
  rcases this with h | h
  · exact h
  · exact seekIn_scopes hf b h

/-- `Enter` puts the blocks it allocates on top of the scopes it starts
from. -/
theorem Enter.scopes {L : Linked} {a a' : Act} {m m' : Mem} {fs : List PathFrame} {k k' : Cont}
    (h : Enter L a m fs k a' m' k') : ∃ new, k'.scopes = new ++ k.scopes := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih =>
    obtain ⟨new, h⟩ := ih; exact ⟨new, by simpa [Cont.scopes] using h⟩
  | @block _ _ _ _ _ _ _ bs _ _ _ _ _ ih =>
    obtain ⟨new, h⟩ := ih
    exact ⟨new ++ bs, by simp [h, Cont.scopes]⟩

/-- What every allocation of a block's objects keeps, `Enter` keeps. -/
theorem Enter.allocs {L : Linked} {P : Act → Mem → Prop}
    (hal : ∀ {a m xs a' m' bs}, AllocLocals L a m xs a' m' bs → P a m → P a' m')
    {a a' : Act} {m m' : Mem} {fs : List PathFrame} {k k' : Cont}
    (h : Enter L a m fs k a' m' k') (hp : P a m) : P a' m' := by
  induction h with
  | nil => exact hp
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih hp
  | block h₁ _ ih => exact ih (hal h₁ hp)

end VerifiedCC.Proof.CStep
