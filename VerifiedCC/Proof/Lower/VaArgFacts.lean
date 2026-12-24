/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwn

/-!
# Facts for the lowered `va_arg`

The types the lowering reads (`vaArgTyOk`) at x86-64: C's chunk is the
IR's (`aChunk`), and the IR type's class selects C's rule (`vaWords` for
an integer or pointer type, `vaClass` SSE for `double`). A reveal ahead
(`Mem.RevealMore`) changes blocks only in their addresses, so it keeps
`IR.NoVolHit`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-- The types `va_arg` is lowered at, other than an enumerated one. -/
theorem vaTy_facts₀ {T : Target} {es : Array EnumInfo} {ty : CType} {fl : Bool} {t : Sty} (hT : T = Target.x86_64_linux)
    (hs : styOf? es T ty fl = some t) (hok : vaArgTyOk ty = true) :
    C.chunkOf T es ty = some (aChunk (isFnPtr ty) t) ∧
      ((t.isFlt = false ∧ C.vaWords T ty = some 1 ∧ C.vaClass T ty = some (.int 1)) ∨
        (t.isFlt = true ∧ C.vaWords T ty = none ∧ C.vaClass T ty = some .sse)) := by
  subst hT
  have key : ∀ t', styOf? es Target.x86_64_linux ty fl = some t' → t = t' := fun t' h => Option.some.inj (hs.symm.trans h)
  unfold vaArgTyOk at hok
  split at hok <;> (try cases hok)
  all_goals first
    | (rename_i q; obtain ⟨q', _, _⟩ := q
       obtain rfl := key .ptr (by cases fl <;> rfl)
       cases q' <;> exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩)
    | (obtain rfl := key (.flt .f64) (by cases fl <;> first | rfl | (simp [styOf?] at hs))
       exact ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
    | (cases fl <;> (obtain rfl := key _ rfl) <;> exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩)

/-- **The types `va_arg` is lowered at** (an enumerated one as its
compatible integer type, `C.vaTy`): C's chunk is the IR's, and the IR
type's class is C's. -/
theorem vaTy_facts {T : Target} {es : Array EnumInfo} {ty : CType} {fl : Bool} {t : Sty} (hT : T = Target.x86_64_linux)
    (hs : styOf? es T ty fl = some t) (hok : vaArgTyOk (C.vaTy es ty) = true) :
    C.chunkOf T es ty = some (aChunk (isFnPtr ty) t) ∧
      ((t.isFlt = false ∧ C.vaWords T (C.vaTy es ty) = some 1 ∧ C.vaClass T (C.vaTy es ty) = some (.int 1) ∧
          C.vaClass T ty ≠ some .sse) ∨
        (t.isFlt = true ∧ C.vaWords T (C.vaTy es ty) = none ∧ C.vaClass T ty = some .sse ∧ C.vaTy es ty = ty)) := by
  by_cases he : ∃ e, ty = .enum e
  · obtain ⟨e, rfl⟩ := he
    subst hT
    obtain ⟨info, -, -, hk, hs'⟩ := styOf?_enum_inv hs
    have hek := Frontend.Slice.enumSliceKind?_enumKind hk
    have hv : C.vaTy es (.enum e) = .int info.compatible := by simp [C.vaTy, hek]
    rw [hv] at hok ⊢
    obtain ⟨hc, hcl⟩ := vaTy_facts₀ rfl hs' hok
    refine ⟨by rw [Frontend.Slice.chunkOf_enum_slice hk]; exact hc, ?_⟩
    rcases hcl with ⟨h1, h2, h3⟩ | ⟨-, -, h3⟩
    · exact .inl ⟨h1, h2, h3, by simp [C.vaClass, C.vaWords]⟩
    · simp [C.vaClass] at h3
  · have hv : C.vaTy es ty = ty := by
      cases ty <;> first | rfl | exact absurd ⟨_, rfl⟩ he
    rw [hv] at hok ⊢
    obtain ⟨hc, hcl⟩ := vaTy_facts₀ hT hs hok
    refine ⟨hc, ?_⟩
    rcases hcl with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, h2, h3, by rw [h3]; simp⟩
    · exact .inr ⟨h1, h2, h3, rfl⟩

/-- A reveal ahead changes a block only in its address. -/
theorem revealMore_back {m m₁ : C.Mem} (h : C.Mem.RevealMore m m₁) {b : C.BlockId} {blk₁ : C.Block}
    (hb : m₁.blocks b = some blk₁) : ∃ blk, m.blocks b = some blk ∧ blk₁ = { blk with addr := blk₁.addr } := by
  induction h generalizing blk₁ with
  | refl => exact ⟨blk₁, hb, rfl⟩
  | step hv _ ih =>
    obtain ⟨blk', hb', e⟩ := ih hb
    cases hv with
    | known => exact ⟨blk', hb', e⟩
    | @fresh blk a hb₀ =>
      rw [update_blocks] at hb'
      split at hb'
      · subst_vars; cases hb'; exact ⟨blk, hb₀, by rw [e]⟩
      · exact ⟨blk', hb', e⟩
  | dead hv _ ih =>
    obtain ⟨blk', hb', e⟩ := ih hb
    cases hv with
    | @fresh _ _ _ blk a hb₀ =>
      rw [update_blocks] at hb'
      split at hb'
      · subst_vars; cases hb'; exact ⟨blk, hb₀, by rw [e]⟩
      · exact ⟨blk', hb', e⟩
    | _ => exact ⟨blk', hb', e⟩

/-- **A reveal ahead keeps `NoVolHit`.** -/
theorem NoVolHit.revealMore {m m₁ : C.Mem} (h : C.Mem.RevealMore m m₁) {b : C.BlockId} {off n : Nat}
    (hn : NoVolHit m b off n) : NoVolHit m₁ b off n := by
  intro blk₁ hb₁
  obtain ⟨blk, hb, e⟩ := revealMore_back h hb₁
  rw [e]; exact hn blk hb

/-- The value a load at `aChunk` reads has the IR type. -/
theorem aload_tyOK {m m' : C.Mem} {fn : Bool} {t : Sty} {al : Nat} {q : C.Ptr} {b off : Nat} {v : C.Val}
    (h : m.Load (aChunk fn t) al q b off m' v) : TyOK t v := by
  cases fn
  · exact load_tyOK h
  · cases t with
    | ptr => exact load_fn_tyOK h
    | _ => exact load_tyOK h

end VerifiedCC.Proof.Lower
