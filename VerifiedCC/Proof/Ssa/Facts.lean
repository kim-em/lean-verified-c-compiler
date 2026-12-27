/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Consistent

/-!
# Facts about the construction's data

The lookups the consistency proof (`Proof/Ssa/Construct.lean`) makes:
environments along a body (`get_envAfter`, `envAfter_even`), the
deduplicated lists (`nodup_dedup`, `mem_dedupL`), the predecessor map
(`mem_predsOf`), the definitions map (`defsOf_getD`), the modulus
(`lt_modulus`) and the parameter versions (`addParams_get`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa

/-! ### Environments along a body -/

theorem updEnv_getElem (σ : Env) (n : Nat) (i : Inst) (x : ATemp) :
    (updEnv σ n i)[x]? = ((updEnv {} n i)[x]?).or σ[x]? := by
  cases i with
  | op i =>
    simp only [updEnv]
    split
    · next y _ =>
      simp only [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]
      split <;> simp
    · simp
  | alloc _ => simp [updEnv]
  | free _ => simp [updEnv]
  | dynAlloc => simp [updEnv]
  | alloca x e =>
    simp only [updEnv, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]
    split <;> simp
  | callMem x _ _ _ _ _ =>
    simp only [updEnv, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]
    split <;> simp
  | endFull => simp [updEnv]

theorem envAfter_getElem : ∀ (σ : Env) (n : Nat) (is : List Inst) (x : ATemp),
    (envAfter σ n is)[x]? = ((envAfter {} n is)[x]?).or σ[x]?
  | σ, _, [], x => by simp [envAfter]
  | σ, n, i :: is, x => by
    simp only [envAfter]
    rw [envAfter_getElem (updEnv σ n i), envAfter_getElem (updEnv {} n i), updEnv_getElem σ]
    simp [Option.or_assoc]

/-- **The version a body leaves** for a temporary other than a floating
one: the last definition's in the body, else the one it started with. -/
theorem get_envAfter (σ : Env) (n : Nat) (is : List Inst) (x : ATemp) :
    (envAfter σ n is).get x = if x.1.isFlt then 0 else ((envAfter {} n is)[x]?).getD (σ.get x) := by
  simp only [Env.get]
  split
  · rfl
  · rw [Std.HashMap.getD_eq_getD_getElem?, envAfter_getElem, Std.HashMap.getD_eq_getD_getElem?]
    cases (envAfter {} n is)[x]? <;> rfl

theorem updEnv_even {n : Nat} {i : Inst} {x : ATemp} {k : Nat} (h : (updEnv {} n i)[x]? = some k) : k % 2 = 0 := by
  cases i with
  | op i =>
    simp only [updEnv] at h
    split at h
    · simp only [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty] at h
      split at h
      · cases h; simp only [defK]; omega
      · cases h
    · simp at h
  | alloc _ => simp [updEnv] at h
  | free _ => simp [updEnv] at h
  | dynAlloc => simp [updEnv] at h
  | alloca x e =>
    simp only [updEnv, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty] at h
    split at h
    · cases h; simp only [defK]; omega
    · cases h
  | callMem x _ _ _ _ _ =>
    simp only [updEnv, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty] at h
    split at h
    · cases h; simp only [defK]; omega
    · cases h
  | endFull => simp [updEnv] at h

/-- Definitions have even versions. -/
theorem envAfter_even : ∀ {n : Nat} {is : List Inst} {x : ATemp} {k : Nat},
    (envAfter {} n is)[x]? = some k → k % 2 = 0
  | _, [], _, _, h => by simp [envAfter] at h
  | n, i :: is, x, k, h => by
    simp only [envAfter] at h
    rw [envAfter_getElem] at h
    cases h' : (envAfter {} (n + 1) is)[x]? with
    | some k' => rw [h'] at h; cases h; exact envAfter_even h'
    | none => rw [h'] at h; exact updEnv_even (by simpa using h)

/-! ### Deduplication -/

theorem nodup_dedupGo : ∀ (xs : List ATemp) {seen : Std.HashSet ATemp} {acc : List ATemp},
    acc.Nodup → (∀ y, seen.contains y = true ↔ y ∈ acc) → (dedupGo seen acc xs).Nodup
  | [], _, _, h, _ => by
    simp only [dedupGo]
    exact List.pairwise_reverse.mpr (h.imp fun h e => h e.symm)
  | x :: xs, seen, acc, hn, hs => by
    unfold dedupGo
    split
    · exact nodup_dedupGo xs hn hs
    · rename_i hx
      refine nodup_dedupGo xs (List.nodup_cons.mpr ⟨fun h => hx ((hs x).mpr h), hn⟩) ?_
      intro y
      rw [Std.HashSet.contains_insert, List.mem_cons, Bool.or_eq_true, beq_iff_eq, hs y]
      exact or_congr ⟨fun h => h.symm, fun h => h.symm⟩ Iff.rfl

theorem nodup_dedup (xs : List ATemp) : (dedup xs).Nodup :=
  nodup_dedupGo xs List.nodup_nil (fun y => by simp)

theorem mem_dedupL_go : ∀ (ls : List Label) (p : List Label × Std.HashSet Label) {l : Label},
    (∀ y, p.2.contains y = true ↔ y ∈ p.1) →
    (l ∈ (ls.foldl (fun (p : List Label × Std.HashSet Label) l =>
      if p.2.contains l then p else (l :: p.1, p.2.insert l)) p).1 ↔ l ∈ p.1 ∨ l ∈ ls)
  | [], _, _, _ => by simp
  | k :: ls, p, l, hp => by
    simp only [List.foldl_cons]
    split
    · rename_i hk
      rw [mem_dedupL_go ls p hp]
      have := (hp k).mp hk
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl this
          · exact .inr h
    · rw [mem_dedupL_go ls _ (fun y => by
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons, hp y]
        exact or_congr ⟨fun h => h.symm, fun h => h.symm⟩ Iff.rfl)]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact .inr (.inl rfl)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr h

theorem mem_dedupL {l : Label} {ls : List Label} : l ∈ dedupL ls ↔ l ∈ ls := by
  unfold dedupL
  rw [List.mem_reverse, mem_dedupL_go ls ([], {}) (fun y => by simp)]
  simp

/-! ### The maps of a function -/

/-- **Every block with an edge to `t` is among `t`'s predecessors.** -/
theorem mem_predsOf {f : Func} {l : Label} {b : Block} (hb : (l, b) ∈ f.blocks) {e : Edge}
    (he : e ∈ b.term.edges) : l ∈ (predsOf f).getD e.target [] := by
  have h := Func.mem_preds hb he
  simp only [predsOf, Std.HashMap.getD_map]
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hp : f.preds[e.target]? with
  | none => rw [hp] at h; cases h
  | some ps => rw [hp] at h; exact mem_dedupL.mpr h

theorem defsOf_getD {f : Func} {bs : Std.HashMap Label Nat} {p : Label} {pb : Block} (h : f.block p = some pb) :
    (defsOf f bs).getD p {} = envAfter {} (bs.getD p 0) pb.body := by
  simp only [defsOf, Std.HashMap.getD_map, f.index_get, h]; rfl

theorem lt_modulus_of {f : Func} {x : ATemp} (h : x ∈ f.vars ∨ f.resParam = some x) : x.2.idx < modulus f := by
  have : ∀ (xs : List ATemp) (n : Nat), (x ∈ xs ∨ x.2.idx < n) →
      x.2.idx < xs.foldl (fun n x => max n (x.2.idx + 1)) n := by
    intro xs
    induction xs with
    | nil => intro n h; simpa using h
    | cons y xs ih =>
      intro n h
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (by dsimp only; omega)
        · exact .inl h
      · exact .inr (by dsimp only; omega)
  rcases h with h | h
  · exact this _ _ (.inl h)
  · exact this _ _ (.inr (by simp only [h, Option.elim_some]; omega))

theorem lt_modulus {f : Func} {x : ATemp} (h : x ∈ f.vars) : x.2.idx < modulus f := lt_modulus_of (.inl h)

/-- The temp entry parameter is below the modulus. -/
theorem lt_modulus_res {f : Func} {x : ATemp} (h : f.resParam = some x) : x.2.idx < modulus f :=
  lt_modulus_of (.inr h)

/-! ### Parameter versions -/

theorem addParams_getElem : ∀ (xs : List ATemp) (p : Env × Nat) {y : ATemp}, y ∉ xs →
    (xs.foldl addParam p).1[y]? = p.1[y]?
  | [], _, _, _ => rfl
  | x :: xs, p, y, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [addParams_getElem xs _ h.2]
    simp only [addParam, Std.HashMap.getElem?_insert]
    have : (x == y) = false := by simpa using fun e => h.1 e.symm
    simp [this]

theorem addParams_get {xs : List ATemp} {p : Env × Nat} {y : ATemp} (h : y ∉ xs) :
    Env.get (xs.foldl addParam p).1 y = Env.get p.1 y := by
  simp only [Env.get, Std.HashMap.getD_eq_getD_getElem?, addParams_getElem xs p h]

theorem addParams_snd : ∀ (xs : List ATemp) (p : Env × Nat), (xs.foldl addParam p).2 = p.2 + xs.length
  | [], _ => rfl
  | x :: xs, p => by
    simp only [List.foldl_cons, List.length_cons]
    rw [addParams_snd xs]; simp only [addParam]; omega

/-- A parameter's version is odd, from the counter's range over its list. -/
theorem addParams_mem : ∀ (xs : List ATemp) (p : Env × Nat) {y : ATemp}, y ∈ xs →
    ∃ c, p.2 ≤ c ∧ c < p.2 + xs.length ∧ (xs.foldl addParam p).1[y]? = some (2 * c + 1)
  | [], _, _, h => by cases h
  | x :: xs, p, y, h => by
    simp only [List.foldl_cons, List.length_cons]
    by_cases hy : y ∈ xs
    · obtain ⟨c, h1, h2, h3⟩ := addParams_mem xs (addParam p x) hy
      exact ⟨c, by simp only [addParam] at h1; omega, by simp only [addParam] at h2; omega, h3⟩
    · have hyx : y = x := by
        rcases List.mem_cons.mp h with h | h
        · exact h
        · exact absurd h hy
      subst hyx
      refine ⟨p.2, Nat.le_refl _, by omega, ?_⟩
      rw [addParams_getElem xs _ hy]
      simp [addParam]

theorem addParams_get_mem {xs : List ATemp} {p : Env × Nat} {y : ATemp} (h : y ∈ xs) (hf : y.1.isFlt = false) :
    ∃ c, p.2 ≤ c ∧ c < (xs.foldl addParam p).2 ∧ Env.get (xs.foldl addParam p).1 y = 2 * c + 1 := by
  obtain ⟨c, h1, h2, h3⟩ := addParams_mem xs p h
  refine ⟨c, h1, by rw [addParams_snd]; exact h2, ?_⟩
  simp only [Env.get, hf, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getD_eq_getD_getElem?, h3, Option.getD_some]

/-- The environment a single-predecessor block starts from, before its
parameters: each live temporary other than a parameter gets `g x`. -/
theorem inherit_getElem (ps : List ATemp) (g : ATemp → Nat) :
    ∀ (L : List ATemp) (σ : Env) (y : ATemp),
      (L.foldl (fun σ x => if x ∈ ps then σ else σ.insert x (g x)) σ)[y]? =
        if y ∈ L ∧ y ∉ ps then some (g y) else σ[y]?
  | [], σ, y => by simp
  | x :: L, σ, y => by
    simp only [List.foldl_cons]
    rw [inherit_getElem ps g L]
    by_cases hy : y ∈ L ∧ y ∉ ps
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      split
      · rename_i hx
        have : ¬ (y ∈ x :: L ∧ y ∉ ps) := by
          rintro ⟨h1, h2⟩
          rcases List.mem_cons.mp h1 with rfl | h1
          · exact h2 hx
          · exact hy ⟨h1, h2⟩
        simp only [this, ↓reduceIte]
      · rename_i hx
        rw [Std.HashMap.getElem?_insert]
        by_cases hxy : x = y
        · subst hxy; simp [hx]
        · have : (x == y) = false := by simpa using hxy
          have hc : ¬ (y ∈ x :: L ∧ y ∉ ps) := by
            rintro ⟨h1, h2⟩
            rcases List.mem_cons.mp h1 with h1 | h1
            · exact hxy h1.symm
            · exact hy ⟨h1, h2⟩
          simp only [this, Bool.false_eq_true, ↓reduceIte, hc]

end VerifiedCC.Proof.Ssa
