/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.UnionAdmit
import VerifiedCC.Frontend.MemberReprFacts
import VerifiedCC.C.OpaqueFacts

/-!
# The pair classifier is sound (ledger 188 H a)

`classify_sound`: for two accesses that `classify` places in `disjoint`,
the semantics cannot take them for one scalar object (`C.Touch.Same`),
and their syntactic referents (`Desig.ref`: root and resolved path)
differ. For a pair in `exact`, the semantics takes them for one object
exactly when their syntactic referents are equal. This holds under every
valuation that satisfies `DVal.Wf`, for touches that match them
(`Desig.At`; that the semantics' touches do is A2's to prove), and
whenever both have a referent. A syntactic referent is a key, C17's
object only within one root and for paths of the same form: `*p` and
`p[0]` have different ones for one object, as do `a[0]` and `*p` after
`p = a`, and `classify` places such pairs conservatively (different roots
that may meet in `unresolved`).

`desig?_memberRepr` and `desig?_kind` give `Desig.At`'s `repr` and
`kind` conditions for an extracted designation (`Expr.desig?`), from
the flag and kind the semantics records (`C.MemberRepr`, `C.touchKind`).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-! ## `Touch.Same` for plain accesses -/

/-- Two plain accesses that are the same object touch one block, and
their byte ranges overlap. -/
theorem Touch.same_overlap {t₁ t₂ : C.Touch} (k₁ : t₁.kind = .plain)
    (s₁ : 0 < t₁.size) (h : t₁.Same t₂) :
    t₁.blk = t₂.blk ∧ t₁.off < t₂.off + t₂.size ∧ t₂.off < t₁.off + t₁.size := by
  unfold C.Touch.Same at h
  obtain ⟨-, -, hb, h⟩ := h
  refine ⟨hb, ?_⟩
  rcases h with ⟨ho, hs, _⟩ | ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
  · omega
  · omega
  · omega
  · rw [k₁] at hk; cases hk
  · rw [k₁] at hk; cases hk

/-- Two plain accesses of different sizes, neither a byte access that
may be to another object's representation, are not the same object. -/
theorem Touch.not_same_sizes {t₁ t₂ : C.Touch} (k₁ : t₁.kind = .plain)
    (hs : t₁.size ≠ t₂.size) (r₁ : ¬ (t₁.size = 1 ∧ t₁.repr = true))
    (r₂ : ¬ (t₂.size = 1 ∧ t₂.repr = true)) : ¬ t₁.Same t₂ := by
  unfold C.Touch.Same
  rintro ⟨_, _, _, h⟩
  rcases h with ⟨_, h, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
  · exact hs h
  · exact r₁ ⟨h1, h2⟩
  · exact r₂ ⟨h1, h2⟩
  · rw [k₁] at hk; cases hk
  · rw [k₁] at hk; cases hk

/-- Two plain accesses of one size are the same object exactly when they
touch the same block at the same offset. -/
theorem Touch.same_iff_eq_size {t₁ t₂ : C.Touch} (k₁ : t₁.kind = .plain) (k₂ : t₂.kind = .plain)
    (s₁ : 0 < t₁.size) (hs : t₁.size = t₂.size) :
    t₁.Same t₂ ↔ t₁.blk = t₂.blk ∧ t₁.off = t₂.off := by
  constructor
  · intro h
    obtain ⟨hb, h1, h2⟩ := Touch.same_overlap k₁ s₁ h
    refine ⟨hb, ?_⟩
    unfold C.Touch.Same at h
    obtain ⟨_, _, _, h⟩ := h
    rcases h with ⟨ho, _, _⟩ | ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    · exact ho
    · omega
    · omega
    · rw [k₁] at hk; cases hk
    · rw [k₁] at hk; cases hk
  · rintro ⟨hb, ho⟩
    unfold C.Touch.Same
    exact ⟨by rw [k₁]; rfl, by rw [k₂]; rfl, hb, Or.inl ⟨ho, hs, by rw [k₁, k₂]⟩⟩

/-! ## Paths -/

/-- A path whose subscripts are all of declared arrays (`pathExt`), with
a referent, starts its access at or after the root and ends it within
`pathExt`. -/
theorem pathOff_bounds {cs : Array Composite} {v : DVal} {size : Nat} :
    ∀ {p : List DStep} {e : Nat} {rs : List RStep} {k : Int},
      pathExt cs size p = some e → resolve v p = some rs → pathOff cs v p = some k →
      0 ≤ k ∧ k + size ≤ e
  | [], e, rs, k, he, _, hk => by
    simp only [pathExt, Option.some.injEq] at he
    simp only [pathOff, Option.some.injEq] at hk
    omega
  | .mem c i :: r, e, rs, k, he, hr, hk => by
    simp only [pathExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨m, hm, e', he', rfl⟩ := he
    simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨m', hm', k', hk', rfl⟩ := hk
    rw [hm] at hm'; cases hm'
    simp only [resolve, Option.map_eq_some_iff] at hr
    obtain ⟨rs', hr', _⟩ := hr
    have := pathOff_bounds he' hr' hk'
    omega
  | .elem s (some n) j :: r, e, rs, k, he, hr, hk => by
    simp only [pathExt, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨e', he', hn⟩ := he
    split at hn
    · cases hn
    · simp only [Option.some.injEq] at hn
      subst hn
      simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      simp only [resolve] at hr
      split at hr
      · rename_i hin
        simp only [decide_eq_true_eq] at hin
        simp only [Option.map_eq_some_iff] at hr
        obtain ⟨rs', hr', _⟩ := hr
        have := pathOff_bounds he' hr' hk'
        have h0 : 0 ≤ (s : Int) * v.idx j := Int.mul_nonneg (Int.natCast_nonneg s) hin.1
        have h1 : (s : Int) * v.idx j ≤ (s : Int) * ((n - 1 : Nat) : Int) := by
          apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
          omega
        have h2 : ((↑((n - 1) * s + e') : Int)) = ((n - 1 : Nat) : Int) * s + e' := by
          simp only [Int.natCast_add, Int.natCast_mul]
        rw [h2]
        constructor
        · omega
        · rw [Int.mul_comm ((n - 1 : Nat) : Int)]
          omega
      · cases hr
  | .elem _ none _ :: _, e, rs, k, he, _, _ => by
    simp [pathExt] at he

/-- Two accesses from one root are kept apart (`Sep`): their sizes differ
and neither is a byte access that may be to another object's
representation, or their ranges, at path offsets `k₁` and `k₂`, are
disjoint. -/
def Sep (d₁ d₂ : Desig) (k₁ k₂ : Int) : Prop :=
  (d₁.size ≠ d₂.size ∧ ¬ (d₁.size = 1 ∧ d₁.repr = true) ∧ ¬ (d₂.size = 1 ∧ d₂.repr = true)) ∨
    k₁ + d₁.size ≤ k₂ ∨ k₂ + d₂.size ≤ k₁

theorem Sep.shift {d₁ d₂ : Desig} {k₁ k₂ : Int} (a : Int) (h : Sep d₁ d₂ k₁ k₂) :
    Sep d₁ d₂ (a + k₁) (a + k₂) := by
  unfold Sep at *
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- A subscript step that resolves: the rest resolves, and the step
resolves to its index under `v`. (`resolve` succeeds only for an index
in range when the step has a length; this lemma does not restate it.) -/
theorem resolve_elem {v : DVal} {s : Nat} {n : Option Nat} {j : List Nat × Nat} {r : List DStep}
    {rs : List RStep} (h : resolve v (.elem s n j :: r) = some rs) :
    ∃ rs', resolve v r = some rs' ∧ rs = RStep.elem (v.idx j) :: rs' := by
  cases hr : resolve v r with
  | none => simp [resolve, hr] at h
  | some rs' =>
    refine ⟨rs', rfl, ?_⟩
    cases n with
    | none => simp [resolve, hr] at h; exact h.symm
    | some n =>
      simp only [resolve, hr, Option.map_some] at h
      split at h
      · simp only [Option.some.injEq] at h; exact h.symm
      · cases h

/-- Elements `i₁ < i₂` are at least a stride apart. -/
theorem stride_far (s : Nat) {i₁ i₂ : Int} (h : i₁ < i₂) : (s : Int) * i₁ + s ≤ (s : Int) * i₂ := by
  have := Int.mul_le_mul_of_nonneg_left (show i₁ + 1 ≤ i₂ by omega) (Int.natCast_nonneg s)
  rw [Int.mul_add, Int.mul_one] at this
  exact this

/-- A rest within a stride starts and ends within one element. -/
theorem withinStride_bounds {cs : Array Composite} {v : DVal} {size s : Nat} {r : List DStep}
    {rs : List RStep} {k : Int} (h : withinStride cs size s r = true) (hr : resolve v r = some rs)
    (hk : pathOff cs v r = some k) : 0 ≤ k ∧ k + size ≤ s := by
  unfold withinStride at h
  split at h
  · rename_i e he
    simp only [decide_eq_true_eq] at h
    have := pathOff_bounds he hr hk
    omega
  · cases h

/-- What `cmpPaths` promises about two paths from one root, with their
offsets and resolved paths. -/
theorem cmpPaths_sound {cs : Array Composite} {d₁ d₂ : Desig} {v : DVal}
    (z₁ : 0 < d₁.size) (z₂ : 0 < d₂.size) :
    ∀ {p₁ p₂ : List DStep} {k₁ k₂ : Int} {rs₁ rs₂ : List RStep},
      pathOff cs v p₁ = some k₁ → pathOff cs v p₂ = some k₂ →
      resolve v p₁ = some rs₁ → resolve v p₂ = some rs₂ →
      (cmpPaths cs d₁ d₂ p₁ p₂ = .disjoint → Sep d₁ d₂ k₁ k₂ ∧ rs₁ ≠ rs₂) ∧
      (cmpPaths cs d₁ d₂ p₁ p₂ = .exact → d₁.size = d₂.size ∧ (k₁ = k₂ ↔ rs₁ = rs₂))
  | [], [], k₁, k₂, rs₁, rs₂, hk₁, hk₂, hr₁, hr₂ => by
    simp only [pathOff, Option.some.injEq] at hk₁ hk₂
    simp only [resolve, Option.some.injEq] at hr₁ hr₂
    subst hk₁ hk₂ hr₁ hr₂
    simp only [cmpPaths]
    by_cases h : d₁.size = d₂.size
    · simp [h]
    · simp [h]
  | .elem s₁ n₁ j₁ :: r₁, .elem s₂ n₂ j₂ :: r₂, k₁, k₂, rs₁, rs₂, hk₁, hk₂, hr₁, hr₂ => by
    simp only [cmpPaths]
    by_cases hc : s₁ = s₂ ∧ n₁ = n₂ ∧ withinStride cs d₁.size s₁ r₁ = true ∧
        withinStride cs d₂.size s₂ r₂ = true
    · rw [ite_eq_left hc]
      obtain ⟨rfl, rfl, hw₁, hw₂⟩ := hc
      simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hk₁ hk₂
      obtain ⟨k₁', hk₁', rfl⟩ := hk₁
      obtain ⟨k₂', hk₂', rfl⟩ := hk₂
      obtain ⟨rs₁', hr₁', rfl⟩ := resolve_elem hr₁
      obtain ⟨rs₂', hr₂', rfl⟩ := resolve_elem hr₂
      obtain ⟨ihd, ihe⟩ := cmpPaths_sound (cs := cs) z₁ z₂ hk₁' hk₂' hr₁' hr₂'
      have b₁ := withinStride_bounds hw₁ hr₁' hk₁'
      have b₂ := withinStride_bounds hw₂ hr₂' hk₂'
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨hsep, hne⟩ := ihd h
        refine ⟨?_, ?_⟩
        · by_cases hi : v.idx j₁ = v.idx j₂
          · rw [hi]; exact hsep.shift _
          · rcases Int.lt_or_gt_of_ne hi with h' | h'
            · have := stride_far s₁ h'
              exact Or.inr (Or.inl (by omega))
            · have := stride_far s₁ h'
              exact Or.inr (Or.inr (by omega))
        · intro h'
          simp only [List.cons.injEq] at h'
          exact hne h'.2
      · obtain ⟨hsz, hiff⟩ := ihe h
        refine ⟨hsz, ?_⟩
        simp only [List.cons.injEq, RStep.elem.injEq]
        constructor
        · intro h'
          by_cases hi : v.idx j₁ = v.idx j₂
          · rw [hi] at h'
            exact ⟨hi, hiff.mp (by omega)⟩
          · rcases Int.lt_or_gt_of_ne hi with h'' | h''
            · have := stride_far s₁ h''; omega
            · have := stride_far s₁ h''; omega
        · rintro ⟨hi, hr⟩
          rw [hi, hiff.mpr hr]
    · rw [ite_eq_right hc]
      exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .mem c₁ i₁ :: r₁, .mem c₂ i₂ :: r₂, k₁, k₂, rs₁, rs₂, hk₁, hk₂, hr₁, hr₂ => by
    simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hk₁ hk₂
    obtain ⟨m₁, hm₁, k₁', hk₁', rfl⟩ := hk₁
    obtain ⟨m₂, hm₂, k₂', hk₂', rfl⟩ := hk₂
    simp only [resolve, Option.map_eq_some_iff] at hr₁ hr₂
    obtain ⟨rs₁', hr₁', rfl⟩ := hr₁
    obtain ⟨rs₂', hr₂', rfl⟩ := hr₂
    simp only [cmpPaths]
    by_cases hc : c₁ = c₂
    · rw [ite_eq_left hc]
      subst hc
      by_cases hi : i₁ = i₂
      · rw [ite_eq_left hi]
        subst hi
        rw [hm₁] at hm₂; cases hm₂
        obtain ⟨ihd, ihe⟩ := cmpPaths_sound (cs := cs) z₁ z₂ hk₁' hk₂' hr₁' hr₂'
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨hsep, hne⟩ := ihd h
          refine ⟨hsep.shift _, ?_⟩
          intro h'
          simp only [List.cons.injEq] at h'
          exact hne h'.2
        · obtain ⟨hsz, hiff⟩ := ihe h
          refine ⟨hsz, ?_⟩
          simp only [List.cons.injEq, true_and]
          constructor
          · intro h'; exact hiff.mp (by omega)
          · intro h'; rw [hiff.mpr h']
      · rw [ite_eq_right hi]
        by_cases hd : divergeOk cs d₁ d₂ c₁ i₁ i₂ r₁ r₂ = true
        · rw [ite_eq_left hd]
          refine ⟨fun _ => ⟨?_, ?_⟩, fun h => (nomatch h)⟩
          · unfold divergeOk at hd
            simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hd
            rcases hd with ⟨⟨hs, h1⟩, h2⟩ | hd
            · refine Or.inl ⟨hs, ?_, ?_⟩
              · intro ⟨a, b⟩; simp [a, b] at h1
              · intro ⟨a, b⟩; simp [a, b] at h2
            · rw [hm₁, hm₂] at hd
              revert hd
              rcases he₁ : pathExt cs d₁.size r₁ with _ | e₁ <;>
                rcases he₂ : pathExt cs d₂.size r₂ with _ | e₂ <;> intro hd <;>
                simp only [decide_eq_true_eq, Bool.false_eq_true] at hd
              have b₁ := pathOff_bounds he₁ hr₁' hk₁'
              have b₂ := pathOff_bounds he₂ hr₂' hk₂'
              rcases hd with hd | hd
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega))
          · intro h
            simp only [List.cons.injEq, RStep.mem.injEq] at h
            exact hi h.1.2
        · rw [ite_eq_right hd]
          exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · rw [ite_eq_right hc]
      exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | [], _ :: _, _, _, _, _, _, _, _, _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .mem .. :: _, [], _, _, _, _, _, _, _, _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .elem .. :: _, [], _, _, _, _, _, _, _, _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .mem .. :: _, .elem .. :: _, _, _, _, _, _, _, _, _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .elem .. :: _, .mem .. :: _, _, _, _, _, _, _, _, _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-! ## The classifier -/

/-- The two classes `classify` admits, as implications. -/
theorem classify_sound' {cs : Array Composite} {d₁ d₂ : Desig} {v : DVal} (hv : v.Wf)
    {t₁ t₂ : C.Touch} {rs₁ rs₂ : List RStep}
    (h₁ : d₁.At cs v t₁) (h₂ : d₂.At cs v t₂)
    (hn₁ : t₁.kind.isOpaque = false) (hn₂ : t₂.kind.isOpaque = false)
    (hr₁ : resolve v d₁.path = some rs₁) (hr₂ : resolve v d₂.path = some rs₂) :
    (classify cs d₁ d₂ = .disjoint → ¬ t₁.Same t₂ ∧ (d₁.root, rs₁) ≠ (d₂.root, rs₂)) ∧
    (classify cs d₁ d₂ = .exact → (t₁.Same t₂ ↔ (d₁.root, rs₁) = (d₂.root, rs₂))) := by
  obtain ⟨o₁, k₁, hb₁, hk₁, ho₁, hs₁, hp₁, hkd₁⟩ := h₁
  obtain ⟨o₂, k₂, hb₂, hk₂, ho₂, hs₂, hp₂, hkd₂⟩ := h₂
  unfold classify
  by_cases hpre : d₁.kind ≠ .plain ∨ d₂.kind ≠ .plain ∨ d₁.size = 0 ∨ d₂.size = 0
  · rw [ite_eq_left hpre]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  rw [ite_eq_right hpre]
  simp only [not_or, ne_eq, Decidable.not_not] at hpre
  obtain ⟨pk₁, pk₂, pz₁, pz₂⟩ := hpre
  have tk₁ : t₁.kind = .plain := (C.TouchKind.base_of_not_opaque hn₁).symm.trans (hkd₁.trans pk₁)
  have tk₂ : t₂.kind = .plain := (C.TouchKind.base_of_not_opaque hn₂).symm.trans (hkd₂.trans pk₂)
  have z₁ : 0 < d₁.size := Nat.pos_of_ne_zero pz₁
  have z₂ : 0 < d₂.size := Nat.pos_of_ne_zero pz₂
  have blk_ne : t₁.blk ≠ t₂.blk → ¬ t₁.Same t₂ := fun hne h => hne h.2.2.1
  by_cases hroot : d₁.root = d₂.root
  · rw [ite_eq_left hroot]
    have hb₂' := hb₂
    rw [← hroot, hb₁] at hb₂'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb₂'
    obtain ⟨hbb, hoo⟩ := hb₂'
    subst hoo
    obtain ⟨hcd, hce⟩ := cmpPaths_sound (cs := cs) (d₁ := d₁) (d₂ := d₂) (v := v) z₁ z₂ hk₁ hk₂ hr₁ hr₂
    have hdis : cmpPaths cs d₁ d₂ d₁.path d₂.path = .disjoint →
        ¬ t₁.Same t₂ ∧ (d₁.root, rs₁) ≠ (d₂.root, rs₂) := by
      intro h
      obtain ⟨hsep, hne⟩ := hcd h
      refine ⟨?_, fun h => hne (Prod.mk.inj h).2⟩
      intro hs
      obtain ⟨_, a, b⟩ := Touch.same_overlap tk₁ (hs₁ ▸ z₁) hs
      unfold Sep at hsep
      rcases hsep with ⟨hne', hr1, hr2⟩ | h | h
      · exact Touch.not_same_sizes tk₁ (by rw [hs₁, hs₂]; exact hne')
          (fun ⟨a, b⟩ => hr1 ⟨hs₁ ▸ a, hp₁ b⟩) (fun ⟨a, b⟩ => hr2 ⟨hs₂ ▸ a, hp₂ b⟩) hs
      · omega
      · omega
    have hex : cmpPaths cs d₁ d₂ d₁.path d₂.path = .exact →
        (t₁.Same t₂ ↔ (d₁.root, rs₁) = (d₂.root, rs₂)) := by
      intro h
      obtain ⟨hsz, hiff⟩ := hce h
      rw [Touch.same_iff_eq_size tk₁ tk₂ (hs₁ ▸ z₁) (by rw [hs₁, hs₂, hsz])]
      rw [hroot]
      simp only [Prod.mk.injEq, true_and]
      rw [← hiff]
      constructor
      · intro ⟨_, h⟩; omega
      · intro h; exact ⟨hbb, by omega⟩
    revert hdis hex
    rcases d₁.root with ⟨u, l, x⟩ | x | n
    · exact fun hdis hex => ⟨hdis, hex⟩
    · exact fun hdis hex => ⟨hdis, hex⟩
    · exact fun _ _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · rw [ite_eq_right hroot]
    have rne : (d₁.root, rs₁) ≠ (d₂.root, rs₂) := fun h => hroot (Prod.mk.inj h).1
    have nn : ∀ u₁ l₁ x₁ u₂ l₂ x₂, d₁.root = .named u₁ l₁ x₁ → d₂.root = .named u₂ l₂ x₂ →
        ¬ t₁.Same t₂ := by
      intro u₁ l₁ x₁ u₂ l₂ x₂ e₁ e₂
      rw [e₁] at hb₁ hroot; rw [e₂] at hb₂ hroot
      exact blk_ne (hv.named_ne _ _ _ _ _ _ _ _ _ _ hroot hb₁ hb₂)
    have u1 : ∀ l x, d₁.root = .named true l x → ¬ t₁.Same t₂ := by
      intro l x e₁
      rw [e₁] at hb₁ hroot
      exact blk_ne (hv.unreached_ne _ _ _ _ _ _ _ (Ne.symm hroot) hb₁ hb₂)
    have u2 : ∀ l x, d₂.root = .named true l x → ¬ t₁.Same t₂ := by
      intro l x e₂
      rw [e₂] at hb₂ hroot
      exact blk_ne (fun h => hv.unreached_ne _ _ _ _ _ _ _ hroot hb₂ hb₁ h.symm)
    revert nn u1 u2 rne
    rcases d₁.root with ⟨u₁, l₁, x₁⟩ | x₁ | n₁ <;> rcases d₂.root with ⟨u₂, l₂, x₂⟩ | x₂ | n₂
    all_goals intro rne nn u1 u2
    all_goals (try cases u₁) <;> (try cases u₂)
    all_goals refine ⟨fun h => ?_, fun h => ?_⟩
    all_goals (try simp at h)
    all_goals first
      | exact ⟨nn _ _ _ _ _ _ rfl rfl, rne⟩
      | exact ⟨u1 _ _ rfl, rne⟩
      | exact ⟨u2 _ _ rfl, rne⟩

/-- **The admission lemma.** A pair that `classify` places in `disjoint`
is not one object in the semantics, and has distinct syntactic referents
(`Desig.ref`). A pair in `exact` is one object in the semantics exactly
when its syntactic referents are equal, for touches that are not opaque
(an opaque touch, `C.touchKindAt`, is the same object as no other in the
semantics, `C.Touch.Same`, the more defined direction). -/
theorem classify_sound {cs : Array Composite} {d₁ d₂ : Desig} {v : DVal} (hv : v.Wf)
    {t₁ t₂ : C.Touch} {r₁ r₂ : DRoot × List RStep}
    (h₁ : d₁.At cs v t₁) (h₂ : d₂.At cs v t₂)
    (hn₁ : t₁.kind.isOpaque = false) (hn₂ : t₂.kind.isOpaque = false)
    (hr₁ : d₁.ref v = some r₁) (hr₂ : d₂.ref v = some r₂) :
    match classify cs d₁ d₂ with
    | .disjoint => ¬ t₁.Same t₂ ∧ r₁ ≠ r₂
    | .exact => (t₁.Same t₂ ↔ r₁ = r₂)
    | .unresolved => True := by
  simp only [Desig.ref, Option.map_eq_some_iff] at hr₁ hr₂
  obtain ⟨rs₁, hrs₁, rfl⟩ := hr₁
  obtain ⟨rs₂, hrs₂, rfl⟩ := hr₂
  obtain ⟨hd, he⟩ := classify_sound' hv h₁ h₂ hn₁ hn₂ hrs₁ hrs₂
  revert hd he
  cases classify cs d₁ d₂ with
  | disjoint => exact fun hd _ => hd rfl
  | exact => exact fun _ he => he rfl
  | unresolved => exact fun _ _ => trivial

/-! ## The representation flag and kind of an extracted designation -/

/-- An extracted designation's `repr` is `C.lvRepr` of its lvalue. -/
theorem desig?_repr {size : QualType → Option Nat} {addr ws : List String} {pos : List Nat} {e : Expr}
    {d : Desig} (h : Expr.desig? size addr ws pos e = some d) : d.repr = C.lvRepr e := by
  unfold Expr.desig? at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h

/-- The semantics flags the access to `e` as a representation access
(`C.MemberRepr`) only where the extracted designation does: `Desig.At`'s
`repr` condition, for the touch of a load or store of `e`. -/
theorem desig?_memberRepr {size : QualType → Option Nat} {addr ws : List String} {pos : List Nat}
    {e : Expr} {d : Desig} {m : C.Mem} {b : C.BlockId} {off : Nat}
    (h : Expr.desig? size addr ws pos e = some d) (hr : C.MemberRepr m b off e = true) : d.repr = true := by
  rw [desig?_repr h]; exact MemberReprFacts.MemberRepr_le hr

theorem chunkOf_isCplx {T : Target} {es : Array EnumInfo} {t : CType} {c : C.Chunk} (h : C.chunkOf T es t = some c) :
    c.isCplx = true ↔ ∃ k, t = .complex k := by
  unfold C.chunkOf at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first
      | (simp only [Option.some.injEq] at h; subst h; simp [C.Chunk.isCplx])
      | (cases h)
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp [C.Chunk.isCplx])

/-- An extracted designation's kind is the semantics' (`C.touchKind`)
for the chunk its lvalue's type is accessed with: `Desig.At`'s `kind`
condition. -/
theorem desig?_kind {size : QualType → Option Nat} {addr ws : List String} {pos : List Nat} {e : Expr}
    {d : Desig} {T : Target} {es : Array EnumInfo} {c : C.Chunk} {al : Nat} (h : Expr.desig? size addr ws pos e = some d)
    (hc : C.accessOf T es e.ty = some (c, al)) : d.kind = C.touchKind c e := by
  have hch : C.chunkOf T es e.ty.ty = some c := by
    unfold C.accessOf at hc
    split at hc
    · rename_i c' al' h1 _; simp only [Option.some.injEq, Prod.mk.injEq] at hc; rw [← hc.1]; exact h1
    · cases hc
  unfold Expr.desig? at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      simp only [C.touchKind]
      split
      · rename_i k hk
        rw [(chunkOf_isCplx hch).mpr ⟨k, hk⟩]; rfl
      · rename_i hk
        have : c.isCplx = false := by
          cases hb : c.isCplx
          · rfl
          · obtain ⟨k, hk'⟩ := (chunkOf_isCplx hch).mp hb; exact absurd hk' (hk k)
        rw [this]; rfl
    · cases h

end VerifiedCC.Frontend.Slice
