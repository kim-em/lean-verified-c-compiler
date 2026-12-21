/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed

/-!
# What a structure the slice assigns is

The structures the slice assigns (`Slice.copyOk`, the aggregates
unblocker's PR B) are those whose value a byte copy stores: a type of
`Slice.copyTyOk` has no padding byte (`copyTyOk_noPad`), so storing a
value of it keeps every byte (`padStore_iff`), which lets the proof take
`Red.assignAgg`'s `PadStore` relation for byte equality (the C rules
themselves admit a padded structure); its layout is known
(`copyTyOk_laidOut`); and, not volatile itself, it has no volatile part
(`copyTyOk_noVol`). `copyOk_facts` collects what `Red.loadAgg` and
`Red.assignAgg` ask of the structure, and `aggAssignOk_spec` what `Typed`
asks of a structure assignment.
-/

namespace VerifiedCC.Frontend

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The conjuncts of `copyTyOk` at a structure. -/
theorem copyTyOk_comp {cs : Array Composite} {fuel : Nat} {c : Nat}
    (h : Slice.copyTyOk cs (fuel + 1) (.composite c) = true) :
    ∃ d, cs[c]? = some d ∧ d.isUnion = false ∧ d.complete = true ∧ d.hasFlexibleArray = false ∧
      (∀ mb ∈ d.members, mb.bitField = none ∧ mb.type.quals.volatile = false ∧
        (layoutSize Target.x86_64_linux cs mb.type.ty).isSome ∧ Slice.copyTyOk cs fuel mb.type.ty = true) ∧
      ∀ o < d.size, ∃ mb ∈ d.members, mb.offset ≤ o ∧
        ∃ s, layoutSize Target.x86_64_linux cs mb.type.ty = some s ∧ o < mb.offset + s := by
  unfold Slice.copyTyOk at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', List.all_eq_true, Array.any_eq_true',
      List.mem_range, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hu, hc⟩, hf⟩, -⟩, hm⟩, hcov⟩ := h
    refine ⟨d, hd, hu, hc, hf, fun mb hmb => ?_, fun o ho => ?_⟩
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hm mb hmb
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨mb, hmb, hle, hs⟩ := hcov o ho
      split at hs
      · rename_i s hs'
        exact ⟨mb, hmb, hle, s, hs', by simpa using hs⟩
      · cases hs
  · cases h

/-- The conjuncts of `copyTyOk` at an array. -/
theorem copyTyOk_arr {cs : Array Composite} {fuel : Nat} {t : CType} {q : Quals} {a : Option String}
    {n : ArrayLen} (h : Slice.copyTyOk cs fuel (.array (.mk t q a) n) = true) :
    ∃ k, n = .fixed k ∧ q.volatile = false ∧ Slice.copyTyOk cs fuel t = true := by
  cases n with
  | fixed k =>
    unfold Slice.copyTyOk at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨k, rfl, h.1.2, h.2⟩
  | _ => simp [Slice.copyTyOk] at h

/-- **No padding**: an object of a type of `copyTyOk` has no padding byte. -/
theorem copyTyOk_noPad {cs : Array Composite} {t : CType} {o : Nat}
    (hp : PadAt Target.x86_64_linux cs t o) : ∀ {fuel}, Slice.copyTyOk cs fuel t = true → False := by
  induction hp with
  | @comp c d o hd ho _ hpad ih =>
    intro fuel h
    cases fuel with
    | zero => simp [Slice.copyTyOk] at h
    | succ fuel =>
      obtain ⟨d', hd', -, -, -, hm, hcov⟩ := copyTyOk_comp h
      rw [hd] at hd'; cases hd'
      obtain ⟨mb, hmb, hle, s, hs, hlt⟩ := hcov o ho
      have hcv : memberCovers Target.x86_64_linux cs mb o := by
        unfold memberCovers
        rw [(hm mb hmb).1]
        exact ⟨hle, fun s' hs' => by rw [hs] at hs'; cases hs'; exact hlt⟩
      exact ih mb hmb hcv (hm mb hmb).2.2.2
  | @elem q n i sz o _ _ _ _ ih =>
    intro fuel h
    obtain ⟨t, qs, a⟩ := q
    obtain ⟨_, -, -, h⟩ := copyTyOk_arr h
    exact ih h
  | @flt k o h₁ h₂ =>
    -- A `float` or `double` fills its storage with its format's bytes;
    -- `long double` is no type of `copyTyOk`.
    intro fuel h
    cases k with
    | longDouble => simp [Slice.copyTyOk] at h
    | float =>
      have : fmtBytes (Target.x86_64_linux.floatFormat .float) =
          (Target.x86_64_linux.floatLayout .float).size := by decide
      omega
    | double =>
      have : fmtBytes (Target.x86_64_linux.floatFormat .double) =
          (Target.x86_64_linux.floatLayout .double).size := by decide
      omega
  | cplx => intro fuel h; simp [Slice.copyTyOk] at h
  | @fam q o =>
    intro fuel h
    obtain ⟨t, qs, a⟩ := q
    obtain ⟨_, h, -⟩ := copyTyOk_arr h
    cases h

/-- **The layout is known** of a type of `copyTyOk`. -/
theorem copyTyOk_laidOut {cs : Array Composite} :
    ∀ (fuel : Nat) (t : CType), Slice.copyTyOk cs fuel t = true → LaidOut Target.x86_64_linux cs t
  | fuel, .int _, _ => .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  | fuel, .pointer _, _ => .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  | fuel, .float _, _ => .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  | fuel, .array (.mk t q a) n, h => by
    obtain ⟨k, rfl, -, h⟩ := copyTyOk_arr h
    exact .elem (copyTyOk_laidOut fuel t h)
  | 0, .composite c, h => by simp [Slice.copyTyOk] at h
  | fuel + 1, .composite c, h => by
    obtain ⟨d, hd, -, -, -, hm, -⟩ := copyTyOk_comp h
    exact .comp hd (fun mb hmb _ _ => (hm mb hmb).2.2.1)
      (fun mb hmb _ => copyTyOk_laidOut fuel mb.type.ty (hm mb hmb).2.2.2)
  | _, .void, h | _, .enum _, h | _, .complex _, h | _, .function _, h | _, .nullptr, h
  | _, .atomic .., h => by simp [Slice.copyTyOk] at h
termination_by fuel t => (fuel, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.left; omega)

/-- **No volatile part**: a qualified type that is not volatile, of a type
of `copyTyOk`. -/
theorem copyTyOk_noVol {cs : Array Composite} {q : QualType} (hv : VolIn cs q) :
    ∀ {fuel}, q.quals.volatile = false → Slice.copyTyOk cs fuel q.ty = true → False := by
  induction hv with
  | here h => intro _ h' _; rw [h] at h'; cases h'
  | @elem q e n hq _ ih =>
    intro fuel _ h
    rw [hq] at h
    obtain ⟨t, qs, a⟩ := e
    obtain ⟨_, -, hvol, h⟩ := copyTyOk_arr h
    exact ih hvol h
  | @member q c i mb hq hmb _ _ ih =>
    intro fuel _ h
    rw [hq] at h
    cases fuel with
    | zero => simp [Slice.copyTyOk] at h
    | succ fuel =>
      obtain ⟨d, hd, -, -, -, hm, -⟩ := copyTyOk_comp h
      have hmem : mb ∈ d.members := by
        unfold memberOf at hmb; rw [hd] at hmb; exact Array.mem_of_getElem? hmb
      exact ih (hm mb hmem).2.1 (hm mb hmem).2.2.2

/-- **Storing a value of a type with no padding byte** keeps its bytes:
`PadStore` is equality, given the layout. -/
theorem padStore_iff {T : Target} {cs : Array Composite} {t : CType} {bs bs' : List AByte}
    (hl : LaidOut T cs t) (hp : ∀ o, ¬ PadAt T cs t o) : PadStore T cs t bs bs' ↔ bs' = bs := by
  constructor
  · rintro ⟨-, hlen, h⟩
    apply List.ext_getElem? ; intro i
    cases hb : bs[i]? with
    | none =>
      have : bs.length ≤ i := List.getElem?_eq_none_iff.1 hb
      exact List.getElem?_eq_none_iff.2 (by omega)
    | some b =>
      have hi : i < bs'.length := by have := (List.getElem?_eq_some_iff.1 hb).1; omega
      obtain ⟨b', hb'⟩ : ∃ b', bs'[i]? = some b' := ⟨_, List.getElem?_eq_getElem hi⟩
      rcases h i b b' hb hb' with ⟨rfl, -⟩ | ⟨hpad, -⟩
      · exact hb'
      · exact absurd hpad (hp i)
  · rintro rfl
    exact ⟨hl, rfl, fun i b b' h1 h2 => .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm,
      fun hpad => absurd hpad (hp i)⟩⟩

/-- **What `Red.loadAgg` and `Red.assignAgg` ask of a structure the slice
assigns**, not volatile: its size and alignment, its layout and no
volatile part; and what the byte-copy proof asks besides, no padding
byte (the C rules step on a padded structure too, `PadStore` letting a
padding byte change; without padding the store's bytes are the copy's,
with it they need not be). -/
theorem copyOk_facts {cs : Array Composite} {c : Nat} {q : QualType} (h : Slice.copyOk cs c = true)
    (hq : q.ty = .composite c) (hv : q.quals.volatile = false) :
    ∃ n al, objSize Target.x86_64_linux cs q.ty = some n ∧ 0 < n ∧ n ≤ Slice.maxCopySize ∧
      objAlign Target.x86_64_linux cs q.ty = some al ∧ LaidOut Target.x86_64_linux cs q.ty ∧
      (∀ o, ¬ PadAt Target.x86_64_linux cs q.ty o) ∧ ¬ VolIn cs q := by
  unfold Slice.copyOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hs⟩, ht⟩ := h
  split at hs
  · rename_i n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨d, hd, -, hc, -⟩ := copyTyOk_comp ht
    refine ⟨n, d.align, by rw [hq]; exact hn, hs.1, hs.2, ?_, ?_, ?_, ?_⟩
    · rw [hq]; simp [objAlign, compAlign, hd, hc]
    · rw [hq]; exact copyTyOk_laidOut _ _ ht
    · rw [hq]; exact fun o hp => copyTyOk_noPad hp ht
    · exact fun hvol => copyTyOk_noVol hvol hv (by rw [hq]; exact ht)
  · cases hs

/-- What `Typed` asks of a structure assignment (`Typed.aggAssignOk`). -/
theorem aggAssignOk_spec {Y : Typed.Ctx} {l r : Expr} {ty : QualType} {fl : Bool}
    (h : Typed.aggAssignOk Y l r ty fl = true) :
    ∃ k e cf fe rp rty c lc, r = .mk (.conv .lvalue e cf fe rp) rty c lc ∧ l.ty.ty = .composite k ∧ ty.ty = .composite k ∧
      e.ty.ty = .composite k ∧ rty.ty = .composite k ∧ l.ty.quals.volatile = false ∧
      e.ty.quals.volatile = false ∧ Typed.lvalue Y e fl = true ∧ Slice.copyOk Y.P.composites k = true := by
  unfold Typed.aggAssignOk at h
  split at h
  · rename_i e cf fe rp rty c lc
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨he, hsh⟩, hok⟩ := h
      unfold Slice.aggAssignShape at hsh
      split at hsh
      · rename_i c₀ c₁ c₂ c₃ h0 h1 h2 h3
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsh
        obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, v1⟩, v2⟩ := hsh
        rw [hk] at h1; cases h1; subst e1 e2 e3
        exact ⟨_, e, cf, fe, rp, rty, c, lc, rfl, hk, h0, h2, h3, v1, v2, he, hok⟩
      · cases hsh
    · cases h
  · cases h

end VerifiedCC.Frontend
