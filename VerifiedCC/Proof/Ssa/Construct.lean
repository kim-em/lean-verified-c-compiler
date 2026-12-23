/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Facts
import VerifiedCC.Proof.Ssa.Rel

/-!
# The construction is consistent

docs/design/SSA.md, section 3.3: `Ssa.func` with its certificate
satisfies C1–C6. Steps 2 and 3 (`initCert`) keep an invariant over the
visit (`Inv`): every block visited is a join, receiving every live
non-floating temporary as a new parameter, or has one predecessor,
already visited, whose end it starts from. So every edge passes, for each
live temporary that is no parameter of its target, the version the
target starts with (`initCert_c4`). Step 4 keeps C4 by substituting the
removed parameter's one other incoming version for its own everywhere
(`removeAt_ok`): parameter versions are odd and definitions' even, so a
body's end maps to the substituted end. A block's removals drop their
parameters from its list together (`removeBlock_ok`, whose invariant is
the certificate with those removed so far dropped).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa

section
variable (f : Func) (bs : Std.HashMap Label Nat)

/-- What every certificate the construction builds satisfies: C3 and C4,
with new parameters live and not floating; and, for SSA form
(`Proof/Ssa/Form.lean`): every non-floating parameter, original or new,
has an odd version (`pver`); no two blocks give parameters for the same
non-floating temporary the same version (`puniq`; parameters for
different temporaries may share a version number); and the entry gives
version 0 to everything but its parameters (`eenv`). -/
structure CertOk (c : Cert) : Prop where
  base : c.base = bs
  modN : c.N = modulus f
  nophi : ∀ l, f.block l = none → c.phiOf l = []
  entry : c.phiOf f.entry = []
  params : ∀ l b, f.block l = some b → (b.params ++ c.phiOf l).Nodup ∧
    ∀ x ∈ c.phiOf l, x ∈ liveIn f l ∧ x.1.isFlt = false
  edge : ∀ l b, f.block l = some b → ∀ e ∈ b.term.edges, ∀ cb, f.block e.target = some cb →
    ∀ x ∈ liveIn f e.target, x ∉ cb.params → x ∉ c.phiOf e.target →
      (c.env e.target).get x = (envAfter (c.env l) (c.baseOf l) b.body).get x
  /-- Non-floating parameters, original and new, have odd versions. -/
  pver : ∀ q qb, f.block q = some qb → ∀ x ∈ qb.params ++ c.phiOf q, x.1.isFlt = false →
    (c.env q).get x % 2 = 1
  /-- No two blocks give a non-floating parameter one version. -/
  puniq : ∀ q qb q' qb', f.block q = some qb → f.block q' = some qb' → ∀ x ∈ qb.params ++ c.phiOf q,
    x ∈ qb'.params ++ c.phiOf q' → x.1.isFlt = false → (c.env q).get x = (c.env q').get x → q = q'
  /-- The entry gives version 0 to every temporary other than its
  parameters. -/
  eenv : ∀ eb, f.block f.entry = some eb → ∀ x, x ∉ eb.params → (c.env f.entry).get x = 0

/-! ### Steps 2 and 3 -/

abbrev envOf (s : St) (l : Label) : Env := s.kIn.getD l {}
abbrev phiS (s : St) (l : Label) : List ATemp := s.phi.getD l []

/-- The invariant of the visit. -/
structure Inv (s : St) : Prop where
  blk : ∀ q, s.kIn.contains q = true → ∃ qb, f.block q = some qb
  unvis : ∀ q, s.kIn.contains q = false → phiS s q = []
  entry : phiS s f.entry = []
  params : ∀ l b, f.block l = some b → (b.params ++ phiS s l).Nodup ∧
    ∀ x ∈ phiS s l, x ∈ liveIn f l ∧ x.1.isFlt = false
  edge : ∀ t cb, f.block t = some cb → s.kIn.contains t = true → t ≠ f.entry →
    (∀ x ∈ liveIn f t, x ∉ cb.params → x ∉ phiS s t → x.1.isFlt = true) ∨
    ∃ p pb, f.block p = some pb ∧ s.kIn.contains p = true ∧
      (∀ l' b', (l', b') ∈ f.blocks → ∀ e ∈ b'.term.edges, e.target = t → l' = p) ∧
      ∀ x ∈ liveIn f t, x ∉ cb.params → Env.get (envOf s t) x = Env.get (envAfter (envOf s p) (bs.getD p 0) pb.body) x
  /-- A visited block's non-floating parameters, original and new, have
  odd versions from the counter's range so far. -/
  pver : ∀ q qb, f.block q = some qb → s.kIn.contains q = true → ∀ x ∈ qb.params ++ phiS s q,
    x.1.isFlt = false → ∃ c, c < s.ctr ∧ (envOf s q).get x = 2 * c + 1
  /-- No two visited blocks give a non-floating parameter one version. -/
  puniq : ∀ q qb q' qb', f.block q = some qb → f.block q' = some qb' → s.kIn.contains q = true →
    s.kIn.contains q' = true → ∀ x ∈ qb.params ++ phiS s q, x ∈ qb'.params ++ phiS s q' → x.1.isFlt = false →
    (envOf s q).get x = (envOf s q').get x → q = q'
  /-- Once visited, the entry gives version 0 to every temporary other
  than its parameters. -/
  eenv : s.kIn.contains f.entry = true → ∀ eb, f.block f.entry = some eb → ∀ x, x ∉ eb.params →
    (envOf s f.entry).get x = 0

theorem contains_ins {β : Type} {m : Std.HashMap Label β} {k a : Label} {v : β} :
    (m.insert k v).contains a = true ↔ k = a ∨ m.contains a = true := by
  rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]

theorem getD_ins_ne {β : Type} {m : Std.HashMap Label β} {k a : Label} {v d : β} (h : k ≠ a) :
    (m.insert k v).getD a d = m.getD a d := by
  rw [Std.HashMap.getD_insert]; simp [h]

theorem getD_ins_self {β : Type} {m : Std.HashMap Label β} {k : Label} {v d : β} :
    (m.insert k v).getD k d = v := by
  rw [Std.HashMap.getD_insert]; simp

variable {f bs}

/-- Visiting `l` with environment `σ` and new parameters `np`. -/
theorem inv_step {s : St} (hs : Inv f bs s) {l : Label} {b : Block} (hb : f.block l = some b)
    (hl : s.kIn.contains l = false) (σ : Env) (np : List ATemp) (k : Nat)
    (hnp : (b.params ++ np).Nodup ∧ ∀ x ∈ np, x ∈ liveIn f l ∧ x.1.isFlt = false)
    (hent : l = f.entry → np = []) (hnew : l ≠ f.entry → (∀ x ∈ liveIn f l, x ∉ b.params → x ∉ np → x.1.isFlt = true) ∨
      ∃ p pb, f.block p = some pb ∧ s.kIn.contains p = true ∧
        (∀ l' b', (l', b') ∈ f.blocks → ∀ e ∈ b'.term.edges, e.target = l → l' = p) ∧
        ∀ x ∈ liveIn f l, x ∉ b.params → Env.get σ x = Env.get (envAfter (envOf s p) (bs.getD p 0) pb.body) x)
    (hσ : ∀ x ∈ b.params ++ np, x.1.isFlt = false → ∃ c, s.ctr ≤ c ∧ c < k ∧ σ.get x = 2 * c + 1)
    (hk : s.ctr ≤ k) (hσe : l = f.entry → ∀ x, x ∉ b.params → σ.get x = 0) :
    Inv f bs ⟨s.kIn.insert l σ, s.phi.insert l np, k⟩ := by
  have ne_of : ∀ q, s.kIn.contains q = true → l ≠ q := fun q hq e => by subst e; rw [hl] at hq; cases hq
  have old_of : ∀ q, l ≠ q → (s.kIn.insert l σ).contains q = true → s.kIn.contains q = true := fun q e hq => by
    rcases contains_ins.mp hq with h | h
    · exact absurd h e
    · exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases contains_ins.mp hq with rfl | hq
    · exact ⟨b, hb⟩
    · exact hs.blk q hq
  · intro q hq
    have h1 : l ≠ q := fun e => by subst e; simp at hq
    have h2 : s.kIn.contains q = false := by
      cases h : s.kIn.contains q
      · rfl
      · simp [h] at hq
    simp only [phiS]; rw [getD_ins_ne h1]; exact hs.unvis q h2
  · simp only [phiS]
    by_cases e : l = f.entry
    · rw [e, getD_ins_self]; exact hent e
    · rw [getD_ins_ne e]; exact hs.entry
  · intro q qb hq
    by_cases e : l = q
    · subst e; rw [hb] at hq; cases hq; simp only [phiS]; rw [getD_ins_self]; exact hnp
    · simp only [phiS]; rw [getD_ins_ne e]; exact hs.params q qb hq
  · intro t cb ht hc hte
    by_cases e : l = t
    · subst e
      rw [hb] at ht; cases ht
      simp only [phiS, envOf]
      rw [getD_ins_self, getD_ins_self]
      rcases hnew hte with h | ⟨p, pb, h1, h2, h3, h4⟩
      · exact .inl h
      · refine .inr ⟨p, pb, h1, contains_ins.mpr (.inr h2), h3, ?_⟩
        rw [getD_ins_ne (ne_of p h2)]; exact h4
    · have hc' : s.kIn.contains t = true := by
        rcases contains_ins.mp hc with h | h
        · exact absurd h e
        · exact h
      simp only [phiS, envOf]
      rw [getD_ins_ne e, getD_ins_ne e]
      rcases hs.edge t cb ht hc' hte with h | ⟨p, pb, h1, h2, h3, h4⟩
      · exact .inl h
      · refine .inr ⟨p, pb, h1, contains_ins.mpr (.inr h2), h3, ?_⟩
        rw [getD_ins_ne (ne_of p h2)]; exact h4
  · intro q qb hq hc x hx hxf
    simp only [phiS, envOf] at hx ⊢
    by_cases e : l = q
    · subst e; rw [hb] at hq; cases hq
      rw [getD_ins_self] at hx ⊢
      obtain ⟨c, -, h2, h3⟩ := hσ x hx hxf
      exact ⟨c, h2, h3⟩
    · rw [getD_ins_ne e] at hx ⊢
      obtain ⟨c, h1, h2⟩ := hs.pver q qb hq (old_of q e hc) x hx hxf
      exact ⟨c, Nat.lt_of_lt_of_le h1 hk, h2⟩
  · intro q qb q' qb' hq hq' hc hc' x hx hx' hxf heq
    simp only [phiS, envOf] at hx hx' heq
    by_cases e1 : l = q <;> by_cases e2 : l = q'
    · exact e1.symm.trans e2
    · subst e1; rw [hb] at hq; cases hq
      rw [getD_ins_self] at hx heq; rw [getD_ins_ne e2] at hx' heq
      obtain ⟨c, h1, -, h3⟩ := hσ x hx hxf
      obtain ⟨c', h1', h2'⟩ := hs.pver q' qb' hq' (old_of q' e2 hc') x hx' hxf
      simp only [envOf] at h2'; rw [h3, h2'] at heq; omega
    · subst e2; rw [hb] at hq'; cases hq'
      rw [getD_ins_self] at hx' heq; rw [getD_ins_ne e1] at hx heq
      obtain ⟨c, h1, -, h3⟩ := hσ x hx' hxf
      obtain ⟨c', h1', h2'⟩ := hs.pver q qb hq (old_of q e1 hc) x hx hxf
      simp only [envOf] at h2'; rw [h3, h2'] at heq; omega
    · rw [getD_ins_ne e1] at hx heq; rw [getD_ins_ne e2] at hx' heq
      exact hs.puniq q qb q' qb' hq hq' (old_of q e1 hc) (old_of q' e2 hc') x hx hx' hxf heq
  · intro hc eb heb x hx
    simp only [envOf]
    by_cases e : l = f.entry
    · rw [← e] at heb ⊢; rw [hb] at heb; cases heb
      rw [getD_ins_self]; exact hσe e x hx
    · rw [getD_ins_ne e]; exact hs.eenv (old_of _ e hc) eb heb x hx

/-- A join's new parameters. -/
abbrev joinPhi (f : Func) (l : Label) (b : Block) : List ATemp :=
  if l == f.entry then [] else
    dedup ((liveIn f l).filter fun x => !(Std.HashSet.ofList b.params).contains x && !x.1.isFlt)

theorem joinPhi_ok {l : Label} {b : Block} (hp : b.params.Nodup) :
    (b.params ++ joinPhi f l b).Nodup ∧ ∀ x ∈ joinPhi f l b, x ∈ liveIn f l ∧ x.1.isFlt = false := by
  unfold joinPhi
  split
  · simpa using hp
  · refine ⟨List.nodup_append.mpr ⟨hp, nodup_dedup _, fun a ha c hc e => ?_⟩, fun x hx => ?_⟩
    · subst e
      have := (List.mem_filter.mp (mem_dedup.mp hc)).2
      simp [ha] at this
    · have := List.mem_filter.mp (mem_dedup.mp hx)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact ⟨this.1, this.2.2⟩

theorem joinPhi_flt {l : Label} {b : Block} (hne : l ≠ f.entry) :
    ∀ x ∈ liveIn f l, x ∉ b.params → x ∉ joinPhi f l b → x.1.isFlt = true := by
  intro x hx hxp hxn
  unfold joinPhi at hxn
  have : (l == f.entry) = false := by simpa using hne
  rw [this] at hxn
  simp only [Bool.false_eq_true, ↓reduceIte] at hxn
  cases hf : x.1.isFlt
  · exact absurd (mem_dedup.mpr (List.mem_filter.mpr ⟨hx, by simp [hxp, hf]⟩)) hxn
  · rfl

/-- **Visiting keeps the invariant.** -/
theorem visit_inv (hpn : ∀ l b, f.block l = some b → b.params.Nodup) {s : St} (hs : Inv f bs s) (l : Label) :
    Inv f bs (visit f f.index (fun l => liveIn f l) (predsOf f) (defsOf f bs) s l) := by
  unfold visit
  split
  · exact hs
  · rename_i hl
    have hl' : s.kIn.contains l = false := by simpa using hl
    split
    · exact hs
    · rename_i b hb
      rw [f.index_get] at hb
      have join : Inv f bs ⟨s.kIn.insert l ((b.params ++ joinPhi f l b).foldl addParam ({}, s.ctr)).1,
          s.phi.insert l (joinPhi f l b), ((b.params ++ joinPhi f l b).foldl addParam ({}, s.ctr)).2⟩ :=
        inv_step hs hb hl' _ _ _ (joinPhi_ok (hpn l b hb)) (fun e => by simp [joinPhi, e])
          (fun hne => .inl (joinPhi_flt hne)) (fun x hx hxf => addParams_get_mem (p := (_, s.ctr)) hx hxf)
          (by rw [addParams_snd]; omega)
          (fun e x hx => by
            have hnp : joinPhi f l b = [] := by simp [joinPhi, e]
            rw [hnp, List.append_nil, addParams_get hx]; simp [Env.get])
      dsimp only
      generalize hq : (predsOf f).getD l [] = ps
      rcases ps with _ | ⟨p, _ | ⟨p', ps⟩⟩
      · exact join
      · dsimp only
        by_cases hc : (l != f.entry && s.kIn.contains p) = true
        · rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
          obtain ⟨hne, hcp⟩ := hc
          obtain ⟨pb, hpb⟩ := hs.blk p hcp
          refine inv_step hs hb hl' _ [] _ ⟨by simpa using hpn l b hb, by simp⟩ (fun _ => rfl) (fun _ => .inr ⟨p, pb, hpb, hcp, ?_, ?_⟩)
            (fun x hx hxf => addParams_get_mem (p := (_, s.ctr)) (by simpa using hx) hxf) (by rw [addParams_snd]; omega)
            (fun e => absurd e hne)
          · intro l' b' hl'b e he het
            have := mem_predsOf hl'b he
            rw [het, hq] at this
            simpa using this
          · intro x hx hxp
            rw [addParams_get hxp, get_envAfter]
            simp only [Env.get]
            split
            · rfl
            · rename_i hfl
              simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
              rw [Std.HashMap.getD_eq_getD_getElem?, inherit_getElem, ite_eq_left ⟨hx, hxp⟩, defsOf_getD hpb]
              simp [hfl]
        · rw [ite_eq_right hc]; exact join
      · exact join

theorem visit_contains (live : Label → List ATemp) (pm : Std.HashMap Label (List Label))
    (ld : Std.HashMap Label Env) (s : St) (l q : Label) :
    s.kIn.contains q = true ∨ (q = l ∧ (f.block l).isSome) →
      (visit f f.index live pm ld s l).kIn.contains q = true := by
  intro h
  unfold visit
  split
  · rename_i hl
    rcases h with h | ⟨rfl, _⟩
    · exact h
    · exact hl
  · split
    · rename_i hb
      rcases h with h | ⟨rfl, h⟩
      · exact h
      · rw [f.index_get] at hb; rw [hb] at h; cases h
    · dsimp only
      have hins : ∀ σ, (s.kIn.insert l σ).contains q = true := fun σ => by
        rcases h with h | ⟨rfl, _⟩
        · exact contains_ins.mpr (.inr h)
        · exact contains_ins.mpr (.inl rfl)
      generalize pm.getD l [] = ps
      rcases ps with _ | ⟨p, _ | ⟨p', ps⟩⟩
      · exact hins _
      · dsimp only; split
        · exact hins _
        · exact hins _
      · exact hins _

theorem fold_contains (live : Label → List ATemp) (pm : Std.HashMap Label (List Label))
    (ld : Std.HashMap Label Env) : ∀ (L : List Label) (s : St) (q : Label),
    s.kIn.contains q = true ∨ (q ∈ L ∧ (f.block q).isSome) →
      (L.foldl (visit f f.index live pm ld) s).kIn.contains q = true
  | [], s, q, h => by simpa using h
  | l :: L, s, q, h => by
    simp only [List.foldl_cons]
    apply fold_contains live pm ld L
    rcases h with h | ⟨hm, hb⟩
    · exact .inl (visit_contains live pm ld s l q (.inl h))
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl (visit_contains live pm ld s q q (.inr ⟨rfl, hb⟩))
      · exact .inr ⟨hm, hb⟩

theorem fold_inv (hpn : ∀ l b, f.block l = some b → b.params.Nodup) :
    ∀ (L : List Label) (s : St), Inv f bs s →
      Inv f bs (L.foldl (visit f f.index (fun l => liveIn f l) (predsOf f) (defsOf f bs)) s)
  | [], _, h => h
  | l :: L, _, h => fold_inv hpn L _ (visit_inv hpn h l)

theorem inv_empty (hpn : ∀ l b, f.block l = some b → b.params.Nodup) : Inv f bs ⟨{}, {}, 0⟩ :=
  ⟨fun q h => by simp at h, fun q _ => by simp [phiS], by simp [phiS],
    fun l b hb => ⟨by simpa [phiS] using hpn l b hb, by simp [phiS]⟩, fun t cb _ h => by simp at h,
    fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h, fun h => by simp at h⟩

/-- **Steps 2 and 3 give a consistent certificate.** -/
theorem initCert_ok (hpn : ∀ l b, f.block l = some b → b.params.Nodup)
    (hent : ∀ l b, (l, b) ∈ f.blocks → ∀ e ∈ b.term.edges, e.target ≠ f.entry) :
    CertOk f (bases f.blocks) (initCert f (fun l => liveIn f l) (predsOf f)) := by
  have hI := fold_inv (bs := bases f.blocks) hpn (order f (predsOf f)) _ (inv_empty hpn)
  have hcov : ∀ l b, f.block l = some b →
      ((order f (predsOf f)).foldl (visit f f.index (fun l => liveIn f l) (predsOf f)
        (defsOf f (bases f.blocks))) ⟨{}, {}, 0⟩).kIn.contains l = true := by
    intro l b hb
    have hm : l ∈ order f (predsOf f) := by
      simp only [order]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(l, b), Func.block_mem hb, rfl⟩)
    exact fold_contains _ _ _ _ _ _ (.inr ⟨hm, by simp [hb]⟩)
  refine ⟨rfl, rfl, fun l hb => hI.unvis l ?_, hI.entry, fun l b hb => hI.params l b hb, ?_,
    fun q qb hq x hx hxf => by
      obtain ⟨k, -, hk⟩ := hI.pver q qb hq (hcov _ _ hq) x hx hxf
      show Env.get (envOf _ q) x % 2 = 1
      rw [hk]; omega,
    fun q qb q' qb' hq hq' x hx hx' hxf heq =>
      hI.puniq q qb q' qb' hq hq' (hcov _ _ hq) (hcov _ _ hq') x hx hx' hxf heq,
    fun eb heb x hx => hI.eenv (hcov _ _ heb) eb heb x hx⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_, h'⟩ := hI.blk l h; rw [hb] at h'; cases h'
  intro l b hb e he cb hcb x hx hxp hxf
  have hne := hent l b (Func.block_mem hb) e he
  rcases hI.edge e.target cb hcb (hcov _ _ hcb) hne with h | ⟨p, pb, hpb, _, hp, heq⟩
  · have := h x hx hxp hxf
    simp [Env.get, this]
  · have := hp l b (Func.block_mem hb) e he rfl
    subst this
    rw [hb] at hpb; cases hpb
    exact heq x hx hxp

/-! ### Step 4 -/

abbrev subK (kp v k : Nat) : Nat := if k = kp then v else k

/-- The blocks `occ` names for each odd version of each temporary
include every block whose environment gives it that version. -/
def OccOk (c : Cert) (occ : Occ) : Prop :=
  ∀ q y k, k % 2 = 1 → (c.env q).get y = k → q ∈ occ.getD (y, k) []

theorem foldl_occ_mono {α : Type} (step : Occ → α → Occ)
    (hs : ∀ o a key q, q ∈ o.getD key [] → q ∈ (step o a).getD key []) :
    ∀ (L : List α) (o : Occ) key q, q ∈ o.getD key [] → q ∈ (L.foldl step o).getD key []
  | [], _, _, _, h => h
  | a :: L, o, key, q, h => foldl_occ_mono step hs L _ key q (hs o a key q h)

theorem foldl_occ_mem {α : Type} (step : Occ → α → Occ)
    (hs : ∀ o a key q, q ∈ o.getD key [] → q ∈ (step o a).getD key [])
    {a : α} {key q} (ha : ∀ o, q ∈ (step o a).getD key []) :
    ∀ (L : List α) (o : Occ), a ∈ L → q ∈ (L.foldl step o).getD key []
  | [], _, h => by cases h
  | b :: L, o, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact foldl_occ_mono step hs L _ key q (ha o)
    · exact foldl_occ_mem step hs ha L _ h

theorem occ_ins_mono (q₀ : Label) (o : Occ) (yk : ATemp × Nat) (key : ATemp × Nat) (q : Label)
    (h : q ∈ o.getD key []) : q ∈ (o.insert yk (q₀ :: o.getD yk [])).getD key [] := by
  rw [Std.HashMap.getD_insert]
  split
  · rename_i e
    have e : yk = key := by simpa using e
    subst e; exact List.mem_cons_of_mem _ h
  · exact h

theorem occ_inner_mono (q₀ : Label) (σ : Env) :
    ∀ (o : Occ) key q, q ∈ o.getD key [] →
      q ∈ (σ.toList.foldl (fun o yk => o.insert yk (q₀ :: o.getD yk [])) o).getD key [] :=
  foldl_occ_mono _ (fun o yk key q h => occ_ins_mono q₀ o yk key q h) _

/-- The index built from the environments is complete. -/
theorem occOf_ok (c : Cert) : OccOk c (occOf c.kIn) := by
  intro q y k hk h
  unfold Cert.env at h
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hq : c.kIn[q]? with
  | none =>
    rw [hq] at h
    simp only [Option.getD_none, Env.get, Std.HashMap.getD_empty] at h
    split at h <;> omega
  | some σ =>
    rw [hq, Option.getD_some] at h
    unfold Env.get at h
    split at h
    · omega
    rw [Std.HashMap.getD_eq_getD_getElem?] at h
    cases hy : σ[y]? with
    | none => rw [hy] at h; simp at h; omega
    | some k' =>
      rw [hy, Option.getD_some] at h
      subst h
      have hmσ : (q, σ) ∈ c.kIn.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hq
      have hmy : (y, k') ∈ σ.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hy
      unfold occOf
      refine foldl_occ_mem _ (fun o qσ key q' h => occ_inner_mono qσ.1 qσ.2 o key q' h) (a := (q, σ)) ?_ _ _ hmσ
      intro o
      exact foldl_occ_mem _ (fun o yk key q' h => occ_ins_mono q o yk key q' h) (a := (y, k'))
        (fun o => by rw [Std.HashMap.getD_insert]; simp) _ _ hmy

theorem subE_idem {x : ATemp} {kp v : Nat} (hkp : kp % 2 = 1) (hv : v ≠ kp) (σ : Env) :
    subE x kp v (subE x kp v σ) = subE x kp v σ := by
  unfold subE
  by_cases h : σ.get x = kp
  · rw [ite_eq_left h]
    have : Env.get (σ.insert x v) x ≠ kp := by
      rw [get_insert_self]
      split
      · rename_i hf; unfold Env.get at h; rw [ite_eq_left hf] at h; omega
      · exact hv
    rw [ite_eq_right this]
  · rw [ite_eq_right h, ite_eq_right h]

theorem foldl_modify {g : Env → Env} (hg : ∀ σ, g (g σ) = g σ) :
    ∀ (qs : List Label) (m : Std.HashMap Label Env) (q : Label),
      (qs.foldl (fun m q => m.modify q g) m)[q]? = if q ∈ qs then (m[q]?).map g else m[q]?
  | [], m, q => by simp
  | a :: qs, m, q => by
    rw [List.foldl_cons, foldl_modify hg qs _ q, Std.HashMap.getElem?_modify]
    by_cases hq : q ∈ qs
    · simp only [hq, ↓reduceIte, List.mem_cons, or_true]
      split
      · rename_i e
        have e : a = q := by simpa using e
        subst e; rw [Option.map_map]; congr 1; funext σ; exact hg σ
      · rfl
    · by_cases ha : a = q
      · subst ha; simp [hq]
      · have : (a == q) = false := by simpa using ha
        simp only [hq, ↓reduceIte, this, Bool.false_eq_true, List.mem_cons, Ne.symm ha, false_or]

/-- One removal at once, a device of the proof: `substAt`, then `x`
dropped from the new parameters of `l`. (`removeBlock` drops a block's
removed parameters together, after its last removal.) -/
def removeAt (c : Cert) (occ : Occ) (l : Label) (x : ATemp) (kp v : Nat) : Cert × Occ :=
  (setPhi (substAt c occ x kp v).1 l ((c.phiOf l).erase x), (substAt c occ x kp v).2)

theorem env_removeAt {c : Cert} {occ : Occ} {l : Label} {x : ATemp} {kp v : Nat} (hkp : kp % 2 = 1)
    (hv : v ≠ kp) (ho : OccOk c occ) (q : Label) :
    (removeAt c occ l x kp v).1.env q = subE x kp v (c.env q) := by
  have hempty : subE x kp v ({} : Env) = {} := by
    have : Env.get ({} : Env) x ≠ kp := by
      simp only [Env.get, Std.HashMap.getD_empty]; split <;> omega
    simp [subE, this]
  have ho' := ho q x kp hkp
  simp only [removeAt, substAt, setPhi, Cert.env, Std.HashMap.getD_eq_getD_getElem?,
    foldl_modify (subE_idem hkp hv)] at ho' ⊢
  split
  · cases c.kIn[q]? with
    | none => exact hempty.symm
    | some σ => rfl
  · rename_i hq
    have hne : (c.kIn[q]?.getD ∅).get x ≠ kp := fun e => hq (ho' e)
    simp only [subE, hne, ↓reduceIte]

theorem phiOf_removeAt {c : Cert} {occ : Occ} {l : Label} {x : ATemp} {kp v : Nat} (q : Label) :
    (removeAt c occ l x kp v).1.phiOf q = if q = l then (c.phiOf l).erase x else c.phiOf q := by
  simp only [removeAt, substAt, setPhi, Cert.phiOf, Std.HashMap.getD_insert]
  by_cases h : q = l
  · subst h; simp
  · simp [h, Ne.symm h]

theorem get_subE {x : ATemp} (hx : x.1.isFlt = false) (kp v : Nat) (σ : Env) (y : ATemp) :
    Env.get (subE x kp v σ) y = if y = x then subK kp v (σ.get x) else σ.get y := by
  simp only [subE, subK]
  by_cases hy : y = x
  · subst hy
    split
    · rw [get_insert_self, hx]; simp
    · simp
  · simp only [hy, ↓reduceIte]
    split
    · exact get_insert_ne (Ne.symm hy)
    · rfl

theorem get_envAfter_subE {x : ATemp} (hx : x.1.isFlt = false) {kp v : Nat} (hkp : kp % 2 = 1) (σ : Env)
    (n : Nat) (is : List Inst) (y : ATemp) :
    Env.get (envAfter (subE x kp v σ) n is) y =
      if y = x then subK kp v ((envAfter σ n is).get x) else (envAfter σ n is).get y := by
  rw [get_envAfter, get_envAfter, get_subE hx]
  by_cases hy : y = x
  · subst hy
    simp only [hx, Bool.false_eq_true, ↓reduceIte]
    cases hD : (envAfter {} n is)[y]? with
    | none => rfl
    | some k =>
      have := envAfter_even hD
      have hne : k ≠ kp := by omega
      simp only [Option.getD_some, subK, hne, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    rw [get_envAfter]

theorem trivialVal_spec {kp v : Nat} {ws : List Nat} (h : trivialVal kp ws = some v) :
    v ≠ kp ∧ ∀ w ∈ ws, w = kp ∨ w = v := by
  unfold trivialVal at h
  split at h
  · cases h
  · rename_i v' rest hf
    split at h
    · rename_i hall
      cases h
      have hv : v ∈ ws.filter (· != kp) := by rw [hf]; simp
      refine ⟨by simpa using (List.mem_filter.mp hv).2, fun w hw => ?_⟩
      by_cases hwk : w = kp
      · exact .inl hwk
      · have : w ∈ ws.filter (· != kp) := List.mem_filter.mpr ⟨hw, by simpa using hwk⟩
        rw [hf] at this
        rcases List.mem_cons.mp this with h | h
        · exact .inr h
        · exact .inr (by simpa using List.all_eq_true.mp hall w h)
    · cases h

/-- Removal keeps the index complete. -/
theorem occ_removeAt {c : Cert} {occ : Occ} {l : Label} {x : ATemp} {kp v : Nat} (hx : x.1.isFlt = false)
    (hkp : kp % 2 = 1) (hv : v ≠ kp) (ho : OccOk c occ) :
    OccOk (removeAt c occ l x kp v).1 (removeAt c occ l x kp v).2 := by
  intro q y k hk h
  rw [env_removeAt hkp hv ho, get_subE hx] at h
  simp only [removeAt, substAt]
  rw [Std.HashMap.getD_insert]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, subK] at h
    split at h
    · rename_i e
      subst h
      simp only [beq_self_eq_true, ↓reduceIte]
      exact List.mem_append_left _ (ho q y kp hkp e)
    · rename_i hne
      have hm := ho q y k hk h
      split
      · rename_i e
        have e : v = k := by simpa using e
        subst e; exact List.mem_append_right _ hm
      · have : ((y, kp) == (y, k)) = false := by simpa [h] using Ne.symm hne
        rw [Std.HashMap.getD_erase, this]; exact hm
  · simp only [hyx, ↓reduceIte] at h
    have hm := ho q y k hk h
    have : ((x, v) == (y, k)) = false := by simp [Ne.symm hyx]
    have h2 : ((x, kp) == (y, k)) = false := by simp [Ne.symm hyx]
    rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Std.HashMap.getD_erase, h2]; exact hm

/-- **Removing a trivial parameter keeps the certificate consistent.** -/
theorem removeAt_ok {c : Cert} {occ : Occ} (hc : CertOk f bs c) (ho : OccOk c occ) {l : Label} {x : ATemp}
    {v : Nat} (hxl : x ∈ c.phiOf l) (hkp : (c.env l).get x % 2 = 1) (hxf : x.1.isFlt = false)
    (hv : trivialVal ((c.env l).get x) (((predsOf f).getD l []).map fun q => kOutFast c (defsOf f bs) q x) = some v) :
    CertOk f bs (removeAt c occ l x ((c.env l).get x) v).1 ∧
      OccOk (removeAt c occ l x ((c.env l).get x) v).1 (removeAt c occ l x ((c.env l).get x) v).2 := by
  obtain ⟨hvk, hws⟩ := trivialVal_spec hv
  obtain ⟨lb, hlb⟩ : ∃ lb, f.block l = some lb := by
    cases h : f.block l with
    | none => rw [hc.nophi l h] at hxl; cases hxl
    | some lb => exact ⟨lb, rfl⟩
  -- A remaining parameter keeps its version: only `l`'s parameter for `x`
  -- has version `kp` for `x`, and it is gone.
  have hold : ∀ q qb, f.block q = some qb → ∀ y ∈ qb.params ++ (removeAt c occ l x ((c.env l).get x) v).1.phiOf q,
      y ∈ qb.params ++ c.phiOf q ∧
        ((removeAt c occ l x ((c.env l).get x) v).1.env q).get y = (c.env q).get y := by
    intro q qb hq y hy
    rw [phiOf_removeAt] at hy
    have hy' : y ∈ qb.params ++ c.phiOf q := by
      split at hy
      · rename_i e; subst e
        exact List.mem_append.mpr ((List.mem_append.mp hy).imp id List.mem_of_mem_erase)
      · exact hy
    refine ⟨hy', ?_⟩
    rw [env_removeAt hkp hvk ho, get_subE hxf]
    split
    · rename_i e; subst e
      simp only [subK]
      split
      · rename_i heq
        exfalso
        have hql : q = l := hc.puniq q qb l lb hq hlb y hy' (List.mem_append_right _ hxl) hxf heq
        subst hql
        rw [hlb] at hq; cases hq
        have hnd := (hc.params q lb hlb).1
        rw [ite_eq_left rfl] at hy
        rcases List.mem_append.mp hy with h | h
        · exact (List.nodup_append.mp hnd).2.2 _ h _ hxl rfl
        · exact (List.Nodup.not_mem_erase (hnd.sublist (List.sublist_append_right _ _))) h
      · rfl
    · rfl
  refine ⟨⟨hc.base, hc.modN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, occ_removeAt hxf hkp hvk ho⟩
  · intro q hq
    rw [phiOf_removeAt]
    split
    · rename_i e; subst e; rw [hc.nophi q hq]; rfl
    · exact hc.nophi q hq
  · rw [phiOf_removeAt]
    split
    · rename_i e; rw [← e, hc.entry]; rfl
    · exact hc.entry
  · intro q b hq
    rw [phiOf_removeAt]
    split
    · rename_i e; subst e
      obtain ⟨h1, h2⟩ := hc.params q b hq
      exact ⟨(List.Sublist.append_left (List.erase_sublist ..) _).nodup h1,
        fun y hy => h2 y (List.mem_of_mem_erase hy)⟩
    · exact hc.params q b hq
  · intro l₁ b₁ hb₁ e he cb hcb y hy hyp hyf
    have hb' : (removeAt c occ l x (Env.get (c.env l) x) v).1.baseOf l₁ = c.baseOf l₁ := rfl
    rw [hb', env_removeAt hkp hvk ho, env_removeAt hkp hvk ho, get_subE hxf, get_envAfter_subE hxf hkp]
    rw [phiOf_removeAt] at hyf
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      by_cases htl : e.target = l
      · rw [htl]
        simp only [subK, ↓reduceIte]
        have hmem := mem_predsOf (Func.block_mem hb₁) he
        rw [htl] at hmem
        have hw := hws _ (List.mem_map.mpr ⟨l₁, hmem, rfl⟩)
        have hk : kOutFast c (defsOf f bs) l₁ y = (envAfter (c.env l₁) (c.baseOf l₁) b₁.body).get y := by
          rw [get_envAfter, hxf]
          simp only [kOutFast, Bool.false_eq_true, ↓reduceIte, Cert.baseOf, hc.base]
          rw [defsOf_getD hb₁]
        rw [hk] at hw
        rcases hw with h | h
        · rw [h]; simp
        · rw [h]; simp [hvk]
      · rw [ite_eq_right htl] at hyf
        rw [hc.edge l₁ b₁ hb₁ e he cb hcb y hy hyp hyf]
    · simp only [hyx, ↓reduceIte]
      apply hc.edge l₁ b₁ hb₁ e he cb hcb y hy hyp
      split at hyf
      · rename_i htl
        rw [htl]
        exact fun h => hyf (List.mem_erase_of_ne hyx |>.mpr h)
      · exact hyf
  · intro q qb hq y hy hyf
    obtain ⟨hy', he⟩ := hold q qb hq y hy
    rw [he]; exact hc.pver q qb hq y hy' hyf
  · intro q qb q' qb' hq hq' y hy hy' hyf heq
    obtain ⟨h1, e1⟩ := hold q qb hq y hy
    obtain ⟨h2, e2⟩ := hold q' qb' hq' y hy'
    rw [e1, e2] at heq
    exact hc.puniq q qb q' qb' hq hq' y h1 h2 hyf heq
  · intro eb heb y hy
    rw [env_removeAt hkp hvk ho]
    by_cases hyf : y.1.isFlt
    · simp [Env.get, hyf]
    rw [get_subE hxf]
    have h0 := hc.eenv eb heb y hy
    split
    · rename_i e; subst e
      rw [h0]; simp only [subK]
      split
      · omega
      · rfl
    · exact h0

theorem CertOk.congr {c c' : Cert} (hN : c'.N = c.N) (hb : c'.base = c.base) (hk : c'.kIn = c.kIn)
    (hp : ∀ q, c'.phiOf q = c.phiOf q) (h : CertOk f bs c) : CertOk f bs c' := by
  have he : ∀ q, c'.env q = c.env q := fun q => by simp only [Cert.env, hk]
  have hbo : ∀ q, c'.baseOf q = c.baseOf q := fun q => by simp only [Cert.baseOf, hb]
  refine ⟨hb.trans h.base, hN.trans h.modN, fun l hl => (hp l).trans (h.nophi l hl), (hp _).trans h.entry,
    fun l b hl => by rw [hp]; exact h.params l b hl, ?_,
    fun q qb hq x hx hxf => by rw [hp] at hx; rw [he]; exact h.pver q qb hq x hx hxf,
    fun q qb q' qb' hq hq' x hx hx' hxf heq => by
      rw [hp] at hx hx'; rw [he, he] at heq; exact h.puniq q qb q' qb' hq hq' x hx hx' hxf heq,
    fun eb heb x hx => by rw [he]; exact h.eenv eb heb x hx⟩
  intro l b hl e he' cb hcb x hx hxp hxf
  rw [he, he, hbo]
  exact h.edge l b hl e he' cb hcb x hx hxp (by rwa [hp] at hxf)

theorem OccOk.congr {c c' : Cert} {occ : Occ} (hk : c'.kIn = c.kIn) (h : OccOk c occ) : OccOk c' occ := by
  intro q y k hk' h'
  exact h q y k hk' (by simpa only [Cert.env, hk] using h')

theorem tryRemove_cases (pm : Std.HashMap Label (List Label)) (ld : Std.HashMap Label Env) (c : Cert)
    (occ : Occ) (l : Label) (x : ATemp) :
    tryRemove pm ld (c, occ) l x = ((c, occ), false) ∨
      ∃ v, (c.env l).get x % 2 = 1 ∧ x.1.isFlt = false ∧
        trivialVal ((c.env l).get x) ((pm.getD l []).map fun q => kOutFast c ld q x) = some v ∧
        tryRemove pm ld (c, occ) l x = (substAt c occ x ((c.env l).get x) v, true) := by
  unfold tryRemove
  dsimp only
  split
  · rename_i hg
    split
    · rename_i v hv
      exact .inr ⟨v, hg.1, hg.2, hv, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem foldl_inv {α β : Type} (g : β → α → β) (I : β → Prop) (h : ∀ s a, I s → I (g s a)) :
    ∀ (L : List α) (s : β), I s → I (L.foldl g s)
  | [], _, hs => hs
  | a :: L, s, hs => foldl_inv g I h L (g s a) (h s a hs)

/-- `foldl_inv` with an invariant that also sees the elements still to
come. -/
theorem foldl_inv_suf {α β : Type} (g : β → α → β) (I : List α → β → Prop)
    (h : ∀ s a L, I (a :: L) s → I L (g s a)) : ∀ (L : List α) (s : β), I L s → I [] (L.foldl g s)
  | [], _, hs => hs
  | a :: L, s, hs => foldl_inv_suf g I h L (g s a) (h s a L hs)

/-- **A block's removals keep the certificate consistent**: over the
fold, the certificate with the parameters removed so far dropped from
`l`'s list is consistent. -/
theorem removeBlock_ok {p : Cert × Occ} (hc : CertOk f bs p.1) (ho : OccOk p.1 p.2) (l : Label) :
    CertOk f bs (removeBlock (predsOf f) (defsOf f bs) p l).1 ∧
      OccOk (removeBlock (predsOf f) (defsOf f bs) p l).1 (removeBlock (predsOf f) (defsOf f bs) p l).2 := by
  have hnd : (p.1.phiOf l).Nodup := by
    cases hb : f.block l with
    | none => rw [hc.nophi l hb]; exact List.nodup_nil
    | some b => exact (hc.params l b hb).1.sublist (List.sublist_append_right _ _)
  unfold removeBlock
  dsimp only
  generalize hxs : p.1.phiOf l = xs at hnd ⊢
  -- The temporaries still to come are in `xs`, distinct and not removed yet.
  let I : List ATemp → (Cert × Occ) × Std.HashSet ATemp → Prop := fun L s =>
    (CertOk f bs (setPhi s.1.1 l (xs.filter fun y => !s.2.contains y)) ∧ OccOk s.1.1 s.1.2) ∧
      L.Nodup ∧ ∀ y ∈ L, y ∈ xs ∧ s.2.contains y = false
  have h0 : I xs (p, {}) := by
    refine ⟨⟨?_, ho⟩, hnd, fun y hy => ⟨hy, by simp⟩⟩
    refine CertOk.congr (c := p.1) rfl rfl rfl (fun q => ?_) hc
    simp only [setPhi, Cert.phiOf, Std.HashMap.getD_insert, Std.HashSet.contains_empty, Bool.not_false]
    by_cases e : l = q
    · subst e; simp only [beq_self_eq_true, ↓reduceIte]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl)]; exact hxs.symm
    · have : (l == q) = false := by simpa using e
      simp only [this, Bool.false_eq_true, ↓reduceIte]
  have step : ∀ (s : (Cert × Occ) × Std.HashSet ATemp) (x : ATemp) L, I (x :: L) s →
      I L ((tryRemove (predsOf f) (defsOf f bs) s.1 l x).1,
        if (tryRemove (predsOf f) (defsOf f bs) s.1 l x).2 then s.2.insert x else s.2) := by
    rintro ⟨⟨c, occ⟩, R⟩ x L ⟨⟨hI, hO⟩, hL, hLm⟩
    dsimp only at hI hO hLm ⊢
    obtain ⟨hxL, hLnd⟩ := List.nodup_cons.mp hL
    rcases tryRemove_cases (predsOf f) (defsOf f bs) c occ l x with h | ⟨v, hkp, hxf, hv, h⟩
    · rw [h]
      exact ⟨⟨hI, hO⟩, hLnd, fun y hy => hLm y (List.mem_cons_of_mem _ hy)⟩
    · rw [h]
      dsimp only [ite_true]
      obtain ⟨hxs, hxR⟩ := hLm x List.mem_cons_self
      have hxl : x ∈ (setPhi c l (xs.filter fun y => !R.contains y)).phiOf l := by
        simp only [setPhi, Cert.phiOf, Std.HashMap.getD_insert_self]
        exact List.mem_filter.mpr ⟨hxs, by simp [hxR]⟩
      have hr := removeAt_ok (c := setPhi c l (xs.filter fun y => !R.contains y)) (occ := occ) hI
        (OccOk.congr rfl hO) (l := l) (x := x) hxl hkp hxf hv
      have hF : ((setPhi c l (xs.filter fun y => !R.contains y)).phiOf l).erase x =
          xs.filter fun y => !(R.insert x).contains y := by
        simp only [setPhi, Cert.phiOf, Std.HashMap.getD_insert_self]
        rw [List.Nodup.erase_eq_filter (hnd.filter _), List.filter_filter]
        apply List.filter_congr
        intro y _
        simp only [Std.HashSet.contains_insert]
        by_cases e : y = x
        · subst e; simp
        · have h1 : (x == y) = false := by simpa using Ne.symm e
          have h2 : (y != x) = true := by simpa using e
          simp [h1, h2]
      refine ⟨⟨CertOk.congr (c := (removeAt (setPhi c l (xs.filter fun y => !R.contains y)) occ l x
        ((c.env l).get x) v).1) rfl rfl rfl (fun q => ?_) hr.1, OccOk.congr rfl hr.2⟩, hLnd, fun y hy => ?_⟩
      · simp only [removeAt, setPhi, substAt, Cert.phiOf, Std.HashMap.getD_insert] at hF ⊢
        by_cases e : l = q
        · subst e; simp only [beq_self_eq_true, ↓reduceIte] at hF ⊢; exact hF.symm
        · have : (l == q) = false := by simpa using e
          simp only [this, Bool.false_eq_true, ↓reduceIte]
      · obtain ⟨h1, h2⟩ := hLm y (List.mem_cons_of_mem _ hy)
        refine ⟨h1, ?_⟩
        have hyx : y ≠ x := fun e => hxL (e ▸ hy)
        have h2' : y ∉ R := by simpa using h2
        simpa using ⟨Ne.symm hyx, h2'⟩
  have := (foldl_inv_suf _ I (fun s a L h => step s a L h) xs (p, {}) h0).1
  exact ⟨this.1, OccOk.congr rfl this.2⟩

theorem removePass_ok (labels : List Label) {p : Cert × Occ} (h : CertOk f bs p.1) (ho : OccOk p.1 p.2) :
    CertOk f bs (removePass labels (predsOf f) (defsOf f bs) p).1 ∧
      OccOk (removePass labels (predsOf f) (defsOf f bs) p).1 (removePass labels (predsOf f) (defsOf f bs) p).2 :=
  foldl_inv _ (fun p => CertOk f bs p.1 ∧ OccOk p.1 p.2) (fun _ l hp => removeBlock_ok hp.1 hp.2 l)
    labels p ⟨h, ho⟩

theorem removeLoop_ok (labels : List Label) : ∀ (n : Nat) (p : Cert × Occ), p.1.size labels = n → CertOk f bs p.1 →
    OccOk p.1 p.2 → CertOk f bs (removeLoop labels (predsOf f) (defsOf f bs) p).1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hn h ho
    rw [removeLoop]
    dsimp only
    have hp := removePass_ok labels h ho
    split
    · rename_i hlt
      exact ih _ (hn ▸ hlt) _ rfl hp.1 hp.2
    · exact hp.1

/-- What every certificate the construction builds satisfies, for a
function with distinct block parameters and no edge to its entry. -/
theorem cert_ok (hpn : ∀ l b, f.block l = some b → b.params.Nodup)
    (hent : ∀ l b, (l, b) ∈ f.blocks → ∀ e ∈ b.term.edges, e.target ≠ f.entry) :
    CertOk f (bases f.blocks) (cert f) := by
  have h0 : CertOk f (bases f.blocks) (initCert f (fun l => (liveSol f).get l) (predsOf f)) :=
    initCert_ok hpn hent
  unfold cert
  dsimp only
  rw [h0.base]
  exact removeLoop_ok _ _ _ rfl h0 (occOf_ok _)

/-- **The certificate is consistent**, for a function with distinct block
parameters and no edge to its entry. -/
theorem cert_consistent (hpn : ∀ l b, f.block l = some b → b.params.Nodup)
    (hent : ∀ l b, (l, b) ∈ f.blocks → ∀ e ∈ b.term.edges, e.target ≠ f.entry) : Consistent f (cert f) := by
  have hc := cert_ok hpn hent
  refine ⟨fun x hx => hc.modN ▸ lt_modulus hx, fun l b hb => (hc.params l b hb).1, ?_, hc.edge, hc.eenv⟩
  intro l x hx
  rw [hc.modN]
  cases hb : f.block l with
  | none => rw [hc.nophi l hb] at hx; cases hx
  | some b => exact lt_modulus (liveIn_sub f l x ((hc.params l b hb).2 x hx).1)

end

/-! ### The functions construction meets -/

theorem mem_pre_blocks {f : Func} {l : Label} {b : Block} (h : (l, b) ∈ (pre f).blocks) :
    (l, b) ∈ f.blocks ∨ b = entryBlock f := by
  unfold pre at h
  split at h
  · simp only [addEntry, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | ⟨_, rfl⟩
    · exact .inl h
    · exact .inr rfl
  · exact .inl h

theorem hasPred_false {f : Func} {l : Label} (h : hasPred f l = false) :
    ∀ l' b, (l', b) ∈ f.blocks → ∀ e ∈ b.term.edges, e.target ≠ l := by
  intro l' b hb e he het
  have : hasPred f l = true := List.any_eq_true.mpr ⟨(l', b), hb, List.any_eq_true.mpr ⟨e, he, by simp [het]⟩⟩
  rw [h] at this; cases this

theorem le_maxLabel_of_block {f : Func} {l : Label} {b : Block} (h : f.block l = some b) : l ≤ maxLabel f :=
  le_maxLabel (Func.block_mem h)

/-- A well-formed function's added entry has no predecessor. -/
theorem hasPred_pre {f : Func} (hf : FuncOk f) : hasPred (pre f) (pre f).entry = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨l, b⟩, hb, he⟩ := List.any_eq_true.mp h
  obtain ⟨e, he, het⟩ := List.any_eq_true.mp he
  simp only [beq_iff_eq] at het
  unfold pre at hb het
  split at hb
  · rename_i hp
    simp only [hp, ↓reduceIte, addEntry] at het
    simp only [addEntry, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hb
    rcases hb with hb | ⟨_, rfl⟩
    · obtain ⟨cb, hcb, _⟩ := hf.edges l b hb e he
      have := le_maxLabel_of_block hcb
      rw [het] at this; exact Nat.not_succ_le_self _ this
    · simp only [Term.edges, List.mem_singleton] at he
      subst he
      obtain ⟨eb, heb, _⟩ := hf.entry
      have := le_maxLabel_of_block heb
      simp only at het
      rw [het] at this; exact Nat.not_succ_le_self _ this
  · rename_i hp
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at het
    have := hasPred_false (Bool.eq_false_iff.mpr hp) l b hb e he
    exact this het

/-- **What construction needs holds of every well-formed function with
distinct block parameters.** -/
theorem ok_of {f : Func} (hf : FuncOk f) (hnd : ∀ lb ∈ f.blocks, lb.2.params.Nodup) : ok f = true := by
  simp only [ok, nodupB_nil, Bool.and_eq_true, (checkFunc_iff f).mpr hf, List.all_eq_true, decide_eq_true_eq,
    hasPred_pre hf, Bool.not_false, and_true, true_and]
  exact hnd

/-- The certificate of a function construction meets satisfies `CertOk`. -/
theorem cf_ok {f : Func} (hok : ok f = true) : CertOk (pre f) (bases (pre f).blocks) (cert (pre f)) := by
  simp only [ok, nodupB_nil, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨_, hnd⟩, hp⟩ := hok
  apply cert_ok
  · intro l b hb
    rcases mem_pre_blocks (Func.block_mem hb) with h | rfl
    · exact hnd _ h
    · simp [entryBlock]
  · exact hasPred_false hp

end VerifiedCC.Proof.Ssa
