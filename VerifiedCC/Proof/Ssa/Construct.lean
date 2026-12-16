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
target starts with (`initCert_c4`). Step 4 (`tryRemove`) keeps C4 by
substituting the removed parameter's one other incoming version for its
own everywhere: parameter versions are odd and definitions' even, so a
body's end maps to the substituted end (`tryRemove_c4`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa

section
variable (f : Func) (bs : Std.HashMap Label Nat)

/-- What every certificate the construction builds satisfies: C3 and C4,
with new parameters live and not floating. -/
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
        ∀ x ∈ liveIn f l, x ∉ b.params → Env.get σ x = Env.get (envAfter (envOf s p) (bs.getD p 0) pb.body) x) :
    Inv f bs ⟨s.kIn.insert l σ, s.phi.insert l np, k⟩ := by
  have ne_of : ∀ q, s.kIn.contains q = true → l ≠ q := fun q hq e => by subst e; rw [hl] at hq; cases hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases contains_ins.mp hq with rfl | hq
    · exact ⟨b, hb⟩
    · exact hs.blk q hq
  · intro q hq
    have h1 : l ≠ q := fun e => by subst e; simp [contains_ins] at hq
    have h2 : s.kIn.contains q = false := by
      cases h : s.kIn.contains q
      · rfl
      · simp [contains_ins, h] at hq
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

/-- A join's new parameters. -/
abbrev joinPhi (f : Func) (l : Label) (b : Block) : List ATemp :=
  if l == f.entry then [] else dedup ((liveIn f l).filter fun x => x ∉ b.params && !x.1.isFlt)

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
      have join : ∀ σ k, Inv f bs ⟨s.kIn.insert l σ, s.phi.insert l (joinPhi f l b), k⟩ := fun σ k =>
        inv_step hs hb hl' σ _ k (joinPhi_ok (hpn l b hb)) (fun e => by simp [joinPhi, e])
          (fun hne => .inl (joinPhi_flt hne))
      dsimp only
      generalize hq : (predsOf f).getD l [] = ps
      rcases ps with _ | ⟨p, _ | ⟨p', ps⟩⟩
      · exact join _ _
      · dsimp only
        by_cases hc : (l != f.entry && s.kIn.contains p) = true
        · rw [if_pos hc]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
          obtain ⟨hne, hcp⟩ := hc
          obtain ⟨pb, hpb⟩ := hs.blk p hcp
          refine inv_step hs hb hl' _ [] _ ⟨by simpa using hpn l b hb, by simp⟩ (fun _ => rfl) (fun _ => .inr ⟨p, pb, hpb, hcp, ?_, ?_⟩)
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
              rw [Std.HashMap.getD_eq_getD_getElem?, inherit_getElem, if_pos ⟨hx, hxp⟩, defsOf_getD hpb]
              simp [hfl]
        · rw [if_neg hc]; exact join _ _
      · exact join _ _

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
  | l :: L, s, h => fold_inv hpn L _ (visit_inv hpn h l)

theorem inv_empty (hpn : ∀ l b, f.block l = some b → b.params.Nodup) : Inv f bs ⟨{}, {}, 0⟩ :=
  ⟨fun q h => by simp at h, fun q _ => by simp [phiS], by simp [phiS],
    fun l b hb => ⟨by simpa [phiS] using hpn l b hb, by simp [phiS]⟩, fun t cb _ h => by simp at h⟩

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
  refine ⟨rfl, rfl, fun l hb => hI.unvis l ?_, hI.entry, fun l b hb => hI.params l b hb, ?_⟩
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

/-- The substitution of `v` for version `kp` of `x`, on one environment. -/
abbrev subE (x : ATemp) (kp v : Nat) (σ : Env) : Env := if σ.get x = kp then σ.insert x v else σ

abbrev subK (kp v k : Nat) : Nat := if k = kp then v else k

theorem env_removeAt {c : Cert} {l : Label} {x : ATemp} {kp v : Nat} (hkp : kp % 2 = 1) (q : Label) :
    (removeAt c l x kp v).env q = subE x kp v (c.env q) := by
  simp only [removeAt, Cert.env, Std.HashMap.getD_map, Std.HashMap.getD_eq_getD_getElem? (m := c.kIn)]
  cases c.kIn[q]? with
  | some σ => rfl
  | none =>
    have : Env.get ({} : Env) x ≠ kp := by
      simp only [Env.get, Std.HashMap.getD_empty]; split <;> omega
    simp [subE, this]

theorem phiOf_removeAt {c : Cert} {l : Label} {x : ATemp} {kp v : Nat} (q : Label) :
    (removeAt c l x kp v).phiOf q = if q = l then (c.phiOf l).erase x else c.phiOf q := by
  simp only [removeAt, Cert.phiOf, Std.HashMap.getD_insert]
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
    · rename_i h; simp [h]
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

/-- **Removing a trivial parameter keeps the certificate consistent.** -/
theorem tryRemove_ok {c : Cert} (hc : CertOk f bs c) (l : Label) (x : ATemp) :
    CertOk f bs (tryRemove (predsOf f) (defsOf f bs) c l x) := by
  unfold tryRemove
  dsimp only
  split
  · rename_i hg
    obtain ⟨hkp, hxl⟩ := hg
    split
    · rename_i v hv
      obtain ⟨hvk, hws⟩ := trivialVal_spec hv
      have hxf : x.1.isFlt = false := by
        cases hb : f.block l with
        | none => rw [hc.nophi l hb] at hxl; cases hxl
        | some b => exact ((hc.params l b hb).2 x hxl).2
      refine ⟨hc.base, hc.modN, ?_, ?_, ?_, ?_⟩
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
        have hb' : (removeAt c l x (Env.get (c.env l) x) v).baseOf l₁ = c.baseOf l₁ := rfl
        rw [hb', env_removeAt hkp, env_removeAt hkp, get_subE hxf, get_envAfter_subE hxf hkp]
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
          · rw [if_neg htl] at hyf
            rw [hc.edge l₁ b₁ hb₁ e he cb hcb y hy hyp hyf]
        · simp only [hyx, ↓reduceIte]
          apply hc.edge l₁ b₁ hb₁ e he cb hcb y hy hyp
          split at hyf
          · rename_i htl
            rw [htl]
            exact fun h => hyf (List.mem_erase_of_ne hyx |>.mpr h)
          · exact hyf
    · exact hc
  · exact hc

theorem removePass_ok : ∀ (labels : List Label) {c : Cert}, CertOk f bs c →
    CertOk f bs (removePass labels (predsOf f) (defsOf f bs) c) := by
  intro labels
  induction labels with
  | nil => intro c h; exact h
  | cons l labels ih =>
    intro c h
    simp only [removePass, List.foldl_cons] at ih ⊢
    apply ih
    have : ∀ (xs : List ATemp) (c : Cert), CertOk f bs c →
        CertOk f bs (xs.foldl (fun c x => tryRemove (predsOf f) (defsOf f bs) c l x) c) := by
      intro xs
      induction xs with
      | nil => intro c h; exact h
      | cons x xs ih' => intro c h; exact ih' _ (tryRemove_ok h l x)
    exact this _ _ h

theorem removeLoop_ok (labels : List Label) : ∀ (n : Nat) (c : Cert), c.size labels = n → CertOk f bs c →
    CertOk f bs (removeLoop labels (predsOf f) (defsOf f bs) c) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hn h
    rw [removeLoop]
    dsimp only
    split
    · rename_i hlt
      exact ih _ (hn ▸ hlt) _ rfl (removePass_ok labels h)
    · exact removePass_ok labels h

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
  exact removeLoop_ok _ _ _ rfl h0

/-- **The certificate is consistent**, for a function with distinct block
parameters and no edge to its entry. -/
theorem cert_consistent (hpn : ∀ l b, f.block l = some b → b.params.Nodup)
    (hent : ∀ l b, (l, b) ∈ f.blocks → ∀ e ∈ b.term.edges, e.target ≠ f.entry) : Consistent f (cert f) := by
  have hc := cert_ok hpn hent
  refine ⟨fun x hx => hc.modN ▸ lt_modulus hx, fun l b hb => (hc.params l b hb).1, ?_, hc.edge⟩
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
  simp only [ok, Bool.and_eq_true, (checkFunc_iff f).mpr hf, List.all_eq_true, decide_eq_true_eq,
    hasPred_pre hf, Bool.not_false, and_true, true_and]
  exact hnd

/-- The certificate of a function construction meets satisfies `CertOk`. -/
theorem cf_ok {f : Func} (hok : ok f = true) : CertOk (pre f) (bases (pre f).blocks) (cert (pre f)) := by
  simp only [ok, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨_, hnd⟩, hp⟩ := hok
  apply cert_ok
  · intro l b hb
    rcases mem_pre_blocks (Func.block_mem hb) with h | rfl
    · exact hnd _ h
    · simp [entryBlock]
  · exact hasPred_false hp

end VerifiedCC.Proof.Ssa
