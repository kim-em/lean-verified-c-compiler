/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Proof.Lc.Seek

/-!
# The paths `setPaths` gives the `goto`s

`setPaths B` changes only the paths of the `goto`s of a statement: it keeps
its binders, labels and checks, and its labelled statements (`Lc.Stmt.cands`,
`Lc.seek`) are those of the statement, with `setPaths B` applied inside the
frames and to the target, through the same scopes.

`setPaths_gotosOk`: on a body whose binders are distinct and whose `goto`s
all have a label, `setPaths b b` passes `Lc.Stmt.gotosOk`.
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.IR VerifiedCC.IR.Lc VerifiedCC.Compile.Lower

/-! ### Structural facts -/

/-- Apply a statement map to the statements inside a frame. -/
def PathFrame.map (f : Lc.Stmt → Lc.Stmt) : Lc.PathFrame → Lc.PathFrame
  | .seq b => .seq (f b)
  | .block => .block
  | .loop b => .loop (f b)
  | .scope ss => .scope ss

theorem scopes_map (f : Lc.Stmt → Lc.Stmt) :
    ∀ fs : List Lc.PathFrame, Lc.PathFrame.scopes (fs.map (PathFrame.map f)) = Lc.PathFrame.scopes fs
  | [] => rfl
  | .seq _ :: fs | .block :: fs | .loop _ :: fs | .scope _ :: fs => by
    simp [PathFrame.map, Lc.PathFrame.scopes, scopes_map f fs]

theorem binders_setPaths (B : Lc.Stmt) : ∀ s : Lc.Stmt, (setPaths B s).binders = s.binders := by
  intro s; induction s <;> simp_all [setPaths, Lc.Stmt.binders]

theorem labels_setPaths (B : Lc.Stmt) : ∀ s : Lc.Stmt, (setPaths B s).labels = s.labels := by
  intro s; induction s <;> simp_all [setPaths, Lc.Stmt.labels]

theorem jumpFree_setPaths (B : Lc.Stmt) : ∀ s : Lc.Stmt, (setPaths B s).jumpFree = s.jumpFree := by
  intro s; induction s <;> simp_all [setPaths, Lc.Stmt.jumpFree]

theorem setPaths_of_jumpFree (B : Lc.Stmt) : ∀ {s : Lc.Stmt}, s.jumpFree = true → setPaths B s = s := by
  intro s; induction s <;> simp_all [setPaths, Lc.Stmt.jumpFree]

theorem hits_setPaths (B : Lc.Stmt) (J : JumpTo) (t : Lc.Stmt) : J.hits (setPaths B t) = J.hits t := by
  cases J <;> cases t <;> rfl

theorem isCase_setPaths (B : Lc.Stmt) (t : Lc.Stmt) : (setPaths B t).isCase = t.isCase := by
  cases t <;> rfl

theorem caseRange_setPaths (B : Lc.Stmt) (t : Lc.Stmt) : (setPaths B t).caseRange = t.caseRange := by
  cases t <;> rfl

/-- The map `setPaths B` makes of a labelled statement with its frames. -/
def mapCand (B : Lc.Stmt) (p : List Lc.PathFrame × Lc.Stmt) : List Lc.PathFrame × Lc.Stmt :=
  (p.1.map (PathFrame.map (setPaths B)), setPaths B p.2)

theorem map_cons_mapCand (B : Lc.Stmt) (fr : Lc.PathFrame) (l : List (List Lc.PathFrame × Lc.Stmt)) :
    ((l.map (mapCand B)).map fun p => (PathFrame.map (setPaths B) fr :: p.1, p.2)) =
      (l.map fun p => (fr :: p.1, p.2)).map (mapCand B) := by
  simp [mapCand]

/-- **The labelled statements of `setPaths B s`** are those of `s`, mapped. -/
theorem cands_setPaths (B : Lc.Stmt) (sw : Bool) :
    ∀ s : Lc.Stmt, (setPaths B s).cands sw = (s.cands sw).map (mapCand B)
  | .label l t | .case l _ _ t | .dflt l t => by
    simp only [setPaths, Lc.Stmt.cands, List.map_cons, cands_setPaths B sw t]; rfl
  | .seq a b => by
    simp only [setPaths, Lc.Stmt.cands, List.map_append, cands_setPaths B sw a, cands_setPaths B sw b]
    rw [← map_cons_mapCand]; rfl
  | .ite _ a b => by
    simp only [setPaths, Lc.Stmt.cands, List.map_append, cands_setPaths B sw a, cands_setPaths B sw b]
  | .block b => by
    simp only [setPaths, Lc.Stmt.cands, cands_setPaths B sw b]
    exact map_cons_mapCand B .block _
  | .loop b => by
    simp only [setPaths, Lc.Stmt.cands, cands_setPaths B sw b]
    exact map_cons_mapCand B (.loop b) _
  | .scope ss b => by
    simp only [setPaths, Lc.Stmt.cands, cands_setPaths B sw b]
    exact map_cons_mapCand B (.scope ss) _
  | .switch _ b => by
    simp only [setPaths, Lc.Stmt.cands, cands_setPaths B sw b]
    split
    · exact map_cons_mapCand B .block _
    · rfl
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .goto _ _ | .dynAlloc .. | .dynFree _ | .dynExit .. | .alloca .. | .callMem .. | .endFull => rfl

/-- **`seek` in `setPaths B s`** finds the target of `seek` in `s`, mapped. -/
theorem seek_setPaths (B : Lc.Stmt) (J : JumpTo) (s : Lc.Stmt) :
    seek J (setPaths B s) = (seek J s).map (mapCand B) := by
  rw [seek_eq_find, seek_eq_find, cands_setPaths, List.find?_map]
  congr 2
  funext p
  simp [Function.comp, mapCand, hits_setPaths]

theorem caseCands_setPaths (B : Lc.Stmt) (s : Lc.Stmt) :
    (setPaths B s).caseCands = s.caseCands.map (mapCand B) := by
  simp only [Lc.Stmt.caseCands, cands_setPaths, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp [Function.comp, mapCand, isCase_setPaths]

theorem isStatic_setPaths (B : Lc.Stmt) : ∀ s : Lc.Stmt, (setPaths B s).isStatic = s.isStatic := by
  intro s; induction s <;> simp_all [setPaths, Lc.Stmt.isStatic]

theorem check_setPaths (B : Lc.Stmt) (ret : Option Sty) :
    ∀ (s : Lc.Stmt) (d : Nat), (setPaths B s).check ret d = s.check ret d := by
  intro s
  induction s with
  | switch e b ih =>
    intro d
    simp only [setPaths, Lc.Stmt.check, ih, caseCands_setPaths, List.all_map]
    congr 1
    apply List.all_congr rfl
    intros
    simp [Function.comp, mapCand, caseRange_setPaths]
  | dynExit ss j ih =>
    intro d
    have hj : (setPaths B j).isJump = j.isJump := by cases j <;> rfl
    simp only [setPaths, Lc.Stmt.check, ih, hj]
  | _ => intro d; simp_all [setPaths, Lc.Stmt.check]

/-! ### `goto` sites -/

/-- The label numbers of the `goto`s of a statement. -/
def gotoTargets : Lc.Stmt → List Nat
  | .goto l _ => [l]
  | .label _ t | .case _ _ _ t | .dflt _ t | .block t | .loop t | .scope _ t | .switch _ t => gotoTargets t
  | .seq a b | .ite _ a b => gotoTargets a ++ gotoTargets b
  | .dynExit _ t => gotoTargets t
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. | .callMem .. | .endFull => []

/-- The `goto`s of a statement, each with the slots of the scopes around
it, outermost first. -/
def gotoSites : Lc.Stmt → List (Nat × List (List SlotId))
  | .goto l _ => [(l, [])]
  | .label _ t | .case _ _ _ t | .dflt _ t | .block t | .loop t | .switch _ t => gotoSites t
  | .scope ss t => (gotoSites t).map fun p => (p.1, ss :: p.2)
  | .seq a b | .ite _ a b => gotoSites a ++ gotoSites b
  | .dynExit _ t => gotoSites t
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. | .callMem .. | .endFull => []

theorem mem_gotoTargets : ∀ {s : Lc.Stmt} {q : Nat × List (List SlotId)}, q ∈ gotoSites s → q.1 ∈ gotoTargets s
  | .goto l _, q, h => by simp_all [gotoSites, gotoTargets]
  | .label _ t, q, h | .case _ _ _ t, q, h | .dflt _ t, q, h | .block t, q, h | .loop t, q, h
  | .switch _ t, q, h => by simpa [gotoTargets] using mem_gotoTargets (s := t) h
  | .scope ss t, q, h => by
    simp only [gotoSites, List.mem_map] at h
    obtain ⟨q', hq', rfl⟩ := h
    simpa [gotoTargets] using mem_gotoTargets hq'
  | .seq a b, q, h | .ite _ a b, q, h => by
    simp only [gotoSites, List.mem_append] at h
    rcases h with h | h
    · simp [gotoTargets, mem_gotoTargets h]
    · simp [gotoTargets, mem_gotoTargets h]
  | .dynExit _ t, q, h => by simpa [gotoTargets] using mem_gotoTargets (s := t) h
  | .skip, _, h | .instr _, _, h | .exit _, _, h | .ret _, _, h | .trap, _, h | .dynAlloc .., _, h
  | .dynFree _, _, h | .alloca .., _, h  | .callMem .., _, h  | .endFull, _, h => by simp [gotoSites] at h

/-- The scopes around a `goto` bind slots the statement binds. -/
theorem gotoSites_binders : ∀ {s : Lc.Stmt} {q : Nat × List (List SlotId)}, q ∈ gotoSites s →
    q.2.flatten.Sublist s.binders
  | .goto l _, q, h => by simp_all [gotoSites]
  | .label _ t, q, h | .case _ _ _ t, q, h | .dflt _ t, q, h | .block t, q, h | .loop t, q, h
  | .switch _ t, q, h => by simpa [Lc.Stmt.binders] using gotoSites_binders (s := t) h
  | .scope ss t, q, h => by
    simp only [gotoSites, List.mem_map] at h
    obtain ⟨q', hq', rfl⟩ := h
    simpa [Lc.Stmt.binders] using (gotoSites_binders hq').append_left ss
  | .seq a b, q, h | .ite _ a b, q, h => by
    simp only [gotoSites, List.mem_append] at h
    rcases h with h | h
    · exact (gotoSites_binders h).trans (List.sublist_append_left _ _)
    · exact (gotoSites_binders h).trans (List.sublist_append_right _ _)
  | .dynExit _ t, q, h => by simpa [Lc.Stmt.binders] using gotoSites_binders (s := t) h
  | .skip, _, h | .instr _, _, h | .exit _, _, h | .ret _, _, h | .trap, _, h | .dynAlloc .., _, h
  | .dynFree _, _, h | .alloca .., _, h  | .callMem .., _, h  | .endFull, _, h => by simp [gotoSites] at h

/-- The path `setPaths B` gives a `goto l`. -/
def pathOf (B : Lc.Stmt) (l : Nat) : List (List SlotId) :=
  match Lc.seek (.label l) B with
  | some (fs, _) => Lc.PathFrame.scopes fs
  | none => []

/-- `gotosOk` of `setPaths B' s` holds if it holds at each `goto`, with the
slots of the scopes around it. -/
theorem gotosOk_setPaths_of_sites (B B' : Lc.Stmt) : ∀ (s : Lc.Stmt) (S₀ : List SlotId),
    (∀ q ∈ gotoSites s, Lc.Stmt.gotosOk B (q.2.reverse.flatten ++ S₀) (.goto q.1 (pathOf B' q.1)) = true) →
    Lc.Stmt.gotosOk B S₀ (setPaths B' s) = true
  | .goto l _, S₀, h => by
    have := h (l, []) (by simp [gotoSites])
    simp only [List.reverse_nil, List.flatten_nil, List.nil_append] at this
    exact this
  | .label _ t, S₀, h | .case _ _ _ t, S₀, h | .dflt _ t, S₀, h | .block t, S₀, h | .loop t, S₀, h
  | .switch _ t, S₀, h => by
    simp only [setPaths, Lc.Stmt.gotosOk]; exact gotosOk_setPaths_of_sites B B' t S₀ h
  | .scope ss t, S₀, h => by
    simp only [setPaths, Lc.Stmt.gotosOk]
    refine gotosOk_setPaths_of_sites B B' t (ss ++ S₀) fun q hq => ?_
    have := h (q.1, ss :: q.2) (by simp only [gotoSites, List.mem_map]; exact ⟨q, hq, rfl⟩)
    simpa using this
  | .seq a b, S₀, h | .ite _ a b, S₀, h => by
    simp only [setPaths, Lc.Stmt.gotosOk, Bool.and_eq_true]
    exact ⟨gotosOk_setPaths_of_sites B B' a S₀ fun q hq => h q (by simp [gotoSites, hq]),
      gotosOk_setPaths_of_sites B B' b S₀ fun q hq => h q (by simp [gotoSites, hq])⟩
  | .dynExit _ t, S₀, h => by
    simp only [setPaths, Lc.Stmt.gotosOk]; exact gotosOk_setPaths_of_sites B B' t S₀ h
  | .skip, _, _ | .instr _, _, _ | .exit _, _, _ | .ret _, _, _ | .trap, _, _ | .dynAlloc .., _, _
  | .dynFree _, _, _ | .alloca .., _, _  | .callMem .., _, _  | .endFull, _, _ => rfl

/-! ### The scopes around a `goto` and on the way to a label -/

/-- The scopes `P` on the way to a label and those `G` around a `goto`
have a common prefix, and the rest of `P` binds no slot of `G`. -/
def Splits (G P : List (List SlotId)) : Prop :=
  ∃ Pc Pe G', P = Pc ++ Pe ∧ G = Pc ++ G' ∧ ∀ x ∈ Pe.flatten, x ∉ G.flatten

theorem splits_disjoint {G P : List (List SlotId)} (h : ∀ x ∈ P.flatten, x ∉ G.flatten) : Splits G P :=
  ⟨[], P, G, rfl, rfl, h⟩

theorem splits_cons {G P : List (List SlotId)} (ss : List SlotId) (h : Splits G P)
    (hd : ∀ x ∈ P.flatten, x ∉ ss) : Splits (ss :: G) (ss :: P) := by
  obtain ⟨Pc, Pe, G', rfl, rfl, hx⟩ := h
  refine ⟨ss :: Pc, Pe, G', rfl, rfl, fun x hxe => ?_⟩
  simp only [List.flatten_cons, List.mem_append, not_or]
  exact ⟨hd x (by simp [List.flatten_append, hxe]), hx x hxe⟩

theorem disj_of_nodup {l₁ l₂ : List SlotId} (h : (l₁ ++ l₂).Nodup) : ∀ x ∈ l₂, x ∉ l₁ := by
  intro x hx h1
  exact (List.nodup_append.1 h).2.2 x h1 x hx rfl

/-- **The key structural lemma.** -/
theorem splits_of_mem : ∀ {s : Lc.Stmt}, s.binders.Nodup → ∀ {q : Nat × List (List SlotId)}
    {p : List Lc.PathFrame × Lc.Stmt}, q ∈ gotoSites s → p ∈ s.cands true →
    Splits q.2 (Lc.PathFrame.scopes p.1)
  | .goto _ _, _, _, _, _, hp => by simp [Lc.Stmt.cands] at hp
  | .label _ t, hn, q, p, hq, hp | .case _ _ _ t, hn, q, p, hq, hp | .dflt _ t, hn, q, p, hq, hp => by
    simp only [Lc.Stmt.cands, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨[], [], q.2, rfl, rfl, by simp⟩
    · exact splits_of_mem (s := t) (by simpa [Lc.Stmt.binders] using hn) hq hp
  | .block t, hn, q, p, hq, hp | .loop t, hn, q, p, hq, hp => by
    simp only [Lc.Stmt.cands, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    simpa [Lc.PathFrame.scopes] using
      splits_of_mem (s := t) (by simpa [Lc.Stmt.binders] using hn) hq hp'
  | .switch _ t, hn, q, p, hq, hp => by
    simp only [Lc.Stmt.cands, ite_true, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    simpa [Lc.PathFrame.scopes] using
      splits_of_mem (s := t) (by simpa [Lc.Stmt.binders] using hn) hq hp'
  | .scope ss t, hn, q, p, hq, hp => by
    simp only [Lc.Stmt.cands, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    simp only [gotoSites, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    simp only [Lc.Stmt.binders] at hn
    simp only [Lc.PathFrame.scopes]
    refine splits_cons ss (splits_of_mem (List.nodup_append.1 hn).2.1 hq' hp') fun x hx => ?_
    exact disj_of_nodup hn x
      ((mem_cands_binders hp').subset (List.mem_append_left _ hx))
  | .seq a b, hn, q, p, hq, hp => by
    simp only [Lc.Stmt.binders] at hn
    simp only [Lc.Stmt.cands, List.mem_append, List.mem_map] at hp
    simp only [gotoSites, List.mem_append] at hq
    have hna := (List.nodup_append.1 hn).1
    have hnb := (List.nodup_append.1 hn).2.1
    rcases hp with ⟨p', hp', rfl⟩ | hp <;> rcases hq with hq | hq
    · simpa [Lc.PathFrame.scopes] using splits_of_mem hna hq hp'
    · simp only [Lc.PathFrame.scopes]
      exact splits_disjoint fun x hx hg => disj_of_nodup hn x
        ((gotoSites_binders hq).subset hg) ((mem_cands_binders hp').subset (List.mem_append_left _ hx))
    · exact splits_disjoint fun x hx hg => disj_of_nodup hn x
        ((mem_cands_binders hp).subset (List.mem_append_left _ hx)) ((gotoSites_binders hq).subset hg)
    · exact splits_of_mem hnb hq hp
  | .ite _ a b, hn, q, p, hq, hp => by
    simp only [Lc.Stmt.binders] at hn
    simp only [Lc.Stmt.cands, List.mem_append] at hp
    simp only [gotoSites, List.mem_append] at hq
    have hna := (List.nodup_append.1 hn).1
    have hnb := (List.nodup_append.1 hn).2.1
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact splits_of_mem hna hq hp
    · exact splits_disjoint fun x hx hg => disj_of_nodup hn x
        ((gotoSites_binders hq).subset hg) ((mem_cands_binders hp).subset (List.mem_append_left _ hx))
    · exact splits_disjoint fun x hx hg => disj_of_nodup hn x
        ((mem_cands_binders hp).subset (List.mem_append_left _ hx)) ((gotoSites_binders hq).subset hg)
    · exact splits_of_mem hnb hq hp
  | .skip, _, _, _, _, hp | .instr _, _, _, _, _, hp | .exit _, _, _, _, _, hp
  | .ret _, _, _, _, _, hp | .dynAlloc .., _, _, _, _, hp | .dynFree _, _, _, _, _, hp | .dynExit .., _, _, _, _, hp
  | .alloca .., _, _, _, _, hp => by simp [Lc.Stmt.cands] at hp

/-! ### The per-`goto` condition -/

theorem mem_reverse_flatten {G : List (List SlotId)} {x : SlotId} : x ∈ G.reverse.flatten ↔ x ∈ G.flatten := by
  simp [List.mem_flatten]

/-- A path that splits from the scopes around a `goto` passes the checks of
`gotosOk` on its kept and entered scopes. -/
theorem kept_ok {G P : List (List SlotId)} (hn : G.flatten.Nodup) (h : Splits G P) :
    (G.reverse.flatten.filter (· ∈ keptSlots G.reverse.flatten P) == keptSlots G.reverse.flatten P &&
      (P.drop (keptScopes G.reverse.flatten P).length).flatten.all (· ∉ G.reverse.flatten)) = true := by
  obtain ⟨Pc, Pe, G', rfl, rfl, hx⟩ := h
  generalize hS : (Pc ++ G').reverse.flatten = S
  have hmem : ∀ x, x ∈ S ↔ x ∈ (Pc ++ G').flatten := fun x => by rw [← hS, mem_reverse_flatten]
  have hk : keptScopes S (Pc ++ Pe) = Pc ++ Pe.takeWhile fun ss => ss.all (· ∈ S) := by
    unfold keptScopes
    apply List.takeWhile_append_of_pos
    intro ss hss
    simp only [List.all_eq_true, decide_eq_true_eq, hmem]
    intro x hxs
    simp only [List.flatten_append, List.mem_append, List.mem_flatten]
    exact Or.inl ⟨ss, hss, hxs⟩
  have hE : ∀ ss ∈ Pe.takeWhile (fun ss => ss.all (· ∈ S)), ss = [] := by
    intro ss hss
    have hp := List.all_eq_true.1 (List.all_takeWhile (l := Pe) (p := fun ss => ss.all (· ∈ S))) ss hss
    have hin := (List.takeWhile_sublist _).subset hss
    simp only [List.all_eq_true, decide_eq_true_eq] at hp
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hxs
    exact hx x (List.mem_flatten.2 ⟨ss, hin, hxs⟩) ((hmem x).1 (hp x hxs))
  have hks : keptSlots S (Pc ++ Pe) = Pc.reverse.flatten := by
    unfold keptSlots
    rw [hk, List.reverse_append, List.flatten_append]
    have : (Pe.takeWhile fun ss => ss.all (· ∈ S)).reverse.flatten = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro x hx'
      obtain ⟨ss, hss, hxs⟩ := List.mem_flatten.1 hx'
      rw [hE ss (List.mem_reverse.1 hss)] at hxs
      simp at hxs
    rw [this, List.nil_append]
  rw [hks, hk]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rw [← hS, List.reverse_append, List.flatten_append, List.filter_append]
    have hn' : (Pc.flatten ++ G'.flatten).Nodup := by simpa [List.flatten_append] using hn
    rw [List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append]
    · intro x hx'; simpa [List.mem_flatten] using hx'
    · intro x hx'
      simp only [decide_eq_true_eq, mem_reverse_flatten]
      exact disj_of_nodup hn' x (mem_reverse_flatten.1 hx')
  · intro x hx' hS'
    rw [List.length_append, List.drop_length_add_append] at hx'
    obtain ⟨ss, hss, hxs⟩ := List.mem_flatten.1 hx'
    exact hx x (List.mem_flatten.2 ⟨ss, List.mem_of_mem_drop hss, hxs⟩) ((hmem x).1 hS')

/-! ### The main theorem -/

/-- **`setPaths b b` passes `gotosOk`**, on a body whose binders are
distinct and each of whose `goto`s has its label. -/
theorem setPaths_gotosOk {b : Lc.Stmt} (hnd : b.binders.Nodup)
    (hg : ∀ l ∈ gotoTargets b, (Lc.seek (.label l) b).isSome) :
    Lc.Stmt.gotosOk (setPaths b b) [] (setPaths b b) = true := by
  apply gotosOk_setPaths_of_sites
  intro q hq
  obtain ⟨⟨fs, t⟩, hs⟩ := Option.isSome_iff_exists.1 (hg q.1 (mem_gotoTargets hq))
  have hsp : Lc.seek (.label q.1) (setPaths b b) = some (mapCand b (fs, t)) := by
    rw [seek_setPaths, hs]; rfl
  have hp : pathOf b q.1 = Lc.PathFrame.scopes fs := by
    unfold pathOf; rw [hs]
  have hn : q.2.flatten.Nodup := hnd.sublist (gotoSites_binders hq)
  have hspl := splits_of_mem hnd hq (mem_of_seek hs).1
  simp only [List.append_nil]
  simp only [Lc.Stmt.gotosOk, hsp, mapCand, scopes_map, hp, beq_self_eq_true, Bool.true_and]
  exact kept_ok hn hspl

end VerifiedCC.Proof.Lower
