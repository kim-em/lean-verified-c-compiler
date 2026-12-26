/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer.Basic

/-!
# The link at a bias (milestone 6)

Moving every component's pieces by `β` moves the linked program's pieces
by `β` (`link_rebase`) and keeps it well formed (`wf_rebase`) when the
moved pieces still end by `2 ^ 47`; the fit of the foreign definitions
(`objsFit_rebase`, `declsFit_rebase`) and our sections' placements
(`placements_rebase`) follow. Nothing here is trusted.
-/

namespace VerifiedCC.Target.PieTransfer

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck

namespace Rebase

theorem zip_tail_map {α β : Type} (f : α → β) (l : List α) :
    (l.map f).zip (l.map f).tail = (l.zip l.tail).map (fun x => (f x.1, f x.2)) := by
  rw [← List.map_tail, List.zip_map]; rfl

/-- **The moved program is well formed.** -/
theorem wf_rebase {L : Linked} (h : L.wfErrors = []) {β : Nat} (hβ : Rebase.Fits β L) :
    (L.rebase β).wfErrors = [] := by
  simp only [Linked.wfErrors, List.append_eq_nil_iff] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨ho, hh⟩, hd⟩, hc⟩, hq⟩, ha⟩, hm⟩ := h
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ha⟩, ?_⟩
  · rw [linked_pieces, zip_tail_map, List.filterMap_map]
    rw [List.filterMap_eq_nil_iff] at ho ⊢
    intro x hx
    have := ho x hx
    simp only [Function.comp_def, piece_hi, piece_base, piece_kind] at this ⊢
    revert this
    split <;> split <;> first | (intro h; exact h) | omega | (intro h; cases h) | skip
    all_goals rename_i h1 h2; exact absurd ⟨by omega, h1.2⟩ h2
  · have : (L.rebase β).pieces.all (fun x => decide (x.hi ≤ 2 ^ 47)) = true := by
      rw [List.all_eq_true]
      intro p hp
      obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hp
      have := hβ q hq'
      simp only [piece_hi, decide_eq_true_eq]; omega
    rw [this]; rfl
  · simpa [List.flatMap_map] using hd
  · rw [List.filterMap_eq_nil_iff] at hc ⊢
    intro p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hp
    have := hc q hq'
    revert this; simp only [piece_dirs, piece_kind]; split <;> simp_all
  · rw [List.filterMap_eq_nil_iff] at hq ⊢
    intro p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hp
    have := hq q hq'
    revert this; simp only [piece_dirs, piece_foreign]; split <;> simp_all
  · simp only [List.flatMap_eq_nil_iff, List.map_eq_nil_iff, linked_pieces, List.mem_map] at hm ⊢
    rintro _ ⟨q, hq', rfl⟩ d hd
    exact hm q hq' d hd

theorem objsFit_rebase (L : Linked) (F : Open.Iface) (β : Nat) :
    Open.objsFit (L.rebase β) F = Open.objsFit L F := rfl

theorem placements_rebase (units : List CompiledUnit) (ours : List Component) (β : Nat) :
    placements units (ours.map (·.rebase β)) = (placements units ours).map (fun x => (x.1, x.2 + β)) := by
  unfold placements
  induction units generalizing ours with
  | nil => simp
  | cons u us ih =>
    cases ours with
    | nil => simp
    | cons c cs =>
      simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_append]
      rw [← ih cs]
      congr 1
      simp only [comp_pieces]
      generalize u.pieces = ps
      generalize c.pieces = qs
      induction ps generalizing qs with
      | nil => simp
      | cons p ps ih2 => cases qs <;> simp [ih2]

theorem addrNat_rebase {L : Linked} (hwf : L.wfErrors = []) {β : Nat} (hβ : Rebase.Fits β L) (l : Label) :
    Open.addrNat (L.rebase β) l = (Open.addrNat L l).map (· + β) := by
  unfold Open.addrNat
  rw [addr]
  cases ha : L.addr l with
  | none => rfl
  | some a =>
    show some ((a + Int64.ofNat β).toBitVec.toNat) = some (a.toBitVec.toNat + β)
    rw [(addr_nat hwf hβ ha).2.1]

theorem ourMentions_rebase (L : Linked) (β : Nat) : Open.ourMentionsOf (L.rebase β) = Open.ourMentionsOf L := by
  simp only [Open.ourMentionsOf, linked_pieces, List.filter_map, List.flatMap_map, Function.comp_def,
    piece_foreign, piece_mentions]

theorem objRanges_eq (L : Linked) (keep : Label → Bool) : Open.objRanges L keep =
    L.symbols.filterMap fun d => if d.func || !keep d.name then none else
      (Open.addrNat L d.name).map fun a => (a, a + d.size) := by
  simp only [Open.objRanges, Open.addrNat, Option.map_map]
  rfl

theorem objRanges_rebase {L : Linked} (hwf : L.wfErrors = []) {β : Nat} (hβ : Rebase.Fits β L)
    (keep : Label → Bool) : Open.objRanges (L.rebase β) keep = (Open.objRanges L keep).map (rebaseRange β) := by
  rw [objRanges_eq, objRanges_eq, linked_symbols, List.map_filterMap]
  congr 1
  funext d
  split
  · rfl
  · rw [addrNat_rebase hwf hβ]
    cases Open.addrNat L d.name <;> simp [rebaseRange, Nat.add_right_comm]

/-- `declsFit` (f) is kept by the move: the tails, the source extents,
the recorded ranges, and the address of each label with an alignment
row and no sized row (compared with every tail's end) all move by `β`. -/
theorem declsFitTail_rebase {L : Linked} {F : Open.Iface} {β : Nat} (hwf : L.wfErrors = [])
    (hβ : Rebase.Fits β L)
    (h : (L.commonTails.isEmpty ||
      F.objAligns.all (fun (l, _) => F.objs.any (·.1 == l) ||
        match Open.addrNat L l with
        | some a => L.commonTails.all fun (_, thi) => decide (thi ≤ a)
        | none => false) &&
      ((F.objs.filterMap fun (l, n, _) => (Open.addrNat L l).map fun a => (a, a + n)) ++
        Open.objRanges L F.declares).all
        fun (lo, hi) => L.commonTails.all fun (tlo, thi) => decide (hi ≤ tlo) || decide (thi ≤ lo)) = true) :
    ((L.rebase β).commonTails.isEmpty ||
      F.objAligns.all (fun (l, _) => F.objs.any (·.1 == l) ||
        match Open.addrNat (L.rebase β) l with
        | some a => (L.rebase β).commonTails.all fun (_, thi) => decide (thi ≤ a)
        | none => false) &&
      ((F.objs.filterMap fun (l, n, _) => (Open.addrNat (L.rebase β) l).map fun a => (a, a + n)) ++
        Open.objRanges (L.rebase β) F.declares).all
        fun (lo, hi) => (L.rebase β).commonTails.all fun (tlo, thi) => decide (hi ≤ tlo) || decide (thi ≤ lo)) =
      true := by
  have hS : (F.objs.filterMap fun (l, n, _) => (Open.addrNat (L.rebase β) l).map fun a => (a, a + n)) =
      (F.objs.filterMap fun (l, n, _) => (Open.addrNat L l).map fun a => (a, a + n)).map (rebaseRange β) := by
    rw [List.map_filterMap]
    congr 1
    funext x
    obtain ⟨l, n, _⟩ := x
    simp only [addrNat_rebase hwf hβ]
    cases Open.addrNat L l <;> simp [rebaseRange, Nat.add_right_comm]
  rw [hS, objRanges_rebase hwf hβ, ← List.map_append, linked_commonTails, List.isEmpty_map]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_map] at h ⊢
  rcases h with h | ⟨ha, hr⟩
  · exact .inl h
  · refine .inr ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨l, al⟩ := x
      rcases ha _ hx with h1 | h1
      · exact .inl h1
      · refine .inr ?_
        simp only [addrNat_rebase hwf hβ] at h1 ⊢
        cases e : Open.addrNat L l with
        | none => simp [e] at h1
        | some a =>
          simp only [e, Option.map_some, List.all_eq_true, List.mem_map, decide_eq_true_eq] at h1 ⊢
          rintro _ ⟨⟨tlo, thi⟩, ht, rfl⟩
          have := h1 _ ht
          simp only [rebaseRange] at this ⊢
          omega
    rintro _ ⟨⟨lo, hi⟩, hr', rfl⟩ _ ⟨⟨tlo, thi⟩, ht, rfl⟩
    have := hr _ hr' _ ht
    simp only [rebaseRange] at this ⊢
    rcases this with h | h
    · exact .inl (decide_eq_true (Nat.add_le_add_right (of_decide_eq_true h) β))
    · exact .inr (decide_eq_true (Nat.add_le_add_right (of_decide_eq_true h) β))

theorem declsFit_rebase {L : Linked} {F : Open.Iface} {β : Nat} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L)
    (hal : ∀ x ∈ F.objs, x.2.2 ∣ β) (hal' : ∀ x ∈ F.objAligns, x.2 ∣ β) (h : Open.declsFit L F = true) :
    Open.declsFit (L.rebase β) F = true := by
  have hA := addrNat_rebase hwf hβ
  unfold Open.declsFit at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  obtain ⟨h, h6⟩ := h
  refine ⟨?_, declsFitTail_rebase hwf hβ h6⟩
  rw [ourMentions_rebase]
  simp only [hA, Bool.and_eq_true, List.all_eq_true, linked_symbols, linked_externs, linked_pieces,
    List.any_map] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun l hl => by simpa using h5 l hl⟩
  · intro x hx
    have h1x := h1 x hx
    have hd := hal x hx
    obtain ⟨l, n, al⟩ := x
    simp only at h1x hd ⊢
    cases e : Open.addrNat L l with
    | none => simp [e] at h1x
    | some a =>
      simp only [e, Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        Function.comp_def, piece_foreign, piece_kind, piece_base, piece_hi] at h1x ⊢
      obtain ⟨h0, ⟨ha, p, hp, ⟨hf, hb⟩, hh⟩, hs⟩ := h1x
      refine ⟨h0, ⟨by rw [Nat.add_mod, ha, Nat.mod_eq_zero_of_dvd hd]; simp, p, hp, ⟨hf, by simp; omega⟩, by omega⟩, hs⟩
  · intro x hx y hy
    have := h2 x hx y hy
    obtain ⟨l, n, _⟩ := x
    obtain ⟨l', n', _⟩ := y
    cases e : Open.addrNat L l <;> cases e' : Open.addrNat L l' <;> simp only [e, e', Option.map_some, Option.map_none] at this ⊢
    · trivial
    · trivial
    · trivial
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
  · intro g hg
    have := h3 g hg
    cases e : Open.addrNat L g with
    | none => simp [e] at this
    | some a =>
      simp only [e, Option.map_some, List.any_eq_true, Function.comp_def, Bool.and_eq_true, decide_eq_true_eq,
        piece_foreign, piece_kind, piece_base, piece_hi, piece_labels] at this ⊢
      obtain ⟨⟨p, hp, ⟨hf, hb⟩, hh⟩, hs⟩ := this
      exact ⟨⟨p, hp, ⟨hf, by simp; omega⟩, by omega⟩, hs⟩
  · intro x hx
    have h4x := h4 x hx
    have hd := hal' x hx
    obtain ⟨l, al⟩ := x
    simp only at h4x hd ⊢
    cases e : Open.addrNat L l with
    | none => simp [e] at h4x
    | some a =>
      simp only [e, Option.map_some, decide_eq_true_eq] at h4x ⊢
      exact ⟨h4x.1, by rw [Nat.add_mod, h4x.2, Nat.mod_eq_zero_of_dvd hd]; simp⟩

/-! ### The link of the moved components -/

theorem zipIdx_map {α γ : Type} (f : α → γ) : ∀ (l : List α) (n : Nat),
    (l.map f).zipIdx n = (l.zipIdx n).map (fun x => (f x.1, x.2))
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_cons, zipIdx_map f l (n + 1)]

variable (β : Nat)

theorem defsOf_rebase (cs : List Component) (l : Label) : defsOf (cs.map (·.rebase β)) l = defsOf cs l := by
  simp [defsOf, zipIdx_map, List.flatMap_map]

theorem winner_rebase (cs : List Component) (l : Label) : winner (cs.map (·.rebase β)) l = winner cs l := by
  simp [winner, defsOf_rebase]

theorem preempted_rebase (cs : List Component) (i : Nat) (l : Label) :
    preempted (cs.map (·.rebase β)) i l = preempted cs i l := by
  simp [preempted, winner_rebase]

theorem erase_rebase (cs : List Component) (i : Nat) (p : Piece) (c : Component) :
    erase (cs.map (·.rebase β)) i (p.rebase β) (c.rebase β) = (erase cs i p c).rebase β := by
  simp only [erase, preempted_rebase, comp_defs, comp_foreign, piece_dirs]; rfl

theorem insertBy_rebase (x : Piece) : ∀ (l : List Piece),
    insertBy (·.base) (x.rebase β) (l.map (·.rebase β)) = (insertBy (·.base) x l).map (·.rebase β)
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, insertBy, piece_base]
    by_cases h : x.base ≤ y.base
    · simp [h]
    · simp [h, insertBy_rebase x ys]

theorem sortBy_rebase (l : List Piece) :
    sortBy (·.base) (l.map (·.rebase β)) = (sortBy (·.base) l).map (·.rebase β) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sortBy, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, insertBy_rebase]

theorem flatMap_map_out {α γ δ : Type} (g : γ → δ) (F : α → List γ) (l : List α) :
    l.flatMap (fun x => (F x).map g) = (l.flatMap F).map g := by
  rw [List.map_flatMap]

/-- The linked program `link` builds before it keeps the read-only
ranges (its first `let`-bound `L`). -/
def linkL0 (cs : List Component) (envRet : Label) : Linked :=
  let names := (cs.flatMap (·.defs)).map (·.name) |>.eraseDups
  let pieces := sortBy (·.base) (cs.zipIdx.flatMap fun (c, i) => c.pieces.map fun p => erase cs i p c)
  let wins := names.filterMap fun l => (winner cs l).map fun (i, d) => ((cs[i]?.map Component.foreign).getD true, d)
  { pieces
    externs := wins.filterMap fun (f, d) => if f && d.func then d.arity.map (d.name, ·) else none
    exported := wins.filterMap fun (f, d) => if !f && d.func then some d.name else none
    envRet
    symbols := wins.map (·.2)
    vols := (cs.filter (!·.foreign)).flatMap Component.ownVols
    relro := []
    profile := .exe
    got := gotKept cs
    fixedLoad := cs.any (·.fixedLoad) }

/-- The linked program a successful `link` returns: its `let`-bound `L`
(`linkL0`, with no ranges) with the kept RELRO ranges filled in. -/
def linkL (cs : List Component) (envRet : Label) : Linked :=
  { linkL0 cs envRet with relro := Linked.relroKept (Linked.relroCandidates cs) cs (linkL0 cs envRet) }

theorem linkL_pieces (cs : List Component) (envRet : Label) :
    (linkL cs envRet).pieces = (linkL0 cs envRet).pieces := rfl

def multiErrs (cs : List Component) : List LinkError :=
  let names := (cs.flatMap (·.defs)).map (·.name) |>.eraseDups
  names.filterMap fun l =>
    if ((defsOf cs l).filter (!·.2.weak)).length ≤ 1 then none else some (LinkError.multiplyDefined l)

def undefErrs (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) =>
    if c.foreign then [] else (c.refs.eraseDups.filter fun l => (winner cs l).isNone).map (LinkError.undefinedRef i)

def notLabelErrs (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) =>
    (c.defs.filter fun d => d.name ∉ c.labels).map fun d => LinkError.defNotLabel i d.name

def noArityErrs (cs : List Component) : List LinkError :=
  ((cs.filter (!·.foreign)).flatMap Component.mentions).eraseDups.filterMap fun l =>
    match winner cs l with
    | some (i, d) =>
      if (cs[i]?.map Component.foreign).getD true && d.func && d.arity.isNone then some (LinkError.noArity l) else none
    | none => none

def envErrs (cs : List Component) (envRet : Label) : List LinkError :=
  if (linkL0 cs envRet).pieces.any fun p => p.foreign && p.kind == .text && envRet ∈ p.labels then []
  else [LinkError.envRet envRet]

def roObjErrs (cs : List Component) (envRet : Label) : List LinkError :=
  (linkL0 cs envRet).readOnlyObjects cs

def linkErrs (cs : List Component) (envRet : Label) : List LinkError :=
  multiErrs cs ++ undefErrs cs ++ notLabelErrs cs ++ noArityErrs cs ++ (linkL0 cs envRet).wfErrors ++
    envErrs cs envRet ++ roObjErrs cs envRet

theorem link_eq (cs : List Component) (envRet : Label) :
    link cs envRet = if (linkErrs cs envRet).isEmpty then .ok (linkL cs envRet) else .error (linkErrs cs envRet) :=
  rfl

theorem map_rebase_comp {α : Type} (g : α → Piece) (l : List α) :
    l.map (fun x => (g x).rebase β) = (l.map g).map (·.rebase β) := by
  rw [List.map_map]; rfl

theorem ownVols_rebase (c : Component) : (c.rebase β).ownVols = c.ownVols := by
  simp only [Component.ownVols, Component.instrLabels, comp_pieces, comp_defs, List.flatMap_map, piece_dirs]
  rfl

theorem gotOf_rebase (cs : List Component) : gotOf (cs.map (·.rebase β)) = (gotOf cs).map (rebaseSlot β) := by
  simp [gotOf, List.flatMap_map, List.map_flatMap]

theorem rebaseSlot_fst (s : Label × Nat) : (rebaseSlot β s).1 = s.1 := rfl

theorem rebaseSlot_snd (s : Label × Nat) : (rebaseSlot β s).2 = s.2 + β := rfl

theorem shift_lt_shift (a b k : Nat) : (a + β < b + β + k) = (a < b + k) := propext (by omega)

theorem shift_le_shift (a b k : Nat) : (a + β + k ≤ b + β) = (a + k ≤ b) := propext (by omega)

theorem gotSlotBad_rebase (c : Component) (all : List (Label × Nat)) (ours : List Label) (n : Label) (a : Nat) :
    (c.rebase β).gotSlotBad (all.map (rebaseSlot β)) ours n (a + β) = c.gotSlotBad all ours n a := by
  simp only [Component.gotSlotBad, comp_foreign, comp_pieces, List.any_map, Function.comp_def, piece_kind,
    piece_base, piece_hi, Nat.add_le_add_iff_right, shift_le_shift, List.filter_map, List.length_map, rebaseSlot,
    shift_lt_shift]

/-- **The kept GOT slots move with the bias**: the slots and the pieces
they must lie in all move by `β`, so the same slots are kept, moved. -/
theorem gotKept_rebase (cs : List Component) :
    gotKept (cs.map (·.rebase β)) = (gotKept cs).map (rebaseSlot β) := by
  simp only [gotKept, gotOf_rebase, List.isEmpty_map]
  split
  · rfl
  simp only [List.flatMap_map, List.filter_map, comp_foreign, comp_defs, comp_labels,
    comp_gotSlots, Function.comp_def, rebaseSlot_fst, rebaseSlot_snd, gotSlotBad_rebase, List.map_flatMap]

theorem linkL0_rebase (cs : List Component) (envRet : Label) :
    linkL0 (cs.map (·.rebase β)) envRet = (linkL0 cs envRet).rebase β := by
  unfold linkL0
  simp only [winner_rebase, zipIdx_map, List.flatMap_map, comp_defs, comp_foreign,
    comp_pieces, List.map_map, Function.comp_def, erase_rebase, List.getElem?_map, Option.map_map,
    List.filter_map, ownVols_rebase]
  simp only [map_rebase_comp, flatMap_map_out, sortBy_rebase, gotKept_rebase, List.any_map, Function.comp_def,
    comp_fixedLoad]
  rfl

theorem multiErrs_rebase (cs : List Component) : multiErrs (cs.map (·.rebase β)) = multiErrs cs := by
  simp [multiErrs, defsOf_rebase, List.flatMap_map]

theorem undefErrs_rebase (cs : List Component) : undefErrs (cs.map (·.rebase β)) = undefErrs cs := by
  simp [undefErrs, zipIdx_map, List.flatMap_map, comp_refs, winner_rebase]

theorem notLabelErrs_rebase (cs : List Component) : notLabelErrs (cs.map (·.rebase β)) = notLabelErrs cs := by
  simp [notLabelErrs, zipIdx_map, List.flatMap_map, comp_labels]

theorem noArityErrs_rebase (cs : List Component) : noArityErrs (cs.map (·.rebase β)) = noArityErrs cs := by
  simp [noArityErrs, List.filter_map, List.flatMap_map, comp_mentions, winner_rebase, List.getElem?_map,
    Option.map_map, Function.comp_def]

theorem envErrs_rebase (cs : List Component) (envRet : Label) :
    envErrs (cs.map (·.rebase β)) envRet = envErrs cs envRet := by
  simp only [envErrs, linkL0_rebase, linked_pieces, List.any_map, Function.comp_def, piece_foreign, piece_kind,
    piece_labels]
  rfl

/-- **The `.rodata` verdict is kept at the bias**: when no object our
units may modify meets a `.rodata` range (`Linked.readOnlyObjects`), none
does after the move, since the ranges and the objects' addresses all move
by `β`. -/
theorem readOnlyObjects_rebase {L : Linked} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L) {cs : List Component}
    (h : L.readOnlyObjects cs = []) : (L.rebase β).readOnlyObjects (cs.map (·.rebase β)) = [] := by
  unfold Linked.readOnlyObjects at h ⊢
  by_cases hk : L.ofKind .rodata = []
  · rw [ofKind, hk]; rfl
  · have hk' : (L.rebase β).ofKind .rodata ≠ [] := by rw [ofKind]; simpa using hk
    simp only [hk', ↓reduceIte]
    simp only [hk, ↓reduceIte] at h
    rw [hulls]
    simp only [List.filter_map, List.flatMap_map, Function.comp_def, comp_foreign, comp_writable]
    rw [List.filterMap_eq_nil_iff] at h ⊢
    intro x hx
    have hx' := h x hx
    obtain ⟨l, n⟩ := x
    simp only at hx' ⊢
    rw [addr]
    cases ha : L.addr l with
    | none => rfl
    | some a =>
      rw [ha] at hx'
      dsimp only at hx'
      simp only [Option.map_some, (addr_nat hwf hβ ha).2.1]
      have hC : ((L.hulls .rodata).all fun r => a.toBitVec.toNat + n ≤ r.1 ∨ r.2 ≤ a.toBitVec.toNat) = true := by
        apply Classical.byContradiction; intro hc; simp only [hc, ↓reduceIte] at hx'; cases hx'
      have hC' : ((L.hulls .rodata).map (rebaseRange β)).all
          (fun r => a.toBitVec.toNat + β + n ≤ r.1 ∨ r.2 ≤ a.toBitVec.toNat + β) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq] at hC
        rw [List.all_eq_true]
        intro r' hr'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        have := hC r hr
        exact decide_eq_true (by simp only [rebaseRange]; omega)
      simp only [hC', ↓reduceIte]

theorem roObjErrs_rebase {cs : List Component} {envRet : Label} (hwf : (linkL0 cs envRet).wfErrors = [])
    (hβ : Rebase.Fits β (linkL0 cs envRet)) (h : roObjErrs cs envRet = []) :
    roObjErrs (cs.map (·.rebase β)) envRet = [] := by
  unfold roObjErrs at h ⊢
  rw [linkL0_rebase]
  exact readOnlyObjects_rebase β hwf hβ h

theorem writableExtents_rebase {L : Linked} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L)
    (cs : List Component) :
    (L.rebase β).writableExtents (cs.map (·.rebase β)) =
      (L.writableExtents cs).map fun (a, b) => (a + β, b + β) := by
  rw [Linked.writableExtents_eq, Linked.writableExtents_eq]
  simp only [List.filter_map, List.flatMap_map, Function.comp_def, comp_foreign, comp_writable]
  rw [List.map_filterMap]
  congr 1
  funext ⟨l, n⟩
  rw [addr]
  cases ha : L.addr l with
  | none => rfl
  | some a =>
    simp only [Option.map_some, (addr_nat hwf hβ ha).2.1, Nat.add_right_comm]

/-- `relroKept`'s writable-extent filter, of candidates moved by `β`. -/
theorem relroKept_rebase_of {L : Linked} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L) (cs : List Component)
    (rs : List (Nat × Nat)) :
    Linked.relroKept (rs.map (rebaseRange β)) (cs.map (·.rebase β)) (L.rebase β) =
      (Linked.relroKept rs cs L).map (rebaseRange β) := by
  rw [Linked.relroKept_eq, Linked.relroKept_eq, writableExtents_rebase β hwf hβ, List.filter_map]
  congr 1
  apply List.filter_congr
  intro ⟨lo, hi⟩ _
  simp only [Function.comp_def, rebaseRange, List.all_map, Nat.add_le_add_iff_right]

theorem relroCandidates_rebase (cs : List Component) :
    Linked.relroCandidates (cs.map (·.rebase β)) = (Linked.relroCandidates cs).map (rebaseRange β) := by
  unfold Linked.relroCandidates
  rw [zipIdx_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext ⟨c, i⟩
  simp only [comp_relro, List.filter_map]
  congr 1
  apply List.filter_congr
  intro ⟨lo, hi⟩ _
  simp only [Function.comp_def, rebaseRange, List.any_map, comp_pieces, piece_hi, piece_base,
    Nat.add_lt_add_iff_right]

theorem relroKept_rebase {L : Linked} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L) (cs : List Component) :
    Linked.relroKept (Linked.relroCandidates (cs.map (·.rebase β))) (cs.map (·.rebase β)) (L.rebase β) =
      (Linked.relroKept (Linked.relroCandidates cs) cs L).map (rebaseRange β) := by
  rw [relroCandidates_rebase, relroKept_rebase_of β hwf hβ]

theorem linkL_rebase {cs : List Component} {envRet : Label} (hwf : (linkL0 cs envRet).wfErrors = [])
    (hβ : Rebase.Fits β (linkL0 cs envRet)) :
    linkL (cs.map (·.rebase β)) envRet = (linkL cs envRet).rebase β := by
  unfold linkL
  rw [linkL0_rebase, relroKept_rebase β hwf hβ]
  rfl

theorem link_rebase {cs : List Component} {envRet : Label} {L : Linked} (h : link cs envRet = .ok L) {β : Nat}
    (hβ : Rebase.Fits β L) : link (cs.map (·.rebase β)) envRet = .ok (L.rebase β) := by
  rw [link_eq] at h ⊢
  split at h
  · rename_i hE
    have hL : linkL cs envRet = L := by injection h
    subst hL
    have hE' : linkErrs cs envRet = [] := List.isEmpty_iff.mp hE
    simp only [linkErrs, List.append_eq_nil_iff] at hE'
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hE'
    have hβ0 : Rebase.Fits β (linkL0 cs envRet) := fun p hp => hβ p (by rw [linkL_pieces]; exact hp)
    have : linkErrs (cs.map (·.rebase β)) envRet = [] := by
      simp only [linkErrs, List.append_eq_nil_iff, multiErrs_rebase, undefErrs_rebase,
        notLabelErrs_rebase, noArityErrs_rebase, envErrs_rebase, linkL0_rebase]
      refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, wf_rebase h5 hβ0⟩, h6⟩, ?_⟩
      exact roObjErrs_rebase β h5 hβ0 h7
    rw [this, linkL_rebase β h5 hβ0]; rfl
  · cases h

end Rebase

end VerifiedCC.Target.PieTransfer
