/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.UnionAdmit

/-!
# B2: the enumeration covers the pairs the semantics compares

For a full expression that the check covers (`Expr.covered`), consider
every state its evaluation may pass through, with the history of which
node made each touch (`ExprReachH`), and the pairs of touches of
positive size, one a write, that these checks compare there: the
touched footprints of two unsequenced operands (`C.KidsConflict`, and
`C.NoConflict` over finished operands): both were made (`ProducedAt`) at
two positions that the enumeration pairs (`pairs`), `covers_sib`
(`CoversSib`). For an operand's write against the node's own access
(`C.WriteClash`, `C.CompoundNoConflict`), the write was made at a
position the enumeration pairs with the node, which names the own
access (it need not be in a footprint yet), `covers_own` (`CoversOwn`). Size-zero touches (`C.tmpMark`) are exempt; other checks
(`C.AggSrcOverlap`) are not covered here.

The proof keeps an invariant of every state (`St`): each touch in it of
positive size was made, by the history, at an occurrence (`occs`) below
the node it stands for, with at least the sequencing flags that
occurrence requires (`Fits`: a call may settle more).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-! ## Occurrences and pairs, structurally -/

theorem mem_zipIdx_attach {α : Type} {l : List α} {x : α} {i : Nat} :
    (∃ h, ((⟨x, h⟩ : {y // y ∈ l}), i) ∈ l.attach.zipIdx) ↔ l[i]? = some x := by
  constructor
  · rintro ⟨h, hm⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp only [List.getElem?_attach, Option.pmap_eq_some_iff] at hm
    obtain ⟨a, _, hl, he⟩ := hm
    simp only [Subtype.mk.injEq] at he
    rw [he]; exact hl
  · intro hx
    refine ⟨List.mem_of_getElem? hx, ?_⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [List.getElem?_attach, Option.pmap_eq_some_iff]
    exact ⟨x, List.mem_of_getElem? hx, hx, rfl⟩

theorem mem_occs {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {o : Occ} :
    o ∈ occs (.mk n ty cat loc) ↔
      (ownTouch n = some o.write ∧ o = ⟨[], o.write, false, false⟩) ∨
      ∃ i k o', (kids n)[i]? = some k ∧ o' ∈ occs k ∧ o = o'.up n i := by
  rw [occs]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (h | ⟨⟨⟨k, hk⟩, i⟩, hm, o', ho', rfl⟩)
    · left
      split at h
      · rename_i w hw
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨hw, rfl⟩
      · cases h
    · right
      exact ⟨i, k, o', (mem_zipIdx_attach.mp ⟨hk, hm⟩), ho', rfl⟩
  · rintro (⟨hw, he⟩ | ⟨i, k, o', hk, ho', rfl⟩)
    · left
      rw [hw, he]
      simp
    · right
      obtain ⟨h, hm⟩ := mem_zipIdx_attach.mpr hk
      exact ⟨(⟨k, h⟩, i), hm, o', ho', rfl⟩

theorem up_mem_occs {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat}
    {a : Expr} {o : Occ} (ha : (kids n)[i]? = some a) (ho : o ∈ occs a) :
    o.up n i ∈ occs (.mk n ty cat loc) :=
  mem_occs.mpr (.inr ⟨i, a, o, ha, ho, rfl⟩)

theorem own_mem_occs {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {w : Bool}
    (h : ownTouch n = some w) : (⟨[], w, false, false⟩ : Occ) ∈ occs (.mk n ty cat loc) :=
  mem_occs.mpr (.inl ⟨h, rfl⟩)

theorem settlesByCall_settles {n : ExprNode} {i : Nat} (h : settlesByCall n i = true) :
    settles n i = true := by
  unfold settlesByCall at h; split at h
  · rfl
  · cases h

/-- An access settled by a call is settled. -/
theorem occ_byCall_settled : ∀ (k : Expr) {o : Occ}, o ∈ occs k → o.byCall = true → o.settled = true
  | .mk n ty cat loc, o, ho, hb => by
    rcases mem_occs.mp ho with ⟨_, he⟩ | ⟨i, a, o', ha, ho', rfl⟩
    · rw [he] at hb; cases hb
    · have := sizeOf_kids_lt (ty := ty) (cat := cat) (loc := loc) (List.mem_of_getElem? ha)
      simp only [Occ.up, Bool.or_eq_true] at hb ⊢
      rcases hb with hb | hb
      · exact .inl (occ_byCall_settled a ho' hb)
      · exact .inr (settlesByCall_settles hb)
  termination_by k => sizeOf k

/-! ## Coverage of the nodes below a covered one -/

theorem covered_mk {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} :
    Expr.covered (.mk n ty cat loc) = true ↔
      coveredNode n = true ∧ ∀ (i : Nat) (a : Expr), (kids n)[i]? = some a → Expr.covered a = true := by
  rw [Expr.covered]
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i a ha => ?_⟩
    exact h2 ⟨a, List.mem_of_getElem? ha⟩ (List.mem_attach _ _)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨a, ha⟩ _ => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    exact h2 i a hi

theorem covered_kid {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    (h : Expr.covered (.mk n ty cat loc) = true) (ha : (kids n)[i]? = some a) : Expr.covered a = true :=
  (covered_mk.mp h).2 i a ha

theorem covered_node {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (h : Expr.covered (.mk n ty cat loc) = true) : coveredNode n = true :=
  (covered_mk.mp h).1

/-! ## Attribution of footprints to the occurrences that made them -/

/-- The touch `t` fits the occurrence `o`: a write only if `o` may write,
and settled (by a call) wherever `o` is. -/
def Fits (o : Occ) (t : C.Touch) : Prop :=
  (t.write = true → o.write = true) ∧ (o.settled = true → t.settled = true) ∧
    (o.byCall = true → t.byCall = true)

/-- A history of which node made each touch. -/
abbrev Hist := List Nat → C.Touch → Prop

/-- Every touch of `fp` of a positive size was made, by the history `H`,
at an occurrence in `os` (positions counted from the node at `P`) that
it fits. -/
def AttrF (H : Hist) (P : List Nat) (os : List Occ) (fp : C.Footprint) : Prop :=
  ∀ t ∈ fp, t.size = 0 ∨ ∃ o ∈ os, Fits o t ∧ ProducedAt H (P ++ o.pos) t

/-- `AttrF` without the sequencing flags. -/
def AttrW (H : Hist) (P : List Nat) (os : List Occ) (fp : C.Footprint) : Prop :=
  ∀ t ∈ fp, t.size = 0 ∨ ∃ o ∈ os, (t.write = true → o.write = true) ∧ ProducedAt H (P ++ o.pos) t

variable {H H' : Hist} {P : List Nat}

theorem Older.refl (t : C.Touch) : Older t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩

theorem Older.trans {a b c : C.Touch} (h₁ : Older a b) (h₂ : Older b c) : Older a c := by
  obtain ⟨w1, b1, o1, s1, r1, k1, st1, bc1⟩ := h₁
  obtain ⟨w2, b2, o2, s2, r2, k2, st2, bc2⟩ := h₂
  exact ⟨w1.trans w2, b1.trans b2, o1.trans o2, s1.trans s2, r1.trans r2, k1.trans k2,
    fun h => st2 (st1 h), fun h => bc2 (bc1 h)⟩

theorem Older.settle (t : C.Touch) : Older t { t with settled := true } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id⟩

theorem Older.settleCall (t : C.Touch) : Older t { t with settled := true, byCall := true } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem ProducedAt.older {p : List Nat} {t t' : C.Touch} (h : ProducedAt H p t) (ho : Older t t') :
    ProducedAt H p t' := by
  obtain ⟨t₀, h₀, ho₀⟩ := h
  exact ⟨t₀, h₀, ho₀.trans ho⟩

theorem ProducedAt.mono {p : List Nat} {t : C.Touch} (h : ProducedAt H p t)
    (hm : ∀ p t, H p t → H' p t) : ProducedAt H' p t := by
  obtain ⟨t₀, h₀, ho₀⟩ := h
  exact ⟨t₀, hm _ _ h₀, ho₀⟩

theorem Fits.older {o : Occ} {t t' : C.Touch} (h : Fits o t) (ho : Older t t') : Fits o t' := by
  obtain ⟨hw, hs, hb⟩ := h
  obtain ⟨w, _, _, _, _, _, st, bc⟩ := ho
  exact ⟨fun h => hw (w.trans h), fun h => st (hs h), fun h => bc (hb h)⟩

theorem AttrF.nil {os : List Occ} : AttrF H P os [] := fun _ h => nomatch h
theorem AttrW.nil {os : List Occ} : AttrW H P os [] := fun _ h => nomatch h

theorem AttrF.append {os : List Occ} {f g : C.Footprint} (hf : AttrF H P os f) (hg : AttrF H P os g) :
    AttrF H P os (f ++ g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hf t h
  · exact hg t h

theorem AttrW.append {os : List Occ} {f g : C.Footprint} (hf : AttrW H P os f) (hg : AttrW H P os g) :
    AttrW H P os (f ++ g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hf t h
  · exact hg t h

theorem AttrF.monoH {os : List Occ} {f : C.Footprint} (h : AttrF H P os f) (hm : ∀ p t, H p t → H' p t) :
    AttrF H' P os f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hf, hp⟩
  · exact .inl h
  · exact .inr ⟨o, ho, hf, hp.mono hm⟩

theorem AttrW.monoH {os : List Occ} {f : C.Footprint} (h : AttrW H P os f) (hm : ∀ p t, H p t → H' p t) :
    AttrW H' P os f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hf, hp⟩
  · exact .inl h
  · exact .inr ⟨o, ho, hf, hp.mono hm⟩

theorem AttrF.attrW {os : List Occ} {f : C.Footprint} (h : AttrF H P os f) : AttrW H P os f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hf, hp⟩
  · exact .inl h
  · exact .inr ⟨o, ho, hf.1, hp⟩

theorem AttrF.of_sub {os : List Occ} {f g : C.Footprint} (h : AttrF H P os f) (hs : ∀ t ∈ g, t ∈ f) :
    AttrF H P os g := fun t ht => h t (hs t ht)

theorem AttrW.settleCall {os : List Occ} {f : C.Footprint} (h : AttrW H P os f) :
    AttrF H P os f.settleCall := by
  intro t ht
  simp only [C.Footprint.settleCall, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  rcases h t' ht' with h | ⟨o, ho, hw, hp⟩
  · exact .inl h
  · exact .inr ⟨o, ho, ⟨hw, fun _ => rfl, fun _ => rfl⟩, hp.older (Older.settleCall t')⟩

theorem AttrF.settleCall {os : List Occ} {f : C.Footprint} (h : AttrF H P os f) :
    AttrF H P os f.settleCall := h.attrW.settleCall

theorem AttrF.size0 {os : List Occ} {f : C.Footprint} (h : ∀ t ∈ f, t.size = 0) : AttrF H P os f :=
  fun t ht => .inl (h t ht)

theorem tmpFp_size0 {cs : Array Composite} {ty : CType} {g : C.Footprint} (h : C.TmpFp cs ty g) :
    ∀ t ∈ g, t.size = 0 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · intro t ht; simp only [List.mem_singleton] at ht; subst ht; rfl
  · intro t ht; cases ht

theorem pos_up {n : ExprNode} {i : Nat} {o : Occ} : P ++ (o.up n i).pos = (P ++ [i]) ++ o.pos := by
  simp [Occ.up]

/-- An operand's footprint, counted at its node. -/
theorem AttrF.up {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (hs : settles n i = false)
    (h : AttrF H (P ++ [i]) (occs a) f) : AttrF H P (occs (.mk n ty cat loc)) f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, ⟨hw, hse, hb⟩, hp⟩
  · exact .inl h
  · have hb' : settlesByCall n i = false := by
      cases h' : settlesByCall n i
      · rfl
      · rw [settlesByCall_settles h'] at hs; cases hs
    refine .inr ⟨o.up n i, up_mem_occs ha ho, ⟨hw, ?_, ?_⟩, by rw [pos_up]; exact hp⟩
    · simp only [Occ.up, hs, Bool.or_false]; exact hse
    · simp only [Occ.up, hb', Bool.or_false]; exact hb

/-- An operand's footprint, settled after it (`Footprint.settle`). -/
theorem AttrF.upSettle {n : ExprNode} {i : Nat} {os : List Occ} {f : C.Footprint}
    (hs : settlesByCall n i = false) (h : AttrF H (P ++ [i]) os f) :
    AttrF H P (os.map (Occ.up n i)) f.settle := by
  intro t ht
  simp only [C.Footprint.settle, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  rcases h t' ht' with h | ⟨o, ho, ⟨hw, _, hb⟩, hp⟩
  · exact .inl h
  · refine .inr ⟨o.up n i, List.mem_map_of_mem ho, ⟨hw, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Occ.up, hs, Bool.or_false]; exact hb
    · rw [pos_up]; exact hp.older (Older.settle t')

theorem AttrF.upMap {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (h : AttrF H P ((occs a).map (Occ.up n i)) f) :
    AttrF H P (occs (.mk n ty cat loc)) f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hf, hp⟩
  · exact .inl h
  · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact .inr ⟨_, up_mem_occs ha ho', hf, hp⟩

theorem AttrW.up {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (h : AttrW H (P ++ [i]) (occs a) f) :
    AttrW H P (occs (.mk n ty cat loc)) f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hw, hp⟩
  · exact .inl h
  · exact .inr ⟨o.up n i, up_mem_occs ha ho, hw, by rw [pos_up]; exact hp⟩

theorem AttrW.upMap {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (h : AttrW H P ((occs a).map (Occ.up n i)) f) :
    AttrW H P (occs (.mk n ty cat loc)) f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hw, hp⟩
  · exact .inl h
  · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact .inr ⟨_, up_mem_occs ha ho', hw, hp⟩

/-! ## The invariant: each state of a node's evaluation, attributed -/

/-- The number of unsequenced operands of `n` (`C.kidsOf`). -/
def nk (n : ExprNode) : Nat := ((C.kidsOf n).getD []).length

mutual
/-- `r` is a state of the evaluation of the source expression `k` at
position `P`, with each touch of positive size of its footprints
attributed, by the history `H`, to an occurrence of `k` that made it
(size-zero touches, `C.tmpMark`, are exempt): a finished value or
designator with its flags (`AttrF`), a call in progress without them
(`AttrW`), an operator with each operand a state of the operand it
stands for (`StL`), and a sequenced operator with its first operand's
footprint settled and the operand it chose running. -/
def St (H : Hist) (k : Expr) (P : List Nat) : C.RExpr → Prop
  | .src e => e = k
  | .val _ fp | .loc _ fp => AttrF H P (occs k) fp
  | .hole fp => AttrW H P (occs k) fp
  | .op n _ ks => (∃ ty' cat loc, k = .mk n ty' cat loc) ∧ StL H n P 0 ks
  | .seqd n _ fp rest => (∃ ty' cat loc, k = .mk n ty' cat loc) ∧
      ∃ a j b, (kids n)[0]? = some a ∧ AttrF H P ((occs a).map (Occ.up n 0)) fp ∧
        (kids n)[j]? = some b ∧ 0 < j ∧ St H b (P ++ [j]) rest
  | .pend _ e => St H k P e

/-- The operands `ks` of `n` at position `P`, from operand `i`. -/
def StL (H : Hist) (n : ExprNode) (P : List Nat) (i : Nat) : List C.RExpr → Prop
  | [] => True
  | r :: ks => ((i < nk n ∧ ∃ a, (kids n)[i]? = some a ∧ St H a (P ++ [i]) r) ∨
      (nk n ≤ i ∧ ∃ bs, r = .val (.agg bs) [])) ∧ StL H n P (i + 1) ks
end

/-- `StL`, operand by operand. -/
def KidSt (H : Hist) (n : ExprNode) (P : List Nat) (i : Nat) (r : C.RExpr) : Prop :=
  (i < nk n ∧ ∃ a, (kids n)[i]? = some a ∧ St H a (P ++ [i]) r) ∨ (nk n ≤ i ∧ ∃ bs, r = .val (.agg bs) [])

theorem stL_iff {n : ExprNode} {ks : List C.RExpr} {i : Nat} :
    StL H n P i ks ↔ ∀ j r, ks[j]? = some r → KidSt H n P (i + j) r := by
  induction ks generalizing i with
  | nil => simp [StL]
  | cons k ks ih =>
    simp only [StL, ih]
    constructor
    · rintro ⟨h0, hs⟩ j r hr
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hr; subst hr; exact h0
      | succ j => have := hs j r hr; rw [show i + (j + 1) = i + 1 + j by omega]; exact this
    · intro h
      refine ⟨h 0 k rfl, fun j r hr => ?_⟩
      have := h (j + 1) r hr
      rw [show i + 1 + j = i + (j + 1) by omega]; exact this

theorem st_op {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} :
    St H k P (.op n ty ks) ↔
      (∃ ty' cat loc, k = .mk n ty' cat loc) ∧ ∀ i r, ks[i]? = some r → KidSt H n P i r := by
  rw [St, stL_iff]; simp only [Nat.zero_add]

theorem mem_touchedList {ks : List C.RExpr} {t : C.Touch} :
    t ∈ C.touchedList ks ↔ ∃ (i : Nat) (r : C.RExpr), ks[i]? = some r ∧ t ∈ C.RExpr.touched r := by
  induction ks with
  | nil => simp [C.touchedList]
  | cons k ks ih =>
    simp only [C.touchedList, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, r, hr, ht⟩)
      · exact ⟨0, k, rfl, h⟩
      · exact ⟨i + 1, r, hr, ht⟩
    · rintro ⟨i, r, hr, ht⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hr; subst hr; exact .inl ht
      | succ i => exact .inr ⟨i, r, hr, ht⟩

theorem kids_getElem?_lt {n : ExprNode} {i : Nat} (h : i < nk n) :
    (kids n)[i]? = ((C.kidsOf n).getD [])[i]? := by
  simp only [kids, nk] at h ⊢
  rw [List.getElem?_append_left h]

/-- Every touch of positive size a state has made was made at an
occurrence. -/
theorem St.touched : ∀ {k : Expr} {P : List Nat} (r : C.RExpr), St H k P r → AttrW H P (occs k) r.touched
  | _, _, .src _, _ => by simp only [C.RExpr.touched]; exact AttrW.nil
  | _, _, .val _ _, h => by simp only [St] at h; exact h.attrW
  | _, _, .loc _ _, h => by simp only [St] at h; exact h.attrW
  | _, _, .hole _, h => by simp only [St] at h; exact h
  | k, P, .op n ty ks, h => by
    obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
    simp only [C.RExpr.touched]
    intro t ht
    obtain ⟨i, r, hr, ht⟩ := mem_touchedList.mp ht
    have : sizeOf r < sizeOf (C.RExpr.op n ty ks) := by
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hr)
      simp only [C.RExpr.op.sizeOf_spec]; omega
    rcases hks i r hr with ⟨_, a, ha, hs⟩ | ⟨_, bs, rfl⟩
    · exact AttrW.up ha (St.touched r hs) t ht
    · cases ht
  | k, P, .seqd n ty fp rest, h => by
    simp only [St] at h
    obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, _, hs⟩ := h
    simp only [C.RExpr.touched]
    exact AttrW.append (hf.attrW.upMap ha) (AttrW.up hb (St.touched rest hs))
  | k, P, .pend _ e, h => by simp only [St] at h; simp only [C.RExpr.touched]; exact St.touched e h
  termination_by _ _ r => sizeOf r
  decreasing_by
    all_goals first
      | assumption
      | (simp only [C.RExpr.seqd.sizeOf_spec, C.RExpr.pend.sizeOf_spec]; omega)
      | (simp_wf; omega)

/-- A larger history keeps the invariant. -/
theorem St.monoH (hm : ∀ p t, H p t → H' p t) :
    ∀ {k : Expr} {P : List Nat} (r : C.RExpr), St H k P r → St H' k P r
  | _, _, .src _, h => h
  | _, _, .val _ _, h => by simp only [St] at h ⊢; exact h.monoH hm
  | _, _, .loc _ _, h => by simp only [St] at h ⊢; exact h.monoH hm
  | _, _, .hole _, h => by simp only [St] at h ⊢; exact h.monoH hm
  | k, P, .op n ty ks, h => by
    obtain ⟨hk, hks⟩ := st_op.mp h
    refine st_op.mpr ⟨hk, fun i r hr => ?_⟩
    have : sizeOf r < sizeOf (C.RExpr.op n ty ks) := by
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hr)
      simp only [C.RExpr.op.sizeOf_spec]; omega
    rcases hks i r hr with ⟨hi, a, ha, hs⟩ | h'
    · exact .inl ⟨hi, a, ha, St.monoH hm r hs⟩
    · exact .inr h'
  | k, P, .seqd n ty fp rest, h => by
    simp only [St] at h ⊢
    obtain ⟨hk, a, j, b, ha, hf, hb, hj, hs⟩ := h
    exact ⟨hk, a, j, b, ha, hf.monoH hm, hb, hj, St.monoH hm rest hs⟩
  | k, P, .pend _ e, h => by simp only [St] at h ⊢; exact St.monoH hm e h
  termination_by _ _ r => sizeOf r
  decreasing_by
    all_goals first
      | assumption
      | (simp only [C.RExpr.seqd.sizeOf_spec, C.RExpr.pend.sizeOf_spec]; omega)
      | (simp_wf; omega)



/-! ## Operands of an operator state -/

theorem settles_own {n : ExprNode} {w : Bool} {i : Nat} (h : ownTouch n = some w) :
    settles n i = false ∧ settlesByCall n i = false := by
  cases n <;> simp [ownTouch] at h <;> simp [settles, settlesByCall]

theorem St.kid {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i : Nat} {r : C.RExpr}
    (h : St H k P (.op n ty ks)) (hr : ks[i]? = some r) (hi : i < nk n) :
    ∃ ty' cat loc a, k = .mk n ty' cat loc ∧ (kids n)[i]? = some a ∧ St H a (P ++ [i]) r := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  rcases hks i r hr with ⟨_, a, ha, hs⟩ | ⟨hle, _⟩
  · exact ⟨ty', cat, loc, a, rfl, ha, hs⟩
  · omega

theorem St.done {k : Expr} {r : C.RExpr} {fp : C.Footprint} (h : St H k P r) (hd : r.done = some fp) :
    AttrF H P (occs k) fp := by
  cases r <;> simp only [C.RExpr.done, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;>
    simp only [St] at h <;> exact h

theorem done_touched {r : C.RExpr} {fp : C.Footprint} (hd : r.done = some fp) : r.touched = fp := by
  cases r <;> simp only [C.RExpr.done, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;> rfl

/-- The footprint of a finished unsequenced operand, counted at the node. -/
theorem St.kidF {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i : Nat} {r : C.RExpr}
    {fp : C.Footprint} (h : St H k P (.op n ty ks)) (hr : ks[i]? = some r) (hd : r.done = some fp)
    (hi : i < nk n) (hs : settles n i = false) : AttrF H P (occs k) fp := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid hr hi
  exact AttrF.up ha hs (hst.done hd)

/-- An operand that is an operator: its node is covered. -/
theorem St.kid_node {k : Expr} {n n' : ExprNode} {ty ty₂ : QualType} {ks ks' : List C.RExpr} {i : Nat}
    (h : St H k P (.op n ty ks)) (hc : Expr.covered k = true) (hr : ks[i]? = some (.op n' ty₂ ks'))
    (hi : i < nk n) : coveredNode n' = true := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid hr hi
  obtain ⟨⟨_, _, _, rfl⟩, _⟩ := st_op.mp hst
  exact Slice.covered_node (covered_kid hc ha)

/-- Accesses made by the node itself, all of whose operands are
finished: made by the step (`Made`), or settled forms of accesses made in
an operand. -/
theorem St.ownF {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {w : Bool}
    {y : C.RExpr} {g : C.Footprint}
    (h : St H k P (.op n ty ks)) (hw : ownTouch n = some w) (hd : ∀ r ∈ ks, r.done.isSome)
    (hmade : ∀ t, Made (.op n ty ks) y t → H P t) (hy : ∀ t ∈ g, t ∈ y.touched)
    (hg : ∀ t ∈ g, t.write = true → w = true) :
    AttrF H P (occs k) g := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  intro t ht
  by_cases hold : ∃ t₀ ∈ (C.RExpr.op n ty ks).touched, Older t₀ t
  · obtain ⟨t₀, ht₀, ho⟩ := hold
    simp only [C.RExpr.touched] at ht₀
    obtain ⟨i, r, hr, ht₀⟩ := mem_touchedList.mp ht₀
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp (hd r (List.mem_of_getElem? hr))
    rw [done_touched hfp] at ht₀
    rcases hks i r hr with ⟨_, a, ha, hs⟩ | ⟨_, bs, rfl⟩
    · rcases AttrF.up (ty := ty') (cat := cat) (loc := loc) ha (settles_own hw).1 (hs.done hfp) t₀ ht₀ with
        h0 | ⟨o, ho', hf, hp⟩
      · exact .inl (by rw [← ho.2.2.2.1]; exact h0)
      · exact .inr ⟨o, ho', hf.older ho, hp.older ho⟩
    · simp only [C.RExpr.done, Option.some.injEq] at hfp; subst hfp; cases ht₀
  · have hm : H P t := hmade t ⟨hy t ht, hold⟩
    refine .inr ⟨_, own_mem_occs hw, ⟨hg t ht, ?_, ?_⟩, ⟨t, by simpa using hm, Older.refl t⟩⟩ <;>
      intro h <;> cases h

theorem St.covered_node {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr}
    (h : St H k P (.op n ty ks)) (hc : Expr.covered k = true) : coveredNode n = true := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, _⟩ := st_op.mp h
  exact Slice.covered_node hc

/-! ## Plugging a step into a state -/

/-- `C.Plug` (`ret = false`) and `C.PlugRet` (`ret = true`) as one
relation. -/
inductive PlugB (ret : Bool) : C.RExpr → C.RExpr → C.RExpr → C.RExpr → Prop
  | here {x y} : PlugB ret x x y y
  | kid {n ty ks i k₀ x y k'} : ks[i]? = some k₀ → PlugB ret k₀ x y k' →
      PlugB ret (.op n ty ks) x y (.op n ty (ks.set i k'))
  | seqd {n ty fp e₀ x y e'} : PlugB ret e₀ x y e' →
      PlugB ret (.seqd n ty fp e₀) x y (.seqd n ty (if ret then fp.settleCall else fp) e')
  | pend {st e₀ x y e'} : PlugB ret e₀ x y e' → PlugB ret (.pend st e₀) x y (.pend st e')

theorem PlugB.of_plug {r x y r' : C.RExpr} (h : C.Plug r x y r') : PlugB false r x y r' := by
  induction h with
  | here => exact .here
  | kid hk _ ih => exact .kid hk ih
  | seqd _ ih => exact .seqd ih
  | pend _ ih => exact .pend ih

theorem PlugB.of_plugRet {r x y r' : C.RExpr} (h : C.PlugRet r x y r') : PlugB true r x y r' := by
  induction h with
  | here => exact .here
  | kid hk _ ih => exact .kid hk ih
  | seqd _ ih => exact .seqd ih
  | pend _ ih => exact .pend ih

theorem PlugB.of_plugRed {r x y r' : C.RExpr} (h : C.PlugRed r x y r') : PlugB x.isBuiltin r x y r' := by
  unfold C.PlugRed at h
  split at h
  · rename_i hb; rw [hb]; exact .of_plugRet h
  · rename_i hb; rw [Bool.not_eq_true] at hb; rw [hb]; exact .of_plug h

theorem plugB_done {ret : Bool} {v x y r' : C.RExpr} (hv : v.done.isSome) (hp : PlugB ret v x y r') :
    x = v := by
  cases hp with
  | here => rfl
  | kid => simp [C.RExpr.done] at hv
  | seqd => simp [C.RExpr.done] at hv
  | pend => simp [C.RExpr.done] at hv

theorem stL_set {n : ExprNode} {ks : List C.RExpr} {i : Nat} {r : C.RExpr}
    (h : ∀ j r, ks[j]? = some r → KidSt H n P j r) (hr : KidSt H n P i r) :
    ∀ j r', (ks.set i r)[j]? = some r' → KidSt H n P j r' := by
  intro j r' hj
  rw [List.getElem?_set] at hj
  split at hj
  · split at hj
    · subst_vars; simp only [Option.some.injEq] at hj; subst hj; exact hr
    · cases hj
  · exact h j r' hj

theorem St.nodeOf {k : Expr} {r : C.RExpr} (h : St H k P r) : NodeOf k r := by
  cases r <;> simp only [St] at h <;> simp only [NodeOf]
  · exact h
  · exact h.1
  · exact h.1

theorem nodeAt_cons {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {P : List Nat} (ha : (kids n)[i]? = some a) : nodeAt (.mk n ty cat loc) (i :: P) = nodeAt a P := by
  simp only [nodeAt, ha]

/-- The redex of a plug into a state: at a position of the source
(`PlugAt`), a state of the node there; filling the hole with a state of
that node, under a larger history, gives a state again. -/
theorem St.plugB {ret : Bool} {r x y r' : C.RExpr} (hp : PlugB ret r x y r') (hx : x.done = none) :
    ∀ {e : Expr} {Q : List Nat}, Expr.covered e = true → St H e Q r →
      ∃ P k, PlugAt ret e r P x y r' ∧ nodeAt e P = some k ∧ Expr.covered k = true ∧
        St H k (Q ++ P) x ∧
        ∀ {H' : Hist}, (∀ p t, H p t → H' p t) → St H' k (Q ++ P) y → St H' e Q r' := by
  induction hp with
  | here =>
    intro e Q hc hs
    exact ⟨[], e, .here hs.nodeOf, rfl, hc, by simpa using hs, fun _ hy => by simpa using hy⟩
  | @kid n ty ks i k₀ x y k' hk hp ih =>
    intro e Q hc hs
    obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp hs
    rcases hks i k₀ hk with ⟨hi, a, ha, hsa⟩ | ⟨hle, bs, rfl⟩
    · obtain ⟨P, k, hpa, hP, hck, hsk, hb⟩ := ih hx (covered_kid hc ha) hsa
      refine ⟨i :: P, k, .kid ha hk hpa, by rw [nodeAt_cons ha]; exact hP, hck,
        by simpa using hsk, fun hm hy => ?_⟩
      refine st_op.mpr ⟨⟨_, _, _, rfl⟩, stL_set (fun j r h => ?_) (.inl ⟨hi, a, ha, hb hm (by simpa using hy)⟩)⟩
      rcases hks j r h with ⟨hj, a', ha', hs'⟩ | h'
      · exact .inl ⟨hj, a', ha', hs'.monoH hm r⟩
      · exact .inr h'
    · have := plugB_done (by simp [C.RExpr.done]) hp
      subst this; simp [C.RExpr.done] at hx
  | @seqd n ty fp e₀ x y e' hp ih =>
    intro e Q hc hs
    simp only [St] at hs
    obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, hj, hsb⟩ := hs
    obtain ⟨P, k, hpa, hP, hck, hsk, hbk⟩ := ih hx (covered_kid hc hb) hsb
    refine ⟨j :: P, k, .seqd hb hj hpa, by rw [nodeAt_cons hb]; exact hP, hck,
      by simpa using hsk, fun hm hy => ?_⟩
    simp only [St]
    refine ⟨⟨_, _, _, rfl⟩, a, j, b, ha, ?_, hb, hj, hbk hm (by simpa using hy)⟩
    cases ret
    · exact hf.monoH hm
    · exact hf.settleCall.monoH hm
  | pend _ ih =>
    intro e Q hc hs
    simp only [St] at hs
    obtain ⟨P, k, hpa, hP, hck, hsk, hb⟩ := ih hx hc hs
    exact ⟨P, k, .pend hpa, hP, hck, hsk, fun hm hy => by simp only [St]; exact hb hm hy⟩

/-! ## Each rule of `C.Red` keeps the invariant -/

theorem St.seqd_node {k : Expr} {n : ExprNode} {ty : QualType} {fp : C.Footprint} {rest : C.RExpr}
    (h : St H k P (.seqd n ty fp rest)) (hc : Expr.covered k = true) : coveredNode n = true := by
  simp only [St] at h
  obtain ⟨⟨ty', cat, loc, rfl⟩, _⟩ := h
  exact Slice.covered_node hc

theorem St.src_node {k : Expr} {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (h : St H k P (.src (.mk n ty cat loc))) (hc : Expr.covered k = true) : coveredNode n = true := by
  simp only [St] at h
  subst h
  exact Slice.covered_node hc

/-- The reads `C.memberFp` adds, for a member within the value's bytes
(`o + n ≤ N`, as `C.Red.memberValAgg` requires), are already in the
footprint. -/
theorem memberFp_sub {f : C.Footprint} {N o n : Nat} (h : o + n ≤ N) :
    ∀ t ∈ C.memberFp f N o n, t ∈ f := by
  intro t ht
  unfold C.memberFp at ht
  split at ht
  · rename_i b off hs
    rcases List.mem_append.mp ht with ht | ht
    · exact ht
    · unfold C.aggSrc at hs
      split at hs
      · rename_i t₀ rest hd
        split at hs
        · rename_i he
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          apply List.mem_of_mem_drop (i := f.length - N)
          rw [he]
          simp only [C.aggTouches, List.mem_map, List.mem_range] at ht ⊢
          obtain ⟨i, hi, rfl⟩ := ht
          exact ⟨o + i, by omega, by simp [Nat.add_assoc]⟩
        · cases hs
      · cases hs
  · exact ht


theorem vmKids_uncovered {n : ExprNode} {es : List Expr} (h : C.vmKids n = some es) :
    coveredNode n = false := by
  cases n <;> simp [C.vmKids] at h <;> rfl

theorem vmStride_uncovered {n : ExprNode} {sz : Expr} (h : C.vmStride n = some sz) :
    coveredNode n = false := by
  cases n <;> simp [C.vmStride] at h <;> rfl

theorem compoundLhs_nk {n : ExprNode} {l : Expr} (h : C.compoundLhs n = some l) : nk n ≤ 2 := by
  cases n <;> simp [C.compoundLhs] at h <;> simp [nk, C.kidsOf]


theorem st_op_dropLast {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {r : C.RExpr}
    (h : St H k P (.op n ty (ks ++ [r]))) : St H k P (.op n ty ks) := by
  obtain ⟨hk, hks⟩ := st_op.mp h
  refine st_op.mpr ⟨hk, fun i r' hr => hks i r' ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr

theorem St.kidSt_pend {n : ExprNode} {i : Nat} {st : C.PendStore} {e : C.RExpr}
    (h : KidSt H n P i (.pend st e)) : KidSt H n P i e := by
  rcases h with ⟨hi, a, ha, hs⟩ | ⟨_, bs, hb⟩
  · simp only [St] at hs; exact .inl ⟨hi, a, ha, hs⟩
  · cases hb

theorem settles_seq_pos {n : ExprNode} {j : Nat} (hn : (∃ a b, n = .logAnd a b) ∨ (∃ a b, n = .logOr a b) ∨
    (∃ c t e, n = .cond c t e) ∨ ∃ a b, n = .comma a b) (hj : 0 < j) : settles n j = false := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rcases hn with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ <;> rfl

/-- The first operand of a sequenced operator, finished: the state after
its sequence point. -/
theorem St.seqStart {k : Expr} {n : ExprNode} {ty : QualType} {r : C.RExpr} {fp : C.Footprint} {j : Nat}
    {b : Expr} (h : St H k P (.op n ty [r])) (hd : r.done = some fp) (h0 : 0 < nk n)
    (hs : settlesByCall n 0 = false) (hb : (kids n)[j]? = some b) (hj : 0 < j) :
    St H k P (.seqd n ty fp.settle (.src b)) := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid (i := 0) rfl h0
  simp only [St]
  exact ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, AttrF.upSettle hs (hst.done hd), hb, hj, rfl⟩

/-- The first operand of a sequenced operator, finished, as its value. -/
theorem St.seqShort {k : Expr} {n : ExprNode} {ty : QualType} {r : C.RExpr} {fp : C.Footprint} {v : C.Val}
    (h : St H k P (.op n ty [r])) (hd : r.done = some fp) (h0 : 0 < nk n)
    (hs : settlesByCall n 0 = false) : St H k P (.val v fp.settle) := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid (i := 0) rfl h0
  simp only [St]
  exact (AttrF.upSettle hs (hst.done hd)).upMap ha

/-- The end of a sequenced operator: both operands' footprints. -/
theorem St.seqEnd {k : Expr} {n : ExprNode} {ty : QualType} {fp fp' : C.Footprint} {v : C.Val}
    (h : St H k P (.seqd n ty fp (.val v fp')))
    (hn : (∃ a b, n = .logAnd a b) ∨ (∃ a b, n = .logOr a b) ∨
      (∃ c t e, n = .cond c t e) ∨ ∃ a b, n = .comma a b) :
    AttrF H P (occs k) (fp ++ fp') := by
  simp only [St] at h
  obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, hj, hsb⟩ := h
  exact AttrF.append (hf.upMap ha) (AttrF.up hb (settles_seq_pos hn hj) hsb)

/-- `Made` depends on the redex only through what it has touched. -/
theorem made_congr {x x' y y' : C.RExpr} (hx : x.touched = x'.touched) (hy : y.touched = y'.touched)
    {t : C.Touch} : Made x y t ↔ Made x' y' t := by
  simp only [Made, hx, hy]

syntax "attr_tac" : tactic
macro_rules
  | `(tactic| attr_tac) => `(tactic| repeat (first
      | exact AttrF.nil
      | exact AttrF.size0 (tmpFp_size0 ‹_›)
      | exact (‹St _ _ _ (.op _ _ _)›).kidF (i := 0) rfl rfl (by simp [nk, C.kidsOf]) rfl
      | exact (‹St _ _ _ (.op _ _ _)›).kidF (i := 1) rfl rfl (by simp [nk, C.kidsOf]) rfl
      | (refine (‹St _ _ _ (.op _ _ _)›).ownF rfl ?_ ‹_› ?_ ?_
         · simp [C.RExpr.done]; done
         · intro t ht
           first
             | (simp [C.RExpr.touched, ht]; done)
             | (simp only [List.mem_singleton] at ht; subst ht; simp [C.RExpr.touched]; done)
             | (simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl <;> simp [C.RExpr.touched]; done)
             | (simp [C.RExpr.touched] at ht ⊢; simp [ht]; done)
         intro t ht
         simp only [C.bfFoot, C.bfTouch, C.aggBits, C.aggTouches, C.aggBitWrites, List.mem_cons,
           List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at ht
         first
           | (subst ht; simp; done)
           | (rcases ht with rfl | rfl <;> simp <;> done)
           | (obtain ⟨_, _, rfl⟩ := ht; simp; done)
           | (rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp <;> done))
      | (refine AttrF.append ?_ ?_)))

theorem St.red {X : C.Ctx} {x y : C.RExpr} {m m' : C.Mem} (h : C.Red X x m y m') :
    ∀ (H : Hist) (k : Expr) (P : List Nat), Expr.covered k = true → (∀ t, Made x y t → H P t) →
      St H k P x → St H k P y := by
  induction h
  all_goals intro H k P hc hmade hs
  all_goals first
    | (have := hs.covered_node hc; simp [coveredNode] at this; done)
    | (have := hs.seqd_node hc; simp [coveredNode] at this; done)
    | (have := hs.src_node hc; simp [coveredNode] at this; done)
    | (have := hs.kid_node hc (i := 0) rfl (by simp [nk, C.kidsOf]); simp [coveredNode] at this; done)
    | (simp only [St]; exact AttrF.nil)
    | (simp only [St]; attr_tac; done)
    | skip
  case unfold =>
    rename_i n ty cat loc es m hes
    simp only [St] at hs; subst hs
    refine st_op.mpr ⟨⟨ty, cat, loc, rfl⟩, fun i r hr => .inl ?_⟩
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    have hi : i < nk n := by
      simp only [nk, hes, Option.getD_some]; exact (List.getElem?_eq_some_iff.mp ha).1
    refine ⟨hi, a, ?_, by simp [St]⟩
    rw [kids_getElem?_lt hi, hes]; exact ha
  case vmUnfold =>
    rename_i n ty cat loc es m hes
    have := hs.src_node hc; rw [vmKids_uncovered hes] at this; cases this
  case vmStride =>
    rename_i n ty sz v₁ f₁ v₂ f₂ m hsz
    have := hs.covered_node hc; rw [vmStride_uncovered hsz] at this; cases this
  case pendFire => simp only [St] at hs; exact hs
  case pendLift =>
    rename_i n ty kids i st k₀ m _ hk
    obtain ⟨hk', hks⟩ := st_op.mp hs
    simp only [St]
    exact (st_op (ty := ty)).mpr ⟨hk', stL_set hks (St.kidSt_pend (hks i _ hk))⟩
  case pendLiftSeqd =>
    simp only [St] at hs ⊢
    exact hs
  case defer =>
    rename_i ih
    have := ih H k P hc (fun t ht => hmade t ((made_congr rfl rfl).mp ht)) hs
    simp only [St] at this ⊢; exact this
  case compoundRead =>
    rename_i n ty p f₁ r m l c al b off m₁ x blk bs hl _ _ _ _ _ _ _ _ _
    obtain ⟨hk', hks⟩ := st_op.mp hs
    refine st_op.mpr ⟨hk', fun i r' hr => ?_⟩
    have := compoundLhs_nk hl
    match i, hr with
    | 0, hr => exact hks 0 r' hr
    | 1, hr => exact hks 1 r' hr
    | 2, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr
      exact .inr ⟨this, bs, hr.symm⟩
  case compoundHeld =>
    rename_i ih
    refine ih H k P hc (fun t ht => hmade t ((made_congr ?_ rfl).mp ht)) (st_op_dropLast (ks := [_, _]) hs)
    simp [C.RExpr.touched, C.touchedList]
  case compoundDrop =>
    exact st_op_dropLast (ks := [_, _]) hs
  case logAndL =>
    rename_i a b ty v fp m t _
    cases t
    · exact hs.seqShort rfl (by simp [nk, C.kidsOf]) rfl
    · exact hs.seqStart (j := 1) rfl (by simp [nk, C.kidsOf]) rfl rfl (by omega)
  case logOrL =>
    rename_i a b ty v fp m t _
    cases t
    · exact hs.seqStart (j := 1) rfl (by simp [nk, C.kidsOf]) rfl rfl (by omega)
    · exact hs.seqShort rfl (by simp [nk, C.kidsOf]) rfl
  case condL =>
    rename_i c t e ty v fp m b _
    cases b
    · exact hs.seqStart (j := 2) rfl (by simp [nk, C.kidsOf]) rfl rfl (by omega)
    · exact hs.seqStart (j := 1) rfl (by simp [nk, C.kidsOf]) rfl rfl (by omega)
  case commaL =>
    rename_i a b ty k₀ fp m hd
    exact hs.seqStart (j := 1) hd (by simp [nk, C.kidsOf]) rfl rfl (by omega)
  case logR =>
    rename_i n ty fp v fp' m t hn _
    simp only [St]
    rcases hn with hn | hn
    · exact hs.seqEnd (.inl hn)
    · exact hs.seqEnd (.inr (.inl hn))
  case valR =>
    rename_i n ty fp v fp' m g hn hg
    simp only [St]
    refine AttrF.append ?_ (AttrF.size0 (tmpFp_size0 hg))
    rcases hn with hn | hn
    · exact hs.seqEnd (.inr (.inr (.inl hn)))
    · exact hs.seqEnd (.inr (.inr (.inr hn)))
  case memberValAgg =>
    rename_i e c i ty bs fp m mb c' n g _ _ _ _ hle hg
    simp only [St]
    refine AttrF.append (AttrF.of_sub ?_ (memberFp_sub hle)) (AttrF.size0 (tmpFp_size0 hg))
    exact hs.kidF (i := 0) rfl rfl (by simp [nk, C.kidsOf]) rfl
  case loadAgg =>
    simp only [St]
    refine AttrF.append (AttrF.append (hs.kidF (i := 0) rfl rfl (by simp [nk, C.kidsOf]) rfl) ?_) ?_ <;>
      refine hs.ownF rfl (by simp [C.RExpr.done]) hmade (fun t ht => by simp [C.RExpr.touched, ht]) ?_ <;>
      intro t ht <;>
      simp only [C.aggBits, C.aggTouches, List.mem_map, List.mem_range] at ht <;>
      obtain ⟨_, _, rfl⟩ := ht <;> simp

/-! ## Calls, returns, and every state of the evaluation -/

theorem mem_valsOf {ks : List C.RExpr} {vs : List C.Val} {fps : List C.Footprint} {t : C.Touch}
    (h : C.valsOf ks = some (vs, fps)) (ht : t ∈ fps.flatten) :
    ∃ (i : Nat) (v : C.Val) (fp : C.Footprint), ks[i]? = some (C.RExpr.val v fp) ∧ t ∈ fp := by
  induction ks generalizing vs fps with
  | nil => simp only [C.valsOf, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; cases ht
  | cons k ks ih =>
    cases k <;> simp only [C.valsOf, reduceCtorEq] at h
    rename_i v fp
    cases hv : C.valsOf ks with
    | none => rw [hv] at h; cases h
    | some p =>
      rw [hv] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [List.flatten_cons, List.mem_append] at ht
      rcases ht with ht | ht
      · exact ⟨0, v, fp, rfl, ht⟩
      · obtain ⟨i, v', fp', hi, ht'⟩ := ih (vs := p.1) (fps := p.2) (by rw [hv]) ht
        exact ⟨i + 1, v', fp', hi, ht'⟩

theorem St.call {k : Expr} {f : Expr} {args : Array Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {ks : List C.RExpr} {vs : List C.Val} {fps : List C.Footprint}
    (h : St H k P (.op (.call f args fty gen) ty ks)) (hv : C.valsOf ks = some (vs, fps)) :
    St H k P (.hole fps.flatten) := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  simp only [St]
  intro t ht
  obtain ⟨i, v, fp, hi, ht⟩ := mem_valsOf hv ht
  rcases hks i _ hi with ⟨_, a, ha, hs⟩ | ⟨_, bs, hb⟩
  · simp only [St] at hs
    exact AttrW.up ha hs.attrW t ht
  · simp only [C.RExpr.val.injEq] at hb; obtain ⟨_, rfl⟩ := hb; cases ht

theorem red_not_done {X : C.Ctx} {x y : C.RExpr} {m m' : C.Mem} (h : C.Red X x m y m') :
    x.done = none := by
  cases h <;> rfl

/-- Every state of a covered full expression's evaluation is attributed
by its history. -/
theorem St.reach {X : C.Ctx} {e : Expr} {r : C.RExpr} {H : Hist} (hc : Expr.covered e = true)
    (h : ExprReachH X e r H) : St H e [] r := by
  induction h with
  | start => simp [St]
  | @red r x y r' m m' H _ hp hred ih =>
    obtain ⟨P, k, hpa, _, hck, hsk, hb⟩ := St.plugB (PlugB.of_plugRed hp) (red_not_done hred) hc ih
    have hm : ∀ p t, H p t → (H p t ∨ (PlugAt x.isBuiltin e r p x y r' ∧ Made x y t)) :=
      fun _ _ h => .inl h
    refine hb hm (St.red hred _ k _ hck (fun t ht => .inr ⟨by simpa using hpa, ht⟩) (hsk.monoH hm x))
  | call _ hp hv ih =>
    obtain ⟨P, k, _, _, _, hsk, hb⟩ := St.plugB (PlugB.of_plug hp) rfl hc ih
    exact hb (fun _ _ h => h) (hsk.call hv)
  | ret _ hp ih =>
    obtain ⟨P, k, _, _, _, hsk, hb⟩ := St.plugB (PlugB.of_plugRet hp) rfl hc ih
    refine hb (fun _ _ h => h) ?_
    simp only [St] at hsk ⊢
    exact hsk.settleCall

/-! ## The node at an evaluable position -/

theorem nodeAt_occs : ∀ {e : Expr} {P : List Nat} {k : Expr} {o : Occ}, nodeAt e P = some k → o ∈ occs k →
    ∃ o' ∈ occs e, o'.pos = P ++ o.pos ∧ o'.write = o.write
  | e, [], k, o, h, ho => by
    simp only [nodeAt, Option.some.injEq] at h; subst h; exact ⟨o, ho, rfl, rfl⟩
  | .mk n ty cat loc, i :: P, k, o, h, ho => by
    simp only [nodeAt] at h
    split at h
    · rename_i a ha
      obtain ⟨o', ho', hp, hw⟩ := nodeAt_occs h ho
      exact ⟨o'.up n i, up_mem_occs ha ho', by simp [Occ.up, hp], hw⟩
    · cases h

theorem mem_pairs_kid {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {p q : List Nat} (ha : (kids n)[i]? = some a) (h : (p, q) ∈ pairs a) :
    (i :: p, i :: q) ∈ pairs (.mk n ty cat loc) := by
  rw [pairs]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  refine .inr ?_
  obtain ⟨hm, hz⟩ := mem_zipIdx_attach.mpr ha
  exact ⟨(⟨a, hm⟩, i), hz, (p, q), h, rfl⟩

theorem nodeAt_pairs : ∀ {e : Expr} {P : List Nat} {k : Expr} {p q : List Nat}, nodeAt e P = some k →
    (p, q) ∈ pairs k → (P ++ p, P ++ q) ∈ pairs e
  | e, [], k, p, q, h, hm => by
    simp only [nodeAt, Option.some.injEq] at h; subst h; exact hm
  | .mk n ty cat loc, i :: P, k, p, q, h, hm => by
    simp only [nodeAt] at h
    split at h
    · rename_i a ha
      exact mem_pairs_kid ha (nodeAt_pairs h hm)
    · cases h

/-! ## The pairs compared at a node -/

theorem mem_ops {n : ExprNode} {i : Nat} {a : Expr} (ha : (kids n)[i]? = some a) :
    (i, (occs a).map (Occ.up n i)) ∈
      ((kids n).attach.zipIdx.map fun (x : {k // k ∈ kids n} × Nat) =>
        (x.2, (occs x.1.1).map (Occ.up n x.2))) := by
  obtain ⟨hm, hz⟩ := mem_zipIdx_attach.mpr ha
  exact List.mem_map.mpr ⟨(⟨a, hm⟩, i), hz, rfl⟩

theorem mem_pairs_sib {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i j : Nat}
    {a b : Expr} {o o' : Occ} (ha : (kids n)[i]? = some a) (hb : (kids n)[j]? = some b)
    (hi : i < nk n) (hj : j < nk n) (hij : i < j) (ho : o ∈ occs a) (ho' : o' ∈ occs b)
    (hw : (o.write || o'.write) = true) :
    (i :: o.pos, j :: o'.pos) ∈ pairs (.mk n ty cat loc) := by
  rw [pairs]
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
  refine .inl (.inl ?_)
  refine ⟨_, ⟨mem_ops ha, by simpa [nk] using hi⟩, _, ⟨mem_ops hb, by simpa [nk] using hj⟩, ?_⟩
  simp only [hij, ite_true, List.mem_flatMap, List.mem_map, List.mem_filter]
  refine ⟨o.up n i, ⟨o, ho, rfl⟩, o'.up n j, ⟨⟨o', ho', rfl⟩, by simpa [Occ.up] using hw⟩, rfl⟩

theorem mem_pairs_own {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {w : Bool}
    {a : Expr} {o : Occ} (hn : ownTouch n = some w) (ha : (kids n)[i]? = some a) (hi : i < nk n)
    (ho : o ∈ occs a) (hm : ownMeets n (o.up n i) = true) :
    ([], i :: o.pos) ∈ pairs (.mk n ty cat loc) := by
  rw [pairs]
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
  refine .inl (.inr ?_)
  simp only [hn, Option.isSome_some, ite_true]
  simp only [List.mem_flatMap, List.mem_filter]
  refine ⟨_, ⟨mem_ops ha, by simpa [nk] using hi⟩, ?_⟩
  exact List.mem_map.mpr ⟨o.up n i, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨o, ho, rfl⟩, hm⟩, rfl⟩

/-- Two unsequenced operands' touches at the node at position `Q`: a pair
the enumeration lists, made at its positions. -/
theorem St.covers_sib {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i j : Nat}
    {ki kj : C.RExpr} {x y : C.Touch} {Q : List Nat} (h : St H k Q (.op n ty ks)) (hi : ks[i]? = some ki)
    (hj : ks[j]? = some kj) (hij : i ≠ j) (hx : x ∈ ki.touched) (hy : y ∈ kj.touched)
    (hx0 : 0 < x.size) (hy0 : 0 < y.size) (hw : x.write = true ∨ y.write = true) :
    ∃ p q, ((i :: p, j :: q) ∈ pairs k ∨ (j :: q, i :: p) ∈ pairs k) ∧
      ProducedAt H (Q ++ i :: p) x ∧ ProducedAt H (Q ++ j :: q) y ∧
      MadeAt k (i :: p) x ∧ MadeAt k (j :: q) y := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  have pick : ∀ {l : Nat} {kl : C.RExpr} {t : C.Touch}, ks[l]? = some kl → t ∈ kl.touched → 0 < t.size →
      ∃ a o, (kids n)[l]? = some a ∧ l < nk n ∧ o ∈ occs a ∧ (t.write = true → o.write = true) ∧
        ProducedAt H (Q ++ l :: o.pos) t := by
    intro l kl t hl ht ht0
    rcases hks l kl hl with ⟨hl', a, ha, hs⟩ | ⟨_, bs, rfl⟩
    · rcases (St.touched _ hs) t ht with h0 | ⟨o, ho, hw, hp⟩
      · omega
      · exact ⟨a, o, ha, hl', ho, hw, by simpa using hp⟩
    · cases ht
  obtain ⟨a, o, ha, hi', ho, hxo, hpx⟩ := pick hi hx hx0
  obtain ⟨b, o', hb, hj', ho', hyo, hpy⟩ := pick hj hy hy0
  have hw' : (o.write || o'.write) = true := by
    rcases hw with hw | hw <;> simp [hxo, hyo, hw]
  have mx : MadeAt (.mk n ty' cat loc) (i :: o.pos) x := ⟨o.up n i, up_mem_occs ha ho, rfl, hxo⟩
  have my : MadeAt (.mk n ty' cat loc) (j :: o'.pos) y := ⟨o'.up n j, up_mem_occs hb ho', rfl, hyo⟩
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨_, _, .inl (mem_pairs_sib ha hb hi' hj' hlt ho ho' hw'), hpx, hpy, mx, my⟩
  · exact ⟨_, _, .inr (mem_pairs_sib hb ha hj' hi' hlt ho' ho (by rw [Bool.or_comm]; exact hw')),
      hpx, hpy, mx, my⟩

/-- A node's own access and an operand's write that is not settled
before it (`C.WriteClash`; for a node that may write, also
`C.CompoundNoConflict`, one not settled by a call): a pair the
enumeration lists, the write made at its position. -/
theorem St.covers_own {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i : Nat} {w : Bool}
    {ki : C.RExpr} {fp : C.Footprint} {t x : C.Touch} {Q : List Nat} (h : St H k Q (.op n ty ks))
    (hn : ownTouch n = some w) (hi : ks[i]? = some ki) (hd : ki.done = some fp) (hx : x ∈ fp)
    (hxw : x.write = true) (hx0 : 0 < x.size) (hr : w = false → x.settled = false)
    (hs : w = true → x.settled = false ∨ x.byCall = false) (ht : t.write = true → w = true) :
    ∃ q, ([], i :: q) ∈ pairs k ∧ ProducedAt H (Q ++ i :: q) x ∧ MadeAt k [] t ∧ MadeAt k (i :: q) x := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  rcases hks i ki hi with ⟨hi', a, ha, hsa⟩ | ⟨_, bs, rfl⟩
  · rcases hsa.done hd x hx with h0 | ⟨o, ho, ⟨hwo, hso, hbo⟩, hpo⟩
    · omega
    · obtain ⟨hs1, hs2⟩ := settles_own (i := i) hn
      have hm : ownMeets n (o.up n i) = true := by
        simp only [ownMeets, Occ.up, hs1, hs2, Bool.or_false, hn, hwo hxw, Bool.true_and]
        cases w
        · have : o.settled = false := by
            cases hos : o.settled
            · rfl
            · rw [hr rfl] at hso; exact absurd (hso hos) (by simp)
          simp [this]
        · have : o.byCall = false := by
            cases hob : o.byCall
            · rfl
            · rcases hs rfl with h' | h'
              · have := hso (occ_byCall_settled a ho hob); rw [h'] at this; cases this
              · have := hbo hob; rw [h'] at this; cases this
          simp [this]
      exact ⟨o.pos, mem_pairs_own hn ha hi' ho hm, by simpa using hpo,
        ⟨_, own_mem_occs hn, rfl, ht⟩, ⟨o.up n i, up_mem_occs ha ho, rfl, fun _ => hwo hxw⟩⟩
  · simp only [C.RExpr.done, Option.some.injEq] at hd; subst hd; cases hx

theorem MadeAt.lift {e k : Expr} {P p : List Nat} {t : C.Touch} (h : nodeAt e P = some k)
    (hm : MadeAt k p t) : MadeAt e (P ++ p) t := by
  obtain ⟨o, ho, rfl, hw⟩ := hm
  obtain ⟨u, hu, hup, huw⟩ := nodeAt_occs h ho
  exact ⟨u, hu, hup, huw ▸ hw⟩

/-! ## B2 -/

/-- B2, for two unsequenced operands of a node at an evaluable position
of a state of a covered full expression's evaluation (`C.KidsConflict`,
`C.NoConflict` in the rules of `C.Red`): two touches of positive size,
one a write, were made at two positions under those operands that the
enumeration pairs. -/
theorem covers_sib {X : C.Ctx} {e : Expr} {r z r' : C.RExpr} {H : Hist} {n : ExprNode} {ty : QualType}
    {ks : List C.RExpr} {i j : Nat} {ki kj : C.RExpr} {x y : C.Touch}
    (hc : Expr.covered e = true) (hr : ExprReachH X e r H) (hp : C.Plug r (.op n ty ks) z r')
    (hi : ks[i]? = some ki) (hj : ks[j]? = some kj) (hij : i ≠ j) (hx : x ∈ ki.touched)
    (hy : y ∈ kj.touched) (hx0 : 0 < x.size) (hy0 : 0 < y.size) (hw : x.write = true ∨ y.write = true) :
    ∃ P, PlugAt false e r P (.op n ty ks) z r' ∧ CoversSib e H P i j x y := by
  obtain ⟨P, k, hpa, hP, _, hs, _⟩ := St.plugB (PlugB.of_plug hp) rfl hc (St.reach hc hr)
  simp only [List.nil_append] at hs
  obtain ⟨p, q, hpq, hpx, hpy, mx, my⟩ := hs.covers_sib hi hj hij hx hy hx0 hy0 hw
  refine ⟨P, hpa, p, q, ?_, hpx, hpy, mx.lift hP, my.lift hP⟩
  rcases hpq with hpq | hpq
  · exact .inl (nodeAt_pairs hP hpq)
  · exact .inr (nodeAt_pairs hP hpq)

/-- B2, for a node's own access `t` at an evaluable position of a state
of a covered full expression's evaluation, and a write `x` of positive
size in a finished operand's footprint. For a node that only reads
(`w = false`), `x` not settled: `C.WriteClash` against the read. For a
node that may write (`w = true`), `x` not settled, or not settled by a
call: `C.WriteClash` skips settled writes against the store, and
`C.CompoundNoConflict` compares the compound's read against the right
operand's writes not settled by a call; the premise covers both. Then
`x` was made at a position under that operand that the enumeration pairs
with the node. -/
theorem covers_own {X : C.Ctx} {e : Expr} {r z r' : C.RExpr} {H : Hist} {n : ExprNode} {ty : QualType}
    {ks : List C.RExpr} {i : Nat} {w : Bool} {ki : C.RExpr} {fp : C.Footprint} {t x : C.Touch}
    (hc : Expr.covered e = true) (hr : ExprReachH X e r H) (hp : C.Plug r (.op n ty ks) z r')
    (hn : ownTouch n = some w) (hi : ks[i]? = some ki) (hd : ki.done = some fp) (hx : x ∈ fp)
    (hxw : x.write = true) (hx0 : 0 < x.size) (hrd : w = false → x.settled = false)
    (hs : w = true → x.settled = false ∨ x.byCall = false) (ht : t.write = true → w = true) :
    ∃ P, PlugAt false e r P (.op n ty ks) z r' ∧ CoversOwn e H P i t x := by
  obtain ⟨P, k, hpa, hP, _, hst, _⟩ := St.plugB (PlugB.of_plug hp) rfl hc (St.reach hc hr)
  simp only [List.nil_append] at hst
  obtain ⟨q, hq, hpx, mt, mx⟩ := hst.covers_own hn hi hd hx hxw hx0 hrd hs ht
  refine ⟨P, hpa, q, ?_, hpx, by simpa using mt.lift hP, mx.lift hP⟩
  simpa using nodeAt_pairs hP hq

end VerifiedCC.Frontend.Slice
