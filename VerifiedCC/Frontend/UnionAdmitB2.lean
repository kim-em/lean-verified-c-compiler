/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.UnionAdmit

/-!
# B2: the enumeration covers every pair the semantics compares

For a full expression that the check covers (`Expr.covered`), consider
every state its evaluation passes through (`ExprReach`), and every pair
of accesses compared there: the touched footprints of two unsequenced
operands (`C.KidsConflict`, `C.NoConflict`), and an operand's writes
against the node's own access (`C.WriteClash`, `C.CompoundNoConflict`).
Each such pair is one the enumeration lists (`pairs`), at positions
where the two touches may have been made (`Covers`).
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

/-! ## Attribution of footprints to occurrences -/

/-- The touch `t` fits the occurrence `o`: a write only if `o` may write,
and settled (by a call) wherever `o` is. -/
def Fits (o : Occ) (t : C.Touch) : Prop :=
  (t.write = true → o.write = true) ∧ (o.settled = true → t.settled = true) ∧
    (o.byCall = true → t.byCall = true)

/-- Every touch of `fp` of a positive size fits an occurrence in `os`. -/
def AttrF (os : List Occ) (fp : C.Footprint) : Prop :=
  ∀ t ∈ fp, t.size = 0 ∨ ∃ o ∈ os, Fits o t

/-- Every touch of `fp` of a positive size may have been made at an
occurrence in `os`. -/
def AttrW (os : List Occ) (fp : C.Footprint) : Prop :=
  ∀ t ∈ fp, t.size = 0 ∨ ∃ o ∈ os, (t.write = true → o.write = true)

theorem AttrF.nil {os : List Occ} : AttrF os [] := fun _ h => nomatch h
theorem AttrW.nil {os : List Occ} : AttrW os [] := fun _ h => nomatch h

theorem AttrF.append {os : List Occ} {f g : C.Footprint} (hf : AttrF os f) (hg : AttrF os g) :
    AttrF os (f ++ g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hf t h
  · exact hg t h

theorem AttrW.append {os : List Occ} {f g : C.Footprint} (hf : AttrW os f) (hg : AttrW os g) :
    AttrW os (f ++ g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hf t h
  · exact hg t h

theorem AttrF.mono {os os' : List Occ} {f : C.Footprint} (h : AttrF os f) (hs : ∀ o ∈ os, o ∈ os') :
    AttrF os' f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hf⟩
  · exact .inl h
  · exact .inr ⟨o, hs o ho, hf⟩

theorem AttrW.mono {os os' : List Occ} {f : C.Footprint} (h : AttrW os f) (hs : ∀ o ∈ os, o ∈ os') :
    AttrW os' f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hf⟩
  · exact .inl h
  · exact .inr ⟨o, hs o ho, hf⟩

theorem AttrF.attrW {os : List Occ} {f : C.Footprint} (h : AttrF os f) : AttrW os f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hf⟩
  · exact .inl h
  · exact .inr ⟨o, ho, hf.1⟩

theorem AttrF.of_sub {os : List Occ} {f g : C.Footprint} (h : AttrF os f) (hs : ∀ t ∈ g, t ∈ f) :
    AttrF os g := fun t ht => h t (hs t ht)

theorem AttrW.of_sub {os : List Occ} {f g : C.Footprint} (h : AttrW os f) (hs : ∀ t ∈ g, t ∈ f) :
    AttrW os g := fun t ht => h t (hs t ht)

theorem AttrW.settleCall {os : List Occ} {f : C.Footprint} (h : AttrW os f) :
    AttrF os f.settleCall := by
  intro t ht
  simp only [C.Footprint.settleCall, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  rcases h t' ht' with h | ⟨o, ho, hw⟩
  · exact .inl h
  · exact .inr ⟨o, ho, hw, fun _ => rfl, fun _ => rfl⟩

theorem AttrF.settleCall {os : List Occ} {f : C.Footprint} (h : AttrF os f) :
    AttrF os f.settleCall := h.attrW.settleCall

theorem AttrF.size0 {os : List Occ} {f : C.Footprint} (h : ∀ t ∈ f, t.size = 0) : AttrF os f :=
  fun t ht => .inl (h t ht)

theorem tmpFp_size0 {cs : Array Composite} {ty : CType} {g : C.Footprint} (h : C.TmpFp cs ty g) :
    ∀ t ∈ g, t.size = 0 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · intro t ht; simp only [List.mem_singleton] at ht; subst ht; rfl
  · intro t ht; cases ht

/-- An operand's footprint, counted at its node. -/
theorem AttrF.up {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (hs : settles n i = false) (h : AttrF (occs a) f) :
    AttrF (occs (.mk n ty cat loc)) f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hw, hse, hb⟩
  · exact .inl h
  · have hb' : settlesByCall n i = false := by
      cases h' : settlesByCall n i
      · rfl
      · rw [settlesByCall_settles h'] at hs; cases hs
    refine .inr ⟨o.up n i, up_mem_occs ha ho, hw, ?_, ?_⟩
    · simp only [Occ.up, hs, Bool.or_false]; exact hse
    · simp only [Occ.up, hb', Bool.or_false]; exact hb

/-- An operand's footprint, settled after it (`Footprint.settle`). -/
theorem AttrF.upSettle {n : ExprNode} {i : Nat} {os : List Occ} {f : C.Footprint}
    (hs : settlesByCall n i = false) (h : AttrF os f) :
    AttrF (os.map (Occ.up n i)) f.settle := by
  intro t ht
  simp only [C.Footprint.settle, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  rcases h t' ht' with h | ⟨o, ho, hw, _, hb⟩
  · exact .inl h
  · refine .inr ⟨o.up n i, List.mem_map_of_mem ho, hw, fun _ => rfl, ?_⟩
    simp only [Occ.up, hs, Bool.or_false]; exact hb

theorem AttrF.upMap {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (h : AttrF ((occs a).map (Occ.up n i)) f) :
    AttrF (occs (.mk n ty cat loc)) f :=
  h.mono fun o ho => by
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact up_mem_occs ha ho'

theorem AttrW.up {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (h : AttrW (occs a) f) :
    AttrW (occs (.mk n ty cat loc)) f := by
  intro t ht
  rcases h t ht with h | ⟨o, ho, hw⟩
  · exact .inl h
  · exact .inr ⟨o.up n i, up_mem_occs ha ho, hw⟩

theorem AttrW.upMap {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {f : C.Footprint} (ha : (kids n)[i]? = some a) (h : AttrW ((occs a).map (Occ.up n i)) f) :
    AttrW (occs (.mk n ty cat loc)) f :=
  h.mono fun o ho => by
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact up_mem_occs ha ho'

/-- The node's own access. -/
theorem AttrF.own {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {w : Bool}
    {t : C.Touch} (h : ownTouch n = some w) (hw : t.write = true → w = true) (hs : t.settled = false := by rfl)
    (hb : t.byCall = false := by rfl) :
    AttrF (occs (.mk n ty cat loc)) [t] := by
  intro t' ht'
  simp only [List.mem_singleton] at ht'
  subst ht'
  refine .inr ⟨_, own_mem_occs h, hw, ?_, ?_⟩ <;> intro h <;> cases h

/-! ## The invariant: each state of a node's evaluation, attributed -/

/-- The number of unsequenced operands of `n` (`C.kidsOf`). -/
def nk (n : ExprNode) : Nat := ((C.kidsOf n).getD []).length

mutual
/-- `r` is a state of the evaluation of the source expression `k`, with
each touch of its footprints attributed to an occurrence of `k`: a
finished value or designator with its flags (`AttrF`), a call in
progress without them (`AttrW`), an operator with each operand a state of
the operand it stands for (`StL`), and a sequenced operator with its
first operand's footprint settled and the operand it chose running. -/
def St (k : Expr) : C.RExpr → Prop
  | .src e => e = k
  | .val _ fp | .loc _ fp => AttrF (occs k) fp
  | .hole fp => AttrW (occs k) fp
  | .op n _ ks => (∃ ty' cat loc, k = .mk n ty' cat loc) ∧ StL n 0 ks
  | .seqd n _ fp rest => (∃ ty' cat loc, k = .mk n ty' cat loc) ∧
      ∃ a j b, (kids n)[0]? = some a ∧ AttrF ((occs a).map (Occ.up n 0)) fp ∧
        (kids n)[j]? = some b ∧ 0 < j ∧ St b rest
  | .pend _ e => St k e

/-- The operands `ks` of `n`, from operand `i`: each unsequenced one a
state of the operand it stands for, past them only a held read
(`C.Red.compoundRead`). -/
def StL (n : ExprNode) (i : Nat) : List C.RExpr → Prop
  | [] => True
  | r :: ks => ((i < nk n ∧ ∃ a, (kids n)[i]? = some a ∧ St a r) ∨
      (nk n ≤ i ∧ ∃ bs, r = .val (.agg bs) [])) ∧ StL n (i + 1) ks
end

/-- `StL`, operand by operand. -/
def KidSt (n : ExprNode) (i : Nat) (r : C.RExpr) : Prop :=
  (i < nk n ∧ ∃ a, (kids n)[i]? = some a ∧ St a r) ∨ (nk n ≤ i ∧ ∃ bs, r = .val (.agg bs) [])

theorem stL_iff {n : ExprNode} {ks : List C.RExpr} {i : Nat} :
    StL n i ks ↔ ∀ j r, ks[j]? = some r → KidSt n (i + j) r := by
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
    St k (.op n ty ks) ↔ (∃ ty' cat loc, k = .mk n ty' cat loc) ∧ ∀ i r, ks[i]? = some r → KidSt n i r := by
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

theorem nk_le_kids (n : ExprNode) : nk n ≤ (kids n).length := by
  simp [nk, kids]

theorem kids_getElem?_lt {n : ExprNode} {i : Nat} (h : i < nk n) :
    (kids n)[i]? = ((C.kidsOf n).getD [])[i]? := by
  simp only [kids, nk] at h ⊢
  rw [List.getElem?_append_left h]

/-- Every touch a state has made may have been made at an occurrence. -/
theorem St.touched : ∀ {k : Expr} (r : C.RExpr), St k r → AttrW (occs k) r.touched
  | _, .src _, _ => by simp only [C.RExpr.touched]; exact AttrW.nil
  | _, .val _ _, h => by simp only [St] at h; exact h.attrW
  | _, .loc _ _, h => by simp only [St] at h; exact h.attrW
  | _, .hole _, h => by simp only [St] at h; exact h
  | k, .op n ty ks, h => by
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
  | k, .seqd n ty fp rest, h => by
    simp only [St] at h
    obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, _, hs⟩ := h
    simp only [C.RExpr.touched]
    exact AttrW.append (hf.attrW.upMap ha) (AttrW.up hb (St.touched rest hs))
  | k, .pend _ e, h => by simp only [St] at h; simp only [C.RExpr.touched]; exact St.touched e h
  termination_by _ r => sizeOf r
  decreasing_by
    all_goals first
      | assumption
      | (simp only [C.RExpr.seqd.sizeOf_spec, C.RExpr.pend.sizeOf_spec]; omega)
      | (simp_wf; omega)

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

/-! ## Operands of an operator state -/

theorem St.kid {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i : Nat} {r : C.RExpr}
    (h : St k (.op n ty ks)) (hr : ks[i]? = some r) (hi : i < nk n) :
    ∃ ty' cat loc a, k = .mk n ty' cat loc ∧ (kids n)[i]? = some a ∧ St a r := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  rcases hks i r hr with ⟨_, a, ha, hs⟩ | ⟨hle, _⟩
  · exact ⟨ty', cat, loc, a, rfl, ha, hs⟩
  · omega

/-- The footprint of a finished unsequenced operand, counted at the node. -/
theorem St.kidF {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i : Nat} {r : C.RExpr}
    {fp : C.Footprint} (h : St k (.op n ty ks)) (hr : ks[i]? = some r) (hd : r.done = some fp)
    (hi : i < nk n) (hs : settles n i = false) : AttrF (occs k) fp := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid hr hi
  cases r <;> simp only [C.RExpr.done, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;>
    exact AttrF.up ha hs hst

/-- The footprint of an operand that is an operator over a finished
operand (`C.Red.bfLoad`: a bit-field designator), counted at the node. -/
theorem St.kidF2 {k : Expr} {n n' : ExprNode} {ty ty₂ : QualType} {ks ks' : List C.RExpr} {i j : Nat}
    {r : C.RExpr} {fp : C.Footprint} (h : St k (.op n ty ks)) (hr : ks[i]? = some (.op n' ty₂ ks'))
    (hi : i < nk n) (hs : settles n i = false)
    (hr' : ks'[j]? = some r) (hd : r.done = some fp) (hj : j < nk n') (hs' : settles n' j = false) :
    AttrF (occs k) fp := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid hr hi
  obtain ⟨_, _, _, rfl⟩ := (st_op.mp hst).1
  exact AttrF.up ha hs (hst.kidF hr' hd hj hs')

/-- Accesses made by the node itself. -/
theorem St.ownF {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {w : Bool} {g : C.Footprint}
    (h : St k (.op n ty ks)) (hw : ownTouch n = some w) (hg : ∀ t ∈ g, t.write = true → w = true) :
    AttrF (occs k) g := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, _⟩ := st_op.mp h
  intro t ht
  refine .inr ⟨_, own_mem_occs hw, hg t ht, ?_, ?_⟩ <;> intro h <;> cases h

theorem St.covered_node {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr}
    (h : St k (.op n ty ks)) (hc : Expr.covered k = true) : coveredNode n = true := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, _⟩ := st_op.mp h
  exact Slice.covered_node hc

/-! ## Plugging a step into a state -/

theorem plug_done {v : C.RExpr} {x y r' : C.RExpr} (hv : v.done.isSome) (hp : C.Plug v x y r') :
    x = v ∧ r' = y := by
  cases hp with
  | here => exact ⟨rfl, rfl⟩
  | kid => simp [C.RExpr.done] at hv
  | seqd => simp [C.RExpr.done] at hv
  | pend => simp [C.RExpr.done] at hv

theorem plugRet_done {v : C.RExpr} {x y r' : C.RExpr} (hv : v.done.isSome) (hp : C.PlugRet v x y r') :
    x = v ∧ r' = y := by
  cases hp with
  | here => exact ⟨rfl, rfl⟩
  | kid => simp [C.RExpr.done] at hv
  | seqd => simp [C.RExpr.done] at hv
  | pend => simp [C.RExpr.done] at hv

theorem stL_set {n : ExprNode} {ks : List C.RExpr} {i : Nat} {r : C.RExpr}
    (h : ∀ j r, ks[j]? = some r → KidSt n j r) (hr : KidSt n i r) :
    ∀ j r', (ks.set i r)[j]? = some r' → KidSt n j r' := by
  intro j r' hj
  rw [List.getElem?_set] at hj
  split at hj
  · split at hj
    · subst_vars; simp only [Option.some.injEq] at hj; subst hj; exact hr
    · cases hj
  · exact h j r' hj

/-- A step at an evaluable position keeps the invariant, if it keeps it
at that position. -/
theorem St.plug {r x y r' : C.RExpr} (hp : C.Plug r x y r') (hx : x.done = none)
    (hstep : ∀ k, Expr.covered k = true → St k x → St k y) :
    ∀ {e : Expr}, Expr.covered e = true → St e r → St e r' := by
  induction hp with
  | here => exact fun hc hs => hstep _ hc hs
  | @kid n ty ks i k₀ x y k' hk _ ih =>
    intro e hc hs
    obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp hs
    refine st_op.mpr ⟨⟨ty', cat, loc, rfl⟩, stL_set hks ?_⟩
    rcases hks i k₀ hk with ⟨hi, a, ha, hsa⟩ | ⟨hle, bs, rfl⟩
    · exact .inl ⟨hi, a, ha, ih hx hstep (covered_kid hc ha) hsa⟩
    · rename_i hp
      obtain ⟨rfl, _⟩ := plug_done (by simp [C.RExpr.done]) hp
      simp [C.RExpr.done] at hx
  | seqd _ ih =>
    intro e hc hs
    simp only [St] at hs ⊢
    obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, hj, hsb⟩ := hs
    exact ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, hj, ih hx hstep (covered_kid hc hb) hsb⟩
  | pend _ ih =>
    intro e hc hs
    simp only [St] at hs ⊢
    exact ih hx hstep hc hs

/-- `St.plug` for a returning call (`C.PlugRet`), which also settles the
first operands of the sequenced operators on the path. -/
theorem St.plugRet {r x y r' : C.RExpr} (hp : C.PlugRet r x y r') (hx : x.done = none)
    (hstep : ∀ k, Expr.covered k = true → St k x → St k y) :
    ∀ {e : Expr}, Expr.covered e = true → St e r → St e r' := by
  induction hp with
  | here => exact fun hc hs => hstep _ hc hs
  | @kid n ty ks i k₀ x y k' hk _ ih =>
    intro e hc hs
    obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp hs
    refine st_op.mpr ⟨⟨ty', cat, loc, rfl⟩, stL_set hks ?_⟩
    rcases hks i k₀ hk with ⟨hi, a, ha, hsa⟩ | ⟨hle, bs, rfl⟩
    · exact .inl ⟨hi, a, ha, ih hx hstep (covered_kid hc ha) hsa⟩
    · rename_i hp
      obtain ⟨rfl, _⟩ := plugRet_done (by simp [C.RExpr.done]) hp
      simp [C.RExpr.done] at hx
  | seqd _ ih =>
    intro e hc hs
    simp only [St] at hs ⊢
    obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, hj, hsb⟩ := hs
    exact ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf.settleCall, hb, hj, ih hx hstep (covered_kid hc hb) hsb⟩
  | pend _ ih =>
    intro e hc hs
    simp only [St] at hs ⊢
    exact ih hx hstep hc hs

/-! ## Each rule of `C.Red` keeps the invariant -/

theorem St.seqd_node {k : Expr} {n : ExprNode} {ty : QualType} {fp : C.Footprint} {rest : C.RExpr}
    (h : St k (.seqd n ty fp rest)) (hc : Expr.covered k = true) : coveredNode n = true := by
  simp only [St] at h
  obtain ⟨⟨ty', cat, loc, rfl⟩, _⟩ := h
  exact Slice.covered_node hc

theorem St.src_node {k : Expr} {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (h : St k (.src (.mk n ty cat loc))) (hc : Expr.covered k = true) : coveredNode n = true := by
  simp only [St] at h
  subst h
  exact Slice.covered_node hc

/-- The reads `C.memberFp` adds are already in the footprint. -/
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
    (h : St k (.op n ty (ks ++ [r]))) : St k (.op n ty ks) := by
  obtain ⟨hk, hks⟩ := st_op.mp h
  refine st_op.mpr ⟨hk, fun i r' hr => hks i r' ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr

theorem St.kidSt_pend {n : ExprNode} {i : Nat} {st : C.PendStore} {e : C.RExpr}
    (h : KidSt n i (.pend st e)) : KidSt n i e := by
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
    {b : Expr} (h : St k (.op n ty [r])) (hd : r.done = some fp) (h0 : 0 < nk n)
    (hs : settlesByCall n 0 = false) (hb : (kids n)[j]? = some b) (hj : 0 < j) :
    St k (.seqd n ty fp.settle (.src b)) := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid (i := 0) rfl h0
  have hf : AttrF (occs a) fp := by
    cases r <;> simp only [C.RExpr.done, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;> exact hst
  simp only [St]
  exact ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, AttrF.upSettle hs hf, hb, hj, rfl⟩

/-- The first operand of a sequenced operator, finished, as its value. -/
theorem St.seqShort {k : Expr} {n : ExprNode} {ty : QualType} {r : C.RExpr} {fp : C.Footprint} {v : C.Val}
    (h : St k (.op n ty [r])) (hd : r.done = some fp) (h0 : 0 < nk n)
    (hs : settlesByCall n 0 = false) : St k (.val v fp.settle) := by
  obtain ⟨ty', cat, loc, a, rfl, ha, hst⟩ := h.kid (i := 0) rfl h0
  have hf : AttrF (occs a) fp := by
    cases r <;> simp only [C.RExpr.done, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;> exact hst
  simp only [St]
  exact (AttrF.upSettle hs hf).upMap ha

/-- The end of a sequenced operator: both operands' footprints. -/
theorem St.seqEnd {k : Expr} {n : ExprNode} {ty : QualType} {fp fp' : C.Footprint} {v : C.Val}
    (h : St k (.seqd n ty fp (.val v fp')))
    (hn : (∃ a b, n = .logAnd a b) ∨ (∃ a b, n = .logOr a b) ∨
      (∃ c t e, n = .cond c t e) ∨ ∃ a b, n = .comma a b) :
    AttrF (occs k) (fp ++ fp') := by
  simp only [St] at h
  obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, hj, hsb⟩ := h
  exact AttrF.append (hf.upMap ha) (AttrF.up hb (settles_seq_pos hn hj) hsb)

syntax "attr_tac" : tactic
macro_rules
  | `(tactic| attr_tac) => `(tactic| repeat (first
      | exact AttrF.nil
      | exact AttrF.size0 (tmpFp_size0 ‹_›)
      | exact (‹St _ (.op _ _ _)›).kidF (i := 0) rfl rfl (by simp [nk, C.kidsOf]) rfl
      | exact (‹St _ (.op _ _ _)›).kidF (i := 1) rfl rfl (by simp [nk, C.kidsOf]) rfl
      | exact (‹St _ (.op _ _ _)›).kidF2 (i := 0) (j := 0) rfl (by simp [nk, C.kidsOf]) rfl rfl rfl (by simp [nk, C.kidsOf]) rfl
      | (refine (‹St _ (.op _ _ _)›).ownF rfl ?_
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
    ∀ k, Expr.covered k = true → St k x → St k y := by
  induction h
  all_goals intro k hc hs
  all_goals first
    | (have := hs.covered_node hc; simp [coveredNode] at this; done)
    | (have := hs.seqd_node hc; simp [coveredNode] at this; done)
    | (have := hs.src_node hc; simp [coveredNode] at this; done)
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
    have := ih k hc hs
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
    exact ih k hc (st_op_dropLast (ks := [_, _]) hs)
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
      refine hs.ownF rfl ?_ <;> intro t ht <;>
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
    (h : St k (.op (.call f args fty gen) ty ks)) (hv : C.valsOf ks = some (vs, fps)) :
    St k (.hole fps.flatten) := by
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

/-- Every state of a covered full expression's evaluation is attributed. -/
theorem St.reach {X : C.Ctx} {e : Expr} {r : C.RExpr} (hc : Expr.covered e = true)
    (h : ExprReach X e r) : St e r := by
  induction h with
  | start => simp [St]
  | red _ hp hred ih =>
    unfold C.PlugRed at hp
    split at hp
    · exact St.plugRet hp (red_not_done hred) (St.red hred) hc ih
    · exact St.plug hp (red_not_done hred) (St.red hred) hc ih
  | call _ hp hv ih =>
    exact St.plug hp rfl (fun _ _ hs => hs.call hv) hc ih
  | ret _ hp ih =>
    refine St.plugRet hp rfl (fun _ _ hs => ?_) hc ih
    simp only [St] at hs ⊢
    exact hs.settleCall

/-! ## The node at an evaluable position -/

theorem nodeAt_cons {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {i : Nat} {a : Expr}
    {P : List Nat} (ha : (kids n)[i]? = some a) : nodeAt (.mk n ty cat loc) (i :: P) = nodeAt a P := by
  simp only [nodeAt, ha]

/-- The operator at an evaluable position of a state is a state of the
node at a position of the source. -/
theorem St.descend {r x y r' : C.RExpr} (hp : C.Plug r x y r') (hx : x.done = none) :
    ∀ {e : Expr}, Expr.covered e = true → St e r →
      ∃ P k, nodeAt e P = some k ∧ Expr.covered k = true ∧ St k x := by
  induction hp with
  | here => exact fun hc hs => ⟨[], _, rfl, hc, hs⟩
  | @kid n ty ks i k₀ x y k' hk hp ih =>
    intro e hc hs
    obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp hs
    rcases hks i k₀ hk with ⟨_, a, ha, hsa⟩ | ⟨_, bs, rfl⟩
    · obtain ⟨P, k, hP, hck, hsk⟩ := ih hx (covered_kid hc ha) hsa
      exact ⟨i :: P, k, by rw [nodeAt_cons ha]; exact hP, hck, hsk⟩
    · obtain ⟨rfl, _⟩ := plug_done (by simp [C.RExpr.done]) hp
      simp [C.RExpr.done] at hx
  | seqd _ ih =>
    intro e hc hs
    simp only [St] at hs
    obtain ⟨⟨ty', cat, loc, rfl⟩, a, j, b, ha, hf, hb, hj, hsb⟩ := hs
    obtain ⟨P, k, hP, hck, hsk⟩ := ih hx (covered_kid hc hb) hsb
    exact ⟨j :: P, k, by rw [nodeAt_cons hb]; exact hP, hck, hsk⟩
  | pend _ ih =>
    intro e hc hs
    simp only [St] at hs
    exact ih hx hc hs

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

theorem Covers.lift {e k : Expr} {P : List Nat} {x y : C.Touch} (h : nodeAt e P = some k)
    (hc : Covers k x y) : Covers e x y := by
  obtain ⟨p, q, hpq, ⟨o, ho, rfl, hx⟩, ⟨o', ho', rfl, hy⟩⟩ := hc
  obtain ⟨u, hu, hup, huw⟩ := nodeAt_occs h ho
  obtain ⟨u', hu', hup', huw'⟩ := nodeAt_occs h ho'
  refine ⟨P ++ o.pos, P ++ o'.pos, ?_, ⟨u, hu, hup, huw ▸ hx⟩, ⟨u', hu', hup', huw' ▸ hy⟩⟩
  rcases hpq with hpq | hpq
  · exact .inl (nodeAt_pairs h hpq)
  · exact .inr (nodeAt_pairs h hpq)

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

theorem settles_own {n : ExprNode} {w : Bool} {i : Nat} (h : ownTouch n = some w) :
    settles n i = false ∧ settlesByCall n i = false := by
  cases n <;> simp [ownTouch] at h <;> simp [settles, settlesByCall]

/-- Two unsequenced operands' touches: a pair the enumeration lists. -/
theorem St.covers_sib {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i j : Nat}
    {ki kj : C.RExpr} {x y : C.Touch} (h : St k (.op n ty ks)) (hi : ks[i]? = some ki)
    (hj : ks[j]? = some kj) (hij : i ≠ j) (hx : x ∈ ki.touched) (hy : y ∈ kj.touched)
    (hx0 : 0 < x.size) (hy0 : 0 < y.size) (hw : x.write = true ∨ y.write = true) : Covers k x y := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  have pick : ∀ {l : Nat} {kl : C.RExpr} {t : C.Touch}, ks[l]? = some kl → t ∈ kl.touched → 0 < t.size →
      ∃ a o, (kids n)[l]? = some a ∧ l < nk n ∧ o ∈ occs a ∧ (t.write = true → o.write = true) := by
    intro l kl t hl ht ht0
    rcases hks l kl hl with ⟨hl', a, ha, hs⟩ | ⟨_, bs, rfl⟩
    · rcases (St.touched _ hs) t ht with h0 | ⟨o, ho, hw⟩
      · omega
      · exact ⟨a, o, ha, hl', ho, hw⟩
    · cases ht
  obtain ⟨a, o, ha, hi', ho, hxo⟩ := pick hi hx hx0
  obtain ⟨b, o', hb, hj', ho', hyo⟩ := pick hj hy hy0
  have hw' : (o.write || o'.write) = true := by
    rcases hw with hw | hw <;> simp [hxo, hyo, hw]
  have mx : MadeAt (.mk n ty' cat loc) (i :: o.pos) x := ⟨o.up n i, up_mem_occs ha ho, rfl, hxo⟩
  have my : MadeAt (.mk n ty' cat loc) (j :: o'.pos) y := ⟨o'.up n j, up_mem_occs hb ho', rfl, hyo⟩
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨_, _, .inl (mem_pairs_sib ha hb hi' hj' hlt ho ho' hw'), mx, my⟩
  · exact ⟨_, _, .inr (mem_pairs_sib hb ha hj' hi' hlt ho' ho (by rw [Bool.or_comm]; exact hw')), mx, my⟩

/-- A node's own access and an operand's write that is not settled
before it (`C.WriteClash`; for a node that may write, also
`C.CompoundNoConflict`, one not settled by a call): a pair the
enumeration lists. -/
theorem St.covers_own {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i : Nat} {w : Bool}
    {ki : C.RExpr} {fp : C.Footprint} {t x : C.Touch} (h : St k (.op n ty ks)) (hn : ownTouch n = some w)
    (hi : ks[i]? = some ki) (hd : ki.done = some fp) (hx : x ∈ fp) (hxw : x.write = true)
    (hx0 : 0 < x.size) (hr : w = false → x.settled = false)
    (hs : w = true → x.settled = false ∨ x.byCall = false) (ht : t.write = true → w = true) :
    Covers k t x := by
  obtain ⟨⟨ty', cat, loc, rfl⟩, hks⟩ := st_op.mp h
  rcases hks i ki hi with ⟨hi', a, ha, hsa⟩ | ⟨_, bs, rfl⟩
  · have hf : AttrF (occs a) fp := by
      cases ki <;> simp only [C.RExpr.done, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;>
        exact hsa
    rcases hf x hx with h0 | ⟨o, ho, hwo, hso, hbo⟩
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
      exact ⟨[], i :: o.pos, .inl (mem_pairs_own hn ha hi' ho hm),
        ⟨_, own_mem_occs hn, rfl, ht⟩, ⟨o.up n i, up_mem_occs ha ho, rfl, fun _ => hwo hxw⟩⟩
  · simp only [C.RExpr.done, Option.some.injEq] at hd; subst hd; cases hx

/-! ## B2 -/

/-- B2, for two unsequenced operands of a node at an evaluable position
of a state of a covered full expression's evaluation (`C.KidsConflict`,
`C.NoConflict` in the rules of `C.Red`): two touches of positive size,
one a write, are a pair the enumeration covers. -/
theorem covers_sib {X : C.Ctx} {e : Expr} {r z r' : C.RExpr} {n : ExprNode} {ty : QualType}
    {ks : List C.RExpr} {i j : Nat} {ki kj : C.RExpr} {x y : C.Touch}
    (hc : Expr.covered e = true) (hr : ExprReach X e r) (hp : C.Plug r (.op n ty ks) z r')
    (hi : ks[i]? = some ki) (hj : ks[j]? = some kj) (hij : i ≠ j) (hx : x ∈ ki.touched)
    (hy : y ∈ kj.touched) (hx0 : 0 < x.size) (hy0 : 0 < y.size) (hw : x.write = true ∨ y.write = true) :
    Covers e x y := by
  obtain ⟨P, k, hP, _, hs⟩ := St.descend hp rfl hc (St.reach hc hr)
  exact Covers.lift hP (hs.covers_sib hi hj hij hx hy hx0 hy0 hw)

/-- B2, for a node's own access `t` at an evaluable position of a state
of a covered full expression's evaluation, and a write `x` of positive
size in a finished operand's footprint, not settled (for a read,
`C.WriteClash`) or not settled by a call (for a write,
`C.WriteClash` and `C.CompoundNoConflict`): a pair the enumeration
covers. -/
theorem covers_own {X : C.Ctx} {e : Expr} {r z r' : C.RExpr} {n : ExprNode} {ty : QualType}
    {ks : List C.RExpr} {i : Nat} {w : Bool} {ki : C.RExpr} {fp : C.Footprint} {t x : C.Touch}
    (hc : Expr.covered e = true) (hr : ExprReach X e r) (hp : C.Plug r (.op n ty ks) z r')
    (hn : ownTouch n = some w) (hi : ks[i]? = some ki) (hd : ki.done = some fp) (hx : x ∈ fp)
    (hxw : x.write = true) (hx0 : 0 < x.size) (hrd : w = false → x.settled = false)
    (hs : w = true → x.settled = false ∨ x.byCall = false) (ht : t.write = true → w = true) :
    Covers e t x := by
  obtain ⟨P, k, hP, _, hst⟩ := St.descend hp rfl hc (St.reach hc hr)
  exact Covers.lift hP (hst.covers_own hn hi hd hx hxw hx0 hrd hs ht)

end VerifiedCC.Frontend.Slice
