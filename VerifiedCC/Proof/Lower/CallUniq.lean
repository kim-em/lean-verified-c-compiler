/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchExpr

/-!
# A matched expression has at most one ready call node

A *ready* call node is a call whose operands are all evaluated
(`ReadyCall`): C may call it next. In a matched operand (`MR`) every node
has at most one operand that is neither code-less nor unevaluated: an
operand to the right of one whose code has not all run is unevaluated
(`Seq2`, `MArgsAt.cons`, the callee before the arguments). Code-less
operands (`MR … []`) and unevaluated ones have no call node, and
nothing in a matched operand is a call's `hole`. So:

* `MRAt.good`: a matched operand has no hole (`HF`) and at most one ready
  call node at one position (`UC`); one with no code left has none
  (`Quiet`);
* `plug_hole`: in a hole-free expression with a node replaced by a hole,
  that hole is the only one, so filling it is replacing the node.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- A call node whose operands are all evaluated. -/
def ReadyCall (N : C.RExpr) : Prop :=
  ∃ fn cargs fty gen ty kids, N = .op (.call fn cargs fty gen) ty kids ∧ ∀ k ∈ kids, k.done.isSome

/-- No call's hole anywhere, and no read-modify-write in progress
(`C.RExpr.rmwOpen`, so a call may start: `C.Step.call`). -/
def HF (k : C.RExpr) : Prop := (∀ fp y e', ¬ C.Plug k (.hole fp) y e') ∧ k.rmwOpen = false

/-- No ready call node anywhere. -/
def NC (k : C.RExpr) : Prop := ∀ N x e', C.Plug k N x e' → ¬ ReadyCall N

/-- At most one ready call node, at one position. -/
def UC (k : C.RExpr) : Prop :=
  ∀ N₁ N₂ x e₁ e₂, C.Plug k N₁ x e₁ → C.Plug k N₂ x e₂ → ReadyCall N₁ → ReadyCall N₂ → N₁ = N₂ ∧ e₁ = e₂

/-- The same for a list of operands: at most one ready call node, in one
operand. -/
def UCL (kids : List C.RExpr) : Prop :=
  ∀ (i j : Nat) ki kj N₁ N₂ x e₁ e₂, kids[i]? = some ki → kids[j]? = some kj → C.Plug ki N₁ x e₁ → C.Plug kj N₂ x e₂ →
    ReadyCall N₁ → ReadyCall N₂ → i = j ∧ N₁ = N₂ ∧ e₁ = e₂

def Quiet (k : C.RExpr) : Prop := HF k ∧ NC k
def Good (k : C.RExpr) : Prop := HF k ∧ UC k

/-! ### Inversions of `Plug` -/

theorem plug_op_inv {n ty kids N x e'} (h : C.Plug (.op n ty kids) N x e') :
    (N = .op n ty kids ∧ e' = x) ∨ ∃ i k k', kids[i]? = some k ∧ C.Plug k N x k' ∧ e' = .op n ty (kids.set i k') := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hi hp => exact .inr ⟨_, _, _, hi, hp, rfl⟩

theorem plug_seqd_inv {n ty fp r N x e'} (h : C.Plug (.seqd n ty fp r) N x e') :
    (N = .seqd n ty fp r ∧ e' = x) ∨ ∃ r', C.Plug r N x r' ∧ e' = .seqd n ty fp r' := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | seqd hp => exact .inr ⟨_, hp, rfl⟩

theorem plug_pend_inv {st r N x e'} (h : C.Plug (.pend st r) N x e') :
    (N = .pend st r ∧ e' = x) ∨ ∃ r', C.Plug r N x r' ∧ e' = .pend st r' := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | pend hp => exact .inr ⟨_, hp, rfl⟩

/-- A leaf is only its own position. -/
def Leaf : C.RExpr → Prop
  | .src _ | .val _ _ | .loc _ _ => True
  | _ => False

theorem plug_leaf {k N x e'} (hl : Leaf k) (h : C.Plug k N x e') : N = k ∧ e' = x := by
  cases h with
  | here => exact ⟨rfl, rfl⟩
  | kid => simp [Leaf] at hl
  | seqd => simp [Leaf] at hl
  | pend => simp [Leaf] at hl

theorem quiet_leaf {k} (hl : Leaf k) : Quiet k := by
  refine ⟨⟨fun fp y e' h => ?_, ?_⟩, fun N x e' h hr => ?_⟩
  · obtain ⟨rfl, -⟩ := plug_leaf hl h; simp [Leaf] at hl
  · cases k <;> simp_all [Leaf, C.RExpr.rmwOpen]
  · obtain ⟨rfl, -⟩ := plug_leaf hl h
    obtain ⟨_, _, _, _, _, _, rfl, -⟩ := hr; simp [Leaf] at hl

theorem quiet_src {e} : Quiet (.src e) := quiet_leaf trivial
theorem quiet_val {v fp} : Quiet (.val v fp) := quiet_leaf trivial
theorem quiet_loc {p fp} : Quiet (.loc p fp) := quiet_leaf trivial
theorem quiet_isSrc {k} (h : IsSrc k) : Quiet k := by obtain ⟨e, rfl⟩ := h; exact quiet_src

theorem Quiet.good {k} (h : Quiet k) : Good k :=
  ⟨h.1, fun _ _ _ _ _ h₁ _ hr₁ _ => absurd hr₁ (h.2 _ _ _ h₁)⟩

/-! ### Nodes -/

theorem rmwOpenList_false : ∀ {ks : List C.RExpr}, (∀ k ∈ ks, k.rmwOpen = false) → C.rmwOpenList ks = false
  | [], _ => rfl
  | k :: ks, h => by
    have hks : C.rmwOpenList ks = false := rmwOpenList_false fun k' hk => h k' (List.mem_cons_of_mem _ hk)
    simp only [C.rmwOpenList, h k List.mem_cons_self, hks, Bool.or_self]

/-- Only a compound assignment's node holds a read (`C.Red.compoundRead`). -/
theorem heldRead_none {n : ExprNode} {ks : List C.RExpr} (h : C.compoundLhs n = none) : C.heldRead n ks = false := by
  unfold C.heldRead; split <;> (try split) <;> simp_all [C.compoundLhs]

/-- A held read is the third operand of a node with three (or four, with
the element size of `+=` or `-=` on a pointer to a VLA after it). -/
theorem heldRead_len {n : ExprNode} {ks : List C.RExpr} (h : ks.length < 3) : C.heldRead n ks = false := by
  unfold C.heldRead; split <;> simp_all

theorem hf_op {n ty kids} (hn : C.heldRead n kids = false) (h : ∀ k ∈ kids, HF k) : HF (.op n ty kids) := by
  refine ⟨fun fp y e' hp => ?_, ?_⟩
  · rcases plug_op_inv hp with ⟨h', -⟩ | ⟨i, k, k', hi, hp', -⟩
    · cases h'
    · exact (h k (List.mem_of_getElem? hi)).1 _ _ _ hp'
  · simp only [C.RExpr.rmwOpen, hn, rmwOpenList_false (fun k hk => (h k hk).2), Bool.or_self]

theorem hf_seqd {n ty fp r} (h : HF r) : HF (.seqd n ty fp r) := by
  refine ⟨fun fp' y e' hp => ?_, by simpa [C.RExpr.rmwOpen] using h.2⟩
  rcases plug_seqd_inv hp with ⟨h', -⟩ | ⟨r', hp', -⟩
  · cases h'
  · exact h.1 _ _ _ hp'

theorem done_nc {k : C.RExpr} (h : k.done.isSome) : NC k := by
  cases k <;> simp [C.RExpr.done] at h <;> first | exact quiet_val.2 | exact quiet_loc.2

theorem uc_op {n ty kids} (h : UCL kids) : UC (.op n ty kids) := by
  intro N₁ N₂ x e₁ e₂ h₁ h₂ hr₁ hr₂
  rcases plug_op_inv h₁ with ⟨rfl, rfl⟩ | ⟨i, ki, ki', hi, hp₁, rfl⟩ <;>
    rcases plug_op_inv h₂ with ⟨rfl, rfl⟩ | ⟨j, kj, kj', hj, hp₂, rfl⟩
  · exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, he, hd⟩ := hr₁
    cases he
    exact absurd hr₂ (done_nc (hd kj (List.mem_of_getElem? hj)) _ _ _ hp₂)
  · obtain ⟨_, _, _, _, _, _, he, hd⟩ := hr₂
    cases he
    exact absurd hr₁ (done_nc (hd ki (List.mem_of_getElem? hi)) _ _ _ hp₁)
  · obtain ⟨rfl, rfl, rfl⟩ := h i j ki kj N₁ N₂ x ki' kj' hi hj hp₁ hp₂ hr₁ hr₂
    exact ⟨rfl, rfl⟩

theorem uc_seqd {n ty fp r} (h : UC r) : UC (.seqd n ty fp r) := by
  intro N₁ N₂ x e₁ e₂ h₁ h₂ hr₁ hr₂
  rcases plug_seqd_inv h₁ with ⟨rfl, rfl⟩ | ⟨r₁, hp₁, rfl⟩
  · obtain ⟨_, _, _, _, _, _, he, -⟩ := hr₁; cases he
  rcases plug_seqd_inv h₂ with ⟨rfl, rfl⟩ | ⟨r₂, hp₂, rfl⟩
  · obtain ⟨_, _, _, _, _, _, he, -⟩ := hr₂; cases he
  obtain ⟨rfl, rfl⟩ := h _ _ _ _ _ hp₁ hp₂ hr₁ hr₂
  exact ⟨rfl, rfl⟩

theorem nc_op {n ty kids} (hn : ∀ f a t g, n ≠ .call f a t g) (h : ∀ k ∈ kids, NC k) : NC (.op n ty kids) := by
  intro N x e' hp hr
  rcases plug_op_inv hp with ⟨rfl, -⟩ | ⟨i, k, k', hi, hp', -⟩
  · obtain ⟨_, _, _, _, _, _, he, -⟩ := hr; cases he; exact hn _ _ _ _ rfl
  · exact h k (List.mem_of_getElem? hi) _ _ _ hp' hr

theorem nc_seqd {n ty fp r} (h : NC r) : NC (.seqd n ty fp r) := by
  intro N x e' hp hr
  rcases plug_seqd_inv hp with ⟨rfl, -⟩ | ⟨r', hp', -⟩
  · obtain ⟨_, _, _, _, _, _, he, -⟩ := hr; cases he
  · exact h _ _ _ hp' hr

theorem ucl_nil : UCL [] := fun _ _ _ _ _ _ _ _ _ hi => by simp at hi

theorem ucl_cons {k ks} (hk : UC k) (hks : UCL ks) (hq : NC k ∨ ∀ k' ∈ ks, NC k') : UCL (k :: ks) := by
  intro i j ki kj N₁ N₂ x e₁ e₂ hi hj h₁ h₂ hr₁ hr₂
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hj; subst hi hj
      obtain ⟨rfl, rfl⟩ := hk _ _ _ _ _ h₁ h₂ hr₁ hr₂; exact ⟨rfl, rfl, rfl⟩
    | succ j =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj; subst hi
      rcases hq with hq | hq
      · exact absurd hr₁ (hq _ _ _ h₁)
      · exact absurd hr₂ (hq kj (List.mem_of_getElem? hj) _ _ _ h₂)
  | succ i =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj; subst hj
      rcases hq with hq | hq
      · exact absurd hr₂ (hq _ _ _ h₂)
      · exact absurd hr₁ (hq ki (List.mem_of_getElem? hi) _ _ _ h₁)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi hj
      obtain ⟨rfl, rfl, rfl⟩ := hks i j ki kj N₁ N₂ x e₁ e₂ hi hj h₁ h₂ hr₁ hr₂
      exact ⟨rfl, rfl, rfl⟩

theorem good_one {n ty k} (h : Good k) : Good (.op n ty [k]) :=
  ⟨hf_op (heldRead_len (by simp)) (by simpa using h.1), uc_op (ucl_cons h.2 ucl_nil (.inr (by simp)))⟩

theorem quiet_one {n ty k} (hn : ∀ f a t g, n ≠ .call f a t g) (h : Quiet k) : Quiet (.op n ty [k]) :=
  ⟨hf_op (heldRead_len (by simp)) (by simpa using h.1), nc_op hn (by simpa using h.2)⟩

theorem good_two {n ty ka kb} (ha : Good ka) (hb : Good kb) (hq : Quiet ka ∨ Quiet kb) : Good (.op n ty [ka, kb]) :=
  ⟨hf_op (heldRead_len (by simp)) (by simp [ha.1, hb.1]),
    uc_op (ucl_cons ha.2 (ucl_cons hb.2 ucl_nil (.inr (by simp))) (hq.imp (·.2) fun h => by simpa using h.2))⟩

/-- Three operands, the first two quiet values (no held read). -/
theorem good_three {n ty v₁ f₁ v₂ f₂ kc} (hc : Good kc) : Good (.op n ty [.val v₁ f₁, .val v₂ f₂, kc]) :=
  have ha : Quiet (.val v₁ f₁) := quiet_val
  have hb : Quiet (.val v₂ f₂) := quiet_val
  ⟨hf_op (by simp [C.heldRead]) (by simp [ha.good.1, hb.good.1, hc.1]),
    uc_op (ucl_cons ha.good.2 (ucl_cons hb.good.2 (ucl_cons hc.2 ucl_nil (.inr (by simp))) (.inl hb.2)) (.inl ha.2))⟩

/-- Three operands, the first two quiet, with no read held. -/
theorem good_three' {n ty k₁ k₂ kc} (h₁ : Quiet k₁) (h₂ : Quiet k₂) (hc : Good kc)
    (hh : C.heldRead n [k₁, k₂, kc] = false) : Good (.op n ty [k₁, k₂, kc]) :=
  ⟨hf_op hh (by simp [h₁.good.1, h₂.good.1, hc.1]),
    uc_op (ucl_cons h₁.good.2 (ucl_cons h₂.good.2 (ucl_cons hc.2 ucl_nil (.inr (by simp))) (.inl h₂.2)) (.inl h₁.2))⟩

/-- Two operands, the first quiet. -/
theorem good_two_quiet {n ty k₁ kc} (h₁ : Quiet k₁) (hc : Good kc) : Good (.op n ty [k₁, kc]) :=
  good_two h₁.good hc (.inl h₁)

theorem good_seqd {n ty fp r} (h : Good r) : Good (.seqd n ty fp r) := ⟨hf_seqd h.1, uc_seqd h.2⟩
theorem quiet_seqd {n ty fp r} (h : Quiet r) : Quiet (.seqd n ty fp r) := ⟨hf_seqd h.1, nc_seqd h.2⟩

theorem seq2_quiet {ka kb : C.RExpr} {ca : List St} (hs : Seq2 ca kb) (ha : ca = [] → Quiet ka) :
    Quiet ka ∨ Quiet kb :=
  hs.imp ha quiet_isSrc

/-! ### Matched operands -/

section
variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

theorem nil_ne {α : Type} {a : List α} {x : α} (h : a ++ [x] = []) : False := by simp at h

mutual
/-- **A matched operand has no hole and at most one ready call node**,
none once its code has all run. -/
theorem MRAt.good {fl : Bool} : ∀ {k n code r n'}, MRAt X G ρ m fl k n code r n' → Good k ∧ (code = [] → Quiet k)
  | _, _, _, _, _, .src _ => ⟨quiet_src.good, fun _ => quiet_src⟩
  | _, _, _, _, _, .val .. => ⟨quiet_val.good, fun _ => quiet_val⟩
  | _, _, _, _, _, .valSet .. => ⟨quiet_val.good, fun _ => quiet_val⟩
  | _, _, _, _, _, .trap => ⟨⟨hf_op rfl (by simp), uc_op ucl_nil⟩, fun hc => by cases hc⟩
  | _, _, _, _, _, .load h _ _ _ _ | _, _, _, _, _, .vload h _ _ _ _ => ⟨good_one (MLAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .arrayDecay h | _, _, _, _, _, .funDecay h | _, _, _, _, _, .addrOf h =>
    ⟨good_one (MLAt.good h).1, fun hc => quiet_one (fun _ _ _ _ h => by cases h) ((MLAt.good h).2 hc)⟩
  | _, _, _, _, _, .toVoid h | _, _, _, _, _, .nullPtr h _ | _, _, _, _, _, .nullKeep h
  | _, _, _, _, _, .ptrPtr h | _, _, _, _, _, .convPtr _ h _ =>
    ⟨good_one (MRAt.good h).1, fun hc => quiet_one (fun _ _ _ _ h => by cases h) ((MRAt.good h).2 hc)⟩
  | _, _, _, _, _, .ptrToInt h _ | _, _, _, _, _, .intToPtr h | _, _, _, _, _, .convInt _ h _
  | _, _, _, _, _, .unary h _ | _, _, _, _, _, .builtin h _ | _, _, _, _, _, .fltConv _ h _ _ _ _
  | _, _, _, _, _, .fneg h _ | _, _, _, _, _, .vaStart h | _, _, _, _, _, .vaEnd h | _, _, _, _, _, .vaArg _ _ h =>
    ⟨good_one (MRAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .logNot h _ => ⟨good_one (MRAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .logNotReady .. => ⟨good_one quiet_val.good, fun hc => by cases hc⟩
  | _, _, _, _, _, .toBool h _ => ⟨good_one (MRAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .toBoolReady .. => ⟨good_one quiet_val.good, fun hc => by cases hc⟩
  | _, _, _, _, _, .arith ha hb hs _ _ | _, _, _, _, _, .cmpPtr ha hb hs | _, _, _, _, _, .cmpInt _ ha hb hs
  | _, _, _, _, _, .ptrDiff ha hb hs _ | _, _, _, _, _, .farith ha hb hs _ _ | _, _, _, _, _, .fcmp _ ha hb hs _ =>
    ⟨good_two (MRAt.good ha).1 (MRAt.good hb).1 (seq2_quiet hs (MRAt.good ha).2), fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .ptrAdd ha hb hs hx _ =>
    ⟨good_two (MRAt.good ha).1 (MRAt.good hb).1 (seq2_quiet hs (MRAt.good ha).2), fun hc => by
      obtain ⟨-, h⟩ := nil_of_append_nil hc
      cases hx <;> cases h⟩
  | _, _, _, _, _, .ptrAddTail _ _ _ ht _ _ _ =>
    ⟨good_two quiet_val.good quiet_val.good (.inl quiet_val), fun hc => by subst hc; cases ht⟩
  | _, _, _, _, _, .armwOldArm .. | _, _, _, _, _, .armwNewArm .. =>
    ⟨good_two quiet_loc.good quiet_val.good (.inl quiet_loc), fun hc => by simp at hc⟩
  | _, _, _, _, _, .valSets .. => ⟨quiet_val.good, fun _ => quiet_val⟩
  | _, _, _, _, _, .valBfRead .. => ⟨quiet_val.good, fun _ => quiet_val⟩
  | _, _, _, _, _, .bfload h _ | _, _, _, _, _, .bfincDec h .. =>
    ⟨good_one (good_one (MLAt.good h).1), fun hc => by simp at hc⟩
  | _, _, _, _, _, .bfassign hl _ hr hs | _, _, _, _, _, .bfcompound hl _ hr hs .. =>
    ⟨good_two (good_one (MLAt.good hl).1) (MRAt.good hr).1
      ((seq2_quiet hs (MLAt.good hl).2).imp (quiet_one (fun _ _ _ _ h => by cases h)) id), fun hc => by simp at hc⟩
  | _, _, _, _, _, .vlaSizeof h => ⟨good_one (MRAt.good h).1, fun hc => quiet_one (fun _ _ _ _ h => by cases h) ((MRAt.good h).2 hc)⟩
  | _, _, _, _, _, .vmPtrAdd ha hb hs _ | _, _, _, _, _, .vmPtrDiff ha hb hs _ _ =>
    ⟨good_two (MRAt.good ha).1 (MRAt.good hb).1 (seq2_quiet hs (MRAt.good ha).2), fun hc => by simp at hc⟩
  | _, _, _, _, _, .vmPtrAddSz _ _ hs | _, _, _, _, _, .vmPtrDiffSz _ _ hs _ =>
    ⟨good_three (MRAt.good hs).1, fun hc => by simp at hc⟩
  | _, _, _, _, _, .vmPtrCompound _ hl hr hs .. =>
    ⟨good_two (MLAt.good hl).1 (MRAt.good hr).1 (seq2_quiet hs (MLAt.good hl).2), fun hc => by simp at hc⟩
  | _, _, _, _, _, .vmPtrCompoundSz _ _ _ hs _ hh =>
    ⟨good_three' quiet_loc quiet_val (MRAt.good hs).1 hh, fun hc => by simp at hc⟩
  | _, _, _, _, _, .vmPtrIncDec _ hl .. => ⟨good_one (MLAt.good hl).1, fun hc => by simp at hc⟩
  | _, _, _, _, _, .vmPtrIncDecSz _ _ hs _ => ⟨good_two_quiet quiet_loc (MRAt.good hs).1, fun hc => by simp at hc⟩
  | _, _, _, _, _, .vlaBound h .. =>
    ⟨good_one (MRAt.good h).1, fun hc => by simp at hc⟩
  | _, _, _, _, _, .vlaBoundRight _ h => ⟨good_seqd (MRAt.good h).1, fun hc => quiet_seqd ((MRAt.good h).2 hc)⟩
  | _, _, _, _, _, .logAnd h .. | _, _, _, _, _, .logOr h .. =>
    ⟨good_one (MRAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .logAndReady .. | _, _, _, _, _, .logOrReady .. =>
    ⟨good_one quiet_val.good, fun hc => by cases hc⟩
  | _, _, _, _, _, .logRight _ _ h _ => ⟨good_seqd (MRAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .condVoid _ h .. | _, _, _, _, _, .condVal _ h .. =>
    ⟨good_one (MRAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .condVoidReady .. | _, _, _, _, _, .condValReady .. =>
    ⟨good_one quiet_val.good, fun hc => by cases hc⟩
  | _, _, _, _, _, .condVoidRight _ _ _ h => ⟨good_seqd (MRAt.good h).1, fun hc => quiet_seqd ((MRAt.good h).2 hc)⟩
  | _, _, _, _, _, .condValRight _ _ _ _ h => ⟨good_seqd (MRAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .comma h _ =>
    ⟨good_one (MRAt.good h).1, fun hc => quiet_one (fun _ _ _ _ h => by cases h) ((MRAt.good h).2 (nil_of_append_nil hc).1)⟩
  | _, _, _, _, _, .commaRight _ h => ⟨good_seqd (MRAt.good h).1, fun hc => quiet_seqd ((MRAt.good h).2 hc)⟩
  | _, _, _, _, _, .assign hl _ hr hs _ _ | _, _, _, _, _, .vassign hl _ hr hs _ _ _ =>
    ⟨good_two (MLAt.good hl).1 (MRAt.good hr).1 (seq2_quiet hs (MLAt.good hl).2), fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .astore hl _ _ hr hs | _, _, _, _, _, .axchg hl _ hr hs =>
    ⟨good_two (MLAt.good hl).1 (MRAt.good hr).1 (seq2_quiet hs (MLAt.good hl).2), fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .armwOld _ _ _ _ _ _ hl hr hs | _, _, _, _, _, .armwNew _ _ _ _ _ _ hl hr hs _ =>
    ⟨good_two (MLAt.good hl).1 (MRAt.good hr).1 (seq2_quiet hs (MLAt.good hl).2), fun hc => by simp at hc⟩
  | _, _, _, _, _, .aload h _ _ => ⟨good_one (MLAt.good h).1, fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .afence | _, _, _, _, _, .asfence => ⟨⟨hf_op rfl (by simp), uc_op ucl_nil⟩, fun hc => by cases hc⟩
  | _, _, _, _, _, .compound hl hr hs .. | _, _, _, _, _, .fcompound hl hr hs .. =>
    ⟨good_two (MLAt.good hl).1 (MRAt.good hr).1 (seq2_quiet hs (MLAt.good hl).2), fun hc => by simp at hc⟩
  | _, _, _, _, _, .ptrCompound hl hr hs .. =>
    ⟨good_two (MLAt.good hl).1 (MRAt.good hr).1 (seq2_quiet hs (MLAt.good hl).2), fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .incDec hl .. | _, _, _, _, _, .ptrIncDec hl .. | _, _, _, _, _, .fincDec hl .. =>
    ⟨good_one (MLAt.good hl).1, fun hc => by simp at hc⟩
  | _, _, _, _, _, .callVoid hc ha hq .. | _, _, _, _, _, .callVal hc ha hq .. => by
    obtain ⟨hgf, hqf⟩ := MCalleeAt.good hc
    obtain ⟨hhf, hul, hqa⟩ := MArgsAt.good ha
    refine ⟨⟨hf_op (heldRead_none rfl) ?_, uc_op (ucl_cons hgf.2 hul ?_)⟩, fun h => (nil_ne h).elim⟩
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hgf.1
      · exact hhf k hk
    · rcases hq with hq | hq
      · exact .inl (hqf hq).2
      · exact .inr fun k hk => (quiet_isSrc (hq k hk)).2

  | _, _, _, _, _, .overflow _ ha .. => by
    obtain ⟨hhf, hul, -⟩ := MArgsAt.good ha
    exact ⟨⟨hf_op (heldRead_none rfl) hhf, uc_op hul⟩, fun h => by simp [Overflow.code] at h⟩
  | _, _, _, _, _, .memcpy _ ha => by
    obtain ⟨hhf, hul, -⟩ := MArgsAt.good ha
    exact ⟨⟨hf_op (heldRead_none rfl) hhf, uc_op hul⟩, fun h => (nil_ne h).elim⟩
  | _, _, _, _, _, .vaCopy ha => by
    obtain ⟨hhf, hul, -⟩ := MArgsAt.good ha
    exact ⟨⟨hf_op (heldRead_none rfl) hhf, uc_op hul⟩, fun h => (nil_ne h).elim⟩
  | _, _, _, _, _, .assignAgg _ hl _ _ =>
    ⟨good_two (MLAt.good hl).1 quiet_src.good (.inr quiet_src), fun hc => by simp at hc⟩
  | _, _, _, _, _, .assignAggOp _ hl he _ =>
    ⟨good_two (MLAt.good hl).1 (good_one (MLAt.good he).1) (.inl ((MLAt.good hl).2 rfl)), fun hc => (nil_ne hc).elim⟩
  | _, _, _, _, _, .ovfTail .. => by
    refine ⟨⟨hf_op rfl ?_, uc_op (ucl_cons quiet_val.good.2 (ucl_cons quiet_val.good.2
      (ucl_cons quiet_val.good.2 ucl_nil (.inl quiet_val.2)) (.inl quiet_val.2)) (.inl quiet_val.2))⟩,
      fun h => by simp at h⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> exact quiet_val.1

theorem MLAt.good {fl : Bool} : ∀ {k n code p n'}, MLAt X G ρ m fl k n code p n' → Good k ∧ (code = [] → Quiet k)
  | _, _, _, _, _, .src _ => ⟨quiet_src.good, fun _ => quiet_src⟩
  | _, _, _, _, _, .loc .. => ⟨quiet_loc.good, fun _ => quiet_loc⟩
  | _, _, _, _, _, .deref h =>
    ⟨good_one (MRAt.good h).1, fun hc => quiet_one (fun _ _ _ _ h => by cases h) ((MRAt.good h).2 hc)⟩
  | _, _, _, _, _, .member h _ => ⟨good_one (MLAt.good h).1, fun hc => (nil_ne hc).elim⟩

theorem MCalleeAt.good {fl : Bool} : ∀ {k n code f n'}, MCalleeAt X G ρ m fl k n code f n' → Good k ∧ (code = [] → Quiet k)
  | _, _, _, _, _, .src _ => ⟨quiet_src.good, fun _ => quiet_src⟩
  | _, _, _, _, _, .val .. => ⟨quiet_val.good, fun _ => quiet_val⟩
  | _, _, _, _, _, .indirect h => MRAt.good h

theorem MArgsAt.good {fl : Bool} : ∀ {ks n code vs n'}, MArgsAt X G ρ m fl ks n code vs n' →
    (∀ k ∈ ks, HF k) ∧ UCL ks ∧ (code = [] → ∀ k ∈ ks, Quiet k)
  | _, _, _, _, _, .nil => ⟨by simp, ucl_nil, fun _ => by simp⟩
  | _, _, _, _, _, .cons h hs hq => by
    obtain ⟨hg, hqk⟩ := MRAt.good h
    obtain ⟨hhf, hul, hqa⟩ := MArgsAt.good hs
    refine ⟨?_, ucl_cons hg.2 hul ?_, fun hc => ?_⟩
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hg.1
      · exact hhf k hk
    · rcases hq with hq | hq
      · exact .inl (hqk hq).2
      · exact .inr fun k hk => (quiet_isSrc (hq k hk)).2
    · obtain ⟨h₁, h₂⟩ := nil_of_append_nil hc
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hqk h₁
      · exact hqa h₂ k hk
end

end

/-! ### The hole of a suspended call -/

/-- **Filling the only hole**: in a hole-free expression `e₁` whose node
`N` is replaced by a hole, filling a hole is replacing `N`. -/
theorem plug_hole {e₁ N F e'} (hf : ∀ fp y e', ¬ C.Plug e₁ (.hole fp) y e') (h : C.Plug e₁ N (.hole F) e') {fp y e''}
    (h2 : C.Plug e' (.hole fp) y e'') : fp = F ∧ C.Plug e₁ N y e'' := by
  generalize hH : C.RExpr.hole F = H at h
  induction h generalizing e'' with
  | here =>
    subst hH
    obtain ⟨h₁, rfl⟩ := plug_leaf_hole h2
    cases h₁
    exact ⟨rfl, .here⟩
  | @kid n ty kids i k r r' k' hi hp ih =>
    rcases plug_op_inv h2 with ⟨h', -⟩ | ⟨j, kj, kj', hj, hp', rfl⟩
    · cases h'
    by_cases hij : j = i
    · subst hij
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1] at hj
      cases hj
      obtain ⟨rfl, hp''⟩ := ih (fun fp' y' e' h' => hf fp' y' _ (.kid hi h')) hp' hH
      refine ⟨rfl, ?_⟩
      rw [List.set_set]
      exact .kid hi hp''
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hj
      exact (hf _ _ _ (.kid hj hp')).elim
  | seqd hp ih =>
    rcases plug_seqd_inv h2 with ⟨h', -⟩ | ⟨r', hp', rfl⟩
    · cases h'
    obtain ⟨rfl, hp''⟩ := ih (fun fp' y' e' h' => hf fp' y' _ (.seqd h')) hp' hH
    exact ⟨rfl, .seqd hp''⟩
  | pend hp ih =>
    rcases plug_pend_inv h2 with ⟨h', -⟩ | ⟨r', hp', rfl⟩
    · cases h'
    obtain ⟨rfl, hp''⟩ := ih (fun fp' y' e' h' => hf fp' y' _ (.pend h')) hp' hH
    exact ⟨rfl, .pend hp''⟩
where
  plug_leaf_hole {F fp y e''} (h : C.Plug (.hole F) (.hole fp) y e'') : C.RExpr.hole F = .hole fp ∧ e'' = y := by
    cases h with
    | here => exact ⟨rfl, rfl⟩

end VerifiedCC.Proof.Lower
