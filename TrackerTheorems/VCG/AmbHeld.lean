/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRedA

/-!
# The length of a held read

The bytes a compound assignment holds (`Red.compoundRead`) are as many
as its access reads (`HeldLen`): what `RedSim.compoundHeld`,
`RedSim.defer` and `RedProg.defer` ask of the held bytes (`hheld`). The
invariant holds of an unevaluated expression, is kept by every step
(`Red`) and at every evaluation position (`Plug`), and holds of the
view's expression too (`ERel`).

The node `+=` on a pointer to a variable length array
(`vmPtrCompoundAssign`) is left out (`heldLhs`): it is outside the
fragment, and its element size, a fourth operand, may take the held
read's place when the read is given up (`Red.vmCompoundDrop`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The designator of a compound assignment whose held read `HeldLen`
covers: `compoundLhs`, but for `vmPtrCompoundAssign`. -/
def heldLhs : ExprNode → Option Ast.Expr
  | .vmPtrCompoundAssign .. => none
  | n => compoundLhs n

/-- At a compound assignment's node, its operands: the two of the
assignment, or those and the bytes it holds, as many as its access
reads. -/
def HeldOK (X : Ctx) (n : ExprNode) (kids : List RExpr) : Prop :=
  ∀ l, heldLhs n = some l → kids.length ≤ 2 ∨ ∃ k₀ k₁ bs, kids = [k₀, k₁, .val (.agg bs) []] ∧
    ∀ c al, accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → bs.length = c.size

mutual
/-- **Every held read of `e` is as long as its access** (`HeldOK` at
every node). -/
def HeldLen (X : Ctx) : RExpr → Prop
  | .op n _ kids => HeldOK X n kids ∧ HeldLens X kids
  | .seqd _ _ _ e => HeldLen X e
  | .pend _ e => HeldLen X e
  | _ => True

/-- `HeldLen` of every element. -/
def HeldLens (X : Ctx) : List RExpr → Prop
  | [] => True
  | k :: ks => HeldLen X k ∧ HeldLens X ks
end

section
variable {X : Ctx}

theorem heldLens_iff : ∀ {ks : List RExpr}, HeldLens X ks ↔ ∀ k ∈ ks, HeldLen X k
  | [] => by simp [HeldLens]
  | k :: ks => by simp [HeldLens, heldLens_iff (ks := ks)]

theorem HeldLens.get {ks : List RExpr} (h : HeldLens X ks) {i : Nat} {k : RExpr} (hk : ks[i]? = some k) :
    HeldLen X k :=
  heldLens_iff.mp h k (List.mem_of_getElem? hk)

theorem HeldLens.set {ks : List RExpr} (h : HeldLens X ks) (i : Nat) {k : RExpr} (hk : HeldLen X k) :
    HeldLens X (ks.set i k) := by
  rw [heldLens_iff] at h ⊢
  intro k' hk'
  rcases List.mem_or_eq_of_mem_set hk' with h' | rfl
  · exact h k' h'
  · exact hk

theorem HeldLens.map_src (es : List Ast.Expr) : HeldLens X (es.map .src) :=
  heldLens_iff.mpr (fun k hk => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
    simp [HeldLen])

/-- A kid that is not a value replaced keeps the node's held read. -/
theorem HeldOK.set {n : ExprNode} {kids : List RExpr} (h : HeldOK X n kids) {i : Nat} {k : RExpr}
    (hk : kids[i]? = some k) (hv : ∀ v fp, k ≠ .val v fp) (k' : RExpr) : HeldOK X n (kids.set i k') := by
  intro l hl
  rcases h l hl with hlen | ⟨k₀, k₁, bs, rfl, hb⟩
  · exact .inl (by simpa using hlen)
  · right
    rcases i with _ | _ | _ | i
    · exact ⟨k', k₁, bs, rfl, hb⟩
    · exact ⟨k₀, k', bs, rfl, hb⟩
    · simp at hk; exact absurd hk.symm (hv _ _)
    · simp at hk

/-- No node with a held read is unevaluated. -/
theorem heldOK_map_src {n : ExprNode} {es : List Ast.Expr} (he : kidsOf n = some es) :
    HeldOK X n (es.map .src) := by
  intro l hl
  left
  cases n <;> simp [heldLhs, compoundLhs, kidsOf] at hl he <;> subst_vars <;> simp

/-- **`HeldLen` of an unevaluated expression.** -/
theorem heldLen_src (e : Ast.Expr) : HeldLen X (.src e) := trivial

/-- No step is from a value. -/
theorem red_not_val {v : Val} {fp : Footprint} {m r' m'} (h : Red X (.val v fp) m r' m') : False := by
  cases h

/-- The bytes `Red.compoundRead` holds are as many as it reads. -/
theorem heldBytes_length {c : Chunk} {raw bs : List AByte} (h : heldBytes c raw = some bs) : bs = raw := by
  unfold heldBytes at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · cases h; rfl

theorem heldOK_none {n : ExprNode} (h : heldLhs n = none) (kids : List RExpr) : HeldOK X n kids := by
  intro l hl; rw [h] at hl; cases hl

theorem heldLen_litOpen (x : String) (ty : QualType) : HeldLen X (litOpen x ty) :=
  ⟨heldOK_none rfl _, trivial⟩

theorem heldLens_litSlots (x : String) (ty : QualType) (steps : List InitStep) :
    HeldLens X (litSlots x ty steps) :=
  heldLens_iff.mpr (fun k hk => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hk
    exact heldLen_litOpen x ty)

theorem heldLens_litHold (v : Val) (e : Ast.Expr) :
    ∀ (sts : List InitStep) {hs : List RExpr}, HeldLens X hs → HeldLens X (litHold v e sts hs) := by
  intro sts
  induction sts with
  | nil => intro hs h; cases hs <;> simpa [litHold] using h
  | cons s sts ih =>
    intro hs h
    cases hs with
    | nil => simpa [litHold] using h
    | cons h₀ hs =>
      obtain ⟨h₁, h₂⟩ := h
      cases s <;> simp only [litHold] <;> refine ⟨?_, ih h₂⟩ <;> (try split) <;> first | trivial | exact h₁

theorem heldLhs_vmKids {n : ExprNode} {es : List Ast.Expr} (h : vmKids n = some es) : heldLhs n = none := by
  cases n <;> simp_all [vmKids, heldLhs, compoundLhs]

theorem heldLhs_vmStride {n : ExprNode} {sz : Ast.Expr} (h : vmStride n = some sz) : heldLhs n = none := by
  cases n <;> simp_all [vmStride, heldLhs, compoundLhs]

theorem compoundLhs_of_held {n : ExprNode} {l : Ast.Expr} (h : heldLhs n = some l) : compoundLhs n = some l := by
  cases n <;> simp_all [heldLhs]

/-- **A step keeps `HeldLen`.** -/
theorem HeldLen.red {r m r' m'} (h : Red X r m r' m') (hr : HeldLen X r) : HeldLen X r' := by
  cases h
  case unfold he => exact ⟨heldOK_map_src he, HeldLens.map_src _⟩
  case logAndL => split <;> trivial
  case logOrL => split <;> trivial
  case vmUnfold he => exact ⟨heldOK_none (heldLhs_vmKids he) _, HeldLens.map_src _⟩
  case vmStride hs => exact ⟨heldOK_none (heldLhs_vmStride hs) _, hr.2.1, hr.2.2.1, trivial, trivial⟩
  case compoundDrop => exact ⟨fun _ _ => .inl (by simp), hr.2.1, hr.2.2.1, trivial⟩
  case pendLift hk =>
    exact ⟨hr.1.set hk (fun _ _ e => by cases e) _, hr.2.set _ (hr.2.get (k := .pend _ _) hk)⟩
  case compoundRead =>
    rename_i hl _ hac _ _ _ hb _ _ _
    refine ⟨fun l' hl' => .inr ⟨_, _, _, rfl, fun c' al' ha => ?_⟩, trivial, hr.2.2.1, trivial, trivial⟩
    rw [compoundLhs_of_held hl'] at hl; cases hl
    rw [hac] at ha; cases ha
    rw [heldBytes_length hb]; simp [getBytes]
  all_goals first | trivial | (simp_all [HeldLen, HeldLens]; done) | skip
  all_goals first
    | (refine ⟨heldOK_none rfl _, ?_⟩
       simp_all [HeldLen, HeldLens, heldLens_litSlots, heldLens_litHold, HeldLens.map_src]; done)
    | skip

theorem plug_val {v : Val} {fp : Footprint} {r r' e' : RExpr} (hp : Plug (.val v fp) r r' e') : r = .val v fp := by
  cases hp; rfl

/-- **`HeldLen` at an evaluation position**: of the redex. -/
theorem HeldLen.of_plug {e r r' e' : RExpr} (hp : Plug e r r' e') (he : HeldLen X e) : HeldLen X r := by
  induction hp with
  | here => exact he
  | kid hk _ ih => exact ih (he.2.get hk)
  | seqd _ ih => exact ih he
  | pend _ ih => exact ih he

/-- **`HeldLen` put back at an evaluation position**: a reduct with
`HeldLen` of a redex that is not a value. -/
theorem HeldLen.plug {e r r' e' : RExpr} (hp : Plug e r r' e') (he : HeldLen X e) (hr : HeldLen X r → HeldLen X r')
    (hv : ∀ v fp, r ≠ .val v fp) : HeldLen X e' := by
  induction hp with
  | here => exact hr he
  | kid hk hp ih =>
    exact ⟨he.1.set hk (fun v fp e => hv _ _ (plug_val (e ▸ hp))) _, he.2.set _ (ih (he.2.get hk) hr hv)⟩
  | seqd _ ih => exact ih he hr hv
  | pend _ ih => exact ih he hr hv

/-- **`HeldLen` after a step at an evaluation position.** -/
theorem HeldLen.plug_red {e r r' e' : RExpr} (hp : Plug e r r' e') (he : HeldLen X e) {m m' : Mem}
    (h : Red X r m r' m') : HeldLen X e' :=
  he.plug hp (HeldLen.red h) (fun _ _ e => by subst e; exact red_not_val h)

theorem plugRet_val {v : Val} {fp : Footprint} {r r' e' : RExpr} (hp : PlugRet (.val v fp) r r' e') :
    r = .val v fp := by
  cases hp; rfl

/-- `HeldLen.plug`, for the value of a returning call or builtin (`PlugRet`). -/
theorem HeldLen.plugRet {e r r' e' : RExpr} (hp : PlugRet e r r' e') (he : HeldLen X e)
    (hr : HeldLen X r → HeldLen X r') (hv : ∀ v fp, r ≠ .val v fp) : HeldLen X e' := by
  induction hp with
  | here => exact hr he
  | kid hk hp ih =>
    exact ⟨he.1.set hk (fun v fp e => hv _ _ (plugRet_val (e ▸ hp))) _, he.2.set _ (ih (he.2.get hk) hr hv)⟩
  | seqd _ ih => exact ih he hr hv
  | pend _ ih => exact ih he hr hv

theorem HeldLen.of_plugRet {e r r' e' : RExpr} (hp : PlugRet e r r' e') (he : HeldLen X e) : HeldLen X r := by
  induction hp with
  | here => exact he
  | kid hk _ ih => exact ih (he.2.get hk)
  | seqd _ ih => exact ih he
  | pend _ ih => exact ih he

/-- `HeldLen.plug` and `HeldLen.plugRet` as `PlugRed` chooses. -/
theorem HeldLen.plugRed {e r r' e' : RExpr} (hp : PlugRed e r r' e') (he : HeldLen X e)
    (hr : HeldLen X r → HeldLen X r') (hv : ∀ v fp, r ≠ .val v fp) : HeldLen X e' := by
  unfold PlugRed at hp
  split at hp
  · exact he.plugRet hp hr hv
  · exact he.plug hp hr hv

/-! ### The premises `hheld` of the held rules -/

theorem heldLhs_of_nodeOK {n : ExprNode} {l : Ast.Expr} (hn : NodeOK n = true) (h : compoundLhs n = some l) :
    heldLhs n = some l := by
  cases n <;> simp_all [heldLhs, NodeOK]

/-- **`hheld` of `RedSim.compoundHeld` and `RedProg.compoundHeld`.** -/
theorem HeldLen.compoundHeld {n ty p f₁ y f₂ bs l c al}
    (he : HeldLen X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]))
    (hf : rfragOK (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) = true) (h₁ : compoundLhs n = some l)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) : bs.length = c.size := by
  rcases he.1 l (heldLhs_of_nodeOK (nodeOK_of_frag hf) h₁) with hlen | ⟨k₀, k₁, bs', e, hb⟩
  · simp at hlen
  · simp only [List.cons.injEq, RExpr.val.injEq, Val.agg.injEq] at e
    rw [e.2.2.1.1]; exact hb c al h₂

/-- **`hheld` of `RedSim.defer` and `RedProg.defer`**, at the deferred
step `h₃` and the touch `h₄` it defers. -/
theorem HeldLen.defer {n ty p f ks m v fp m₂ t} (he : HeldLen X (.op n ty (.loc p f :: ks)))
    (hf : rfragOK (.op n ty (.loc p f :: ks)) = true) (h₃ : Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂)
    (h₄ : fp.getLast? = some t) : ∀ y f₂ bs, ks = [.val y f₂, .val (.agg bs) []] → bs.length = t.size := by
  intro y f₂ bs e
  subst e
  cases h₃
  case compoundHeld =>
    rename_i h₂ h₁ _ _ h₅
    exact (he.compoundHeld hf h₁ h₂).trans (held_size h₁ h₂ hf h₅ h₄).symm

end

/-! ### The view's expression -/

section
variable {K : KG} {M : Mem} {X : Ctx}

theorem ERels.length_eq : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → ksv.length = ks.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [ERels.length_eq hs]

theorem ERel.held_val {bs : List AByte} {fp : Footprint} {kv : RExpr} (h : ERel K M (.val (.agg bs) fp) kv) :
    ∃ bsv, kv = .val (.agg bsv) fp ∧ bsv.length = bs.length := by
  rcases h.val_l with ⟨vv, rfl, ⟨rfl, -⟩ | ⟨_, _, e, -, -⟩⟩ | ⟨_, bsv, e, rfl, hh⟩
  · exact ⟨bs, rfl, rfl⟩
  · cases e
  · cases e; exact ⟨bsv, rfl, hh.bytes.length⟩

theorem ERel.held_val' {bsv : List AByte} {fp : Footprint} {k : RExpr} (h : ERel K M k (.val (.agg bsv) fp)) :
    ∃ bs, k = .val (.agg bs) fp ∧ bsv.length = bs.length := by
  rcases h.val_r with ⟨u, rfl, ⟨rfl, -⟩ | ⟨_, _, -, e, -⟩⟩ | ⟨bs, _, rfl, e, hh⟩
  · exact ⟨bsv, rfl, rfl⟩
  · cases e
  · cases e; exact ⟨bs, rfl, hh.bytes.length⟩

theorem HeldOK.erels {n : ExprNode} {ks ksv : List RExpr} (h : HeldOK X n ks) (hs : ERels K M ks ksv) :
    HeldOK X n ksv := by
  intro l hl
  rcases h l hl with hlen | ⟨k₀, k₁, bs, rfl, hb⟩
  · exact .inl (by rw [hs.length_eq]; exact hlen)
  · cases hs with
    | cons _ hs => cases hs with
      | cons _ hs => cases hs with
        | cons h₂ hs =>
          cases hs
          obtain ⟨bsv, rfl, hl'⟩ := h₂.held_val
          exact .inr ⟨_, _, bsv, rfl, fun c al ha => hl'.trans (hb c al ha)⟩

theorem HeldOK.erels' {n : ExprNode} {ks ksv : List RExpr} (h : HeldOK X n ksv) (hs : ERels K M ks ksv) :
    HeldOK X n ks := by
  intro l hl
  rcases h l hl with hlen | ⟨k₀, k₁, bsv, rfl, hb⟩
  · exact .inl (by rw [← hs.length_eq]; exact hlen)
  · cases hs with
    | cons _ hs => cases hs with
      | cons _ hs => cases hs with
        | cons h₂ hs =>
          cases hs
          obtain ⟨bs, rfl, hl'⟩ := h₂.held_val'
          exact .inr ⟨_, _, bs, rfl, fun c al ha => hl'.symm.trans (hb c al ha)⟩

mutual
/-- **`HeldLen` of the view's expression**: held bytes related are as
many (`HeldRel.bytes`). -/
theorem ERel.heldLen : ∀ {e ev : RExpr}, ERel K M e ev → HeldLen X e → HeldLen X ev
  | _, _, .src _, _ => trivial
  | _, _, .val _ _, _ => trivial
  | _, _, .loc _ _, _ => trivial
  | _, _, .held _ _, _ => trivial
  | _, _, .hole _, _ => trivial
  | _, _, .op _ _ hs, he => ⟨he.1.erels hs, ERels.heldLen hs he.2⟩
  | _, _, .seqd _ _ _ h, he => by have := ERel.heldLen h he; exact this
  | _, _, .pend _ h, he => by have := ERel.heldLen h he; exact this

theorem ERels.heldLen : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → HeldLens X ks → HeldLens X ksv
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, he => ⟨ERel.heldLen h he.1, ERels.heldLen hs he.2⟩
end

mutual
/-- `ERel.heldLen`, view to real. -/
theorem ERel.heldLen' : ∀ {e ev : RExpr}, ERel K M e ev → HeldLen X ev → HeldLen X e
  | _, _, .src _, _ => trivial
  | _, _, .val _ _, _ => trivial
  | _, _, .loc _ _, _ => trivial
  | _, _, .held _ _, _ => trivial
  | _, _, .hole _, _ => trivial
  | _, _, .op _ _ hs, he => ⟨he.1.erels' hs, ERels.heldLen' hs he.2⟩
  | _, _, .seqd _ _ _ h, he => by have := ERel.heldLen' h he; exact this
  | _, _, .pend _ h, he => by have := ERel.heldLen' h he; exact this

theorem ERels.heldLen' : ∀ {ks ksv : List RExpr}, ERels K M ks ksv → HeldLens X ksv → HeldLens X ks
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, he => ⟨ERel.heldLen' h he.1, ERels.heldLen' hs he.2⟩
end

end

end VerifiedCC.Logic.VCG
