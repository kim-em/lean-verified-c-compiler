/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.UnionAdmitB1Touch
import VerifiedCC.Frontend.UnionAdmitFacts

/-!
# B1: each access is made once, and `b1` (ledger 188 H a, A2)

The touches of positive size that the run attributes to an access
position with a designation all come from one step: the step of the
access node, whose result is marked `Passed` (for a deferred store the
result is a pending store whose effect is still to come; `Passed` means
only that no operator redex is at that position again,
`plugAt_passed`). So they share one designator, and the valuation each
gives (`ValOk`, at the position, `access_made`) can be chosen once per
position. Of the keys a position's designation reads, its opaque root
and its subscript slots are local to the position (`LocalTo`); the
bases of named and `ptr` roots are shared by all positions, fixed by
`rootBase`. So the
choices combine into one valuation (`b1`).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-! ## Positions where no operator redex can occur again -/

theorem passed_op {n : ExprNode} {ty : QualType} {ks : List C.RExpr} : ¬ Passed (.op n ty ks) [] := by
  simp [Passed]

/-- `Passed` of an operand of a node: the operand is one of the source's. -/
theorem passed_op_cons {n : ExprNode} {ty : QualType} {ks : List C.RExpr} {i : Nat} {q : List Nat} :
    Passed (.op n ty ks) (i :: q) ↔ i < (kids n).length ∧ ∃ k, ks[i]? = some k ∧ Passed k q := by
  simp only [Passed, passedL_iff]

/-- A step keeps the positions it does not reach passed. -/
theorem passed_plug {ret : Bool} {r x y r' : C.RExpr} (hp : PlugB ret r x y r')
    (hl : ∀ q, Passed x q → Passed y q) : ∀ q, Passed r q → Passed r' q := by
  induction hp with
  | here => exact hl
  | @kid n ty ks i k₀ x y k' hk _ ih =>
    intro q hq
    cases q with
    | nil => exact absurd hq passed_op
    | cons j q =>
      rw [passed_op_cons] at hq ⊢
      obtain ⟨hlt, k, hkj, hpk⟩ := hq
      refine ⟨hlt, ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [hk] at hkj; cases hkj
        exact ⟨k', by simp [(List.getElem?_eq_some_iff.mp hk).1], ih hl q hpk⟩
      · exact ⟨k, by rw [List.getElem?_set_ne hij]; exact hkj, hpk⟩
  | seqd _ ih =>
    intro q hq
    cases q with
    | nil => simp [Passed] at hq
    | cons j q =>
      simp only [Passed] at hq ⊢
      rcases hq with h | h
      · exact .inl h
      · exact .inr (ih hl q h)
  | pend _ ih =>
    intro q hq
    simp only [Passed] at hq ⊢
    exact ih hl q hq

/-- A redex at a passed position is passed (`Passed x []`): so it is not
an operator node's state (`passed_op`), and no access step happens
there. (It can be a pending store firing, or a hole a return fills.) -/
theorem plugAt_passed {ret : Bool} {e : Expr} {r x y r' : C.RExpr} {P : List Nat}
    (hp : PlugAt ret e r P x y r') (h : Passed r P) : Passed x [] := by
  induction hp with
  | here => exact h
  | kid _ hk _ ih =>
    rw [passed_op_cons] at h
    obtain ⟨-, k, hkj, hpk⟩ := h
    rw [hk] at hkj; cases hkj
    exact ih hpk
  | seqd _ hj _ ih =>
    simp only [Passed] at h
    rcases h with h | h
    · omega
    · exact ih h
  | pend _ ih =>
    simp only [Passed] at h
    exact ih h

/-- Plugging a result that is passed (`Passed y []`; for a deferred
store, a pending one) marks the position passed. -/
theorem plugAt_passed_new {ret : Bool} {e : Expr} {r x y r' : C.RExpr} {P : List Nat}
    (hp : PlugAt ret e r P x y r') (hy : Passed y []) : Passed r' P := by
  induction hp with
  | here => exact hy
  | kid ha hk _ ih =>
    rw [passed_op_cons]
    exact ⟨(List.getElem?_eq_some_iff.mp ha).1, _, by simp [(List.getElem?_eq_some_iff.mp hk).1], ih hy⟩
  | seqd _ _ _ ih =>
    simp only [Passed]
    exact .inr (ih hy)
  | pend _ ih =>
    simp only [Passed]
    exact ih hy

/-- The node at a plug's position, which is covered and of the redex. -/
theorem plugAt_node {ret : Bool} {e : Expr} {r x y r' : C.RExpr} {P : List Nat}
    (hp : PlugAt ret e r P x y r') (hc : Expr.covered e = true) :
    ∃ k, nodeAt e P = some k ∧ Expr.covered k = true ∧ NodeOf k x := by
  induction hp with
  | here hn => exact ⟨_, rfl, hc, hn⟩
  | kid ha _ _ ih =>
    obtain ⟨k, hk, hck, hn⟩ := ih (covered_kid hc ha)
    exact ⟨k, by rw [nodeAt_cons ha]; exact hk, hck, hn⟩
  | seqd hb _ _ ih =>
    obtain ⟨k, hk, hck, hn⟩ := ih (covered_kid hc hb)
    exact ⟨k, by rw [nodeAt_cons hb]; exact hk, hck, hn⟩
  | pend _ ih => exact ih hc

theorem VT.nodeOf {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {addr ws : List String}
    {k : Expr} {r : C.RExpr} (h : VT cs B addr ws k r) : NodeOf k r := by
  cases r <;> simp only [VT] at h <;> simp only [NodeOf]
  · exact h
  · exact h.1
  · exact h.1

/-- A step keeps every passed position passed (on a covered node's
redex). -/
theorem passed_red {X : C.Ctx} {x y : C.RExpr} {m m' : C.Mem} (h : C.Red X x m y m') :
    ∀ (k : Expr), Expr.covered k = true → NodeOf k x → ∀ q, Passed x q → Passed y q := by
  induction h
  all_goals intro k hc hno q hq
  all_goals first
    | (simp [Passed]; done)
    | (simp [Passed] at hq; done)
    | (simp only [NodeOf] at hno; obtain ⟨_, _, _, rfl⟩ := hno
       have := Slice.covered_node hc; simp [coveredNode] at this; done)
    | (simp only [NodeOf] at hno; subst hno
       have := Slice.covered_node hc; simp [coveredNode] at this; done)
    | skip
  case logAndL t _ =>
    cases q with
    | nil => simp [Passed] at hq
    | cons i q => cases i <;> cases t <;> simp [Passed, PassedL] at hq ⊢
  case logOrL t _ =>
    cases q with
    | nil => simp [Passed] at hq
    | cons i q => cases i <;> cases t <;> simp [Passed, PassedL] at hq ⊢
  case condL =>
    cases q with
    | nil => simp [Passed] at hq
    | cons i q => cases i <;> simp [Passed, PassedL] at hq ⊢
  case commaL =>
    cases q with
    | nil => simp [Passed] at hq
    | cons i q => cases i <;> simp [Passed, PassedL] at hq ⊢
  case pendFire => simpa [Passed] using hq
  case pendLiftSeqd =>
    cases q with
    | nil => simp [Passed] at hq
    | cons i q => simpa [Passed] using hq
  case pendLift n ty kids i st k₀ m _ hk =>
    simp only [Passed]
    cases q with
    | nil => exact absurd hq passed_op
    | cons j q =>
      rw [passed_op_cons] at hq ⊢
      obtain ⟨hlt, k', hkj, hpk⟩ := hq
      refine ⟨hlt, ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [hk] at hkj; cases hkj
        exact ⟨k₀, by simp [(List.getElem?_eq_some_iff.mp hk).1], by simpa [Passed] using hpk⟩
      · exact ⟨k', by rw [List.getElem?_set_ne hij]; exact hkj, hpk⟩
  case compoundRead =>
    cases q with
    | nil => exact absurd hq passed_op
    | cons i q =>
      rw [passed_op_cons] at hq ⊢
      obtain ⟨hlt, k', hkj, hpk⟩ := hq
      refine ⟨hlt, k', ?_, hpk⟩
      match i, hkj with
      | 0, hkj => exact hkj
      | 1, hkj => exact hkj
  case compoundDrop hl _ =>
    cases q with
    | nil => exact absurd hq passed_op
    | cons i q =>
      rw [passed_op_cons] at hq ⊢
      obtain ⟨hlt, k', hkj, hpk⟩ := hq
      have h2 := compoundLhs_kids2 hl
      have : i < 2 := by
        rcases Nat.lt_or_ge i 2 with h | h
        · exact h
        · have := List.getElem?_eq_none_iff.mp h2; omega
      refine ⟨hlt, k', ?_, hpk⟩
      match i, hkj, this with
      | 0, hkj, _ => exact hkj
      | 1, hkj, _ => exact hkj
  case vmStride hsz =>
    simp only [NodeOf] at hno; obtain ⟨_, _, _, rfl⟩ := hno
    have := Slice.covered_node hc; rw [vmStride_uncovered hsz] at this; cases this
  all_goals fail "remaining"

/-! ## The touches of a position come from one step -/

theorem desig?_parts {size : QualType → Option Nat} {addr ws : List String} {pos : List Nat} {e : Expr}
    {d : Desig} (h : Expr.desig? size addr ws pos e = some d) :
    size e.ty = some d.size ∧ Expr.desigPath addr ws pos e = some (d.root, d.path) := by
  unfold Expr.desig? at h
  split at h
  · cases h
  · split at h
    · rename_i sz r p hs hp
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hs, hp⟩
    · cases h

theorem occDesig_parts {size : QualType → Option Nat} {addr : List String} {e : Expr} {p : List Nat}
    {d : Desig} (h : occDesig size addr e p = some d) :
    ∃ l, Expr.desigPath addr (Expr.writtenLocals e) p l = some (d.root, d.path) := by
  unfold occDesig at h
  split at h
  · obtain ⟨l, -, hl⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨l, (desig?_parts hl).2⟩
  · cases h

section Run

variable {X : C.Ctx} {e : Expr} {size : QualType → Option Nat} {addr : List String}
  {B : DRoot → Option (C.BlockId × Nat)}

/-- A touch the step makes at a position with a designation: of the
access node there, whose result is passed (for a deferred store,
`Red.defer`, a pending store, whose footprint already holds the write's
touch while the memory write is still to come: the update is sequenced
after the value computation, 6.5.16p3 for assignment, 6.5.16.2p3 for
compound assignment, 6.5.2.4p2 for `i++`, 6.5.3.1p2 for `++i`), and
matching the
designation under a valuation that fixes `B` (`access_made`, `ValOk`). -/
theorem new_entry {ret : Bool} {r x y r' : C.RExpr} {m m' : C.Mem} {k' : Expr} (hc : Expr.covered e = true)
    (hsz : SizeAgrees X size) (hred : C.Red X x m y m')
    (hamb : ∀ n ty ks, x = .op n ty ks → ∀ k ∈ ks, NotAmbR k)
    (hvt : VT (X.L.comps X.act.unit) B addr (Expr.writtenLocals e) k' x)
    {q : List Nat} {t : C.Touch} {d : Desig} (hpa : PlugAt ret e r q x y r') (hm : Made x y t)
    (hpos : 0 < t.size) (hd : occDesig size addr e q = some d) :
    (∃ n ty s f ks, x = .op n ty (.loc (.blk t.blk t.off s) f :: ks)) ∧ Passed y [] ∧
      ∃ σ, Fixes B σ ∧ Desig.At (X.L.comps X.act.unit) σ d t := by
  obtain ⟨k, hk, hck, hnk⟩ := plugAt_node hpa hc
  rcases k with ⟨n, ty', cat, loc⟩
  unfold occDesig at hd; rw [hk] at hd; simp only at hd
  obtain ⟨l, hl, hdl⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨hs, hdp⟩ := desig?_parts hdl
  obtain ⟨c, al, hacc, hdc⟩ := hsz _ _ hs
  have hk0 : ∀ n' ty k₀ ks, x = .op n' ty (k₀ :: ks) → NodeOf l k₀ := by
    intro n' ty₀ k₀ ks hx; subst hx
    obtain ⟨-, hks⟩ := vt_op.mp hvt
    simp only [NodeOf, Expr.mk.injEq] at hnk; obtain ⟨_, _, _, rfl, -⟩ := hnk
    have := hks 0 k₀ rfl; unfold KidVT at this; rw [kids_access0 hl] at this; exact this.nodeOf
  obtain ⟨⟨n', ty₀, s, f, ks, rfl⟩, hy, hsize, hrepr⟩ :=
    access_made hred n ty' cat loc l hck hnk hl hamb hk0 t hm hpos ⟨c, al, hacc⟩
  refine ⟨⟨_, _, _, _, _, rfl⟩, hy, ?_⟩
  simp only [NodeOf, Expr.mk.injEq] at hnk; obtain ⟨_, _, _, rfl, -⟩ := hnk
  obtain ⟨-, hks⟩ := vt_op.mp hvt
  have hv := hks 0 _ rfl; unfold KidVT at hv; rw [kids_access0 hl] at hv; simp only [VT] at hv
  obtain ⟨σ, hf, b, off, s', o, kk, hp, hb, hpo, ho⟩ := hv q _ hdp t.blk t.off _ rfl
  cases hp
  obtain ⟨hsz', hkind⟩ := hsize c al hacc
  refine ⟨σ, hf, o, kk, hb, hpo, ho, by rw [hsz', hdc], fun hr => ?_, by rw [hkind, desig?_kind hdl hacc]⟩
  obtain ⟨m₀, b₀, off₀, hmr⟩ := hrepr hr
  exact desig?_memberRepr hdl hmr

/-- The invariant of the run: every touch of positive size at a position
with a designation is at a passed position, matches the designation
under some valuation that fixes `B`, and has the designator of every
other such touch there. -/
def Inv (X : C.Ctx) (B : DRoot → Option (C.BlockId × Nat)) (size : QualType → Option Nat)
    (addr : List String) (e : Expr) (r : C.RExpr) (H : Hist) : Prop :=
  ∀ q t d, H q t → 0 < t.size → occDesig size addr e q = some d →
    Passed r q ∧ (∃ σ, Fixes B σ ∧ Desig.At (X.L.comps X.act.unit) σ d t) ∧
      ∀ t', H q t' → 0 < t'.size → t'.blk = t.blk ∧ t'.off = t.off

theorem Inv.run {pb : String → Option (C.BlockId × Nat)} (hc : Expr.covered e = true) (hsz : SizeAgrees X size)
    {r : C.RExpr} {m : C.Mem} {H : Hist} (h : ExprRun X e (StepOk addr e pb) r m H) :
    Inv X (rootBase X addr pb) size addr e r H := by
  induction h with
  | start => intro q t d h; exact h.elim
  | @red r x y r' m m' H hrun hp hred hg ih =>
    have hvtr := VT.run hc hrun
    obtain ⟨k', hck', hvt', -⟩ := VT.plugB (PlugB.of_plugRed hp) (red_not_done hred) hc hvtr
    have hpres := passed_plug (PlugB.of_plugRed hp) (passed_red hred k' hck' hvt'.nodeOf)
    have hne := fun {q t d} (hpa : PlugAt x.isBuiltin e r q x y r') (hm : Made x y t) (hpos : 0 < t.size)
        (hd : occDesig size addr e q = some d) =>
      new_entry hc hsz hred hg.1 hvt' hpa hm hpos hd
    intro q t d hH hpos hd
    rcases hH with hold | ⟨hpa, hm⟩
    · obtain ⟨hpass, hσ, hsame⟩ := ih q t d hold hpos hd
      refine ⟨hpres q hpass, hσ, fun t' hH' hpos' => ?_⟩
      rcases hH' with hold' | ⟨hpa', hm'⟩
      · exact hsame t' hold' hpos'
      · obtain ⟨⟨_, _, _, _, _, rfl⟩, -, -⟩ := hne hpa' hm' hpos' hd
        exact absurd (plugAt_passed hpa' hpass) passed_op
    · obtain ⟨⟨_, _, _, _, _, hx⟩, hy, hσ⟩ := hne hpa hm hpos hd
      refine ⟨plugAt_passed_new hpa hy, hσ, fun t' hH' hpos' => ?_⟩
      rcases hH' with hold' | ⟨hpa', hm'⟩
      · obtain ⟨hpass', -, -⟩ := ih q t' d hold' hpos' hd
        have := plugAt_passed hpa hpass'; rw [hx] at this; exact absurd this passed_op
      · obtain ⟨⟨_, _, _, _, _, hx'⟩, -, -⟩ := hne hpa' hm' hpos' hd
        rw [hx] at hx'
        simp only [C.RExpr.op.injEq, List.cons.injEq, C.RExpr.loc.injEq, C.Ptr.blk.injEq, and_true, true_and] at hx'
        exact ⟨hx'.2.2.1.1.1.symm, hx'.2.2.1.1.2.1.symm⟩
  | call _ hp _ ih =>
    intro q t d hH hpos hd
    obtain ⟨hpass, hσ, hsame⟩ := ih q t d hH hpos hd
    exact ⟨passed_plug (PlugB.of_plug hp) (fun _ _ => by simp [Passed]) q hpass, hσ, hsame⟩
  | ret _ hp ih =>
    intro q t d hH hpos hd
    obtain ⟨hpass, hσ, hsame⟩ := ih q t d hH hpos hd
    exact ⟨passed_plug (PlugB.of_plugRet hp) (fun _ _ => by simp [Passed]) q hpass, hσ, hsame⟩

end Run

/-! ## One valuation -/

/-- A valuation that agrees with `σ` on the slots of a designation local
to `p` and on its root if that is `p`'s opaque root, and with `B` on
every root that is not opaque, matches what `σ` matches. -/
theorem at_congr {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {σ v : DVal} {p : List Nat}
    {d : Desig} {t : C.Touch} (hl : LocalTo p (d.root, d.path)) (hf : Fixes B σ)
    (hvb : ∀ r, (∀ q, r ≠ .opaque q) → v.base r = B r) (hvo : d.root = .opaque p → v.base (.opaque p) = σ.base (.opaque p))
    (hvi : ∀ j, v.idx (p, j) = σ.idx (p, j)) (h : Desig.At cs σ d t) : Desig.At cs v d t := by
  obtain ⟨o, k, hb, hk, ho, hs, hr, hkd⟩ := h
  have hbase : v.base d.root = σ.base d.root := by
    by_cases hq : ∃ q, d.root = .opaque q
    · obtain ⟨q, hq⟩ := hq
      have := hl.1 q hq; subst this; rw [hq, hvo hq]
    · have hn : ∀ q, d.root ≠ .opaque q := fun q h => hq ⟨q, h⟩
      rw [hvb _ hn, hf _ hn]
  have hpath : pathOff cs v d.path = pathOff cs σ d.path := by
    refine pathOff_congr fun s l sl hm => ?_
    obtain ⟨h1, -⟩ := hl.2 s l sl hm
    obtain ⟨a, b⟩ := sl; simp only at h1; subst h1; exact hvi b
  exact ⟨o, k, by rw [hbase]; exact hb, by rw [hpath]; exact hk, ho, hs, hr, hkd⟩

/-- **B1**: for a run each of whose red steps meets `StepOk` for one
`pb`, one valuation `v` matches every touch of positive size the run
has produced at a position with a designation. `StepOk`'s two
conditions, `NoAmb` (#1253) and `PtrStable` (#1255), are debts PR B's
composed theorem must not carry; they are asked of this run's red steps
only.

For `DVal.Wf` (A3), `v`'s bases are those of `rootBase` on every root
that is not opaque (only the root record extraction gives each variable
has a base, and a `ptr` root has `pb`'s), and an opaque root `.opaque q`
has a base only where a touch at `q` has a designation whose root it
is. -/
theorem b1 {X : C.Ctx} {e : Expr} {size : QualType → Option Nat} {addr : List String} {r : C.RExpr}
    {m : C.Mem} {H : Hist} {pb : String → Option (C.BlockId × Nat)} (hc : Expr.covered e = true)
    (hsz : SizeAgrees X size) (h : ExprRun X e (StepOk addr e pb) r m H) :
    ∃ v, Agrees (X.L.comps X.act.unit) size addr e H v ∧ Fixes (rootBase X addr pb) v ∧
      ∀ q bo, v.base (.opaque q) = some bo →
        ∃ t d, H q t ∧ 0 < t.size ∧ occDesig size addr e q = some d ∧ d.root = .opaque q := by
  classical
  have hinv := Inv.run (size := size) hc hsz h
  have hch : ∀ q, ∃ σ : DVal, (∃ t d, H q t ∧ 0 < t.size ∧ occDesig size addr e q = some d) →
      ∃ t d, H q t ∧ 0 < t.size ∧ occDesig size addr e q = some d ∧ Fixes (rootBase X addr pb) σ ∧
        Desig.At (X.L.comps X.act.unit) σ d t := by
    intro q
    by_cases hq : ∃ t d, H q t ∧ 0 < t.size ∧ occDesig size addr e q = some d
    · obtain ⟨t, d, hH, hp, hd⟩ := hq
      obtain ⟨-, ⟨σ, hf, ha⟩, -⟩ := hinv q t d hH hp hd
      exact ⟨σ, fun _ => ⟨t, d, hH, hp, hd, hf, ha⟩⟩
    · exact ⟨⟨rootBase X addr pb, fun _ => 0⟩, fun h => absurd h hq⟩
  let σq : List Nat → DVal := fun q => Classical.choose (hch q)
  have hσq := fun q => Classical.choose_spec (hch q)
  let v : DVal := ⟨fun r => match r with
      | .opaque q => if ∃ t d, H q t ∧ 0 < t.size ∧ occDesig size addr e q = some d ∧ d.root = .opaque q
          then (σq q).base (.opaque q) else none
      | r => rootBase X addr pb r, fun sl => (σq sl.1).idx sl⟩
  refine ⟨v, fun p t d hpr hpos hd => ?_, fun r hr => ?_, fun q bo hq => ?_⟩
  rotate_left
  · cases r <;> first | rfl | exact absurd rfl (hr _)
  · simp only [v] at hq
    split at hq
    · assumption
    · cases hq
  obtain ⟨t₀, hH₀, hold⟩ := hpr
  obtain ⟨hw, hblk, hoff, hsize, hrep, hkind, -, -⟩ := hold
  have hpos₀ : 0 < t₀.size := hsize ▸ hpos
  obtain ⟨t₁, d₁, hH₁, hp₁, hd₁, hf, ha₁⟩ := hσq p ⟨t₀, d, hH₀, hpos₀, hd⟩
  rw [hd] at hd₁; cases hd₁
  obtain ⟨-, ⟨σ₀, -, ha₀⟩, -⟩ := hinv p t₀ d hH₀ hpos₀ hd
  obtain ⟨-, -, hsame⟩ := hinv p t₁ d hH₁ hp₁ hd
  obtain ⟨hb₀, ho₀⟩ := hsame t₀ hH₀ hpos₀
  obtain ⟨-, -, -, -, -, hs₀, hr₀, hk₀⟩ := ha₀
  obtain ⟨o, k, hb, hk, ho, -, -, -⟩ := ha₁
  have hat : Desig.At (X.L.comps X.act.unit) (σq p) d t :=
    ⟨o, k, by rw [← hblk, hb₀]; exact hb, hk, by rw [← hoff, ho₀]; exact ho, by rw [← hsize]; exact hs₀,
      by rw [← hrep]; exact hr₀, by rw [← hkind]; exact hk₀⟩
  obtain ⟨l, hdp⟩ := occDesig_parts hd
  refine at_congr (localTo_desigPath hdp) hf (fun r hr => ?_) (fun hro => ?_) (fun _ => rfl) hat
  · cases r <;> first | rfl | exact absurd rfl (hr _)
  · simp only [v]
    split
    · rfl
    · rename_i hn; exact absurd ⟨t₀, d, hH₀, hpos₀, hd, hro⟩ hn

end VerifiedCC.Frontend.Slice
