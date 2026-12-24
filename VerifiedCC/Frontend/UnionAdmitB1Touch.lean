/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.UnionAdmitB1
import VerifiedCC.C.OpaqueFacts

/-!
# B1: the touch of an access (ledger 188 H a, A2)

A step whose redex is an access node (`accessLv?`) that is covered
(`Expr.covered`, which excludes volatile accesses), whose
operands are not ambiguous pointers (`NotAmbR`), and whose lvalue's type
has a chunk (`C.accessOf`; so not a structure or union, whose accesses
also match `accessLv?`), makes its touches of positive size at the
object and offset its designator gives (`access_made`): the designator
is the node's first operand, a `.loc` of a pointer that is not
ambiguous, and a successful `Mem.Resolve` of such a pointer gives its
block and offset back (`resolve_notAmb`; a null one has no
resolution). The size is the chunk's, the kind `C.touchKind`'s, and a touch
with the `repr` flag has a `C.MemberRepr` witness.
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

mutual
/-- A conservative mark that no operator redex can occur at the
position `q` in the state `r` or any later state (it does not say the
position was evaluated: under `0 && rhs` once that is a value, the
positions of `rhs` are passed too, 6.5.13p4, as are those of an
unchosen `?:` arm): along `q` (an operand of a node, an arm of a sequenced
operator, through a pending store, as `PlugAt` goes), `r` reaches a
finished state, a call in progress, or the first operand of a sequenced
operator, which is finished; along a node it never takes an operand the
source node does not have. Under a sequenced operator any index past
the first is accepted once the rest is passed; whether `q` is a source
position at all is `PlugAt`'s check. A step whose redex is at a passed
position has a passed redex (`plugAt_passed`), so it is not an operator
node's step and makes no new access touch there. -/
def Passed : C.RExpr → List Nat → Prop
  | .val _ _, _ => True
  | .loc _ _, _ => True
  | .hole _, _ => True
  | .pend _ e, q => Passed e q
  | .op n _ ks, i :: q => i < (kids n).length ∧ PassedL ks i q
  | .seqd _ _ _ rest, j :: q => j = 0 ∨ Passed rest q
  | _, _ => False

/-- `Passed` of the operand `i` of `ks`. -/
def PassedL : List C.RExpr → Nat → List Nat → Prop
  | [], _, _ => False
  | k :: _, 0, q => Passed k q
  | _ :: ks, i + 1, q => PassedL ks i q
end

theorem passedL_iff {ks : List C.RExpr} {i : Nat} {q : List Nat} :
    PassedL ks i q ↔ ∃ k, ks[i]? = some k ∧ Passed k q := by
  induction ks generalizing i with
  | nil => simp [PassedL]
  | cons k ks ih => cases i <;> simp [PassedL, ih]

theorem resolve_notAmb {m : C.Mem} {p : C.Ptr} {n al b off : Nat} (hn : NotAmb p)
    (h : m.Resolve (m.norm p) n al b off) : ∃ s, p = .blk b off s := by
  rw [norm_notAmb hn] at h
  cases h with
  | blk => exact ⟨_, rfl⟩
  | amb => exact absurd hn id

theorem load_notAmb {m m' : C.Mem} {c : C.Chunk} {al : Nat} {p : C.Ptr} {b off : Nat} {v : C.Val}
    (hn : NotAmb p) (h : m.Load c al p b off m' v) : ∃ s, p = .blk b off s := by
  cases h with
  | mk hr => exact resolve_notAmb hn hr

theorem loadV_notAmb {m m' : C.Mem} {c : C.Chunk} {al : Nat} {p : C.Ptr} {b off : Nat} {v : C.Val}
    (hn : NotAmb p) (h : m.LoadV c al p b off m' v) : ∃ s, p = .blk b off s := by
  obtain ⟨_, _, hl⟩ := h.toLoad
  exact load_notAmb hn hl

theorem store_notAmb {m m' : C.Mem} {c : C.Chunk} {al : Nat} {p : C.Ptr} {v : C.Val} {b off : Nat}
    (hn : NotAmb p) (h : m.Store c al p v b off m') : ∃ s, p = .blk b off s := by
  cases h with
  | mk hr => exact resolve_notAmb hn hr

/-- A step makes only the touches its result adds to the redex's. -/
theorem made_append {x y : C.RExpr} {fp new : C.Footprint} {t : C.Touch} (hx : x.touched = fp)
    (hy : y.touched = fp ++ new) (h : Made x y t) : t ∈ new := by
  obtain ⟨h₁, h₂⟩ := h
  rw [hy, List.mem_append] at h₁
  rcases h₁ with h₁ | h₁
  · exact absurd ⟨t, hx ▸ h₁, Older.refl t⟩ h₂
  · exact h₁

theorem made_same {x y : C.RExpr} {t : C.Touch} (hy : y.touched = x.touched) (h : Made x y t) : False := by
  have := made_append (new := []) rfl (by rw [hy, List.append_nil]) h
  simp at this

theorem touchedList_set {ks : List C.RExpr} {i : Nat} {a a' : C.RExpr} (hi : ks[i]? = some a)
    (ha : a'.touched = a.touched) : C.touchedList (ks.set i a') = C.touchedList ks := by
  induction ks generalizing i with
  | nil => simp at hi
  | cons k ks ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      simp [C.touchedList, ha]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp [C.touchedList, ih hi]

theorem touchedList_src (es : List Expr) : C.touchedList (es.map C.RExpr.src) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [C.touchedList, C.RExpr.touched, ih]

/-- What an access's touch has: it is at the block and offset of the
redex's first operand, the result is passed, its size and kind are the
chunk's when `l`'s type has one (the kind with its opacity taken
off, `C.TouchKind.base`), and if its `repr` flag is set then
some `C.MemberRepr` holds of `l` (a flag that is not set says nothing).
Matching these to a designation's path is `new_entry`'s work. -/
def TouchOk (X : C.Ctx) (l : Expr) (x y : C.RExpr) (t : C.Touch) : Prop :=
  (∃ n ty s f ks, x = .op n ty (.loc (.blk t.blk t.off s) f :: ks)) ∧ Passed y [] ∧
    (∀ c al, C.accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → t.size = c.size ∧ t.kind.base = C.touchKind c l) ∧
    (t.repr = true → ∃ m b off, C.MemberRepr m b off l = true)

/-- The touches of an access step, from its designator `p`: each is at
`p`'s block and offset, of the chunk's size and kind. -/
theorem touchOk_of {X : C.Ctx} {l : Expr} {n : ExprNode} {ty : QualType} {f : C.Footprint}
    {ks : List C.RExpr} {b off : Nat} {t : C.Touch} {cs : C.Chunk} {al₀ : Nat} {m₀ : C.Mem} {w : Bool}
    {v : C.Val} {fp : C.Footprint} {s : C.PtrSub}
    (hacc : C.accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (cs, al₀))
    (ht : t = ⟨w, b, off, cs.size, false, false, C.MemberRepr m₀ b off l, C.touchKindAt m₀ b off cs l⟩) :
    TouchOk X l (.op n ty (.loc (.blk b off s) f :: ks)) (.val v fp) t := by
  subst ht
  exact ⟨⟨_, _, _, _, _, rfl⟩, by simp [Passed], fun c al h => by rw [hacc] at h; cases h; exact ⟨rfl, C.touchKindAt_base _ _ _ _ _⟩,
    fun hr => ⟨_, _, _, hr⟩⟩

theorem accessOf_none {X : C.Ctx} {l : Expr} (h : C.chunkOf X.L.target (X.L.enums X.act.unit) l.ty.ty = none)
    (hacc : ∃ c al, C.accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) : False := by
  obtain ⟨c, al, h'⟩ := hacc
  unfold C.accessOf at h'; rw [h] at h'; cases h'

syntax "node_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| node_tac) => `(tactic| (
      simp only [NodeOf, Expr.mk.injEq] at hno; obtain ⟨_, _, _, rfl, -⟩ := hno
      simp only [accessLv?, Option.some.injEq] at hl; subst hl))

syntax "made_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| made_tac) => `(tactic| (
      have ht := made_append (by simp only [C.RExpr.touched, C.touchedList, List.append_nil]; rfl)
        (by simp only [C.RExpr.touched, C.touchedList, List.append_nil, List.append_assoc]; rfl) hm
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht))

syntax "amb_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| amb_tac) => `(tactic| (
      have hn := hamb _ _ _ rfl _ List.mem_cons_self; simp only [NotAmbR] at hn))

theorem kids_access0 {n : ExprNode} {l : Expr} (h : accessLv? n = some l) : (kids n)[0]? = some l := by
  cases n <;> simp only [accessLv?, reduceCtorEq, Option.some.injEq] at h <;> (try split at h) <;>
    simp_all [kids, C.kidsOf]

/-- The redex's designator operand is no bit-field (whose node is not
covered). -/
theorem kid0_bitField {n : ExprNode} {ty' : QualType} {cat : ValueCat} {loc : SrcPos} {l : Expr}
    (hc : Expr.covered (.mk n ty' cat loc) = true) (hl : accessLv? n = some l) {x c i bty ks}
    (hk : NodeOf l (.op (.bitField x c i) bty ks)) : False := by
  obtain ⟨_, _, _, rfl⟩ := hk
  have := Slice.covered_node (covered_kid hc (kids_access0 hl))
  simp [coveredNode] at this

theorem access_made {X : C.Ctx} {x y : C.RExpr} {m m' : C.Mem} (h : C.Red X x m y m') :
    ∀ (n : ExprNode) (ty' : QualType) (cat : ValueCat) (loc : SrcPos) (l : Expr),
      Expr.covered (.mk n ty' cat loc) = true → NodeOf (.mk n ty' cat loc) x → accessLv? n = some l →
      (∀ n' ty ks, x = .op n' ty ks → ∀ r ∈ ks, NotAmbR r) →
      (∀ n' ty k₀ ks, x = .op n' ty (k₀ :: ks) → NodeOf l k₀) →
      ∀ t, Made x y t → 0 < t.size → (∃ c al, C.accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) →
      TouchOk X l x y t := by
  induction h
  all_goals intro n ty' cat loc l hc hno hl hamb hk0 t hm hpos hacc
  all_goals first
    | (simp only [NodeOf, Expr.mk.injEq] at hno; obtain ⟨_, _, _, rfl, _⟩ := hno; simp [accessLv?] at hl; done)
    | (simp only [NodeOf, Expr.mk.injEq] at hno; obtain ⟨rfl, _, _, _⟩ := hno; simp [accessLv?] at hl; done)
    | (refine (made_same ?_ hm).elim; simp [C.RExpr.touched, C.touchedList, touchedList_src]; done)
    | (simp only [NodeOf, Expr.mk.injEq] at hno; obtain ⟨_, _, _, rfl, -⟩ := hno
       exact (kid0_bitField hc hl (hk0 _ _ _ _ rfl)).elim)
    | skip
  case load hacc' hlv _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    exact touchOk_of hacc' ht
  case assign hacc' _ hst _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := store_notAmb hn hst; made_tac
    exact touchOk_of hacc' ht
  case compound hacc' _ hlv _ _ _ _ _ _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    rcases ht with ht | ht <;> exact touchOk_of hacc' ht
  case fcompound hacc' _ hlv _ _ _ _ _ _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    rcases ht with ht | ht <;> exact touchOk_of hacc' ht
  case incDec hacc' _ _ _ hlv _ _ _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    rcases ht with ht | ht <;> exact touchOk_of hacc' ht
  case fincDec hacc' _ hlv _ _ _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    rcases ht with ht | ht <;> exact touchOk_of hacc' ht
  case ptrCompound hacc' _ hlv _ _ _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    rcases ht with ht | ht <;> exact touchOk_of hacc' ht
  case ptrIncDec hacc' hlv _ _ _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    rcases ht with ht | ht <;> exact touchOk_of hacc' ht
  case intPtrAdd hacc' _ hlv _ _ _ _ _ _ =>
    node_tac; amb_tac; obtain ⟨_, rfl⟩ := loadV_notAmb hn hlv; made_tac
    rcases ht with ht | ht <;> exact touchOk_of hacc' ht
  case loadAgg hty _ _ _ _ =>
    node_tac; exact (accessOf_none (by rw [hty]; rfl) hacc).elim
  case assignAgg hty _ _ _ _ _ _ _ =>
    node_tac; exact (accessOf_none (by rw [hty]; rfl) hacc).elim
  case loadNullptr hty _ _ =>
    node_tac; exact (accessOf_none (by rw [hty]; rfl) hacc).elim
  case assignNullptr hty _ _ _ _ =>
    node_tac; exact (accessOf_none (by rw [hty]; rfl) hacc).elim
  case defer ih =>
    exact ih n ty' cat loc l hc hno hl hamb hk0 t ((made_congr rfl rfl).mp hm) hpos hacc
  case compoundHeld ih =>
    have := ih n ty' cat loc l hc hno hl (fun n' ty ks hx r hr => by
        cases hx; exact hamb _ _ _ rfl r (List.mem_append_left _ hr))
      (fun n' ty k₀ ks hx => by cases hx; exact hk0 _ _ _ _ rfl) t
      ((made_congr (by simp [C.RExpr.touched, C.touchedList]) rfl).mp hm) hpos hacc
    obtain ⟨⟨_, _, _, _, _, he⟩, h1, h2, h3⟩ := this
    cases he
    exact ⟨⟨_, _, _, _, _, rfl⟩, h1, h2, h3⟩
  case pendLift hk =>
    refine (made_same ?_ hm).elim
    simp only [C.RExpr.touched]
    exact touchedList_set hk rfl
  case valR hn' hg =>
    simp only [NodeOf, Expr.mk.injEq] at hno; obtain ⟨_, _, _, rfl, -⟩ := hno
    rcases hn' with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [accessLv?] at hl
  all_goals fail "remaining"

end VerifiedCC.Frontend.Slice
