/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallIn
import VerifiedCC.Proof.CallSpec.TopLevel
import TrackerTheorems.Logic.VaSlots

/-!
# Link monotonicity for the call-in bridge (#913): the reads

What the semantics reads of a link at one unit (`AgreeAt`), the
extension relation (`Extends`, the premises (b-nr) and (c) of #913), the
slot bound `NB`, and the transports of the expression-level relations
(`Red`, `RedUB`, `RedStar`, `AtomicStep`, `AtomicUBSome`) and of the
statement-level ones the step uses, between a link and an extension
that agree at the activation's unit (`CtxAgree`). `LinkStep.lean`
transports the step, `LinkExec.lean` executions, and `LinkBridge.lean`
proves `CImplementsFrom.link`.
-/

namespace VerifiedCC.Logic.Link

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

/-- **`L'` agrees with `L` on what the semantics reads at unit `u`**: the
target, `u`'s program (so its composite and enumeration tables), and the
blocks `u`'s names and string literals resolve to. -/
structure AgreeAt (L L' : Linked) (u : Nat) : Prop where
  target : L'.target = L.target
  units : L'.units[u]? = L.units[u]?
  resolve : ∀ n, L'.resolve u n = L.resolve u n
  strBlock : ∀ n, L'.strBlock u n = L.strBlock u n

namespace AgreeAt

variable {L L' : Linked} {u : Nat}

theorem comps (h : AgreeAt L L' u) : L'.comps u = L.comps u := by
  simp only [Linked.comps, h.units]

theorem enums (h : AgreeAt L L' u) : L'.enums u = L.enums u := by
  simp only [Linked.enums, h.units]

theorem prog (h : AgreeAt L L' u) : L'.prog u = L.prog u := by
  simp only [Linked.prog, h.units]

theorem enumInt (h : AgreeAt L L' u) : L'.enumInt u = L.enumInt u :=
  funext fun e => by simp only [Linked.enumInt, enumKind, h.enums]

theorem declTy (h : AgreeAt L L' u) (t : QualType) : L'.declTy u t = L.declTy u t := by
  simp only [Linked.declTy, h.target, h.comps, h.enums]

theorem symm (h : AgreeAt L L' u) : AgreeAt L' L u :=
  ⟨h.target.symm, h.units.symm, fun n => (h.resolve n).symm, fun n => (h.strBlock n).symm⟩

end AgreeAt

/-! ### Compatibility with an empty table on the left -/

section Compat

variable {R : Nat → Nat → Bool} {E E' : EnumCmp}

theorem promoChangesIn_none {K : Nat → Option IntKind} :
    ∀ q : CType, promoChangesIn (fun _ => none) q = false → promoChangesIn K q = false
  | .enum _, h => by simp [promoChangesIn] at h
  | .atomic b _ _, h => by
    simp only [promoChangesIn] at h ⊢
    exact promoChangesIn_none b h
  | .void, h | .int _, h | .float _, h | .complex _, h | .pointer _, h | .array _ _, h | .function _, h
  | .composite _, h | .nullptr, h => by simpa [promoChangesIn] using h

mutual
/-- **Compatibility judged with an empty left table holds with any**:
`tyCompatIn` with no enumeration entries on the left (`rel` and `left`
empty) implies it with any `rel` and `left`, the right side unchanged. -/
theorem tyCompatIn_mono (hr : ∀ a b, E.rel a b = false) (hl : ∀ a, E.left a = none) (hrt : E'.right = E.right) :
    ∀ t T : CType, tyCompatIn R E t T = true → tyCompatIn R E' t T = true
  | .void, T, h | .int _, T, h | .enum _, T, h | .float _, T, h | .complex _, T, h | .composite _, T, h
  | .nullptr, T, h => by cases T <;> simp_all [tyCompatIn]
  | .pointer a, T, h => by
    cases T with
    | pointer b => simp only [tyCompatIn] at h ⊢; exact qtCompatIn_mono hr hl hrt a b h
    | _ => simp [tyCompatIn] at h
  | .array a n, T, h => by
    cases T with
    | array b n' =>
      simp only [tyCompatIn, Bool.and_eq_true] at h ⊢
      exact ⟨qtCompatIn_mono hr hl hrt a b h.1, h.2⟩
    | _ => simp [tyCompatIn] at h
  | .function f, T, h => by
    cases T with
    | function g => simp only [tyCompatIn] at h ⊢; exact funCompatIn_mono hr hl hrt f g h
    | _ => simp [tyCompatIn] at h
  | .atomic a sz al, T, h => by
    cases T with
    | atomic b sz' al' =>
      simp only [tyCompatIn, Bool.and_eq_true] at h ⊢
      exact ⟨tyCompatIn_mono hr hl hrt a b h.1, h.2⟩
    | _ => simp [tyCompatIn] at h
  termination_by structural t => t

theorem qtCompatIn_mono (hr : ∀ a b, E.rel a b = false) (hl : ∀ a, E.left a = none) (hrt : E'.right = E.right) :
    ∀ q Q : QualType, qtCompatIn R E q Q = true → qtCompatIn R E' q Q = true
  | .mk t _ _, .mk t' _ _, h => by
    simp only [qtCompatIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tyCompatIn_mono hr hl hrt t t' h.2⟩
  termination_by structural q => q

theorem funCompatIn_mono (hr : ∀ a b, E.rel a b = false) (hl : ∀ a, E.left a = none) (hrt : E'.right = E.right) :
    ∀ f g : FunType, funCompatIn R E f g = true → funCompatIn R E' f g = true
  | .mk r ps v p, .mk r' ps' v' p', h => by
    simp only [funCompatIn, Bool.and_eq_true] at h ⊢
    refine ⟨qtCompatIn_mono hr hl hrt r r' h.1, ?_⟩
    have h2 := h.2
    split
    · split at h2
      · simp only [Bool.and_eq_true] at h2 ⊢
        exact ⟨h2.1, paramsCompatIn_mono hr hl hrt ps ps' h2.2⟩
      · contradiction
    · split at h2
      · contradiction
      · split
        · split at h2
          · simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h2 ⊢
            refine ⟨h2.1, fun q hq => ?_⟩
            have := h2.2 q hq
            have hK : E.left = fun _ => none := funext hl
            rw [hK] at this
            exact promoChangesIn_none _ this
          · contradiction
        · split at h2
          · contradiction
          · rw [hrt]; exact h2
  termination_by structural f => f

theorem paramsCompatIn_mono (hr : ∀ a b, E.rel a b = false) (hl : ∀ a, E.left a = none) (hrt : E'.right = E.right) :
    ∀ qs Qs : List QualType, paramsCompatIn R E qs Qs = true → paramsCompatIn R E' qs Qs = true
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h => by
    simp only [paramsCompatIn, Bool.and_eq_true] at h ⊢
    exact ⟨tyCompatIn_mono hr hl hrt t t' h.1, paramsCompatIn_mono hr hl hrt qs qs' h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [paramsCompatIn] at h
  termination_by structural qs => qs
end

end Compat

/-! ### The extension -/

/-- **`L'` extends `L`** for the call-in bridge (#913, the premises
agreed there): `L`'s units are a prefix of `L'`'s, with the same target
and the same profile at every index; `L`'s units resolve their names and
string literals in `L'` as in `L` (c); and a program-wide function (its
symbol has no unit, `Sym.unit = none`) that `L` defines has a `_Noreturn` declaration in `L'`
only if it has one in `L` (b-nr). -/
structure Extends (E : EnvSpec) (L L' : Linked) : Prop where
  target : L'.target = L.target
  profile : L'.profile = L.profile
  pre : L.units <+: L'.units
  resolve : ∀ u < L.units.length, ∀ n, L'.resolve u n = L.resolve u n
  strBlock : ∀ u < L.units.length, ∀ n, L'.strBlock u n = L.strBlock u n
  noreturn : ∀ s, L.funDefs ⟨none, s⟩ ≠ [] → (∃ d ∈ L'.funDecls ⟨none, s⟩, d.2.noreturn = true) →
    ∃ d ∈ L.funDecls ⟨none, s⟩, d.2.noreturn = true

namespace Extends

variable {E : EnvSpec} {L L' : Linked}

theorem units_lt (h : Extends E L L') {u : Nat} (hu : u < L.units.length) : L'.units[u]? = L.units[u]? := by
  obtain ⟨t, ht⟩ := h.pre
  rw [← ht, List.getElem?_append_left hu]

theorem units_ge (_h : Extends E L L') {u : Nat} (hu : L.units.length ≤ u) : L.units[u]? = none :=
  List.getElem?_eq_none hu

theorem agreeAt (h : Extends E L L') {u : Nat} (hu : u < L.units.length) : AgreeAt L L' u :=
  ⟨h.target, h.units_lt hu, h.resolve u hu, h.strBlock u hu⟩

end Extends

theorem compatTy_agree {L L' : Linked} {u₁ u₂ : Nat} (h₁ : AgreeAt L L' u₁) (h₂ : AgreeAt L L' u₂) {t₁ t₂ : CType} :
    L'.CompatTy u₁ u₂ t₁ t₂ ↔ L.CompatTy u₁ u₂ t₁ t₂ := by
  have he : L'.enumRel u₁ u₂ = L.enumRel u₁ u₂ := by
    simp only [Linked.enumRel, h₁.enumInt, h₂.enumInt, h₁.enums, h₂.enums]
  simp only [Linked.CompatTy, Linked.CompatBy, Linked.CompRel, he, h₁.comps, h₂.comps]

/-- A compatibility judged at a unit past `L`'s list (an empty table)
holds in any extension. -/
theorem compatTy_ge {L L' : Linked} {u₁ u₂ : Nat} (h₁ : L.units[u₁]? = none) (h₂ : AgreeAt L L' u₂) (hne : u₁ ≠ u₂)
    {t₁ t₂ : CType} (h : L.CompatTy u₁ u₂ t₁ t₂) : L'.CompatTy u₁ u₂ t₁ t₂ := by
  obtain ⟨R, hR, -, hP⟩ := h
  have hR0 : ∀ a b, R a b = false := by
    intro a b
    cases hab : R a b
    · rfl
    · obtain ⟨c, -, hc, -⟩ := hR a b hab
      simp [Linked.comps, h₁] at hc
  have hRf : R = fun _ _ => false := funext fun a => funext fun b => hR0 a b
  subst hRf
  refine ⟨fun _ _ => false, fun _ _ h => by simp at h, fun _ _ _ h => by simp at h, ?_⟩
  refine tyCompatIn_mono (E := L.enumRel u₁ u₂) ?_ ?_ ?_ t₁ t₂ hP
  · intro a b
    simp [Linked.enumRel, hne, Linked.enums, h₁]
  · intro a
    simp [Linked.enumRel, Linked.enumInt, enumKind, Linked.enums, h₁]
  · simp only [Linked.enumRel, h₂.enumInt]

theorem vaArgOK_ext {E : EnvSpec} {L L' : Linked} (hx : Extends E L L') {u u' : Nat} (hu' : u' < L.units.length)
    {t T : CType} {v : Val} (h : VaArgOK L u t u' T v) : VaArgOK L' u t u' T v := by
  unfold VaArgOK at h ⊢
  rw [hx.target]
  refine h.imp (fun hc => ?_) id
  by_cases hu : u < L.units.length
  · exact (compatTy_agree (hx.agreeAt hu) (hx.agreeAt hu')).2 hc
  · exact compatTy_ge (hx.units_ge (by omega)) (hx.agreeAt hu') (by omega) hc

theorem decayExtent_agree {L L' : Linked} {a : Act} (hA : AgreeAt L L' a.unit) (m : Mem) (e : Expr) :
    decayExtent L' a m e = decayExtent L a m e := by
  simp only [decayExtent, hA.target, hA.prog]

/-! ### The designation reads agree -/

section Designation

variable {L L' : Linked} {a : Act} (hA : AgreeAt L L' a.unit)
include hA

theorem elemLoc_agree : elemLoc ⟨L', a⟩ = elemLoc ⟨L, a⟩ := by
  funext el idx loc off
  simp only [elemLoc, hA.target, hA.comps, hA.enums]

theorem subscriptObj_agree : subscriptObj ⟨L', a⟩ = subscriptObj ⟨L, a⟩ := by
  funext idx o
  simp only [subscriptObj.eq_def, elemLoc_agree hA]

theorem fmCount_agree : fmCount ⟨L', a⟩ = fmCount ⟨L, a⟩ := by
  funext dst t
  simp only [fmCount, hA.comps]

theorem firstMemberObjs_agree : firstMemberObjs ⟨L', a⟩ = firstMemberObjs ⟨L, a⟩ := by
  funext dst fuel o
  fun_induction firstMemberObjs ⟨L, a⟩ dst fuel o
  all_goals
    conv => lhs; rw [firstMemberObjs.eq_def]
    simp only [hA.comps, fmCount_agree hA, hA.target, hA.enums]
    (repeat' split) <;> first | rfl | (subst_vars; congr 1; funext mb; exact ‹∀ mb : Member, _› mb) | simp_all

theorem firstMemberObj_agree : firstMemberObj ⟨L', a⟩ = firstMemberObj ⟨L, a⟩ := by
  funext dst fuel o
  simp only [firstMemberObj.eq_def, fmCount_agree hA, firstMemberObjs_agree hA]

theorem namedObj_agree' :
    (∀ e, namedObj ⟨L', a⟩ e = namedObj ⟨L, a⟩ e) ∧
    (∀ acc pd e, ptrObj ⟨L', a⟩ acc pd e = ptrObj ⟨L, a⟩ acc pd e) ∧
    (∀ dst e, parentObj ⟨L', a⟩ dst e = parentObj ⟨L, a⟩ dst e) := by
  apply namedObj.mutual_induct ⟨L, a⟩
    (fun e => namedObj ⟨L', a⟩ e = namedObj ⟨L, a⟩ e)
    (fun acc pd e => ptrObj ⟨L', a⟩ acc pd e = ptrObj ⟨L, a⟩ acc pd e)
    (fun dst e => parentObj ⟨L', a⟩ dst e = parentObj ⟨L, a⟩ dst e)
  all_goals intros
  all_goals try simp_all [namedObj, ptrObj, parentObj, hA.target, hA.comps, hA.units, hA.target, hA.enums,
    subscriptObj_agree hA, firstMemberObj_agree hA]
  all_goals (repeat' split) <;> try simp_all
  all_goals
    exfalso
    obtain ⟨d, hd, hm⟩ := Option.bind_eq_some_iff.1 ‹_ = some _›
    have hs : ∀ d' : Composite, (L.comps a.unit)[_]? = some d' → d'.members.size ≤ _ := ‹_›
    rw [Array.getElem?_eq_none (hs d hd)] at hm
    cases hm

theorem namedObj_agree : namedObj ⟨L', a⟩ = namedObj ⟨L, a⟩ := funext (namedObj_agree' hA).1

theorem hasLayout_agree : hasLayout ⟨L', a⟩ = hasLayout ⟨L, a⟩ := by
  funext t
  simp only [hasLayout.eq_def, hA.target, hA.comps, hA.enums]

theorem volTouch_agree : VolTouch ⟨L', a⟩ = VolTouch ⟨L, a⟩ := by
  funext e blk off n mask
  simp only [VolTouch, namedObj_agree hA, hasLayout_agree hA, hA.target, hA.comps, hA.enums]

theorem volTouchAgg_agree : VolTouchAgg ⟨L', a⟩ = VolTouchAgg ⟨L, a⟩ := by
  funext e blk off n
  simp only [VolTouchAgg, namedObj_agree hA, hasLayout_agree hA]

theorem bfTouch_agree : BFTouch ⟨L', a⟩ = BFTouch ⟨L, a⟩ := by
  funext x c i blk bf o
  simp only [BFTouch, namedObj_agree hA, hA.comps, volTouch_agree hA]

end Designation

/-- **No variadic slot names a unit at or past `B`** (`Mem.vaSlots`):
the memory premise of the link monotonicity, with `B` the smaller link's
number of units. -/
def NB (B : Nat) (m : Mem) : Prop := ∀ b o x, m.vaSlots b o = some x → x.1 < B

theorem NB.of_eq {B : Nat} {m m' : Mem} (h : NB B m) (e : m'.vaSlots = m.vaSlots) : NB B m' :=
  fun b o x hx => h b o x (e ▸ hx)

theorem NB.slot {B : Nat} {m m' : Mem} {b o x} (h : NB B m) (e : m'.vaSlots = m.vaSlots)
    (hx : m'.vaSlots b o = some x) : x.1 < B :=
  h b o x (e ▸ hx)

/-- **`L'` agrees with `L` on what the expression semantics reads for an
activation of unit `u`**: `AgreeAt`, and the `va_arg` check of a slot
passed from a unit below `B` (`VaArgOK`, which reads the passing unit's
tables); the memory premise `NB B` keeps every slot read below `B`. -/
structure CtxAgree (L L' : Linked) (u B : Nat) : Prop where
  at_ : AgreeAt L L' u
  va : ∀ u₀ < B, ∀ t T v, VaArgOK L' u₀ t u T v ↔ VaArgOK L u₀ t u T v

theorem CtxAgree.symm {L L' : Linked} {u B : Nat} (h : CtxAgree L L' u B) : CtxAgree L' L u B :=
  ⟨h.at_.symm, fun u₀ hu t T v => (h.va u₀ hu t T v).symm⟩

theorem Extends.ctxAgree {E : EnvSpec} {L L' : Linked} (hx : Extends E L L') {u : Nat} (hu : u < L.units.length) :
    CtxAgree L L' u L.units.length := by
  refine ⟨hx.agreeAt hu, fun u₀ hu₀ t T v => ?_⟩
  unfold VaArgOK
  rw [hx.target, compatTy_agree (hx.agreeAt hu₀) (hx.agreeAt hu)]

set_option hygiene false in
/-- The reads the expression-level transports rewrite by. -/
macro "agree_setup" : tactic => `(tactic| (
  have hT := hA.at_.target
  have hC := hA.at_.comps
  have hE := hA.at_.enums
  have hP := hA.at_.prog
  have hU := hA.at_.units
  have hR := hA.at_.resolve
  have hS := hA.at_.strBlock
  have hD := decayExtent_agree hA.at_
  have hVT := volTouch_agree hA.at_
  have hVA := volTouchAgg_agree hA.at_
  have hBF := bfTouch_agree hA.at_))

set_option hygiene false in
/-- The tactic of the expression-level transports: rebuild each case with
its constructor, the reads rewritten. -/
macro "agree_cases" : tactic => `(tactic| (
  all_goals first
    | apply_case_ctor Red
    | apply_case_ctor RedUB
    | apply_case_ctor RedStar
    | apply_case_ctor AtomicStep
    | apply_case_ctor AtomicUBSome
    | (dsimp only; simp only [← hT, ← hC, ← hE]; first
        | apply_case_ctor Red | apply_case_ctor RedUB | apply_case_ctor RedStar
        | apply_case_ctor AtomicStep | apply_case_ctor AtomicUBSome)
  all_goals (try simp only [hT, hC, hE, hP, hU, hR, hS, hD, hVT, hVA, hBF])
  all_goals first
    | assumption
    | exact fun ⟨r', m', h⟩ => ‹¬ ∃ _ _, _› ⟨r', m', hRed (NB.of_eq hN (by va_close)) h⟩
    | exact hFwd (NB.of_eq hN (by va_close)) ‹_›
    | exact ‹NB _ _ → _› (NB.of_eq hN (by va_close))))

set_option hygiene false in
/-- The `va_arg` cases: the slot read names a unit below `B` (`NB`). -/
macro "agree_va_reg" r:ident : tactic => `(tactic| (
  rcases ‹(VaCursor _ _ _ _ ∧ _ ∧ _) ∨ VaEnvArea _ _› with ⟨h1, h2, h3⟩ | h1
  · have hu := NB.slot hN (by va_close) h2
    apply $r
    all_goals (try simp only [hT, hE])
    all_goals first | assumption | exact .inl ⟨h1, h2, (hA.va _ hu _ _ _).2 h3⟩
  · apply $r
    all_goals (try simp only [hT, hE])
    all_goals first | assumption | exact .inr h1))

set_option hygiene false in
macro "agree_va_ovf" r:ident : tactic => `(tactic| (
  rcases ‹(Mem.vaSlots _ _ _ = _ ∧ _) ∨ VaEnvArea _ _› with ⟨h2, h3⟩ | h1
  · have hu := NB.slot hN (by va_close) h2
    apply $r
    all_goals (try simp only [hT, hE])
    all_goals first | assumption | exact .inl ⟨h2, (hA.va _ hu _ _ _).2 h3⟩
  · apply $r
    all_goals (try simp only [hT, hE])
    all_goals first | assumption | exact .inr h1))

set_option maxHeartbeats 8000000 in
/-- `Red` reads its link only at the activation's unit, and the
`va_arg` checks of the slots it reads (`CtxAgree`, `NB`). -/
theorem red_agree {L L' : Linked} {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B)
    {r : RExpr} {m : Mem} {r' : RExpr} {m' : Mem} (hN : NB B m) (h : Red ⟨L, a⟩ r m r' m') :
    Red ⟨L', a⟩ r m r' m' := by
  agree_setup
  have hRed : ∀ {r m r' m'}, NB B m → Red ⟨L, a⟩ r m r' m' → Red ⟨L, a⟩ r m r' m' := fun _ h => h
  have hFwd : ∀ {r m r' m'}, NB B m → Red ⟨L', a⟩ r m r' m' → Red ⟨L', a⟩ r m r' m' := fun _ h => h
  revert hN
  induction h <;> intro hN
  case vaArgReg => agree_va_reg Red.vaArgReg
  case vaArgOvf => agree_va_ovf Red.vaArgOvf
  case vaArgSse => agree_va_reg Red.vaArgSse
  case vaArgSseOvf => agree_va_ovf Red.vaArgSseOvf
  all_goals agree_cases

/-- `VaArgLoad` reads its link only for the target. -/
theorem vaArgLoad_agree {L L' : Linked} {a : Act} (hT : L'.target = L.target) (hE : L'.enums a.unit = L.enums a.unit) {m : Mem} {p : Ptr} {ty : QualType}
    {c : Chunk} {bq : BlockId} {oq : Nat} {m₂ : Mem} (h : VaArgLoad ⟨L, a⟩ m p ty c bq oq m₂) :
    VaArgLoad ⟨L', a⟩ m p ty c bq oq m₂ := by
  cases h with
  | reg h1 h2 h3 h4 h5 h6 =>
    exact .reg (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6
  | ovf h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact .ovf (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6 h7 h8 h9
  | sse h1 h2 h3 h4 h5 h6 =>
    exact .sse (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6
  | sseOvf h1 h2 h3 h4 h5 h6 =>
    exact .sseOvf (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6

/-- `VaArgRead` reads its link for the target and the type check of the
slot read (`CtxAgree.va`, a unit below `B`: `NB`): the reads at `L'`
have checks that imply those at `L`. -/
theorem vaArgRead_agree {L L' : Linked} {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B) {m : Mem} {p : Ptr}
    {ty : QualType} {Ck : Prop} (hN : NB B m) (h : VaArgRead ⟨L, a⟩ m p ty Ck) :
    ∃ Ck', VaArgRead ⟨L', a⟩ m p ty Ck' ∧ (Ck' → Ck) := by
  have hT := hA.at_.target
  have hE := hA.at_.enums
  cases h with
  | reg h1 h2 h3 h4 h5 h6 =>
    refine ⟨_, .reg (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6, ?_⟩
    rintro ⟨⟨ovf', bo, oo, u, t, sf, ⟨hg, hc, hs, hk⟩ | he'⟩, hsh⟩
    · exact ⟨⟨ovf', bo, oo, u, t, sf, .inl ⟨hg, hc, hs, (hA.va _ (NB.slot hN (by va_close) hs) _ _ _).1 hk⟩⟩, hsh⟩
    · exact ⟨⟨ovf', bo, oo, u, t, sf, .inr he'⟩, hsh⟩
  | ovf h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine ⟨_, .ovf (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6 h7 h8 h9, ?_⟩
    rintro ⟨⟨u, t, sf, hs, hk⟩ | he', hsh⟩
    · exact ⟨.inl ⟨u, t, sf, hs, (hA.va _ (NB.slot hN (by va_close) hs) _ _ _).1 hk⟩, hsh⟩
    · exact ⟨.inr he', hsh⟩
  | sse h1 h2 h3 h4 h5 h6 =>
    refine ⟨_, .sse (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6, ?_⟩
    rintro ⟨ovf', bo, oo, u, t, sg, ⟨hg, hc, hs, hk⟩ | he'⟩
    · exact ⟨ovf', bo, oo, u, t, sg, .inl ⟨hg, hc, hs, (hA.va _ (NB.slot hN (by va_close) hs) _ _ _).1 hk⟩⟩
    · exact ⟨ovf', bo, oo, u, t, sg, .inr he'⟩
  | sseOvf h1 h2 h3 h4 h5 h6 =>
    refine ⟨_, .sseOvf (by dsimp only; rw [hT]; exact h1) (by dsimp only; rw [hT, hE]; exact h2) h3 h4 h5 h6, ?_⟩
    rintro (⟨u, t, sg, hs, hk⟩ | he')
    · exact .inl ⟨u, t, sg, hs, (hA.va _ (NB.slot hN (by va_close) hs) _ _ _).1 hk⟩
    · exact .inr he'

set_option maxHeartbeats 8000000 in
theorem redUB_agree {L L' : Linked} {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B) {r : RExpr} {m : Mem}
    (hN : NB B m) (h : RedUB ⟨L, a⟩ r m) : RedUB ⟨L', a⟩ r m := by
  agree_setup
  have hRed : ∀ {r m r' m'}, NB B m → Red ⟨L', a⟩ r m r' m' → Red ⟨L, a⟩ r m r' m' :=
    fun hn h => red_agree hA.symm hn h
  have hFwd : ∀ {r m r' m'}, NB B m → Red ⟨L, a⟩ r m r' m' → Red ⟨L', a⟩ r m r' m' := fun hn h => red_agree hA hn h
  revert hN
  induction h <;> intro hN
  case volVaArg hr hl hb ht hs =>
    exact .volVaArg hr (vaArgLoad_agree hT hE hl) hb (by rw [hVT]; exact ht) (by dsimp only; rw [hT, hE]; exact hs)
  case vaArgBad hr hrd hnc hs =>
    obtain ⟨Ck', h', himp⟩ := vaArgRead_agree hA (NB.of_eq hN (Mem.RevealMore.va hr)) hrd
    exact .vaArgBad hr h' (fun hc => hnc (himp hc)) (by dsimp only; rw [hT, hE]; exact hs)
  all_goals agree_cases

set_option maxHeartbeats 8000000 in
theorem atomicStep_agree {L L' : Linked} {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B) {r : RExpr} {m : Mem}
    {acc : AtomicAcc} {r' : RExpr} {m' : Mem} (_hN : NB B m) (h : AtomicStep ⟨L, a⟩ r m acc r' m') :
    AtomicStep ⟨L', a⟩ r m acc r' m' := by
  agree_setup
  have hRed : ∀ {r m r' m'}, NB B m → Red ⟨L', a⟩ r m r' m' → Red ⟨L, a⟩ r m r' m' :=
    fun hn h => red_agree hA.symm hn h
  have hFwd : ∀ {r m r' m'}, NB B m → Red ⟨L, a⟩ r m r' m' → Red ⟨L', a⟩ r m r' m' := fun hn h => red_agree hA hn h
  cases h
  agree_cases

set_option maxHeartbeats 8000000 in
theorem atomicUBSome_agree {L L' : Linked} {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B) {r : RExpr} {m : Mem}
    (_hN : NB B m) (h : AtomicUBSome ⟨L, a⟩ r m) : AtomicUBSome ⟨L', a⟩ r m := by
  agree_setup
  have hRed : ∀ {r m r' m'}, NB B m → Red ⟨L', a⟩ r m r' m' → Red ⟨L, a⟩ r m r' m' :=
    fun hn h => red_agree hA.symm hn h
  have hFwd : ∀ {r m r' m'}, NB B m → Red ⟨L, a⟩ r m r' m' → Red ⟨L', a⟩ r m r' m' := fun hn h => red_agree hA hn h
  have hPick : ∀ {t cas p m₁}, AtomicPick ⟨L, a⟩ t cas p m m₁ →
      AtomicPick ⟨L', a⟩ t cas p m m₁ ∧ NB B m₁ := by
    intro t cas p m₁ hp
    obtain ⟨c, al, m₀, b, off, xs, hac, hpc, hsz, hmore, hres, hpk⟩ := hp
    refine ⟨⟨c, al, m₀, b, off, xs, ?_, hpc, hsz, hmore, hres, hpk⟩, NB.of_eq _hN ?_⟩
    · dsimp only at hac ⊢; rw [hT, hE]; exact hac
    · rw [hpk.va, hmore.va]
  have hIn : ∀ {n}, AtomicNodeIn L.target (L.enums a.unit) n → AtomicNodeIn L'.target (L'.enums a.unit) n := by
    intro n hn; rw [hT, hE]; exact hn
  have hNo : ∀ {r m₁}, NB B m₁ → (¬ ∃ acc r' m', AtomicStep ⟨L, a⟩ r m₁ acc r' m') →
      ¬ ∃ acc r' m', AtomicStep ⟨L', a⟩ r m₁ acc r' m' :=
    fun hn hno ⟨acc, r', m', h⟩ => hno ⟨acc, r', m', atomicStep_agree hA.symm hn h⟩
  cases h
  case pickedRMW =>
    have hp := (hPick ‹AtomicPick _ _ _ _ _ _›); exact .pickedRMW hp.1 (hIn ‹AtomicNodeIn _ _ _›) (hNo hp.2 ‹¬ ∃ _ _ _, _›)
  case pickedLoad =>
    have hp := (hPick ‹AtomicPick _ _ _ _ _ _›); exact .pickedLoad hp.1 (hIn ‹AtomicNodeIn _ _ _›) (hNo hp.2 ‹¬ ∃ _ _ _, _›)
  case pickedExchange =>
    have hp := (hPick ‹AtomicPick _ _ _ _ _ _›); exact .pickedExchange hp.1 (hIn ‹AtomicNodeIn _ _ _›) (hNo hp.2 ‹¬ ∃ _ _ _, _›)
  case pickedCas =>
    have hp := (hPick ‹AtomicPick _ _ _ _ _ _›); exact .pickedCas hp.1 (hIn ‹AtomicNodeIn _ _ _›) (hNo hp.2 ‹¬ ∃ _ _ _, _›)
  all_goals agree_cases

theorem redStar_agree {L L' : Linked} {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B) {r : RExpr} {m : Mem}
    {r' : RExpr} {m' : Mem} (hN : NB B m) (h : RedStar ⟨L, a⟩ r m r' m') : RedStar ⟨L', a⟩ r m r' m' := by
  induction h with
  | refl => exact .refl
  | step hp hr _ ih => exact .step hp (red_agree hA hN hr) (ih (NB.of_eq hN (Red.va hr)))

/-! ### The statement-level reads -/

section StepReads

variable {L L' : Linked}

theorem allocLocals_agree {a : Act} (hA : AgreeAt L L' a.unit) {m xs a' m' bs} (h : AllocLocals L a m xs a' m' bs) :
    AllocLocals L' a m xs a' m' bs ∧ a'.unit = a.unit := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons hx hn hc _ ih =>
    obtain ⟨ih, hu⟩ := ih hA
    refine ⟨?_, hu⟩
    have e1 := hA.target
    have e2 := hA.comps
    have e3 := hA.declTy
    simp only [← e1, ← e2, ← e3, ← hA.enums] at hn hc ih ⊢
    exact .cons hx hn hc ih

theorem enter_agree {a : Act} (hA : AgreeAt L L' a.unit) {m fs k a' m' k'} (h : Enter L a m fs k a' m' k') :
    Enter L' a m fs k a' m' k' ∧ a'.unit = a.unit := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | block hal _ ih =>
    obtain ⟨hal', hu₁⟩ := allocLocals_agree hA hal
    obtain ⟨ih, hu⟩ := ih (hu₁ ▸ hA)
    exact ⟨.block hal' ih, hu.trans hu₁⟩
  | _ _ ih =>
    obtain ⟨ih, hu⟩ := ih hA
    exact ⟨by constructor; exact ih, hu⟩

theorem bindParams_agree {a : Act} (hA : AgreeAt L L' a.unit) {m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) :
    BindParams L' a m ps vs a' m' bs := by
  induction h with
  | nil => exact .nil
  | _ =>
    rename_i ih
    have ih := ih hA
    apply_case_ctor BindParams <;> (try simp only [hA.target, hA.comps, hA.enums, hA.declTy]) <;> assumption

theorem toAbiRet_agree (hT : L'.target = L.target) {cs es m t v m' a} (h : ToAbiRet L cs es m t v m' a) :
    ToAbiRet L' cs es m t v m' a := by
  cases h <;> apply_case_ctor ToAbiRet <;> (try simp only [hT]) <;> assumption

theorem ofAbiRet_agree (hT : L'.target = L.target) {cs es m t a m' v} (h : OfAbiRet L cs es m t a m' v) :
    OfAbiRet L' cs es m t a m' v := by
  cases h <;> apply_case_ctor OfAbiRet <;> (try simp only [hT]) <;> assumption

theorem volStep_agree {a : Act} (hA : AgreeAt L L' a.unit) {r m ev r' m'} (h : VolStep L a r m ev r' m') :
    VolStep L' a r m ev r' m' := by
  cases h <;> apply_case_ctor VolStep <;> (try simp only [hA.target, hA.enums]) <;> assumption

theorem atomicVolStep_agree {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B) {r m ev r' m'} (hN : NB B m)
    (h : AtomicVolStep L a r m ev r' m') : AtomicVolStep L' a r m ev r' m' := by
  have hT := hA.at_.target
  cases h <;> apply_case_ctor AtomicVolStep <;> (try simp only [hT, hA.at_.enums]) <;>
    first | assumption | exact atomicStep_agree hA hN ‹_›

/-- `Step.atomicVolUB`'s volatile premise: a volatile-lvalue redex, or an
atomic access that hits a volatile bit, under either link. -/
theorem atomicVolHit_agree {a : Act} {B : Nat} (hA : CtxAgree L L' a.unit B) {r m} (hN : NB B m)
    (h : AtomicVolRedex r ∨ ∃ acc r'' m', AtomicStep ⟨L, a⟩ r m acc r'' m' ∧ acc.VolHit m) :
    AtomicVolRedex r ∨ ∃ acc r'' m', AtomicStep ⟨L', a⟩ r m acc r'' m' ∧ acc.VolHit m :=
  h.imp id fun ⟨acc, r'', m', hs, hv⟩ => ⟨acc, r'', m', atomicStep_agree hA hN hs, hv⟩

theorem pathSized_agree {a : Act} (hA : AgreeAt L L' a.unit) {fs} : PathSized L' a fs ↔ PathSized L a fs := by
  simp only [PathSized, hA.target, hA.comps, hA.enums]

theorem vlaSizeOk_agree {a : Act} (hA : AgreeAt L L' a.unit) {m t s} : VlaSizeOk L' a m t s ↔ VlaSizeOk L a m t s := by
  simp only [VlaSizeOk, hA.target, hA.units]

theorem vlaSizeKnown_agree {a : Act} (hA : AgreeAt L L' a.unit) {m t} : VlaSizeKnown L' a m t ↔ VlaSizeKnown L a m t := by
  simp only [VlaSizeKnown, hA.target, hA.units]

end StepReads

end VerifiedCC.Logic.Link
