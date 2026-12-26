/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallAsgL

/-!
# A call inside an otherwise pure expression, and `&&`/`||` over such operands

* Wrappers (`WFrame`, `Wrap`, `Wrap.plug`): the places of an operand of `&&`, `||`, `,` or
  a `?:` test, before and after its sequence point. A wrapper frame has the hole as its only
  kid, so every redex of `w.plug r` other than `r`'s own is a frame node, which has no step
  while its kid is not done (`Wrap.plug_inv`, `WFrame.red_fill`). A call returning inside
  settles the footprints of the `seqd` frames on its path (`PlugRet.seqd`), so after a call
  the wrapper is `w.settleCall` (`Wrap.plugRet_inv`).
* `OpReach`: an integer operand evaluated under any wrapper; `reach_andG`, `reach_orG`
  (C17 6.5.13p3-4, 6.5.14p3-4).

## Limits

Operands are integer-valued only: a pointer left operand (`p && ..`) is not covered.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### Wrappers -/

/-- The sequenced operators. -/
def SeqNode : ExprNode → Prop
  | .logAnd .. | .logOr .. | .comma .. | .cond .. => True
  | _ => False

/-- **A one-hole wrapper frame with no sibling left to evaluate**: the place of an operand of
`&&`, `||`, `,` or a `?:` test, before (`kid`) and after (`seqd`) the sequence point. -/
inductive WFrame
  | andL (a b : Ast.Expr) (ty : QualType)          -- .op (.logAnd a b) ty [·]
  | orL (a b : Ast.Expr) (ty : QualType)           -- .op (.logOr a b) ty [·]
  | commaL (a b : Ast.Expr) (ty : QualType)        -- .op (.comma a b) ty [·]
  | condL (c t e : Ast.Expr) (ty : QualType)       -- .op (.cond c t e) ty [·]
  | seqd (n : ExprNode) (ty : QualType) (fp : Footprint) (hn : SeqNode n)   -- .seqd n ty fp (·), n one of the four

/-- The frame with `r` in its hole. -/
def WFrame.fill : WFrame → RExpr → RExpr
  | .andL a b ty, r => .op (.logAnd a b) ty [r]
  | .orL a b ty, r => .op (.logOr a b) ty [r]
  | .commaL a b ty, r => .op (.comma a b) ty [r]
  | .condL c t e ty, r => .op (.cond c t e) ty [r]
  | .seqd n ty fp _, r => .seqd n ty fp r

/-- The frame after a call returned through it (`PlugRet.seqd`). -/
def WFrame.settleCall : WFrame → WFrame
  | .seqd n ty fp hn => .seqd n ty fp.settleCall hn
  | f => f

abbrev Wrap := List WFrame                          -- innermost first

/-- The wrapper with `r` in its hole. -/
def Wrap.plug : Wrap → RExpr → RExpr
  | [], r => r
  | f :: w, r => Wrap.plug w (f.fill r)

/-- The wrapper after a call returned through it. -/
def Wrap.settleCall (w : Wrap) : Wrap := w.map WFrame.settleCall

@[simp] theorem Wrap.plug_nil (r : RExpr) : Wrap.plug [] r = r := rfl
@[simp] theorem Wrap.plug_cons (f : WFrame) (w : Wrap) (r : RExpr) : Wrap.plug (f :: w) r = w.plug (f.fill r) := rfl

theorem Footprint.settleCall_idem (fp : Footprint) : fp.settleCall.settleCall = fp.settleCall := by
  simp [Footprint.settleCall, List.map_map, Function.comp_def]

theorem WFrame.settleCall_idem (f : WFrame) : f.settleCall.settleCall = f.settleCall := by
  cases f <;> simp [WFrame.settleCall, Footprint.settleCall_idem]

theorem Wrap.settleCall_idem (w : Wrap) : w.settleCall.settleCall = w.settleCall := by
  simp [Wrap.settleCall, List.map_map, Function.comp_def, WFrame.settleCall_idem]

@[simp] theorem Wrap.settleCall_cons (f : WFrame) (w : Wrap) :
    Wrap.settleCall (f :: w) = f.settleCall :: w.settleCall := rfl

@[simp] theorem Wrap.settleCall_nil : Wrap.settleCall [] = [] := rfl

/-- Not a pending store. -/
def NotPend (r : RExpr) : Prop := ∀ st e, r ≠ .pend st e

theorem WFrame.fill_done (f : WFrame) (r : RExpr) : (f.fill r).done = none := by
  cases f <;> rfl

theorem WFrame.fill_notPend (f : WFrame) (r : RExpr) : NotPend (f.fill r) := by
  cases f <;> simp [WFrame.fill, NotPend]

theorem Wrap.plug_done : ∀ (w : Wrap) {r : RExpr}, r.done = none → (w.plug r).done = none
  | [], _, h => h
  | f :: w, _, _ => Wrap.plug_done w (f.fill_done _)

theorem Wrap.plug_notPend : ∀ (w : Wrap) {r : RExpr}, NotPend r → NotPend (w.plug r)
  | [], _, h => h
  | f :: w, _, _ => Wrap.plug_notPend w (f.fill_notPend _)

theorem Wrap.plug_rmwOpen : ∀ (w : Wrap) {r : RExpr}, r.rmwOpen = false → (w.plug r).rmwOpen = false
  | [], _, h => h
  | f :: w, r, h => Wrap.plug_rmwOpen w (by cases f <;> simp [WFrame.fill, RExpr.rmwOpen, heldRead, rmwOpenList, h])

/-! ### Positions through a wrapper -/

theorem WFrame.plug_inv {f : WFrame} {r r₀ x r' : RExpr} (h : Plug (f.fill r) r₀ x r') :
    (r₀ = f.fill r ∧ r' = x) ∨ ∃ r'', Plug r r₀ x r'' ∧ r' = f.fill r'' := by
  cases f with
  | seqd => exact plug_seqd_inv h
  | _ => exact plug_single h

theorem WFrame.plugRet_inv {f : WFrame} {r r₀ x r' : RExpr} (h : PlugRet (f.fill r) r₀ x r') :
    (r₀ = f.fill r ∧ r' = x) ∨ ∃ r'', PlugRet r r₀ x r'' ∧ r' = f.settleCall.fill r'' := by
  cases f with
  | seqd => exact plugRet_seqd_inv h
  | _ => exact plugRet_single_eq h

theorem WFrame.plug_lift (f : WFrame) {r r₀ x r'' : RExpr} (h : Plug r r₀ x r'') :
    Plug (f.fill r) r₀ x (f.fill r'') := by
  cases f with
  | seqd => exact .seqd h
  | _ => exact .kid (i := 0) rfl h

theorem WFrame.plugRet_lift (f : WFrame) {r r₀ x r'' : RExpr} (h : PlugRet r r₀ x r'') :
    PlugRet (f.fill r) r₀ x (f.settleCall.fill r'') := by
  cases f with
  | seqd => exact .seqd h
  | _ => exact .kid (i := 0) rfl h

theorem Wrap.plug_lift : ∀ (w : Wrap) {r r₀ x r'' : RExpr}, Plug r r₀ x r'' → Plug (w.plug r) r₀ x (w.plug r'')
  | [], _, _, _, _, h => h
  | f :: w, _, _, _, _, h => Wrap.plug_lift w (f.plug_lift h)

theorem Wrap.plugRet_lift : ∀ (w : Wrap) {r r₀ x r'' : RExpr}, PlugRet r r₀ x r'' →
    PlugRet (w.plug r) r₀ x (w.settleCall.plug r'')
  | [], _, _, _, _, h => h
  | f :: w, _, _, _, _, h => Wrap.plugRet_lift w (f.plugRet_lift h)

/-- **The positions of `w.plug r`**: a frame node over a kid that is not done, or a
position of `r`. -/
theorem Wrap.plug_inv : ∀ (w : Wrap) {r r₀ x r' : RExpr}, r.done = none → NotPend r →
    Plug (w.plug r) r₀ x r' →
    (∃ (f : WFrame) (k : RExpr), r₀ = f.fill k ∧ k.done = none ∧ NotPend k) ∨ ∃ r'', Plug r r₀ x r'' ∧ r' = w.plug r''
  | [], _, _, _, _, _, _, h => .inr ⟨_, h, rfl⟩
  | f :: w, r, r₀, x, r', hd, hn, h => by
    rcases Wrap.plug_inv w (f.fill_done r) (f.fill_notPend r) h with hfr | ⟨r'', hp, rfl⟩
    · exact .inl hfr
    · rcases f.plug_inv hp with ⟨rfl, rfl⟩ | ⟨r₁, hp₁, rfl⟩
      · exact .inl ⟨f, r, rfl, hd, hn⟩
      · exact .inr ⟨r₁, hp₁, rfl⟩

theorem Wrap.plugRet_inv : ∀ (w : Wrap) {r r₀ x r' : RExpr}, r.done = none → NotPend r →
    PlugRet (w.plug r) r₀ x r' →
    (∃ (f : WFrame) (k : RExpr), r₀ = f.fill k ∧ k.done = none ∧ NotPend k) ∨ ∃ r'', PlugRet r r₀ x r'' ∧ r' = w.settleCall.plug r''
  | [], _, _, _, _, _, _, h => .inr ⟨_, h, rfl⟩
  | f :: w, r, r₀, x, r', hd, hn, h => by
    rcases Wrap.plugRet_inv w (f.fill_done r) (f.fill_notPend r) h with hfr | ⟨r'', hp, rfl⟩
    · exact .inl hfr
    · rcases f.plugRet_inv hp with ⟨rfl, rfl⟩ | ⟨r₁, hp₁, rfl⟩
      · exact .inl ⟨f, r, rfl, hd, hn⟩
      · exact .inr ⟨r₁, hp₁, rfl⟩

/-- A frame node over a kid that is not done has no step. -/
theorem WFrame.red_fill {X : Ctx} {f : WFrame} {k x : RExpr} {m m' : Mem} (hd : k.done = none) (hn : NotPend k)
    (h : Red X (f.fill k) m x m') : False := by
  cases f <;> simp only [WFrame.fill] at h <;> cases h <;>
    first
    | (simp_all [RExpr.done]; done)
    | (rename_i hi; exact hn _ _ (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm)
    | (exact hn _ _ rfl)
    | skip

/-- A frame node over a kid that is not done is inert. -/
theorem WFrame.inert_fill {L : Linked} {a : Act} {m : Mem} {f : WFrame} {k : RExpr} (hd : k.done = none) :
    Inert L a m (f.fill k) := by
  have hsl : ¬ RedInSlice L.target (L.enums a.unit) (f.fill k) := by
    cases f <;> simp [RedInSlice, WFrame.fill, hd]
  exact {
    notBuiltin := by cases f <;> rfl
    notCall := by intros; cases f <;> simp [WFrame.fill]
    notVol := by intro _ _ _ _ hv; cases f <;> cases hv
    notVolRedex := by cases f <;> simp [VolRedex, WFrame.fill]
    notAtomic := by intro _ _ _ _ _ h; cases f <;> cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases f <;> cases h
    notAtomicRedex := by cases f <;> simp [AtomicRedex, AtomicNodeIn, WFrame.fill]
    notAtomicUBSome := by intro _ _ h; cases f <;> cases h
    notAgg := by intro _ _ _ he; cases f <;> simp [WFrame.fill] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he <;> simp [AggNodeIn]
    notStmtExpr := by intros; cases f <;> simp [WFrame.fill]
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases f <;> cases h
    notVolRMWRedex := by cases f <;> simp [VolRMWRedex, WFrame.fill]
    notUB := by
      intro hu
      cases f <;> simp only [WFrame.fill] at hu hsl <;> cases hu <;>
        first
        | exact hsl ‹_›
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [accessed, NullptrRedex]
    slice := fun hs => (hsl hs).elim }

/-- No conflict is added by a wrapper: its frame nodes have one kid. -/
theorem Wrap.not_conflict (w : Wrap) {r : RExpr} (hd : r.done = none) (hn : NotPend r) (h : ¬ ExprConflict r) :
    ¬ ExprConflict (w.plug r) := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  rcases w.plug_inv hd hn hp with ⟨f, k, he, -, -⟩ | ⟨r'', hp', -⟩
  · obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
    have hk : kids = [k] := by cases f <;> simp [WFrame.fill] at he <;> exact he.2.2
    subst hk
    rw [List.getElem?_eq_some_iff] at hi hj
    obtain ⟨hi, -⟩ := hi; obtain ⟨hj, -⟩ := hj
    simp at hi hj; omega
  · exact h ⟨n, ty, kids, _, _, hp', hc⟩

/-- The redexes of `w.plug r`: the frame nodes are inert. -/
theorem Wrap.redexes {L : Linked} {a : Act} {m : Mem} (w : Wrap) {r : RExpr} (hd : r.done = none) (hn : NotPend r)
    (h : Redexes L a m r) : Redexes L a m (w.plug r) where
  plug r₀ x r' hp := by
    rcases w.plug_inv hd hn hp with ⟨f, k, rfl, hk, -⟩ | ⟨r'', hp', -⟩
    · exact .inl (WFrame.inert_fill hk)
    · exact h.plug _ _ _ hp'
  plugRet r₀ x r' hp := by
    rcases w.plugRet_inv hd hn hp with ⟨f, k, rfl, hk, -⟩ | ⟨r'', hp', -⟩
    · exact .inl (WFrame.inert_fill hk)
    · exact h.plugRet _ _ _ hp'

/-- The inert positions of `w.plug r`. -/
theorem Wrap.inert {L : Linked} {a : Act} {m : Mem} (w : Wrap) {r : RExpr} (hd : r.done = none) (hn : NotPend r)
    (h : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀) : ∀ r₀ x r', Plug (w.plug r) r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  rcases w.plug_inv hd hn hp with ⟨f, k, rfl, hk, -⟩ | ⟨r'', hp', -⟩
  · exact WFrame.inert_fill hk
  · exact h _ _ _ hp'

theorem Wrap.inertRet {L : Linked} {a : Act} {m : Mem} (w : Wrap) {r : RExpr} (hd : r.done = none) (hn : NotPend r)
    (h : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀) :
    ∀ r₀ x r', PlugRet (w.plug r) r₀ x r' → Inert L a m r₀ := by
  intro r₀ x r' hp
  rcases w.plugRet_inv hd hn hp with ⟨f, k, rfl, hk, -⟩ | ⟨r'', hp', -⟩
  · exact WFrame.inert_fill hk
  · exact h _ _ _ hp'

/-- A step of `w.plug r` is a step of `r`. -/
theorem Wrap.red_inv {X : Ctx} {m m' : Mem} (w : Wrap) {r r₀ x r' : RExpr} (hd : r.done = none) (hn : NotPend r)
    (hp : Plug (w.plug r) r₀ x r') (hr : Red X r₀ m x m') : ∃ r'', Plug r r₀ x r'' ∧ r' = w.plug r'' := by
  rcases w.plug_inv hd hn hp with ⟨f, k, rfl, hk, hkn⟩ | h
  · exact (WFrame.red_fill hk hkn hr).elim
  · exact h

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {log : List Event}

/-- **The ordinary steps of `w.plug r`**, every redex of `r` inert: those of `r`, under
the wrapper. -/
theorem reach_wsteps {w : Wrap} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hc : NotAsm c) (hd : r.done = none) (hn : NotPend r)
    (hin : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀) (hinR : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀)
    (hnc : ¬ ExprConflict r) (hex : ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m')
    (hI : I (.expr (w.plug r) c k a stk m, log))
    (hk : ∀ r₀ x r' m', Plug r r₀ x r' → Red ⟨L, a⟩ r₀ m x m' →
      Reach (openLTS L E) I W Q (.expr (w.plug r') c k a stk m', log)) :
    Reach (openLTS L E) I W Q (.expr (w.plug r) c k a stk m, log) := by
  have hd' := w.plug_done hd
  have hnc' := w.not_conflict hd hn hnc
  obtain ⟨r₀, x, r', m', hp, hb, hr⟩ := hex
  refine reach_silent hI (step_of_red hnc' hb (w.plug_lift hp) hr)
    (fun l s hs => (step_inert (w.inert hd hn hin) (w.inertRet hd hn hinR) hnc' hd' hc hs).1) fun s hs => ?_
  obtain ⟨-, r₀, x, r', m', hp, hr, rfl⟩ := step_inert (w.inert hd hn hin) (w.inertRet hd hn hinR) hnc' hd' hc hs
  obtain ⟨r'', hp', rfl⟩ := w.red_inv hd hn hp hr
  exact hk _ _ _ _ hp' hr
end

/-! ### The steps of `&&` and `||` -/

section
variable {X : Ctx} {m m' : Mem} {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos} {x : RExpr}

theorem red_logAnd_src (h : Red X (.src (.mk (.logAnd A B) ty cat l)) m x m') :
    x = .op (.logAnd A B) ty [.src A] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_logOr_src (h : Red X (.src (.mk (.logOr A B) ty cat l)) m x m') :
    x = .op (.logOr A B) ty [.src A] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_logAnd_val {z : Int} {fp : Footprint} (h : Red X (.op (.logAnd A B) ty [.val (.int z) fp]) m x m') :
    x = (if z != 0 then .seqd (.logAnd A B) ty fp.settle (.src B) else .val (.int 0) fp.settle) ∧ m' = m := by
  cases h with
  | logAndL ht => simp [truth] at ht; subst ht; exact ⟨rfl, rfl⟩
  | pendLift _ hi => exact absurd (List.mem_singleton.mp (List.mem_of_getElem? hi)) (by simp)
  | _ => simp_all [vmStride, storeLhs, compoundLhs]

theorem red_logOr_val {z : Int} {fp : Footprint} (h : Red X (.op (.logOr A B) ty [.val (.int z) fp]) m x m') :
    x = (if z != 0 then .val (.int 1) fp.settle else .seqd (.logOr A B) ty fp.settle (.src B)) ∧ m' = m := by
  cases h with
  | logOrL ht => simp [truth] at ht; subst ht; exact ⟨rfl, rfl⟩
  | pendLift _ hi => exact absurd (List.mem_singleton.mp (List.mem_of_getElem? hi)) (by simp)
  | _ => simp_all [vmStride, storeLhs, compoundLhs]

theorem red_logR {n : ExprNode} {fp fp' : Footprint} {y : Int} (hn : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (h : Red X (.seqd n ty fp (.val (.int y) fp')) m x m') :
    x = .val (.int (if y != 0 then 1 else 0)) (fp ++ fp') ∧ m' = m := by
  cases h with
  | logR _ ht => simp [truth] at ht; subst ht; exact ⟨rfl, rfl⟩
  | valR hn' => rcases hn with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hn' with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | _ => rcases hn with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
end

section
variable {L : Linked} {a : Act} {m : Mem} {A B : Ast.Expr} {ty : QualType}

/-- A node with a step in every memory, of no other kind, is inert. -/
theorem inert_logOp {n : ExprNode} {k : RExpr} (hn : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (hex : ∀ m₁, ∃ r' m', Red ⟨L, a⟩ (.op n ty [k]) m₁ r' m') (hk : ∀ st r, k ≠ .pend st r) :
    Inert L a m (.op n ty [k]) := by
  rcases hn with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩ <;> exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | exact ‹¬ ∃ _ _, _› (hex _)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [accessed, vaAccessed]
    slice := fun _ => hex _ }

theorem inert_logSeqd {n : ExprNode} {fp : Footprint} {k : RExpr}
    (hn : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (hex : ∀ m₁, ∃ r' m', Red ⟨L, a⟩ (.seqd n ty fp k) m₁ r' m') :
    Inert L a m (.seqd n ty fp k) := by
  rcases hn with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩ <;> exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | exact ‹¬ ∃ _ _, _› (hex _)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [accessed, vaAccessed]
    slice := fun _ => hex _ }
end

end VerifiedCC.Logic.VCG
