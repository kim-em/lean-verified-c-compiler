/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Rel

/-!
# Flat states that agree on the live temporaries step alike

docs/design/SSA.md, section 5.4. The selected entry block zeroes only the
temporaries live at the start of the entry block (`entryTemps`), while
the flat `Cfg` semantics starts an activation with every temporary zero.
The registers of the other temporaries hold anything until the code
writes them, so the selection proof relates a machine state to a flat
state that agrees with the flat semantics' own state on every
activation's **live** temporaries (`SEq`), not to that state itself.

`SEq s₁ s₂`: the two states are equal but for their activations'
temporaries, which agree on the temporaries live at each activation's
point: a running activation's at the rest of its block
(`liveAt`: `Cfg.liveBefore` over `Cfg.liveIn`, a post-fixpoint of the
liveness equations, `Cfg.liveIn_fix`), a suspended one's after its call,
other than the call's destination (`liveAfter`, which the return
writes). `SEq` is an equivalence, and a simulation in both directions
(`step_sim`): an instruction reads only its uses, which are live before
it; an edge passes arguments read by its terminator and lands at a
block whose live-in set the post-fixpoint covers; a return delivers the
same value to both callers. So states related by `SEq` have the same
steps, with the same events, to related states, and go wrong together.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.IR.Cfg (FAct exprVars calleeVars instrUses instrDef setDst resolveCallee)

/-! ### Temporaries as pairs -/

/-- A temporary as an index and a type, as selection's sets hold them. -/
def tk (v : ATemp) : Nat × Sty := (v.2.idx, v.1)

theorem exprVars_temps : ∀ {t : Sty} (e : Expr t), e.temps = (exprVars e).map tk
  | _, .temp _ => rfl
  | _, .const _ | _, .sym _ | _, .slot _ | _, .null | _, .fconst _ => rfl
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => by
      simp only [Expr.temps, exprVars, List.map_append, exprVars_temps a, exprVars_temps b]
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => by
      simp only [Expr.temps, exprVars, exprVars_temps a]

/-- Agreement on a set of live temporaries. -/
def LAgree (S : List ATemp) (e₁ e₂ : FTemps) : Prop := ∀ v ∈ S, e₁ v.1 v.2.idx = e₂ v.1 v.2.idx

theorem LAgree.symm {S : List ATemp} {e₁ e₂ : FTemps} (h : LAgree S e₁ e₂) : LAgree S e₂ e₁ :=
  fun v hv => (h v hv).symm

theorem LAgree.trans {S : List ATemp} {e₁ e₂ e₃ : FTemps} (h₁ : LAgree S e₁ e₂) (h₂ : LAgree S e₂ e₃) :
    LAgree S e₁ e₃ := fun v hv => (h₁ v hv).trans (h₂ v hv)

theorem LAgree.mono {S S' : List ATemp} {e₁ e₂ : FTemps} (h : LAgree S e₁ e₂) (hs : ∀ v ∈ S', v ∈ S) :
    LAgree S' e₁ e₂ := fun v hv => h v (hs v hv)

theorem LAgree.agree {S : List ATemp} {e₁ e₂ : FTemps} (h : LAgree S e₁ e₂) : Agree (S.map tk) e₁ e₂ := by
  intro i t hi
  obtain ⟨v, hv, he⟩ := List.mem_map.mp hi
  simp only [tk, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact h v hv

theorem LAgree.set {S : List ATemp} {e₁ e₂ : FTemps} (h : LAgree S e₁ e₂) {t : Sty} (x : Temp t)
    (v : BitVec t.width) : LAgree S (e₁.set x v) (e₂.set x v) := by
  intro u hu
  simp only [FTemps.set]
  split
  · rfl
  · exact h u hu

theorem LAgree.set_self {S : List ATemp} {e₁ e₂ : FTemps} (h : LAgree S e₁ e₂) {t : Sty} (x : Temp t)
    (v : BitVec t.width) : LAgree (⟨t, x⟩ :: S) (e₁.set x v) (e₂.set x v) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · simp [FTemps.set]
  · exact h.set x v u hu

/-! ### Evaluation reads only the uses -/

section Congr

variable {FL : FlatLayout}

theorem eval_live {fa : FAct} {e₂ : FTemps} {S : List ATemp} (hA : LAgree S fa.temps e₂) {t : Sty} {e : Expr t}
    (hS : ∀ v ∈ exprVars e, v ∈ S) : ({ fa with temps := e₂ } : FAct).eval FL e = fa.eval FL e :=
  eval_congr hA.agree (fun p hp => by
    rw [exprVars_temps] at hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map_of_mem (hS v hv))

theorem evalList_live {fa : FAct} {e₂ : FTemps} {S : List ATemp} (hA : LAgree S fa.temps e₂) {es : List AExpr}
    (hS : ∀ v ∈ es.flatMap (fun a => exprVars a.2), v ∈ S) :
    ({ fa with temps := e₂ } : FAct).evalList FL es = fa.evalList FL es :=
  evalList_congr hA.agree (fun p hp => by
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    rw [exprVars_temps] at hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map_of_mem (hS v (List.mem_flatMap.mpr ⟨a, ha, hv⟩)))

theorem resolve_live {gs : List Cfg.Unit} {fa : FAct} {e₂ : FTemps} {S : List ATemp} (hA : LAgree S fa.temps e₂)
    {f : Callee} (hS : ∀ v ∈ calleeVars f, v ∈ S) :
    resolveCallee gs FL { fa with temps := e₂ } f = resolveCallee gs FL fa f := by
  cases f with
  | direct => rfl
  | indirect p => simp only [resolveCallee, eval_live hA (e := p) hS]

/-- The flat step of an instruction other than a call reads only its
uses: from temporaries that agree on a set holding the uses, it gives
the same memory and temporaries that agree on the set and the
destination. -/
theorem instr_live {fa : FAct} {e₂ : FTemps} {S : List ATemp} (hA : LAgree S fa.temps e₂) {i : IR.Instr}
    (hS : ∀ v ∈ instrUses i, v ∈ S) {R W : Nat → Bool} {m m' : FMem} {temps : FTemps}
    (h : fa.instr FL R W m i = some (temps, m')) :
    ∃ temps', ({ fa with temps := e₂ } : FAct).instr FL R W m i = some (temps', m') ∧
      LAgree ((instrDef i).toList ++ S) temps temps' := by
  have ev : ∀ {t : Sty} (e : Expr t), (∀ v ∈ exprVars e, v ∈ instrUses i) →
      ({ fa with temps := e₂ } : FAct).eval FL e = fa.eval FL e :=
    fun e he => eval_live hA fun v hv => hS v (he v hv)
  cases i with
  | set x e =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨e₂.set x v, ?_, hA.set_self x v⟩
    simp only [FAct.instr, ev e (fun u hu => by simpa [instrUses] using hu), hv]; rfl
  | load x p al =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, bs, hb, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev p (fun u hu => by simpa [instrUses] using hu), hv,
      Option.bind_eq_bind, Option.bind_some, hb]; rfl
  | store p e al =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, xv, hx, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [FAct.instr, ev p (fun u hu => by simp [instrUses, hu]), ev e (fun u hu => by simp [instrUses, hu]),
      hv, hx, Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | init p e al =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, xv, hx, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [FAct.instr, ev p (fun u hu => by simp [instrUses, hu]), ev e (fun u hu => by simp [instrUses, hu]),
      hv, hx, Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | ptrAdd x p n sc _ =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, c, hc, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev p (fun u hu => by simp [instrUses, hu]), ev n (fun u hu => by simp [instrUses, hu]),
      hv, hc, Option.bind_eq_bind, Option.bind_some]; rfl
  | ptrCmp x op p q =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, w, hw, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev p (fun u hu => by simp [instrUses, hu]), ev q (fun u hu => by simp [instrUses, hu]),
      hv, hw, Option.bind_eq_bind, Option.bind_some]; rfl
  | ptrDiff x p q sc =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨v, hv, w, hw, h⟩ := h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i h0
      refine ⟨_, ?_, hA.set_self x _⟩
      simp only [FAct.instr, ev p (fun u hu => by simp [instrUses, hu]), ev q (fun u hu => by simp [instrUses, hu]),
        hv, hw, Option.bind_eq_bind, Option.bind_some, h0, ↓reduceIte]; rfl
  | ptrToInt x p =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev p (fun u hu => by simpa [instrUses] using hu), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | intToPtr x e =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev e (fun u hu => by simpa [instrUses] using hu), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | ptrTruth x p =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev p (fun u hu => by simpa [instrUses] using hu), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | copy d s n =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, w, hw, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [FAct.instr, ev d (fun u hu => by simp [instrUses, hu]), ev s (fun u hu => by simp [instrUses, hu]),
      hv, hw, Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | call => simp [FAct.instr] at h
  | farith x op p q =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, w, hw, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev p (fun u hu => by simp [instrUses, hu]), ev q (fun u hu => by simp [instrUses, hu]),
      hv, hw, Option.bind_eq_bind, Option.bind_some]; rfl
  | fconv x p =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set_self x _⟩
    simp only [FAct.instr, ev p (fun u hu => by simpa [instrUses] using hu), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl

/-- `setAll` of the same values onto temporaries that agree on `S`: they
agree on `S` and the parameters. -/
theorem setAll_live {S : List ATemp} :
    ∀ {e₁ e₂ : FTemps} {ps : List ATemp} {vs : List FVal} {e₁' : FTemps}, LAgree S e₁ e₂ →
      e₁.setAll ps vs = some e₁' → ∃ e₂', e₂.setAll ps vs = some e₂' ∧ LAgree (ps ++ S) e₁' e₂'
  | _, _, [], [], _, hA, h => by
      simp only [FTemps.setAll, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hA⟩
  | _, _, [], _ :: _, _, _, h => by simp [FTemps.setAll] at h
  | _, _, _ :: _, [], _, _, h => by simp [FTemps.setAll] at h
  | e₁, e₂, ⟨t, x⟩ :: ps, ⟨t', v⟩ :: vs, e₁', hA, h => by
      simp only [FTemps.setAll] at h ⊢
      split at h
      · rename_i ht
        subst ht
        obtain ⟨e₂', h₂, hA'⟩ := setAll_live (hA.set_self x v) h
        refine ⟨e₂', by simpa using h₂, fun u hu => hA' u ?_⟩
        simp only [List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with (hu | hu) | hu
        · exact .inr (.inl hu)
        · exact .inl hu
        · exact .inr (.inr hu)
      · cases h

theorem setDst_live {S : List ATemp} {e₁ e₂ : FTemps} (hA : LAgree S e₁ e₂) {d : Option ATemp}
    {r : Option FVal} {e₁' : FTemps} (h : setDst e₁ d r = some e₁') :
    ∃ e₂', setDst e₂ d r = some e₂' ∧ LAgree (d.toList ++ S) e₁' e₂' := by
  rcases d with _ | ⟨t, x⟩
  · simp only [setDst, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hA⟩
  · rcases r with _ | ⟨t', v⟩
    · simp [setDst] at h
    · simp only [setDst] at h ⊢
      split at h
      · rename_i ht; subst ht
        simp only [Option.some.injEq] at h; subst h
        exact ⟨_, by simp, hA.set_self x v⟩
      · cases h

theorem setDst_isSome (e₁ e₂ : FTemps) (d : Option ATemp) (r : Option FVal) :
    (setDst e₁ d r).isSome = (setDst e₂ d r).isSome := by
  rcases d with _ | ⟨t, x⟩
  · rfl
  · rcases r with _ | ⟨t', v⟩
    · rfl
    · simp only [setDst]; split <;> rfl

end Congr

/-! ### The relation -/

/-- The temporaries live at a point of `f`: before the rest `body` of a
block and its terminator. -/
def liveAt (f : Cfg.Func) (body : List Cfg.Inst) (term : Cfg.Term) : List ATemp :=
  Cfg.liveBefore f (Cfg.liveIn f) body term

/-- The temporaries live after a call, other than its destination: what
a suspended activation must keep until the return writes `dst`. -/
def liveAfter (f : Cfg.Func) (dst : Option ATemp) (body : List Cfg.Inst) (term : Cfg.Term) : List ATemp :=
  (liveAt f body term).filter fun v => decide (v ∉ dst.toList)

/-- Two flat activations equal but for their temporaries, which agree on
`S`. -/
def ActEq (S : List ATemp) (a a' : FAct) : Prop := ∃ t, a' = { a with temps := t } ∧ LAgree S a.temps t

inductive FrEq : Cfg.FFrame → Cfg.FFrame → Prop
  | internal {a a' : FAct} {dst : Option ATemp} {rest : List Cfg.Inst} {term : Cfg.Term} :
      ActEq (liveAfter a.fn dst rest term) a a' → FrEq (.internal a dst rest term) (.internal a' dst rest term)
  | pending {a a' : FAct} {dst : Option ATemp} {ret : Option Sty} {f : String} {rest : List Cfg.Inst}
      {term : Cfg.Term} :
      ActEq (liveAfter a.fn dst rest term) a a' → FrEq (.pending a dst ret f rest term) (.pending a' dst ret f rest term)

/-- Related call stacks: frame by frame. -/
inductive StkEq : List Cfg.FFrame → List Cfg.FFrame → Prop
  | nil : StkEq [] []
  | cons {fr fr' : Cfg.FFrame} {stk stk' : List Cfg.FFrame} : FrEq fr fr' → StkEq stk stk' → StkEq (fr :: stk) (fr' :: stk')

/-- Flat states equal but for their activations' temporaries, which agree
on each activation's live temporaries. -/
inductive SEq : Cfg.FState → Cfg.FState → Prop
  | run {a a' : FAct} {body : List Cfg.Inst} {term : Cfg.Term} {stk stk' : List Cfg.FFrame} {m : FMem} :
      ActEq (liveAt a.fn body term) a a' → StkEq stk stk' → SEq (.run a body term stk m) (.run a' body term stk' m)
  | wait {stk stk' : List Cfg.FFrame} {m : FMem} {sp : Nat} {h : Flat.Heap} :
      StkEq stk stk' → SEq (.wait stk m sp h) (.wait stk' m sp h)
  | fault : SEq .fault .fault
  | wrong : SEq .wrong .wrong
  | envWrong : SEq .envWrong .envWrong
  | halted : SEq .halted .halted
  | trapped : SEq .trapped .trapped

theorem ActEq.refl (S : List ATemp) (a : FAct) : ActEq S a a := ⟨a.temps, rfl, fun _ _ => rfl⟩

theorem ActEq.symm {S : List ATemp} {a a' : FAct} (h : ActEq S a a') : ActEq S a' a := by
  obtain ⟨t, rfl, hA⟩ := h
  exact ⟨a.temps, rfl, hA.symm⟩

theorem ActEq.trans {S : List ATemp} {a a' a'' : FAct} (h₁ : ActEq S a a') (h₂ : ActEq S a' a'') : ActEq S a a'' := by
  obtain ⟨t, rfl, hA⟩ := h₁
  obtain ⟨t', rfl, hA'⟩ := h₂
  exact ⟨t', rfl, hA.trans hA'⟩

theorem ActEq.fn {S : List ATemp} {a a' : FAct} (h : ActEq S a a') : a'.fn = a.fn := by
  obtain ⟨t, rfl, -⟩ := h; rfl

theorem ActEq.mono {S S' : List ATemp} {a a' : FAct} (h : ActEq S a a') (hs : ∀ v ∈ S', v ∈ S) : ActEq S' a a' := by
  obtain ⟨t, rfl, hA⟩ := h; exact ⟨t, rfl, hA.mono hs⟩

theorem FrEq.refl : ∀ fr : Cfg.FFrame, FrEq fr fr
  | .internal a .. => .internal (.refl _ a)
  | .pending a .. => .pending (.refl _ a)

theorem FrEq.symm {fr fr' : Cfg.FFrame} (h : FrEq fr fr') : FrEq fr' fr := by
  cases h with
  | internal h => exact .internal (h.fn ▸ h.symm)
  | pending h => exact .pending (h.fn ▸ h.symm)

theorem FrEq.trans {fr fr' fr'' : Cfg.FFrame} (h₁ : FrEq fr fr') (h₂ : FrEq fr' fr'') : FrEq fr fr'' := by
  cases h₁ with
  | internal h => cases h₂ with | internal h' => exact .internal (h.trans (h.fn ▸ h'))
  | pending h => cases h₂ with | pending h' => exact .pending (h.trans (h.fn ▸ h'))

theorem StkEq.refl : ∀ stk : List Cfg.FFrame, StkEq stk stk
  | [] => .nil
  | fr :: stk => .cons (.refl fr) (StkEq.refl stk)

theorem StkEq.symm : ∀ {stk stk' : List Cfg.FFrame}, StkEq stk stk' → StkEq stk' stk
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.symm (StkEq.symm hs)

theorem StkEq.trans : ∀ {stk stk' stk'' : List Cfg.FFrame}, StkEq stk stk' → StkEq stk' stk'' → StkEq stk stk''
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (h.trans h') (StkEq.trans hs hs')

theorem SEq.refl : ∀ s : Cfg.FState, SEq s s
  | .run a .. => .run (.refl _ a) (.refl _)
  | .wait .. => .wait (.refl _)
  | .fault => .fault
  | .wrong => .wrong
  | .envWrong => .envWrong
  | .halted => .halted
  | .trapped => .trapped

theorem SEq.symm {s s' : Cfg.FState} (h : SEq s s') : SEq s' s := by
  cases h with
  | run h hs => exact .run (h.fn ▸ h.symm) hs.symm
  | wait hs => exact .wait hs.symm
  | fault => exact .fault
  | wrong => exact .wrong
  | envWrong => exact .envWrong
  | halted => exact .halted
  | trapped => exact .trapped

theorem SEq.trans {s s' s'' : Cfg.FState} (h₁ : SEq s s') (h₂ : SEq s' s'') : SEq s s'' := by
  cases h₁ with
  | run h hs => cases h₂ with | run h' hs' => exact .run (h.trans (h.fn ▸ h')) (hs.trans hs')
  | wait hs => cases h₂ with | wait hs' => exact .wait (hs.trans hs')
  | fault => exact h₂
  | wrong => exact h₂
  | envWrong => exact h₂
  | halted => exact h₂
  | trapped => exact h₂

/-! ### What the temporaries do not affect -/

theorem ActEq.reserved {S : List ATemp} {a a' : FAct} (h : ActEq S a a') : a'.reserved = a.reserved := by
  obtain ⟨t, rfl, -⟩ := h; rfl

theorem StkEq.reserved {stk stk' : List Cfg.FFrame} (h : StkEq stk stk') :
    Cfg.stackReserved stk' = Cfg.stackReserved stk := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    cases hf with
    | internal h =>
      obtain ⟨t, rfl, -⟩ := h
      funext x
      show (_ || Cfg.stackReserved _ x) = (_ || Cfg.stackReserved _ x)
      rw [ih]; rfl
    | pending h =>
      obtain ⟨t, rfl, -⟩ := h
      funext x
      show (_ || _ || Cfg.stackReserved _ x) = (_ || _ || Cfg.stackReserved _ x)
      rw [ih]; rfl

theorem StkEq.envTop {stk stk' : List Cfg.FFrame} (h : StkEq stk stk') (sp : Nat) :
    Cfg.envTop stk' sp = Cfg.envTop stk sp := by
  cases h with
  | nil => rfl
  | cons hf _ => cases hf <;> rfl

theorem StkEq.notInternal {stk stk' : List Cfg.FFrame} (h : StkEq stk stk') (hn : Cfg.NotInternal stk) :
    Cfg.NotInternal stk' := by
  intro a dst rest term s he
  subst he
  cases h with
  | cons hf _ => cases hf with | internal => exact hn _ _ _ _ _ rfl

section Env

variable {gs : List Cfg.Unit} {FL : FlatLayout}

theorem StkEq.envResp {stk stk' : List Cfg.FFrame} (h : StkEq stk stk') {sp : Nat} {m : FMem} {hp : Flat.Heap}
    {ops : List C.EnvOp} {m' : FMem} (he : Cfg.EnvResp gs FL stk sp m hp ops m') : Cfg.EnvResp gs FL stk' sp m hp ops m' := by
  unfold Cfg.EnvResp at he ⊢; rw [h.reserved]; exact he

theorem StkEq.envRespBad {stk stk' : List Cfg.FFrame} (h : StkEq stk stk') {sp : Nat} {m : FMem} {hp : Flat.Heap}
    {ops : List C.EnvOp} (he : Cfg.EnvRespBad gs FL stk sp m hp ops) : Cfg.EnvRespBad gs FL stk' sp m hp ops := by
  unfold Cfg.EnvRespBad at he ⊢; rw [h.reserved]; exact he

theorem StkEq.envSP {stk stk' : List Cfg.FFrame} (h : StkEq stk stk') {sp sp' : Nat}
    (he : Cfg.EnvSP FL stk sp sp') : Cfg.EnvSP FL stk' sp sp' := by
  unfold Cfg.EnvSP at he ⊢; rw [h.envTop]; exact he

theorem StkEq.envWrong {stk stk' : List Cfg.FFrame} (h : StkEq stk stk') {m : FMem} {sp : Nat} {hp : Flat.Heap}
    {e : C.Event} (he : Cfg.EnvWrong gs FL stk m sp hp e) : Cfg.EnvWrong gs FL stk' m sp hp e := by
  cases e with
  | extRet r ops =>
    obtain ⟨a, dst, ret, f, rest, term, s, rfl, hb⟩ := he
    cases h with
    | cons hf hs =>
      cases hf with
      | pending =>
        refine ⟨_, _, _, _, _, _, _, rfl, ?_⟩
        rcases hb with hb | ⟨m', hr, hn⟩
        · exact .inl ((StkEq.cons (.pending ‹_›) hs).envRespBad hb)
        · exact .inr ⟨m', (StkEq.cons (.pending ‹_›) hs).envResp hr, hn⟩
  | callIn fa args ops =>
    obtain ⟨hn, hb⟩ := he
    refine ⟨h.notInternal hn, ?_⟩
    rcases hb with hb | ⟨m', hr, hn⟩ | ⟨u, fn, m', hf, hr, hn⟩
    · exact .inl (h.envRespBad hb)
    · exact .inr (.inl ⟨m', h.envResp hr, hn⟩)
    · exact .inr (.inr ⟨u, fn, m', hf, h.envResp hr, hn⟩)
  | exit _ ops => exact h.envRespBad he
  | abort ops => exact h.envRespBad he
  | envStep ops =>
    obtain ⟨a, dst, ret, f, rest, term, s, rfl, hb⟩ := he
    cases h with
    | cons hf hs =>
      cases hf with
      | pending => exact ⟨_, _, _, _, _, _, _, rfl, (StkEq.cons (.pending ‹_›) hs).envRespBad hb⟩
  | _ => exact he.elim

end Env

/-! ### Liveness at a point -/

theorem mem_liveAt_cons {f : Cfg.Func} {i : Cfg.Inst} {is : List Cfg.Inst} {t : Cfg.Term} {v : ATemp} :
    v ∈ liveAt f (i :: is) t ↔ v ∈ i.uses ∨ (v ∈ liveAt f is t ∧ v ∉ i.defs) :=
  Cfg.mem_liveBefore_cons

theorem uses_liveAt {f : Cfg.Func} {i : Cfg.Inst} {is : List Cfg.Inst} {t : Cfg.Term} {v : ATemp}
    (hv : v ∈ i.uses) : v ∈ liveAt f (i :: is) t := mem_liveAt_cons.mpr (.inl hv)

theorem liveAt_tail {f : Cfg.Func} {i : Cfg.Inst} {is : List Cfg.Inst} {t : Cfg.Term} {v : ATemp}
    (hv : v ∈ liveAt f is t) : v ∈ i.defs ++ liveAt f (i :: is) t := by
  by_cases hd : v ∈ i.defs
  · exact List.mem_append_left _ hd
  · exact List.mem_append_right _ (mem_liveAt_cons.mpr (.inr ⟨hv, hd⟩))

theorem liveAfter_of {f : Cfg.Func} {dst : Option ATemp} {c : Callee} {sig : Sig} {args : List AExpr}
    {is : List Cfg.Inst} {t : Cfg.Term} {v : ATemp} (hv : v ∈ liveAfter f dst is t) :
    v ∈ liveAt f (.op (.call dst c sig args) :: is) t := by
  simp only [liveAfter, List.mem_filter, decide_eq_true_eq] at hv
  exact mem_liveAt_cons.mpr (.inr ⟨hv.1, by simpa [Cfg.Inst.defs, instrDef] using hv.2⟩)

theorem liveAt_of_after {f : Cfg.Func} {dst : Option ATemp} {is : List Cfg.Inst} {t : Cfg.Term} {v : ATemp}
    (hv : v ∈ liveAt f is t) : v ∈ dst.toList ++ liveAfter f dst is t := by
  by_cases hd : v ∈ dst.toList
  · exact List.mem_append_left _ hd
  · exact List.mem_append_right _ (by simp only [liveAfter, List.mem_filter, decide_eq_true_eq]; exact ⟨hv, hd⟩)

theorem term_uses_liveAt {f : Cfg.Func} {t : Cfg.Term} {v : ATemp} (hv : v ∈ t.uses) : v ∈ liveAt f [] t :=
  Cfg.mem_liveOut.mpr (.inl hv)

theorem term_edge_liveAt {f : Cfg.Func} {t : Cfg.Term} {e : Cfg.Edge} (he : e ∈ t.edges) {v : ATemp}
    (hv : v ∈ Cfg.liveIn f e.target) (hp : v ∉ f.paramsOf e.target) : v ∈ liveAt f [] t :=
  Cfg.mem_liveOut.mpr (.inr (List.mem_flatMap.mpr ⟨e, he, List.mem_filter.mpr ⟨hv, by simpa using hp⟩⟩))

section Steps

variable {gs : List Cfg.Unit} {FL : FlatLayout}

/-- An edge taken from temporaries that agree on its arguments' uses and
on what its target needs (its live-in set, but for its parameters). -/
theorem edge_live {a : FAct} {t : FTemps} {S : List ATemp} (hA : LAgree S a.temps t) {e : Cfg.Edge}
    (hu : ∀ v ∈ e.uses, v ∈ S) (hL : ∀ v ∈ Cfg.liveIn a.fn e.target, v ∉ a.fn.paramsOf e.target → v ∈ S)
    {a₁ : FAct} {blk : Cfg.Block} (h : a.edge FL e = some (a₁, blk)) :
    ∃ a₁', ({ a with temps := t } : FAct).edge FL e = some (a₁', blk) ∧ ActEq (liveAt a.fn blk.body blk.term) a₁ a₁' := by
  simp only [FAct.edge, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨b, hb, vs, hv, temps, hs, rfl, rfl⟩ := h
  obtain ⟨temps', hs', hA'⟩ := setAll_live hA hs
  refine ⟨{ a with temps := temps' }, ?_, ⟨temps', rfl, hA'.mono fun v hv' => ?_⟩⟩
  · simp only [FAct.edge, Option.bind_eq_bind, hb, Option.bind_some,
      evalList_live hA (es := e.args) hu, hv, hs']
    rfl
  · have hblk : a.fn.block e.target = some b := hb
    have hin := Cfg.liveIn_fix hblk v hv'
    by_cases hp : v ∈ b.params
    · exact List.mem_append_left _ hp
    · refine List.mem_append_right _ (hL v hin ?_)
      rw [Cfg.Func.paramsOf_def, hblk]; exact hp

/-- A call step from related states. -/
theorem callStep_live {a a' : FAct} {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr}
    {rest : List Cfg.Inst} {term : Cfg.Term} {stk stk' : List Cfg.FFrame} {m : FMem} {l : Option C.Event}
    {s : Cfg.FState} (hA : ActEq (liveAt a.fn (.op (.call dst f sig args) :: rest) term) a a') (hS : StkEq stk stk')
    (h : Cfg.FCallStep gs FL a dst f sig args rest term stk m l s) :
    ∃ s', Cfg.FCallStep gs FL a' dst f sig args rest term stk' m l s' ∧ SEq s s' := by
  have hfr : FrEq (.internal a dst rest term) (.internal a' dst rest term) := .internal (hA.mono fun _ => liveAfter_of)
  have hfp : ∀ ret g, FrEq (.pending a dst ret g rest term) (.pending a' dst ret g rest term) :=
    fun _ _ => .pending (hA.mono fun _ => liveAfter_of)
  obtain ⟨t, rfl, hAg⟩ := hA
  have hu : ∀ v ∈ instrUses (.call dst f sig args), v ∈ liveAt a.fn (.op (.call dst f sig args) :: rest) term :=
    fun v hv => uses_liveAt hv
  have hr : resolveCallee gs FL { a with temps := t } f = resolveCallee gs FL a f :=
    resolve_live hAg fun v hv => hu v (by simp [instrUses, hv])
  have hl : ({ a with temps := t } : FAct).evalList FL args = a.evalList FL args :=
    evalList_live hAg fun v hv => hu v (by simp only [instrUses]; exact List.mem_append_right _ hv)
  cases h with
  | internal h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact ⟨_, .internal (hr ▸ h1) h2 h3 (hl ▸ h4) h5 h6 h7 h8, .run (.refl _ _) (.cons hfr hS)⟩
  | fault h1 h2 h3 h4 h5 h6 => exact ⟨_, .fault (hr ▸ h1) h2 h3 (hl ▸ h4) h5 h6, .fault⟩
  | external h1 h2 h3 h4 h5 =>
    exact ⟨_, .external (hr ▸ h1) h2 h3 h4 (hl ▸ h5), .wait (.cons (hfp _ _) hS)⟩

end Steps

end VerifiedCC.Backend.X64.Select
