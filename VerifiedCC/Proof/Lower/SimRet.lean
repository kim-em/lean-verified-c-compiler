/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimEnv

/-!
# Step lemmas: returns

The steps of `Lc` from a returning activation (`Lc.State.ret`), against
the C semantics' steps, in the terms of the overall relation
(`Rel.lean`):

* `retInternal_step`: into a caller of the units. The blocks the two
  activations free are the same (`MS.ret`). `Lc` asks only that the
  value is not indeterminate; C asks more (`C.Passable`: a pointer to a
  live object), and is undefined otherwise (`C.Step.retIndetUB`). The
  value fills the caller's hole; how the suspended expression then
  matches is the expression match's (`ResumesInt`, a hypothesis on
  `EMatch`, as `ResumesExt` is for external calls).
* `retIndetUB_step`: an indeterminate value is not `Passable` either.
* `retOut_step`, `retOutUB_step`: to the environment; C passes the value
  at the function's C result type as `Lc` passes it at the lowered one
  (`toAbiRet_lc`, `toAbiRet_c`), when the two types are related
  (`RetsOK`: the first slice has no function returning a function
  pointer; a hypothesis here, which holds of every list of units,
  `retsOKAt`).

`ret_step` collects them.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-! ### Live objects keep positive sizes -/

theorem objPos_freeAll : ∀ (bs : List Spike.BlockId) {m : C.Mem}, ObjPos m → ObjPos (m.freeAll bs)
  | [], _, hp => hp
  | b :: bs, m, hp => by
    simp only [C.Mem.freeAll]
    split
    · exact objPos_freeAll bs (objPos_free hp)
    · exact objPos_freeAll bs hp

theorem objPos_toAbi {T : Target} {cs es} {m m' : C.Mem} {t v a} (h : C.ToAbi T cs es m t v m' a) (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | int | f32 | f64 => exact hp
  | ptr _ h => exact objPos_ptrToInt h hp
  | agg _ _ h _ => exact objPos_exposeFrags h hp
  | enum _ _ _ ih => exact ih

theorem objPos_toAbiRet {L : C.Linked} {cs es} {m m' : C.Mem} {t v r} (h : C.ToAbiRet L cs es m t v m' r) (hp : ObjPos m) :
    ObjPos m' := by
  cases h with
  | void => exact hp
  | val h => exact objPos_toAbi h hp
  | missing | missingFlt => exact hp
  | missingAgg | missingEnum => exact hp

/-! ### Hypotheses -/

/-- The C result type of every function the units lower lowers to its
lowering's (a fact of the first slice, which has no function returning
a function pointer). With the floats slice, only of a result type that
is not floating: that is what the progress invariant gives of a
returning state (`Progress.SInv` at `.ret`), and the facts of a floating
result are the ABI facts at the flag of floats PR 3b-2h3. Without it,
the proposition is the first slice's, unrestricted, since lowering at
`false` refuses a floating result (`sigOf?_fltRet`). It holds at either
flag of every list of units (`retsOKAt`). -/
def RetsOKAt : Bool → List Program → Prop
  | false, ps => ∀ (u : Nat) P d body fn, ps[u]? = some P →
      Lower.func Target.x86_64_linux P d body false = .ok fn → RetTyR Target.x86_64_linux d.type.ret fn.sig.ret
  | true, ps => ∀ (u : Nat) P d body fn, ps[u]? = some P → Lower.func Target.x86_64_linux P d body true = .ok fn →
      C.isFltTy d.type.ret.ty = false → RetTyR Target.x86_64_linux d.type.ret fn.sig.ret

/-- `RetsOKAt` without the floats slice. -/
abbrev RetsOK := RetsOKAt false

/-- A type that is no pointer to a function, as `AbiTyR` asks. -/
theorem noFn_of_retFnPtr {q : QualType} (h : retFnPtr q = false) :
    ∀ q', q.ty = .pointer q' → ∀ g, q'.ty ≠ .function g := by
  intro q' hq g hg
  obtain ⟨t', qs', w'⟩ := q'
  simp only [QualType.ty] at hg; subst hg
  simp [retFnPtr, hq] at h

/-- A type that is not floating lowers alike at either flag. -/
theorem styOf?_noFlt {T : Target} {c : CType} (h : C.isFltTy c = false) (fl : Bool) :
    styOf? T c fl = styOf? T c := by
  cases fl with
  | false => rfl
  | true =>
    cases c with
    | int k => cases k <;> rfl
    | float k => simp [C.isFltTy] at h
    | complex k => simp [C.isFltTy] at h
    | _ => rfl

/-- The lowered signature at `false` has no floating result. -/
theorem sigOf?_fltRet {T : Target} {f : FunType} {sig : Sig} (h : sigOf? T f = some sig) :
    C.isFltTy f.ret.ty = false := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hv; rw [hv]; rfl
    · cases hs : styOf? T f.ret.ty with
      | none => rw [hs] at h; cases h
      | some t =>
        clear h hm
        revert hs
        generalize f.ret.ty = c
        intro hs
        cases c with
        | float k => simp [styOf?] at hs
        | complex k => simp [styOf?] at hs
        | atomic b q w => simp [styOf?] at hs
        | _ => rfl

/-- **A lowered function's result type**, at either flag, when it is not
floating. -/
theorem retTyR_ofAt {T : Target} {f : FunType} {sig : Sig} {fl : Bool} (h : sigOf? T f fl = some sig)
    (hr : retFnPtr f.ret = false) (hn : C.isFltTy f.ret.ty = false) : RetTyR T f.ret sig.ret := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hv; cases h; exact .inl ⟨hv, rfl⟩
    · cases hs : styOf? T f.ret.ty fl with
      | none => rw [hs] at h; cases h
      | some t =>
        rw [hs] at h; cases h
        rw [styOf?_noFlt hn] at hs
        exact .inr ⟨t, rfl, hs, noFn_of_retFnPtr hr⟩

/-- **`RetsOKAt` holds**, at either flag. -/
theorem retsOKAt : ∀ (fl : Bool) (ps : List Program), RetsOKAt fl ps
  | false, _ => fun _ _ _ _ _ _ hf =>
    retTyR_ofAt (func_inv hf).2.1 (func_retFnPtr hf) (sigOf?_fltRet (func_inv hf).2.1)
  | true, _ => fun _ _ _ _ _ _ hf hn => retTyR_ofAt (func_inv hf).2.1 (func_retFnPtr hf) hn

/-- What the overall relation needs of the expression match at the
return of an internal call: a suspended expression, its hole filled
with a value that is not indeterminate (C may pass it, `C.Passable`),
matches the code still to run with that value in the call's
destination. -/
def ResumesInt (EM : EMatch) : Prop :=
  ∀ X e c k a dst code B a' fp e' v m mL, EM.susp X e c k a dst code B a' →
    C.PlugRet e (.hole fp) (.val v fp.settleCall) e' → ¬ v.Indet → DstOK dst v → MemEq m mL →
      EM.cur X e' c k a m mL code B (a'.setDst dst v)

theorem passable_not_indet {m : C.Mem} {v : C.Val} (h : C.Passable m v) : ¬ v.Indet := by
  cases v <;> simp_all [C.Passable, C.Val.Indet]

variable {EM : EMatch} {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}

theorem _root_.VerifiedCC.C.Mem.MemEq.freeAll {mC mL : C.Mem} (hm : MemEq mC mL) (bs : List Spike.BlockId) :
    (mC.freeAll bs) = (mL.freeAll bs).withExt mC.extDefs ∧ MemEq (mC.freeAll bs) (mL.freeAll bs) := by
  have h := hm.eq_withExt
  have h₁ : mC.freeAll bs = (mL.freeAll bs).withExt mC.extDefs := by
    conv => lhs; rw [h]
    rw [freeAll_ext]
  exact ⟨h₁, by rw [h₁]; exact memEq_withExt _ _⟩

theorem ret_objPos {v k a stk} {m : C.Mem} (hinv : Inv ps (.ret v k a stk m)) : ObjPos m := hinv.2 m rfl

/-- A suspended frame of the progress invariant has its call hole. -/
theorem internal_hole {L : C.Linked} {m : C.Mem} {cur e c k a stk}
    (h : Progress.MemOK L m cur (.internal e c k a :: stk)) : ∃ fp, ∀ x, ∃ e', C.Plug e (.hole fp) x e' := by
  obtain ⟨-, -, hf⟩ := h
  obtain ⟨-, P, B, -, -, hh, -⟩ := hf _ (List.mem_cons_self ..)
  exact hole_plug e (by omega)

/-! ### The steps -/

/-- **Returning into a caller of the units.** -/
theorem retInternal_step (hU : Progress.Units (srcL ps)) (hres : ResumesInt EM)
    {i v k a stk m K a' dst K' a'' stk' m'}
    (hms : MS EM ps us i (.ret v K a' (.internal dst K' a'' :: stk') m') (.ret v k a stk m))
    (hinv : Inv ps (.ret v k a stk m)) :
    Matched EM ps us E log (.ret v k a stk m) none (.stmt .skip K' (a''.setDst dst v) stk' (m'.freeAll K.scopes)) := by
  cases hms with
  | ret hA hk hrv hs hdc hm =>
    obtain ⟨e, c, k', a₀, stk₀, rfl, ⟨P, X, hA', hX, hV, hsusp⟩, hs₀⟩ := hs.internal
    by_cases hp : C.Passable m v
    · obtain ⟨fp, hplug⟩ := internal_hole hinv.1.1
      obtain ⟨e₀, hpl₀⟩ := hplug (.val v fp.settleCall)
      obtain ⟨e', hpl⟩ := hpl₀.plugRet
      have hst := C.Step.retInternal (L := srcL ps) (E := E) (log := log) (k := k) (a := a) (c := c) (k' := k') (a' := a₀) (stk := stk₀) hp hpl
      have hfm : MemEq (m.freeAll k.scopes) (m'.freeAll K.scopes) := by rw [hk]; exact (hm.freeAll K.scopes).2
      refine ⟨_, hst, .inr (.inr ⟨meas .skip K', .expr (hA'.setDst dst v) hX hV
        (hres X e c k' a₀ dst _ _ a'' fp e' v _ _ hsusp hpl (passable_not_indet hp) (dstOK_of hdc.1 hrv) hfm)
        (Nat.le_refl _) hs₀ (hdc.2.setDst dst v), ?_⟩)⟩
      exact Inv.step hU hst hinv fun m₃ h₃ => by
          cases h₃; exact objPos_freeAll _ (ret_objPos hinv)
    · exact ⟨_, .retIndetUB hp, .inl rfl⟩

/-- Returning an indeterminate value into the units. -/
theorem retIndetUB_step {i v k a stk m K a' dst K' a'' stk' m'}
    (hms : MS EM ps us i (.ret v K a' (.internal dst K' a'' :: stk') m') (.ret v k a stk m)) (hv : v.Indet) :
    Matched EM ps us E log (.ret v k a stk m) none .wrong := by
  cases hms with
  | ret _ _ _ hs _ _ =>
    obtain ⟨e, c, k', a₀, stk₀, rfl, -, -⟩ := hs.internal
    refine ⟨_, .retIndetUB ?_, .inl rfl⟩
    cases v <;> simp_all [C.Passable, C.Val.Indet]

/-- **Returning to the environment.** -/
theorem retOut_step (hU : Progress.Units (srcL ps)) (hR : RetsOK ps) {i v k a stk m K a' stk' m' m₁ r m₃}
    (hms : MS EM ps us i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : Inv ps (.ret v k a stk m))
    (hn : ∀ dst k' a'' stk₀, stk' ≠ .internal dst k' a'' :: stk₀)
    (hr : Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r) (hx : (m₁.freeAll K.scopes).ExposeClosure [v] m₃) :
    Matched EM ps us E log (.ret v k a stk m) (some (.retOut r)) (.wait (Lc.recordEv stk' (.retOut r)) m₃) := by
  cases hms with
  | ret hA hk hrv hs hdc hm =>
    have hrt := hR _ _ _ _ _ hA.prog hA.fn
    have hr' : C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) m a.fn.type.ret.ty.nonAtomic v (m₁.withExt m.extDefs) r := by
      rw [hm.eq_withExt, retTyR_nonAtomic hrt]; exact toAbiRet_lc hrt (hr.ext _)
    have hx' : ((m₁.withExt m.extDefs).freeAll k.scopes).ExposeClosure [v] (m₃.withExt m.extDefs) := by
      rw [hk, ← freeAll_ext]; exact hx.ext _
    have hst := C.Step.retOut (L := srcL ps) (E := E) (log := log) (hs.notInternal hn) hr' hx'
    refine ⟨_, hst, .inr (.inr ⟨0, .wait (hs.recordEv _) (fun r => (hdc.any hn r).recordEv _) (memEq_withExt _ _), ?_⟩)⟩
    exact Inv.step hU hst hinv fun m₄ h₄ => by
      cases h₄
      exact objPos_exposeClosure hx' (objPos_freeAll _ (objPos_toAbiRet hr' (ret_objPos hinv)))

/-- A value C cannot pass to the environment: `Lc` cannot either. -/
theorem retOutUB_step (hR : RetsOK ps) {i v k a stk m K a' stk' m'}
    (hms : MS EM ps us i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : Inv ps (.ret v k a stk m))
    (hn : ∀ dst k' a'' stk₀, stk' ≠ .internal dst k' a'' :: stk₀)
    (hno : ¬ ∃ m₁ r, Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r) :
    Matched EM ps us E log (.ret v k a stk m) none .wrong := by
  cases hms with
  | ret hA hk hrv hs hdc hm =>
    have hrt := hR _ _ _ _ _ hA.prog hA.fn
    refine ⟨_, .retOutUB (hs.notInternal hn) (.inl (CStep.noAbiTy_false hinv.1.2.1)) (fun t ht c hc => by
      simp at ht; subst ht; exact absurd hc (hinv.1.2.2 c)) ?_, .inl rfl⟩
    rintro ⟨m₁, r, h⟩
    rw [retTyR_nonAtomic hrt] at h
    have := (toAbiRet_c hrt h).ext m'.extDefs
    rw [hm] at this
    exact hno ⟨_, r, this⟩

/-- **Returns.** Every step of a matching returning `Lc` state is
matched. -/
theorem ret_step (hU : Progress.Units (srcL ps)) (hR : RetsOK ps) (hres : ResumesInt EM)
    {i v k a stk m K a' stk' m' l t'}
    (hms : MS EM ps us i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : Inv ps (.ret v k a stk m))
    (h : Lc.Step us E log (.ret v K a' stk' m') l t') : Matched EM ps us E log (.ret v k a stk m) l t' := by
  cases h with
  | retInternal _ => exact retInternal_step hU hres hms hinv
  | retIndetUB hv => exact retIndetUB_step hms hv
  | retOut hn hr hx => exact retOut_step hU hR hms hinv hn hr hx
  | retOutUB hn hno => exact retOutUB_step hR hms hinv hn hno

end VerifiedCC.Proof.Lower
