/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.RetMemFacts

/-!
# Step lemmas: returns

The steps of `Lc` from a returning activation (`Lc.State.ret`), against
the C semantics' steps, in the terms of the overall relation
(`Rel.lean`):

* `retInternal_step`: into a caller of the units. The blocks the two
  activations free are the same (`MSAt.ret`). `Lc` asks only that the
  value is not indeterminate; C asks more (`C.Passable`: a pointer to a
  live object), and is undefined otherwise (`C.Step.retIndetUB`). The
  value fills the caller's hole; how the suspended expression then
  matches is the expression match's (`ResumesInt`, a hypothesis on
  `EMatch`, as `ResumesExt` is for external calls).
* `retIndetUB_step`: an indeterminate value is not `Passable` either.
* `retOut_step`, `retOutUB_step`: to the environment; with no result
  object, C passes the value at the function's C result type as `Lc`
  passes it at the lowered one (`toAbiRetAt_lc`, `toAbiRetAt_c`), when
  the two types are related (`RetsOKAt fl`: the first slice has no
  function returning a function pointer; a hypothesis here, which holds
  of every list of units, `retsOKAt`); with a result object, the value
  is `.void` (`MSAt.ret`'s condition; in supported typed source it comes
  from falling through the closing `}`, C17 6.8.6.4p1 excluding a bare
  `return;` there and 6.9.1p12 making the caller's use of the missing
  result undefined): C returns any bits without storing
  (`retOutMemMissing`), as `Lc` does at the pointer result type
  (`ToAbiRet.missing`).

These are the returns where C and `Lc` hold the same value (`MSAt.ret`);
`ret_step` collects them. The return of a result in memory, where C
holds the aggregate and `Lc` its address, is `SimRetMem.lean`
(`MSAt.retMem`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-! ### Live objects keep positive sizes -/

theorem objPos_freeAll : ∀ (bs : List C.BlockId) {m : C.Mem}, ObjPos m → ObjPos (m.freeAll bs)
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

/-- The C result type of every function the units lower whose result is
not returned in memory (`retInMem … = false`) lowers to its
lowering's, at the flag `fl` (`RetTyRAt fl`, through `AbiTyRAt`, a
pointer to a function included since fn-ptr F3b-i, its result marked
as one by `Sig.fnRet`; a fact of the slice). It holds at either
flag of every list of units (`retsOKAt`). -/
def RetsOKAt (fl : Bool) (ps : List Program) : Prop :=
  ∀ (u : Nat) P d body fn, ps[u]? = some P → C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false →
    Lower.func Target.x86_64_linux P.view d body fl = .ok fn → RetTyRAt (unitEnums ps u) fl Target.x86_64_linux d.type.ret fn.sig.ret

/-- `RetsOKAt` without the floats slice. -/
abbrev RetsOK := RetsOKAt false

/-- **A lowered function's result type**, at either flag, on x86-64. -/
theorem retTyR_ofAt {es : Array EnumInfo} {f : FunType} {sig : Sig} {fl : Bool} (h : sigOf? es Target.x86_64_linux f fl = some sig) :
    RetTyRAt es fl Target.x86_64_linux f.ret sig.ret := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es Target.x86_64_linux q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hv; cases h; exact .inl ⟨hv, rfl⟩
    · cases hs : sigStyOf? es Target.x86_64_linux f.ret.ty fl with
      | none => rw [hs] at h; cases h
      | some t =>
        rw [hs] at h; cases h
        have hs' := (sigStyOf?_some hs)
        exact .inr ⟨t, rfl, hs', noAbiTy_of_styOfAt hs'⟩

/-- **`RetsOKAt` holds**, at either flag. -/
theorem retsOKAt (fl : Bool) (ps : List Program) : RetsOKAt fl ps :=
  fun _ _ d b _ hP hm hf => unitEnums_of hP ▸ Frontend.Slice.defType_ret d b ▸ retTyR_ofAt (func_inv hf hm).2.1

/-- What the overall relation needs of the expression match at the
return of an internal call: a suspended expression, its hole filled
with a value that is not indeterminate (`¬ v.Indet`) and fits the
destination (`DstOK`), matches the code still to run with that value in the call's
destination. -/
def ResumesInt (EM : EMatch) : Prop :=
  ∀ X e c k a dst code B a' fp e' v m mL, EM.susp X e c k a dst code B a' →
    C.PlugRet e (.hole fp) (.val v fp.settleCall) e' → ¬ v.Indet → DstOK dst v → MemEq m mL →
      EM.cur X e' c k a m mL code B (a'.setDst dst v)

theorem passable_not_indet {m : C.Mem} {v : C.Val} (h : C.Passable m v) : ¬ v.Indet := by
  cases v <;> simp_all [C.Passable, C.Val.Indet]

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool} {vo : Bool}

theorem _root_.VerifiedCC.C.Mem.MemEq.freeAll {mC mL : C.Mem} (hm : MemEq mC mL) (bs : List C.BlockId) :
    (mC.freeAll bs) = (mL.freeAll bs).withExt mC.extCalls ∧ MemEq (mC.freeAll bs) (mL.freeAll bs) := by
  have h := hm.eq_withExt
  have h₁ : mC.freeAll bs = (mL.freeAll bs).withExt mC.extCalls := by
    conv => lhs; rw [h]
    rw [freeAll_ext]
  exact ⟨h₁, by rw [h₁]; exact memEq_withExt _ _⟩

theorem ret_objPos {am mem : Bool} {vo : Bool} {v k a stk} {m : C.Mem} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m)) : ObjPos m := hinv.2 m rfl

/-- A suspended frame of the progress invariant has its call hole. -/
theorem internal_hole {am mem : Bool} {vo : Bool} {L : C.Linked} {m : C.Mem} {cur e c k a stk}
    (h : Progress.MemOKAt ⟨fl, vo, false, am, mem⟩ L m cur (.internal e c k a :: stk)) : ∃ fp, ∀ x, ∃ e', C.Plug e (.hole fp) x e' := by
  obtain ⟨-, -, hf⟩ := h
  obtain ⟨-, P, B, -, -, hh, -⟩ := hf _ (List.mem_cons_self ..)
  exact hole_plug e (by omega)

/-- A suspended full expression returning its value has no result
object (`GoodCAt .ret`). -/
theorem internal_retNone {am mem : Bool} {vo : Bool} {L : C.Linked} {m : C.Mem} {cur e c k a stk}
    (h : Progress.MemOKAt ⟨fl, vo, false, am, mem⟩ L m cur (.internal e c k a :: stk)) : c = .ret → a.resDest = none := by
  obtain ⟨-, -, hf⟩ := h
  obtain ⟨-, P, B, -, -, -, -, hc, -⟩ := hf _ (List.mem_cons_self ..)
  rintro rfl; exact hc

/-! ### The steps -/

/-- **Returning into a caller of the units.** -/
theorem retInternal_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) (hres : ResumesInt EM)
    {i v k a stk m K a' dst K' a'' stk' m'}
    (hms : MSAt EM ps us fl i (.ret v K a' (.internal dst K' a'' :: stk') m') (.ret v k a stk m))
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m)) (hlr : LcRes (.ret v K a' (.internal dst K' a'' :: stk') m'))
    (hd₀ : a.resDest = none) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.ret v k a stk m) none (.stmt .skip K' (a''.setDst dst v) stk' (m'.freeAll K.scopes)) := by
  cases hms with
  | retMem _ _ _ _ _ _ _ _ hw => cases hw
  | ret hA hk hrv hs hdc hm =>
    obtain ⟨e, c, k', a₀, stk₀, rfl, hsr, hs₀⟩ := hs.internal
    have hrm := Progress.SInvAt.ret_notMem hinv.1 hd₀
    rcases hsr with ⟨P, X, hA', hX, hXv, hsusp⟩ |
      ⟨rfl, k₁, bs₀, P₀, X, L, B, post, rfl, hA₀, htm₀, hbs, hX, hV', ⟨W, fp, n₀, n₀', rfl, hW, -⟩, rfl, hk₁, hK₀⟩
    rotate_left
    · -- A caller suspended in a call returned in memory, of a callee with
      -- no result object: the callee runs a lowering with no result in
      -- memory (`ActRAt.resBytes_none`), so `void` (`DstChain`), and C
      -- returns `.void` into its hole (`retInternal`), the value plugged
      -- into the call's context (`MemMRAt.done`).
      have hvv : ∀ bs', v ≠ .agg bs' := by
        rcases hdc.1 with hdt | ⟨-, -, hrb, -⟩
        · intro bs' hv; subst hv
          have h₀ : a'.fn.sig.ret = none := hdt.symm
          rw [h₀] at hrv; cases hrv
        · rw [hA.resBytes_none hd₀] at hrb; cases hrb
      by_cases hp : C.Passable m v
      · have hst : C.Step (srcL ps) E log (.ret v k a (.internal (W.plug (.hole fp)) (.tmps bs₀ .discard) (k₁.addBases bs₀) a₀ :: stk₀) m)
            none (.expr (W.plug (.val v fp.settleCall)) (.tmps bs₀ .discard) (k₁.addBases bs₀) a₀ stk₀ (m.freeAll k.scopes)) :=
          .retInternal hrm hp (W.plugRet _ _)
        obtain ⟨n₁, hle, hW'⟩ := hW.done
        refine ⟨_, hst, .inr (.inr ⟨meas .skip K', .memExpr hA₀ htm₀ hX hV' (.done (n := n₁) hle) hW'
          (memValAt_of_notAgg hvv)
          (.inr ⟨hbs, rfl⟩) hk₁ (by simp [cfg, flatS, hK₀]) ?_ (Nat.le_refl _) hs₀ hdc.2, ?_⟩)⟩
        · rw [hk]; exact (hm.freeAll K.scopes).2
        · exact InvAt.step hU hV hst hinv (fun m₃ h₃ => by
            cases h₃; exact objPos_freeAll _ (ret_objPos hinv))
      · exact ⟨_, .retIndetUB hp, .inl rfl⟩
    by_cases hp : C.Passable m v
    · obtain ⟨fp, hplug⟩ := internal_hole hinv.1.1
      obtain ⟨e₀, hpl₀⟩ := hplug (.val v fp.settleCall)
      obtain ⟨e', hpl⟩ := hpl₀.plugRet
      have hst := C.Step.retInternal (L := srcL ps) (E := E) (log := log) (k := k) (a := a) (c := c) (k' := k') (a' := a₀) (stk := stk₀) hrm hp hpl
      have hfm : MemEq (m.freeAll k.scopes) (m'.freeAll K.scopes) := by rw [hk]; exact (hm.freeAll K.scopes).2
      refine ⟨_, hst, .inr (.inr ⟨meas .skip K', .expr (hA'.setDst dst v (hA'.frameDst hlr.2.1)) hX hXv
        (hres X e c k' a₀ dst _ _ a'' fp e' v _ _ hsusp hpl (passable_not_indet hp) (dstOK_of (hdc.1.resolve_right fun h => h.2.2.2 hA'.tmps) hrv) hfm)
        (Nat.le_refl _) hs₀ (hdc.2.setDst dst v) (internal_retNone hinv.1.1), ?_⟩)⟩
      exact InvAt.step hU hV hst hinv (fun m₃ h₃ => by
          cases h₃; exact objPos_freeAll _ (ret_objPos hinv))
    · exact ⟨_, .retIndetUB hp, .inl rfl⟩

/-- Returning an indeterminate value into the units. -/
theorem retIndetUB_step {am mem : Bool} {i v k a stk m K a' dst K' a'' stk' m'}
    (hms : MSAt EM ps us fl i (.ret v K a' (.internal dst K' a'' :: stk') m') (.ret v k a stk m)) (hv : v.Indet) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.ret v k a stk m) none .wrong := by
  cases hms with
  | retMem _ _ _ _ _ _ _ _ hw => cases hw
  | ret _ _ _ hs _ _ =>
    obtain ⟨e, c, k', a₀, stk₀, rfl, -, -⟩ := hs.internal
    refine ⟨_, .retIndetUB ?_, .inl rfl⟩
    cases v <;> simp_all [C.Passable, C.Val.Indet]

/-- A returning activation with no result object has a supported result
type (`noAbiTy` false, which `void` satisfies too) that is no structure
or union, and no result object (`SInvAt`'s first disjunct). It gives
no conversion of `v`: a `void` function has no ABI result at all. -/
theorem InvAt.retNone {am mem : Bool} {vo : Bool} {v k a stk m} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m)) (hd : a.resDest = none) :
    C.noAbiTy (srcL ps).target a.fn.type.ret.ty = false ∧ (∀ c, a.fn.type.ret.ty ≠ .composite c) ∧
      a.resDest = none := by
  rcases hinv.sinv.2 with h | ⟨hs, -⟩
  · exact h
  · rw [hd] at hs; cases hs

/-- **Returning to the environment.** With a result object, the value
is `.void` (`MSAt.ret`'s condition; in supported typed source, a fall
through the closing `}`): C returns any INTEGER
bits (`retOutMemMissing`), as `Lc` returns at the pointer result type
(`ToAbiRet.missing`). -/
theorem retOut_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) (hR : RetsOKAt fl ps) {i v k a stk m K a' stk' m' m₁ r m₃ m₄ sn}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m))
    (hn : ∀ dst k' a'' stk₀, stk' ≠ .internal dst k' a'' :: stk₀)
    (hr : Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret m' v m₁ r) (hx : (m₁.freeAll K.scopes).ExposeClosure [v] m₃)
    (hrs : m₃.RevealShared m₄) (hsn : m₄.SnapOK sn) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.ret v k a stk m) (some (.retOut r sn))
      (.wait (Lc.recordEv stk' (.retOut r (C.Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet) := by
  cases hms with
  | retMem _ _ _ _ _ _ _ _ hw => cases hw
  | ret hA hk hrv hs hdc hm hrn =>
    cases hd : a.resDest with
    | none =>
      rw [hA.resBytes_none hd, Cfg.retPrep_none] at hr
      have hrt := hR _ _ _ _ _ hA.prog (hA.scalar_of_none hd) hA.fn
      have hr' : C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) m a.fn.type.ret.ty.nonAtomic v (m₁.withExt m.extCalls) r := by
        rw [hm.eq_withExt, retTyR_nonAtomic hrt]; exact toAbiRetAt_lc hrt (hr.ext _)
      have hx' : ((m₁.withExt m.extCalls).freeAll k.scopes).ExposeClosure [v] (m₃.withExt m.extCalls) := by
        rw [hk, ← freeAll_ext]; exact hx.ext _
      have hst : C.Step (srcL ps) E log (.ret v k a stk m) (some (.retOut r sn))
          (.wait (C.recordEv stk (.retOut r (C.Snapshot.restrict sn m₄.sharedMask))) (m₄.withExt m.extCalls).recordRet) :=
        C.Step.retOut (L := srcL ps) (E := E) (log := log) (hs.notInternal hn) hd hr' hx' (hrs.ext _) (hsn.ext _)
      refine ⟨_, hst, .inr (.inr ⟨0, .wait (hs.recordEv _) (fun r => (hdc.any hn r).recordEv _)
        (memEq_withExt m₄.recordRet m.extCalls), ?_⟩)⟩
      exact InvAt.step hU hV hst hinv (fun m₅ h₅ => by
        cases h₅
        exact (objPos_revealShared (hrs.ext _) (objPos_exposeClosure hx'
          (objPos_freeAll _ (objPos_toAbiRet hr' (ret_objPos hinv)))) : ObjPos (m₄.withExt m.extCalls)))
    | some p =>
      obtain rfl : v = .void := hrn.resolve_left (by rw [hd]; nofun)
      rw [Cfg.retPrep_void, hA.sigRet_mem hd] at hr
      obtain ⟨w, rfl, rfl⟩ : ∃ w : BitVec 64, r = some (.mk 64 w) ∧ m₁ = m' := by
        cases hr with
        | val h => cases h
        | missing _ => exact ⟨_, rfl, rfl⟩
      have hx' : (m.freeAll k.scopes).ExposeClosure [] (m₃.withExt m.extCalls) := by
        have h := (exposeClosure_void.1 hx).ext (d := m.extCalls)
        rw [freeAll_ext, ← hm.eq_withExt, ← hk] at h; exact h
      have hst : C.Step (srcL ps) E log (.ret .void k a stk m) (some (.retOut (some (.mk 64 w)) sn))
          (.wait (C.recordEv stk (.retOut (some (.mk 64 w)) (C.Snapshot.restrict sn m₄.sharedMask)))
            (m₄.withExt m.extCalls).recordRet) :=
        C.Step.retOutMemMissing (L := srcL ps) (E := E) (log := log) (hs.notInternal hn) hd hx' (hrs.ext _) (hsn.ext _)
      refine ⟨_, hst, .inr (.inr ⟨0, .wait (hs.recordEv _) (fun r => (hdc.any hn r).recordEv _)
        (memEq_withExt m₄.recordRet m.extCalls), ?_⟩)⟩
      exact InvAt.step hU hV hst hinv (fun m₅ h₅ => by
        cases h₅
        exact (objPos_revealShared (hrs.ext _) (objPos_exposeClosure hx' (objPos_freeAll _ (ret_objPos hinv))) :
          ObjPos (m₄.withExt m.extCalls)))

/-- **A placement refusal at a return to the environment**: C refuses
too, at the same memory. -/
theorem retOutRefused_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) (hR : RetsOKAt fl ps) {i v k a stk m K a' stk' m' f m₁ r m₃}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m))
    (hn : ∀ dst k' a'' stk₀, stk' ≠ .internal dst k' a'' :: stk₀)
    (hr : Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret (m'.withAddrs f) v m₁ r) (hx : (m₁.freeAll K.scopes).ExposeClosure [v] m₃)
    (hno : ¬ ∃ m₁ r m₃ m₄, Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret m' v m₁ r ∧ (m₁.freeAll K.scopes).ExposeClosure [v] m₃ ∧
      m₃.RevealShared m₄) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.ret v k a stk m) none .refused := by
  cases hms with
  | retMem _ _ _ _ _ _ _ _ hw => cases hw
  | ret hA hk hrv hs hdc hm hrn =>
    cases hd : a.resDest with
    | none =>
      simp only [hA.resBytes_none hd, Cfg.retPrep_none] at hr hno
      have hrt := hR _ _ _ _ _ hA.prog (hA.scalar_of_none hd) hA.fn
      have hr' : C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (m.withAddrs f)
          a.fn.type.ret.ty.nonAtomic v (m₁.withExt m.extCalls) r := by
        rw [hm.eq_withExt, ← C.Mem.withAddrs_withExt, retTyR_nonAtomic hrt]; exact toAbiRetAt_lc hrt (hr.ext _)
      have hx' : ((m₁.withExt m.extCalls).freeAll k.scopes).ExposeClosure [v] (m₃.withExt m.extCalls) := by
        rw [hk, ← freeAll_ext]; exact hx.ext _
      have hno' : ¬ ∃ m₁ r m₃ m₄, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) m
          a.fn.type.ret.ty.nonAtomic v m₁ r ∧ (m₁.freeAll k.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄ := by
        rintro ⟨m₁c, rc, m₃c, m₄c, h₁, h₂, h₃⟩
        rw [retTyR_nonAtomic hrt] at h₁
        have h₁' := (toAbiRetAt_c hrt h₁).ext m'.extCalls
        rw [hm] at h₁'
        have h₂' := h₂.ext m'.extCalls
        rw [freeAll_ext, hk] at h₂'
        exact hno ⟨_, _, _, _, h₁', h₂', h₃.ext m'.extCalls⟩
      have hst : C.Step (srcL ps) E log (.ret v k a stk m) none .refused :=
        C.Step.retOutRefused (L := srcL ps) (E := E) (log := log) (hs.notInternal hn) hd hr' hx' hno'
      exact ⟨_, hst, .inr (.inr ⟨0, .refused, InvAt.step hU hV hst hinv (fun _ h => by cases h)⟩)⟩
    | some p =>
      obtain rfl : v = .void := hrn.resolve_left (by rw [hd]; nofun)
      simp only [Cfg.retPrep_void] at hr hno
      rw [hA.sigRet_mem hd] at hr hno
      obtain rfl : m₁ = m'.withAddrs f := by
        cases hr with
        | val h => cases h
        | missing _ => rfl
      have hx' : ((m.withAddrs f).freeAll k.scopes).ExposeClosure [] (m₃.withExt m.extCalls) := by
        have h := (exposeClosure_void.1 hx).ext (d := m.extCalls)
        rw [freeAll_ext, C.Mem.withAddrs_withExt, ← hm.eq_withExt, ← hk] at h; exact h
      have hno' : ¬ ∃ m₃ m₄, (m.freeAll k.scopes).ExposeClosure [] m₃ ∧ m₃.RevealShared m₄ := by
        rintro ⟨m₃c, m₄c, h₂, h₃⟩
        have h₂' := h₂.ext m'.extCalls
        rw [freeAll_ext, hm, hk] at h₂'
        exact hno ⟨m', _, _, _, .missing (t := .ptr) (a := 0) rfl, exposeClosure_void.2 h₂', h₃.ext m'.extCalls⟩
      have hst : C.Step (srcL ps) E log (.ret .void k a stk m) none .refused :=
        C.Step.retOutMemMissingRefused (L := srcL ps) (E := E) (log := log) (hs.notInternal hn) hd hx' hno'
      exact ⟨_, hst, .inr (.inr ⟨0, .refused, InvAt.step hU hV hst hinv (fun _ h => by cases h)⟩)⟩

/-- A value `Lc` cannot pass to the environment at any choice of addresses
(no `Cfg.ToAbiRet` at any `withAddrs`): C
cannot either, and goes wrong. With a result object there is no such
value: the value is `.void` (`MSAt.ret`'s condition; in supported typed
source, a fall through the closing `}`), and `Lc` returns any bits at
the pointer result type (`ToAbiRet.missing`). -/
theorem retOutUB_step {am mem : Bool} {vo : Bool} (hR : RetsOKAt fl ps) {i v k a stk m K a' stk' m'}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m))
    (hn : ∀ dst k' a'' stk₀, stk' ≠ .internal dst k' a'' :: stk₀)
    (hno : ¬ ∃ f m₁ r, Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret (m'.withAddrs f) v m₁ r) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.ret v k a stk m) none .wrong := by
  cases hms with
  | retMem _ _ _ _ _ _ _ _ hw => cases hw
  | ret hA hk hrv hs hdc hm hrn =>
    cases hd : a.resDest with
    | none =>
      simp only [hA.resBytes_none hd, Cfg.retPrep_none] at hno
      have hrt := hR _ _ _ _ _ hA.prog (hA.scalar_of_none hd) hA.fn
      obtain ⟨hna, hnc, hnd⟩ := hinv.retNone hd
      refine ⟨_, .retOutUB (hs.notInternal hn) hnd (.inl hna) (fun t ht c hc => by
        simp at ht; subst ht; exact absurd hc (hnc c)) ?_, .inl rfl⟩
      rintro ⟨f, m₁, r, h⟩
      rw [retTyR_nonAtomic hrt] at h
      have := (toAbiRetAt_c hrt h).ext m'.extCalls
      rw [hm.eq_withExt, ← C.Mem.withAddrs_withExt, withExt_withExt] at this
      exact hno ⟨f, _, r, this⟩
    | some p =>
      obtain rfl : v = .void := hrn.resolve_left (by rw [hd]; nofun)
      simp only [Cfg.retPrep_void] at hno
      rw [hA.sigRet_mem hd] at hno
      exact absurd ⟨fun _ => none, _, _, .missing (t := .ptr) (a := 0) rfl⟩ hno

/-- **Returns.** Every step of a matching returning `Lc` state is
matched. -/
theorem ret_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) (hR : RetsOKAt fl ps) (hres : ResumesInt EM)
    {i v k a stk m K a' stk' m' l t'}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m))
    (hlr : LcRes (.ret v K a' stk' m'))
    (hd₀ : ∀ dst K₀ a'' stk₀, stk' = .internal dst K₀ a'' :: stk₀ → a.resDest = none)
    (h : Lc.Step us E log (.ret v K a' stk' m') l t') : MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.ret v k a stk m) l t' := by
  have htm : a'.tmps = [] := by
    cases hms with
    | ret hA => exact hA.tmps
    | retMem _ hA _ _ _ _ _ _ hw => cases hw
  cases h with
  | retInternal _ => rw [htm, List.append_nil]; exact retInternal_step hU hV hres hms hinv hlr (hd₀ _ _ _ _ rfl)
  | retIndetUB hv => exact retIndetUB_step hms hv
  | retOut hn hr hx hrs hsn =>
    rw [htm, List.append_nil] at hx; exact retOut_step hU hV hR hms hinv hn hr hx hrs hsn
  | retOutRefused hn hr hx hno =>
    rw [htm, List.append_nil] at hx hno; exact retOutRefused_step hU hV hR hms hinv hn hr hx hno
  | retOutUB hn hno => exact retOutUB_step hR hms hinv hn hno

end VerifiedCC.Proof.Lower
