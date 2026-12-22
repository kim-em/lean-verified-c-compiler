/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtCtl
import VerifiedCC.Proof.Lower.RetMemFacts

/-!
# The return of a result in memory

`return x;` of a definition whose result is returned in memory
(`LowSAt.retMem`): `Lc` copies `x` into the result object, exposes the
pointer fragments among the stored bytes and returns the object's
address; C reaches its return state `.ret (.agg bs)` and, at once, its
store, exposure, conversion of the address and closure
(`Step.retOutMem`). `MSAt.retMem` relates the two between the copy and
the return to the environment (`RetWin`).

* `retMemWin_reach`: the steps of `Lc` in the windows, after the copy
  (`RetWin.copied`), after the exposure (`RetWin.exposed`) and at the
  return (`RetWin.ret`). The exposure and its failure are C's first
  fallback (`retOutMemShareUB`: no exposure); `Lc`'s return to the
  environment is `retOutMem`, with `Lc`'s exposure, and its failure the
  second fallback (an exposure after which no conversion and closure
  follow).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Frontend

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}

/-- The result object's pointer is pinned in the memory after the store
and in every later one of the windows. -/
theorem retMem_pinned {vo : Bool} {bs k a stk m p n al bs' b off mS mX mL}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p)
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hk : PickKeep mS mX) (hm : MemEq mX mL) :
    Pinned mL p b off ∧ ∃ blk, mS.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
      off + n ≤ blk.size ∧ getBytes blk off n = bs' := by
  obtain ⟨hP, h⟩ := storeAgg_facts hst (by have := hinv.resSize hp hn; omega)
  exact ⟨by rw [← hm]; exact (hP.keep hk).keep (pk_withExt _ _), h⟩

/-- `Lc`'s `exposeFrags` of the result object's address, after the
copy, is C's exposure of the stored bytes. -/
theorem retMem_expose_c {vo : Bool} {bs k a stk m a' P p n al bs' b off mS mL ρ m₁}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hm : MemEq mS mL)
    (h : InstrStep (a'.ctx us) a'.temps (.exposeFrags (.temp resTemp) n) mL ρ m₁) :
    ρ = a'.temps ∧ mS.ExposeFrags bs' (m₁.withExt mS.extDefs) := by
  obtain ⟨hP, blk, hb, -, -, -, hg⟩ := retMem_pinned hinv hp hn hst (PickKeep.refl _) hm
  obtain ⟨s, hns⟩ := hP.norm
  have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
  cases h with
  | exposeFrags he hn' hb' _ _ _ hef =>
    simp only [Expr.eval, hA.resVal p hp, Option.some.injEq, C.Val.ptr.injEq] at he; subst he
    rw [hns] at hn'; cases hn'
    rw [hbL] at hb'; cases hb'
    rw [hg] at hef
    refine ⟨rfl, ?_⟩
    have := hef.ext (d := mS.extDefs)
    rwa [← hm.eq_withExt] at this

/-- C's exposure of the stored bytes is a step of `Lc`'s `exposeFrags`. -/
theorem retMem_expose_lc {vo : Bool} {bs k a stk m a' P p n al bs' b off mS mL M}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hm : MemEq mS mL) (hef : mS.ExposeFrags bs' M) :
    InstrStep (a'.ctx us) a'.temps (.exposeFrags (.temp resTemp) n) mL a'.temps (M.withExt mL.extDefs) := by
  obtain ⟨hP, blk, hb, h1, h2, h3, hg⟩ := retMem_pinned hinv hp hn hst (PickKeep.refl _) hm
  obtain ⟨s, hns⟩ := hP.norm
  have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
  have hev : (Expr.temp (t := .ptr) resTemp).eval (a'.ctx us) a'.temps = some (.ptr p) := by
    simp [Expr.eval, hA.resVal p hp]
  have := hef.ext (d := mL.extDefs)
  rw [hm] at this
  exact .exposeFrags hev hns hbL h1 h2 h3 (by rw [hg]; exact this)

theorem cfg_window {S : St} {K B : Lc.Cont} {L : List St} {x : St} (h : cfg S K = (x :: L, B))
    (hs : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')) {us : List Lc.Unit} {E : C.EnvSpec}
    {log : List C.Event} {a : Lc.Act} {stk : List Lc.Frame} {m : C.Mem} {l : Option C.Event} {t : Lc.State}
    (hst : Lc.Step us E log (.stmt S K a stk m) l t) :
    l = none ∧ ∃ S' K', t = .stmt S' K' a stk m ∧ cfg S' K' = (x :: L, B) ∧ meas S' K' < meas S K := by
  obtain ⟨rfl, S', K', rfl, hc, hlt⟩ := stutter_cfg hst hs
  exact ⟨rfl, S', K', rfl, hc.trans h, hlt⟩

/-- **The steps of `Lc` in the windows of the return of a result in
memory** (`MSAt.retMem`, `RetWin`). -/
theorem retMemWin_reach {vo : Bool} (hU : Progress.UnitsAt fl vo (srcL ps)) (hV : ObjsNoVol ps)
    {log i t l t' bs k a stk m a' stk' P p n al bs' b off mS}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty = some n)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty bs bs')
    (hst : m.StoreAgg n al p bs' b off mS) (hs : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn.sig.ret stk')
    (hw : RetWin p n k.scopes bs' mS a' stk' i t) (h : Lc.Step us E log t l t') :
    ReachAt fl EM ps us E i (.ret (.agg bs) k a stk m, log) l t' := by
  have hne := cNotInternal_of_res hinv hp
  have hn' := notInternal_of_res (EM := EM) hinv hp hs
  have hsig := hA.sigRet_mem hp
  cases hw with
  | @copied S K L B mL hc hsc hm hi =>
    by_cases hstu : Stutter S K
    · obtain ⟨rfl, S', K', rfl, hc', hlt⟩ := cfg_window hc hstu h
      exact reach_stay (.retMem hp hA hn hal hps hst hs hdc (.copied hc' hsc hm (Nat.le_refl _))) (by omega)
    obtain ⟨rfl, hK⟩ := head_of_cfg hstu hc
    cases h with
    | instr hi' =>
      obtain ⟨rfl, hef⟩ := retMem_expose_c hinv hp hA hn hst hm hi'
      refine reach_stay (.retMem hp hA hn hal hps hst hs hdc
        (.exposed (by rw [cfg_skip, hK]) hsc hef (memEq_withExt _ _) (Nat.le_refl _))) ?_
      simp only [meas, stSize] at hi ⊢; omega
    | instrUB _ _ hno =>
      refine reach_wrong (.retOutMemShareUB hne hp rfl hn hal hps hst (.inl ?_))
      rintro ⟨m₁', -, -, -, hef, -, -⟩
      exact hno ⟨_, _, retMem_expose_lc hinv hp hA hn hst hm hef⟩
    | vol hv => cases hv
    | volUB hv => cases hv
    | call hc => cases hc
    | callUB hc => cases hc
  | @exposed S K L B mX mL hc hsc hef hm hi =>
    by_cases hstu : Stutter S K
    · obtain ⟨rfl, S', K', rfl, hc', hlt⟩ := cfg_window hc hstu h
      exact reach_stay (.retMem hp hA hn hal hps hst hs hdc (.exposed hc' hsc hef hm (Nat.le_refl _))) (by omega)
    obtain ⟨rfl, hK⟩ := head_of_cfg hstu hc
    have hev : (Expr.temp (t := .ptr) resTemp).eval (a'.ctx us) a'.temps = some (.ptr p) := by
      simp [Expr.eval, hA.resVal p hp]
    cases h with
    | retSome hv =>
      simp only [hev, Option.some.injEq] at hv; subst hv
      refine reach_stay (i' := 0) (.retMem hp hA hn hal hps hst hs hdc (.ret ?_ hef hm)) ?_
      · rw [scopes_kflat, hK]; exact hsc
      · simp only [meas, stSize] at hi; omega
    | retSomeUB hv => simp [hev] at hv
  | @ret K mX mL hsc hef hm =>
    obtain ⟨hPL, -⟩ := retMem_pinned hinv hp hn hst (pk_exposeFrags hef) hm
    cases h with
    | retInternal => exact absurd rfl (hn' _ _ _ _)
    | retIndetUB => exact absurd rfl (hn' _ _ _ _)
    | @retOut _ _ _ _ _ m₁ r m₃ sn _ hr hx hsn =>
      rw [hsig] at hr
      obtain ⟨w, rfl, hto, hcl⟩ := retAbi_c_of_lc (T := (srcL ps).target) (cs := (srcL ps).comps a.unit)
        (es := (srcL ps).enums a.unit) (t := a.fn.type.ret) (bs := bs) hPL hr hx
      have hto' := hto.ext (d := mX.extDefs)
      rw [← hm.eq_withExt] at hto'
      have hcl' := hcl.ext (d := mX.extDefs)
      rw [freeAll_ext, hsc] at hcl'
      have hstep : C.Step (srcL ps) E log (.ret (.agg bs) k a stk m) (some (.retOut (some (.mk 64 w)) sn))
          (.wait (C.recordEv stk (.retOut (some (.mk 64 w)) (C.Snapshot.restrict sn m₃.sharedMask)))
            (m₃.withExt mX.extDefs).recordRet) :=
        C.Step.retOutMem (L := srcL ps) (E := E) (log := log) hne hp rfl hn hal hps hst hef hto' hcl' (hsn.ext _)
      refine Matched.reach (vo := vo) ⟨_, hstep, .inr (.inr ⟨0, .wait (hs.recordEv _) (fun r => (hdc.any hn' r).recordEv _)
        (memEq_withExt m₃.recordRet mX.extDefs), ?_⟩)⟩
      exact InvAt.step hU hV hstep hinv (fun m₄ h₄ => by
        cases h₄
        exact (objPos_exposeClosure hcl' (objPos_freeAll _ (objPos_toAbi hto'
          (objPos_exposeFrags hef (objPos_storeAgg hst (ret_objPos hinv))))) : ObjPos (m₃.withExt mX.extDefs)))
    | retOutUB _ hno =>
      refine reach_wrong (.retOutMemShareUB hne hp rfl hn hal hps hst (.inr ⟨mX, hef, ?_⟩))
      rintro ⟨m₂, r, m₃, hto, -⟩
      have hto' := hto.ext (d := mL.extDefs)
      rw [hm] at hto'
      cases hto' with
      | ptr h1 h2 => exact hno ⟨_, _, by rw [hsig]; exact .val (.ptr h1 h2)⟩

end VerifiedCC.Proof.Lower
