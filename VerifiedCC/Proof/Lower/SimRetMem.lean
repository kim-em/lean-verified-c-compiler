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
  return (`RetWin.ret`). A successful exposure of `Lc` advances to
  `RetWin.exposed` while C waits; a failed one (`Lc.Step.exposeRefused`)
  is a refusal of `Lc`, matched by no C step (`reach_refused`), and the
  exposure's operand, the result object's address, is never at fault
  (`retMem_exposeFails`). At the return, `Lc`'s return to the
  environment is C's `retOutMem`, with `Lc`'s exposure, and `Lc`'s
  refusal is matched by no C step; `Lc` is never undefined there, as its
  return has its shape at a choice of addresses (`retMem_lcShape`);
* `retMem_retOut_c`, `retMemRet_step`: the last window from its data
  alone, with no invariant (`SimRetMemTests` instantiates them);
* `retMem_run`: the `copy`, from the statement `return x;` (`StRAt.run`
  of `LowSAt.retMem`): C runs `return x;`, and either fails on the way
  (where the lvalue conversion has no reduction, `exprAggUB` makes it
  `.wrong`) or reaches `.ret (.agg bs)`; then either C cannot store
  into the result object, and can step to the environment's violation
  (`retOutMemGone`), or its store is the `copy`'s.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Frontend

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}

/-- `Lc`'s `exposeFrags` of the result object's address, after the
copy, is C's exposure of the stored bytes. -/
theorem retMem_expose_c {vo : Bool} {bs k a stk m a' P p n al bs' b off mS mL ρ m₁}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hm : MemEq mS mL)
    (h : InstrStep (a'.ctx us) a'.temps (.exposeFrags (.temp resTemp) n) mL ρ m₁) :
    ρ = a'.temps ∧ mS.ExposeFrags bs' (m₁.withExt mS.extCalls) := by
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
    have := hef.ext (d := mS.extCalls)
    rwa [← hm.eq_withExt] at this

/-- C's exposure of the stored bytes is a step of `Lc`'s `exposeFrags`. -/
theorem retMem_expose_lc {vo : Bool} {bs k a stk m a' P p n al bs' b off mS mL M}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hm : MemEq mS mL) (hef : mS.ExposeFrags bs' M) :
    InstrStep (a'.ctx us) a'.temps (.exposeFrags (.temp resTemp) n) mL a'.temps (M.withExt mL.extCalls) := by
  obtain ⟨hP, blk, hb, h1, h2, h3, hg⟩ := retMem_pinned hinv hp hn hst (PickKeep.refl _) hm
  obtain ⟨s, hns⟩ := hP.norm
  have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
  have hev : (Expr.temp (t := .ptr) resTemp).eval (a'.ctx us) a'.temps = some (.ptr p) := by
    simp [Expr.eval, hA.resVal p hp]
  have := hef.ext (d := mL.extCalls)
  rw [hm] at this
  exact .exposeFrags hev hns hbL h1 h2 h3 (by rw [hg]; exact this)

/-- **The exposure's operand is never at fault** after the copy: where
C's exposure of the stored bytes has no witness, `Lc`'s exposure fails
(`Cfg.ExposeFails`), at the result object, a live object holding them. -/
theorem retMem_exposeFails {vo : Bool} {bs k a stk m a' P p n al bs' b off mS mL}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hm : MemEq mS mL) (hno : ¬ ∃ M, mS.ExposeFrags bs' M) :
    Cfg.ExposeFails (fun e => e.eval (a'.ctx us) a'.temps) mL (.exposeFrags (.temp resTemp) n) := by
  obtain ⟨hP, blk, hb, h1, h2, h3, hg⟩ := retMem_pinned hinv hp hn hst (PickKeep.refl _) hm
  obtain ⟨s, hns⟩ := hP.norm
  have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
  refine ⟨p, b, off, s, blk, by simp [Expr.eval, hA.resVal p hp], hns, hbL, h1, h2, h3, ?_⟩
  rintro ⟨M, hef⟩
  rw [hg] at hef
  have := hef.ext (d := mS.extCalls)
  rw [← hm.eq_withExt] at this
  exact hno ⟨_, this⟩

theorem cfg_window {S : St} {K B : Lc.Cont} {L : List St} {x : St} (h : cfg S K = (x :: L, B))
    (hs : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')) {us : List Lc.Unit} {E : C.EnvSpec}
    {log : List C.Event} {a : Lc.Act} {stk : List Lc.Frame} {m : C.Mem} {l : Option C.Event} {t : Lc.State}
    (hst : Lc.Step us E log (.stmt S K a stk m) l t) :
    l = none ∧ ∃ S' K', t = .stmt S' K' a stk m ∧ cfg S' K' = (x :: L, B) ∧ meas S' K' < meas S K := by
  obtain ⟨rfl, S', K', rfl, hc, hlt⟩ := stutter_cfg hst hs
  exact ⟨rfl, S', K', rfl, hc.trans h, hlt⟩

/-- **`Lc`'s return of the result object's address to the environment
is C's `retOutMem`** at the last window (`RetWin.ret`), from the window's
data alone: C stores the padded bytes `bs'` (`StoreAgg`), exposes them
as `Lc` did (`ExposeFrags`), converts the address as `Lc` does (`ToAbi`,
`retAbi_c_of_lc`), completes the closure rooted at the returned
aggregate value `.agg bs` that `Lc`'s closure rooted at the address
completes (`exposeClosure_ptr_agg`), and resolves the shared bytes as
`Lc` does (`RevealShared`), with `Lc`'s snapshot. -/
theorem retMem_retOut_c {L : C.Linked} {E : C.EnvSpec} {log bs k a stk m p n al bs' b off mS mX mL}
    {K : Lc.Cont} {m₁ r m₃ m₄ sn}
    (hne : ∀ e c k' a'' stk₀, stk ≠ .internal e c k' a'' :: stk₀) (hp : a.resDest = some p)
    (hn : C.objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n) (hn0 : 0 < n)
    (hal : C.objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty bs bs')
    (hst : m.StoreAgg n al p bs' b off mS) (hsc : K.scopes = k.scopes) (hef : mS.ExposeFrags bs' mX)
    (hm : MemEq mX mL) (hr : Cfg.ToAbiRet mL (some .ptr) (.ptr p) m₁ r)
    (hx : (m₁.freeAll K.scopes).ExposeClosure [.ptr p] m₃) (hrs : m₃.RevealShared m₄) (hsn : m₄.SnapOK sn) :
    ∃ w, r = some (.mk 64 w) ∧
      C.ToAbi L.target (L.comps a.unit) (L.enums a.unit) mX (.pointer a.fn.type.ret) (.ptr p)
        (m₁.withExt mX.extCalls) (.mk 64 w) ∧
      ((m₁.withExt mX.extCalls).freeAll k.scopes).ExposeClosure [.agg bs] (m₃.withExt mX.extCalls) ∧
      (m₃.withExt mX.extCalls).RevealShared (m₄.withExt mX.extCalls) ∧
      C.Step L E log (.ret (.agg bs) k a stk m) (some (.retOut r sn))
        (.wait (C.recordEv stk (.retOut r (C.Snapshot.restrict sn m₄.sharedMask))) (m₄.withExt mX.extCalls).recordRet) := by
  have hPL : Pinned mL p b off := by
    rw [← hm]; exact (((storeAgg_facts hst hn0).1).keep (pk_exposeFrags hef)).keep (pk_withExt _ _)
  obtain ⟨w, rfl, hto, hcl⟩ := retAbi_c_of_lc (T := L.target) (cs := L.comps a.unit) (es := L.enums a.unit)
    (t := a.fn.type.ret) (bs := bs) hPL hr hx
  have hto' := hto.ext (d := mX.extCalls)
  rw [← hm.eq_withExt] at hto'
  have hcl' := hcl.ext (d := mX.extCalls)
  rw [freeAll_ext, hsc] at hcl'
  have hrs' := hrs.ext (d := mX.extCalls)
  exact ⟨w, rfl, hto', hcl', hrs', C.Step.retOutMem (L := L) (E := E) (log := log) hne hp rfl hn hal hps hst hef hto'
    hcl' hrs' (hsn.ext _)⟩

/-- **Every step of `Lc` at the last window is matched** (`retMem_retOut_c`),
from the window's data, the two stacks having no internal frame on top
and `Lc`'s return having its shape at some choice of addresses (`hsh`,
`retMem_lcShape`), with no invariant: `Lc` refuses, or it returns to the
environment, which is C's `retOutMem` with the same event, and comes
with C's conversion of the address, closure and resolution of the
shared bytes (which `retMemWin_reach` uses to re-establish `InvAt`).
`Lc` is not undefined there: it converts the address at the choice
`hsh` gives. -/
theorem retMemRet_step {L : C.Linked} {us : List Lc.Unit} {E : C.EnvSpec} {log l t' bs k a stk m a' stk' p n al bs' b
    off mS K mX mL}
    (hne : ∀ e c k' a'' stk₀, stk ≠ .internal e c k' a'' :: stk₀)
    (hn' : ∀ dst K' a'' stk₀, stk' ≠ .internal dst K' a'' :: stk₀) (hp : a.resDest = some p)
    (hn : C.objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n) (hn0 : 0 < n)
    (hal : C.objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty bs bs')
    (hst : m.StoreAgg n al p bs' b off mS) (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = [])
    (hsc : K.scopes = k.scopes) (hef : mS.ExposeFrags bs' mX) (hm : MemEq mX mL)
    (hsh : ∃ f m₁ r m₃, Cfg.ToAbiRet (mL.withAddrs f) (some .ptr) (.ptr p) m₁ r ∧
      (m₁.freeAll K.scopes).ExposeClosure [.ptr p] m₃)
    (h : Lc.Step us E log (.ret (.ptr p) K a' stk' mL) l t') :
    (l = none ∧ t' = .refused) ∨
      ∃ (r : Option C.AbiVal) (sn : C.Snapshot) (m₁ m₃ m₄ : C.Mem) (w : BitVec 64), l = some (.retOut r sn) ∧
        r = some (.mk 64 w) ∧
        t' = .wait (Lc.recordEv stk' (.retOut r (C.Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet ∧
        C.ToAbi L.target (L.comps a.unit) (L.enums a.unit) mX (.pointer a.fn.type.ret) (.ptr p)
          (m₁.withExt mX.extCalls) (.mk 64 w) ∧
        ((m₁.withExt mX.extCalls).freeAll k.scopes).ExposeClosure [.agg bs] (m₃.withExt mX.extCalls) ∧
        (m₃.withExt mX.extCalls).RevealShared (m₄.withExt mX.extCalls) ∧
        C.Step L E log (.ret (.agg bs) k a stk m) l
          (.wait (C.recordEv stk (.retOut r (C.Snapshot.restrict sn m₄.sharedMask))) (m₄.withExt mX.extCalls).recordRet) := by
  cases h with
  | retInternal => exact absurd rfl (hn' _ _ _ _)
  | retIndetUB => exact absurd rfl (hn' _ _ _ _)
  | @retOut _ _ _ _ _ m₁ r m₃ m₄ sn _ hr hx hrs hsn =>
    rw [htm, List.append_nil] at hx
    rw [hsig] at hr
    obtain ⟨w, rfl, hto', hcl', hrs', hstep⟩ :=
      retMem_retOut_c (E := E) (log := log) hne hp hn hn0 hal hps hst hsc hef hm hr hx hrs hsn
    exact .inr ⟨_, sn, m₁, m₃, m₄, w, rfl, rfl, rfl, hto', hcl', hrs', hstep⟩
  | retOutRefused => exact .inl ⟨rfl, rfl⟩
  | retOutUB _ hno =>
    rw [hsig] at hno
    obtain ⟨f, m₁, r, -, h₁, -⟩ := hsh
    exact absurd ⟨f, m₁, r, h₁⟩ hno

/-- **The steps of `Lc` in the windows of the return of a result in
memory** (`MSAt.retMem`, `RetWin`). -/
theorem retMemWin_reach {vo : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false⟩ (srcL ps)) (hV : ObjsVolOK ps) (hAN : ∀ P ∈ (srcL ps).units, Progress.AutoNoVol (srcL ps).target P)
    {log i t l t' bs k a stk m a' stk' P p n al bs' b off mS}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty bs bs')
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
    | instrUB _ _ hno _ hnf =>
      by_cases hx : ∃ M, mS.ExposeFrags bs' M
      · obtain ⟨M, hx⟩ := hx
        exact absurd ⟨_, _, retMem_expose_lc hinv hp hA hn hst hm hx⟩ hno
      · exact absurd (retMem_exposeFails hinv hp hA hn hst hm hx) hnf
    | exposeRefused => exact reach_refused (by simp only [meas, stSize] at hi; omega)
    | vol hv => cases hv
    | atomVol hv => cases hv
    | volUB hv => cases hv
    | call hc => cases hc
    | callUB hc => cases hc
    | vaArgPlacedUB hva => cases hva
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
      refine reach_stay (i' := 1) (.retMem hp hA hn hal hps hst hs hdc (.ret ?_ hef hm Nat.one_pos)) ?_
      · rw [scopes_kflat, hK]; exact hsc
      · simp only [meas, stSize] at hi; omega
    | retSomeUB hv => simp [hev] at hv
  | @ret K mX mL hsc hef hm hi0 =>
    rcases retMemRet_step (E := E) (log := log) hne hn' hp hn (by have := hinv.resSize hp hn; omega) hal hps hst hsig
        hA.tmps hsc hef hm (retMem_lcShape K.scopes hinv hp hn hst hef hm) h with
      ⟨rfl, rfl⟩ | ⟨r, sn, m₁, m₃, m₄, w, rfl, -, rfl, hto', hcl', hrs', hstep⟩
    · exact reach_refused hi0
    · refine Matched.reach (vo := vo) ⟨_, hstep, .inr (.inr ⟨0, .wait (hs.recordEv _) (fun r => (hdc.any hn' r).recordEv _)
        (memEq_withExt m₄.recordRet mX.extCalls), ?_⟩)⟩
      exact InvAt.step hU hV hAN hstep hinv (fun m₅ h₅ => by
        cases h₅
        exact (objPos_revealShared hrs' (objPos_exposeClosure hcl' (objPos_freeAll _ (objPos_toAbi hto'
          (objPos_exposeFrags hef (objPos_storeAgg hst (ret_objPos hinv)))))) : ObjPos (m₄.withExt mX.extCalls)))

/-! ### The copy -/

/-- What the typing of `return x;` says when the result is returned in
memory (`Typed.retMem`): the result goes in memory, and `x` and the
conversion's value are of the result's type. -/
theorem typed_retMem_facts {Y : Typed.Ctx} {ret : QualType} {x : String} {xt : QualType} {xc xl cf fe rp}
    {t : QualType} {tc tl}
    (h : Typed.retMem Y ret (.mk (.conv .lvalue (.mk (.var (.local x)) xt xc xl) cf fe rp) t tc tl) = true) :
    C.retInMem Y.T Y.P.composites Y.P.enums ret.ty = true ∧ (∃ vt, Y.varTy x = some vt ∧ vt.ty = ret.ty) ∧ t.ty = ret.ty := by
  simp only [Typed.retMem, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h5⟩ := h
  obtain ⟨vt, hvt, hv⟩ := (Option.any_eq_true _ _).1 h2
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv
  exact ⟨h1, ⟨vt, hvt, hv.2⟩, h5⟩

/-- **The copy of `return x;` into the result object** (`LowSAt.retMem`,
at its `copy`): C returns the bytes of `x` (`Step.retSome`, `Red.unfold`,
`Red.localVar`, `Red.loadAgg`, `Step.retV`). The source comes first:
where the lvalue conversion of `x` has no reduction, C goes wrong
(`Step.exprAggUB`, `silentBad_of_redWrong`), and a silent failure on the way
is C's too; otherwise C reaches `.ret (.agg bs)`. Only then is the
destination checked: if the result object cannot be stored into there,
C can step to the environment's violation (`retOutMemGone`). Otherwise
C's store (`StoreAgg`, of the bytes with their padding zeroed:
`PadStore`, `padStore_of`) is the `copy`'s, which then has a step: C's
resolution of the result object's address gives one at alignment 1
(`resolve_align1`) at the same block and offset as the `copy`'s
(`resolve_det`), `x`'s object is the
source, of the result's size, at offset 0, so it overlaps the result
object only exactly, and neither touches a volatile byte (`LocalNoVol`,
`InvAt.resNoVolHit`). -/
theorem retMem_run {vo : Bool} (hS : SettingAt fl vo ps us) (hU : Progress.UnitsAt ⟨fl, vo, false⟩ (srcL ps))
    {log i S K a' stk' m' v xt xc xl fc fe rp ty c l k a stk m l' t' P X n₀ code ad n₁ L B kk sz}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hty : ty.ty = .composite kk) (hsz : C.objSize X.E.T X.E.P.composites X.E.P.enums ty.ty = some sz)
    (hl : LowLAt X.E fl (.mk (.var (.local v)) xt xc xl) n₀ code ad n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (flatS (.seq (seqList code) (.seq (.instr (.copy (.temp resTemp) ad sz
        (aggPad X.E.T X.E.P.composites X.E.P.enums kk sz))) (.seq (.instr (.exposeFrags (.temp resTemp) sz))
          (.ret (some ⟨.ptr, .temp resTemp⟩))))) ++ L, B))
    (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hinv : InvAt fl vo ps (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l)))
      k a stk m))
    (hn : ¬ Stutter S K) (h : Lc.Step us E log (.stmt S K a' stk' m') l' t') :
    ReachAt fl EM ps us E i (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l)))
      k a stk m, log) l' t' := by
  cases hl with
  | «local» hsl =>
  simp only [seqList, flatS, List.nil_append, List.cons_append] at hc
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  -- The facts of the return, from the invariant.
  obtain ⟨-, hact, P', B', hP', hg, hk'⟩ := hinv.sinv
  replace hk' := Progress.goodK_of hk' (by nostop)
  have hcs : (srcL ps).comps a.unit = P.composites := CStep.comps_of_unit hA.prog
  have hes : (srcL ps).enums a.unit = P.enums := CStep.enums_of_unit hA.prog
  have hPP : P' = P := by
    have h₁ := hA.prog; rw [show ps[a.unit]? = some P' from hP'] at h₁; cases h₁; rfl
  subst hPP
  obtain ⟨cc, hcc⟩ : ∃ cc, a.fn.type.ret.ty = .composite cc := by
    by_cases hr : ∃ cc, a.fn.type.ret.ty = .composite cc
    · exact hr
    · exact absurd hty (ret_notComp_of_typedAt hg.1 (fun k hk => hr ⟨k, hk⟩) _)
  obtain ⟨x', xt', xc', xl', cf', fe', rp', t', tc', tl', heq, hxt, hxv, hxB⟩ := hg.retMem hcc
  simp only [Ast.Expr.mk.injEq, ExprNode.conv.injEq, ExprNode.var.injEq, VarRef.local.injEq] at heq
  obtain ⟨⟨-, ⟨e1, e2, e3, e4⟩, e5, e6, e7⟩, e8, e9, e10⟩ := heq
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  obtain ⟨hrim, ⟨vt, hvt, hvty⟩, htyr⟩ := typed_retMem_facts (typed_retMem_of_comp hg.1 hcc)
  have hsm : a.resDest.isSome := by rw [← hA.res]; exact hrim
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsm
  obtain ⟨hlo, -, hal₀, hnv, hcopy⟩ := Progress.act_memFacts hU hact hsm
  obtain ⟨al, hal⟩ := Option.isSome_iff_exists.1 hal₀
  rw [hX] at hsz
  have hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some sz := by
    rw [hcs, hes, ← htyr]; exact hsz
  obtain ⟨bx, hbxk, hbx⟩ := Progress.GoodKAt.bound hk' v hxB
  obtain ⟨lv, blkx, hlv, hblkx, hszx⟩ := hact.bound v bx hbx
  obtain ⟨lv', hlv', hlvt⟩ := Progress.varTy_localVar hvt
  rw [hlv] at hlv'; cases hlv'
  rw [hlvt, hvty, hn] at hszx; cases hszx
  have h16 : 16 < blkx.size := C.objSize_gt16_of_retInMem (T := (srcL ps).target) (cs := (srcL ps).comps a.unit)
    (es := (srcL ps).enums a.unit) (by rw [hcs, hes]; exact hrim) hn
  -- C's run to the return state.
  have hxty : xt.ty = .composite cc := hxt.trans hcc
  have hage : Progress.AggOK (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp)
      ty :=
    ⟨hxv, hnv xt hxt hxv, ⟨cc, hxty⟩, by show (C.objSize _ _ _ xt.ty).isSome = true; rw [hxt, hn]; rfl⟩
  have hrs : RStar (srcL ps) a (.src (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l)) m
      (.op (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty [.loc (.blk bx 0 .whole) []]) m :=
    (RStar.single (RStep.red (C.Red.unfold rfl))).trans
      (RStar.single ((RStep.red (C.Red.localVar hbx)).ctx (isCtx_one _ _)))
  have hs₁ : C.Step (srcL ps) E log (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp)
      ty c l))) k a stk m) none
      (.expr (.src (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l)) .ret k a stk m) := .retSome
  by_cases hL : ¬ ∃ r m₁, C.Red ⟨srcL ps, a⟩
      (.op (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty [.loc (.blk bx 0 .whole) []]) m r m₁
  · exact .inl (silentBad_prepend (s' := (_, log)) ⟨hs₁, by simp⟩ (silentBad_of_redWrong (K := id) IsCtx.id hrs
      (.inr ⟨_, _, _, rfl, by simp [C.RExpr.done], Progress.aggOK_in hage _, hL⟩)))
  rw [Classical.not_not] at hL
  obtain ⟨r, m₁, hr⟩ := hL
  cases hr with
  | @loadAgg _ _ _ _ _ _ _ _ _ _ bS oS _ _ _ hv hnvl hc' hn' hal' hla hcl => ?_
  | load _ hacc =>
    have hacc' : C.accessOf Target.x86_64_linux _ xt = _ := hacc
    rw [Progress.accessOf_composite hxty] at hacc'; cases hacc'
  | loadNullptr _ ht =>
    have ht' : xt.ty = .nullptr := ht
    rw [hxty] at ht'; cases ht'
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | defer hs => simp [C.storeLhs] at hs
  cases hla with
  | @mk blkS hres hblkS =>
  have hn'' : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) xt.ty = some _ := hn'
  rw [hxt, hn] at hn''; cases hn''
  cases hres with
  | blk hbS hlive hobj hsz1 hagn =>
  rw [hblkx] at hbS; cases hbS
  have hr1 : C.Red ⟨srcL ps, a⟩ (.op (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty [.loc (.blk bx 0 .whole) []]) m
      (.val (.agg (C.Mem.getBytes blkx 0 blkx.size)) ([] ++ C.aggBits bx 0 blkx.size ++ C.aggTouches false bx 0 blkx.size))
      m :=
    .loadAgg hv hnvl hc' hn' hal' (.mk (.blk hblkx hlive hobj hsz1 hagn) hblkx) hcl
  -- The return state.
  have hrv : C.Step (srcL ps) E log (.expr (.val (.agg (C.Mem.getBytes blkx 0 blkx.size))
      ([] ++ C.aggBits bx 0 blkx.size ++ C.aggTouches false bx 0 blkx.size)) .ret k a stk m) none
      (.ret (.agg (C.Mem.getBytes blkx 0 blkx.size)) k a stk m) := .retV (fun h => by cases h)
  have hrun : Plus (C.openLTS (srcL ps) E)
      (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l))) k a stk m, log) []
      (.ret (.agg (C.Mem.getBytes blkx 0 blkx.size)) k a stk m, log) ∨
      SilentBad (C.openLTS (srcL ps) E)
        (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l))) k a stk m, log) := by
    have hs₁' : (C.openLTS (srcL ps) E).step
        (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l))) k a stk m, log) none
        (.expr (.src (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l)) .ret k a stk m, log) :=
      ⟨hs₁, by simp⟩
    have hrv' : (C.openLTS (srcL ps) E).step (.expr (.val (.agg (C.Mem.getBytes blkx 0 blkx.size))
        ([] ++ C.aggBits bx 0 blkx.size ++ C.aggTouches false bx 0 blkx.size)) .ret k a stk m, log) none
        (.ret (.agg (C.Mem.getBytes blkx 0 blkx.size)) k a stk m, log) := ⟨hrv, by simp⟩
    rcases hrs.plus_of_step (E := E) (c := .ret) (k := k) (stk := stk) (log := log) (RStep.red hr1) with h₁ | h₁
    · exact .inl (Plus.step hs₁' (by simpa using h₁.star.trans (Star.single hrv')))
    · exact .inr (silentBad_prepend (s' := (_, log)) ⟨hs₁, by simp⟩ h₁)
  rcases hrun with hrun | hb
  rotate_left
  · exact .inl hb
  have hinv₄ := InvAt.star hU hS.objs hS.novol hS.autoNoVol hrun.star hinv
  have hne := cNotInternal_of_res hinv₄ hp
  -- The destination check.
  by_cases hw : ¬ ∃ b off blk, C.Mem.Resolve m (m.norm p) blkx.size al b off ∧ m.blocks b = some blk ∧
      blk.WritableBytes off blkx.size
  · exact .inl (silentBad_of_star hrun.star ⟨(.envWrong, log), Star.single (l := none)
      ⟨.retOutMemGone (v := .agg _) hne hp (fun h => by cases h) hn hal hw, by simp⟩, .inr trivial⟩)
  rw [Classical.not_not] at hw
  obtain ⟨b, off, blk, hR, hB, hW⟩ := hw
  -- The padding.
  have hkk : a.fn.type.ret.ty = .composite kk := htyr.symm.trans hty
  have hpad : ∀ o, o ∈ aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size ↔
      o < blkx.size ∧ C.PadAt (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty o := by
    intro o
    rw [hX, mem_aggPad, hkk, hcs, hes]
    rw [hcs, hes, hkk] at hcopy
    exact and_congr_right fun _ => Frontend.padB_iff _ _ _ hcopy
  have hlen : (C.Mem.getBytes blkx 0 blkx.size).length = blkx.size := by simp [C.Mem.getBytes]
  have hps : C.PadStore (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty (C.Mem.getBytes blkx 0 blkx.size)
      (zeroPad (aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size) (C.Mem.getBytes blkx 0 blkx.size)) := by
    refine Frontend.padStore_of hlo (zeroPad_length _ _) fun j hj => ?_
    rw [zeroPad_getElem?, List.getElem?_eq_getElem hj]
    by_cases hpj : C.PadAt (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty j
    · exact .inr ⟨hpj, by simp [(hpad j).2 ⟨by omega, hpj⟩]⟩
    · exact .inl ⟨hpj, by simp [show j ∉ aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size from fun h => hpj ((hpad j).1 h).2]⟩
  have hst := C.Mem.StoreAgg.mk (m := m) (n := blkx.size) (al := al) (p := p)
    (bs := zeroPad (aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size) (C.Mem.getBytes blkx 0 blkx.size)) hR hB hW
    (by rw [zeroPad_length, hlen])
  have hsc : B.scopes = k.scopes := (lowK_scopes hk).symm
  -- The `copy`'s premises.
  have hmb : m'.blocks = m.blocks := hm.blocks.symm
  have hnorm : ∀ q, m'.norm q = m.norm q := fun q => by rw [← hm]; rfl
  have hRL : ∀ {q n al b off}, C.Mem.Resolve m q n al b off → C.Mem.Resolve m' q n al b off := fun h => by
    rw [← hm]; exact h.ext _
  have hevd : (Expr.temp (t := .ptr) resTemp).eval (a'.ctx us) a'.temps = some (.ptr p) := by
    simp [Expr.eval, hA.resVal p hp]
  have hevs : ∀ {sl}, X.E.slotOf v = some sl → (Expr.slot sl).eval (a'.ctx us) a'.temps = some (.ptr (.blk bx 0 .whole)) := by
    intro sl hsl
    have := (hA.atomR hS.lower).slot v sl (by rw [← hX]; exact hsl)
    rw [hbx] at this
    simp [Expr.eval, this]
  have hdst : IR.NoVolHit m' b off blkx.size :=
    (hinv₄.resNoVolHit hp hn (by omega) hR).of_blocks hmb
  have hsrc : IR.NoVolHit m' bx 0 blkx.size :=
    ((hinv.stmtNoVol hS.novol hbx hlv (AutoVolTy.not_of_composite (by rw [hlvt, hvty, hcc]))).hit 0
      blkx.size).of_blocks hmb
  have hdisj : b ≠ bx ∨ off + blkx.size ≤ 0 ∨ 0 + blkx.size ≤ off ∨ off = 0 := by
    by_cases hbb : b = bx
    · subst hbb
      rw [hblkx] at hB; cases hB
      have := (resolve_live hR hblkx).2.2
      exact .inr (.inr (.inr (by omega)))
    · exact .inl hbb
  have hmS : MemEq ((m.commit p true).update b (C.Mem.setBytes blk off
        (zeroPad (aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size) (C.Mem.getBytes blkx 0 blkx.size))))
      (((m'.commit p true).commit (.blk bx 0 .whole) true).update b (C.Mem.setBytes blk off
        (zeroPad (aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size) (C.Mem.getBytes blkx 0 blkx.size)))) :=
    memEq_upd (memEq_commit hm p true) b _
  have hcopyL : ∀ {sl}, X.E.slotOf v = some sl → InstrStep (a'.ctx us) a'.temps (.copy (.temp resTemp) (.slot sl) blkx.size
      (aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size)) m' a'.temps
      (((m'.commit p true).commit (.blk bx 0 .whole) true).update b (C.Mem.setBytes blk off
        (zeroPad (aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size) (C.Mem.getBytes blkx 0 blkx.size)))) := fun hsl =>
    .copy (by omega) (fun o ho => ((hpad o).1 ho).1) hevd (hevs hsl) (by rw [hnorm]; exact hRL (resolve_align1 hR))
      (hRL (resolve_align1 (.blk hblkx hlive hobj hsz1 hagn))) (by rw [hmb]; exact hB) hW (by rw [hmb]; exact hblkx)
      hdisj hdst hsrc
  have hreach : ∀ {M}, MemEq ((m.commit p true).update b (C.Mem.setBytes blk off
        (zeroPad (aggPad X.E.T X.E.P.composites X.E.P.enums kk blkx.size) (C.Mem.getBytes blkx 0 blkx.size)))) M →
      ReachAt fl EM ps us E i (.stmt (.ret (some (.mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l)))
        k a stk m, log) none (.stmt .skip K a' stk' M) := fun hM =>
    .inr ⟨_, _, .inl hrun, .inl (.retMem hp hA hn hal hps hst hstk hd
      (.copied (by rw [cfg_skip, hK]) hsc hM (Nat.le_refl _)))⟩
  cases h with
  | instr hi =>
    generalize hN : blkx.size = N at hi
    cases hi with
    | @copy _ _ _ pd ps' bd od bs' os blkd blks _ _ _ _ hd' hs' hRd hRs hbd _ hbs _ =>
      subst hN
      rw [hevd] at hd'; cases hd'
      rw [hevs hsl] at hs'; cases hs'
      rw [hnorm] at hRd
      obtain ⟨rfl, rfl⟩ := resolve_det hR hRd
      have hRs' : C.Mem.Resolve m' (.blk bx 0 .whole) _ 1 bs' os := hRs
      cases hRs'
      rw [hmb, hB] at hbd; cases hbd
      rw [hmb, hblkx] at hbs; cases hbs
      exact hreach hmS
    | copyZero => omega
  | instrUB _ _ hno => exact absurd ⟨_, _, hcopyL hsl⟩ hno
  | vol hv => cases hv
  | atomVol hv => cases hv
  | volUB hv => cases hv
  | call hc => cases hc
  | callUB hc => cases hc
  | vaArgPlacedUB hva => cases hva

end VerifiedCC.Proof.Lower
