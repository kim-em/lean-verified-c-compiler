/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDone

/-!
# The return of a call returned in memory into its caller

A callee with a result object (`a.resDest = some p`) whose caller is
suspended in a call returned in memory at statement position
(`FrameRAt.internalMem`, `MemSuspRAt`): once `Lc` has copied the result
into the object (`RetWin.ret`), its `ret` pops to the caller, discarding
the address (`Lc.Step.retInternal`, no destination); C stores the result
and plugs it into the caller's hole (`C.Step.retInternalMem`), and the
two are matched again by `MSAt.memExpr` with the call's value back
(`MemMRAt.done`), its temporaries still alive (`.tmps`), the target at
the code after the call: the assignment's `copy`, if any, then `endFull`
(`retMemRet_internalMem`; with no value, a fall through the
callee's closing `}`, `retMissing_internalMem`). Its `endFull` is
`memExpr_end`'s. At any `mem`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress
open VerifiedCC.Sem VerifiedCC.C.Mem

/-- **A suspended match is at no context with temporaries**: an
expression with a hole suspended in an ordinary call (`EMatch.susp`)
has none (`.tmps`), which only a call returned in memory adds. With
`Progress.ResOK`, a callee with a result object has no such caller
(`susp_not_res`). -/
def NoTmpsSusp (EM : EMatch) : Prop :=
  ∀ X e c k a dst code B a' (_ : C.Mem), EM.susp X e c k a dst code B a' → e.holes ≠ 0 → c.tmpsOf = []

theorem fullR_tmpsOf {fl : Bool} {G rt X c k r n tail B} (h : FullRAt fl G rt X c k r n tail B) : c.tmpsOf = [] := by
  cases h <;> rfl

theorem decR_tmpsOf {fl : Bool} {X c k t code B} (h : DecRAt fl X c k t code B) : c.tmpsOf = [] := by
  cases h <;> rfl

/-- **The expression match is `NoTmpsSusp`**: the suspended expression,
its hole plugged (`hole_plug`, `Plug.plugRet`) with `.void`, a value for
every destination, is `FullMAt`, whose contexts (`FullRAt`, `DecRAt`)
have no temporaries. -/
theorem exprMatch_noTmpsSusp (fl : Bool) (us : List Lc.Unit) : NoTmpsSusp (exprMatchAt fl us) := by
  intro X e c k a dst code B a' m hs hh
  obtain ⟨fp, hp⟩ := hole_plug e hh
  obtain ⟨_, hp⟩ := hp (.val .void fp.settleCall)
  obtain ⟨e', hr⟩ := hp.plugRet
  have hd : DstOK dst .void := by
    rcases dst with _ | ⟨t, x⟩
    · rfl
    · cases t <;> simp [DstOK, RetVal, TyOK]
  rcases hs fp e' .void m hr hd with ⟨_, _, _, _, _, -, -, hf⟩ | ⟨_, _, _, -, -, hd⟩ |
    ⟨_, _, _, _, _, _, _, -, -, -, -, hf⟩
  · exact fullR_tmpsOf hf
  · exact decR_tmpsOf hd
  · exact fullR_tmpsOf hf

/-- **A callee with a result object has no ordinary suspended caller**
(`NoTmpsSusp`, `Progress.ResOK`: its caller's context holds the object's
block among its temporaries). -/
theorem susp_not_res {EM : EMatch} (hN : NoTmpsSusp EM) {L : C.Linked} {m : C.Mem} {a a₀ : C.Act} {e c k stk p}
    {X dst code B a'} (hr : Progress.ResOK L m a (.internal e c k a₀ :: stk)) (hp : a.resDest = some p)
    (hs : EM.susp X e c k a₀ dst code B a') (hh : e.holes ≠ 0) : False := by
  rcases hr.1 with h | ⟨b, -, hb, -⟩
  · rw [hp] at h; cases h
  · rw [hN _ _ _ _ _ _ _ _ _ m hs hh] at hb; cases hb

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool}

/-- **The return into a caller suspended in a call returned in memory**:
`Lc`'s `ret` of the result's address (`RetWin.ret`) to the caller's
`.internal none K₀` frame (`FrameRAt.internalMem`'s fields), against C's
`retInternalMem`. -/
theorem retMemRet_internalMem {E : C.EnvSpec} {log : List C.Event} {i l t' bs k a e c k₀ bs₀ a₀ stk₁ m a' a'' stk₁'
    p n al bs' b off mS K K₀ mL P₀} {X : SCtx} {L B}
    (hrm : C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = true)
    (hp : a.resDest = some p)
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty bs bs')
    (hst : m.StoreAgg n al p bs' b off mS) (htm : a'.tmps = []) (hsc : K.scopes = k.scopes) (hm : MemEq mS mL)
    (hA₀ : ActRAt fl ps us P₀ a₀ { a'' with tmps := [] }) (htm₀ : a''.tmps = bs₀) (hbs : bs₀ ≠ [])
    (hX : X.E = (funcCtx Target.x86_64_linux P₀ a₀.body).E) (hV : X.vars = funcVars a₀.body)
    {post} (he : MemHoleAt X.E (a''.ctx us) a''.temps bs₀ e post) (hc : c = .tmps bs₀ .discard) (hk : LowKAt fl X k₀ L B)
    (hK₀ : kflat K₀ = (post ++ .endFull :: L, B))
    (hro : ∃ b, p = .blk b 0 .whole ∧ b ∈ bs₀ ∧ Progress.TmpBlk (srcL ps) a m b)
    (hstk : StkRAt EM ps us fl stk₁ stk₁') (hdc : DstChain a''.fn stk₁')
    (h : Lc.Step us E log (.ret (.ptr p) K a' (.internal none K₀ a'' :: stk₁') mL) l t') :
    ReachAt fl EM ps us E i (.ret (.agg bs) k a (.internal e c (k₀.addBases bs₀) a₀ :: stk₁) m, log) l t' := by
  obtain ⟨W, fp, n₀, n₀', rfl, hW, hptr⟩ := he
  subst hc
  -- The result object, for an assignment's `copy`: the callee stored
  -- the value's bytes into it (`StoreAgg`), which freeing the callee's
  -- blocks keeps (`freeAll_keep`).
  have hval : MemValAt a''.temps (mS.freeAll k.scopes) bs₀ post (.agg bs') := by
    cases hW with
    | top => simp [MemValAt]
    | assignR =>
      obtain ⟨bt, rfl, hpt⟩ := hptr
      obtain ⟨b, rfl, hb, -, blk, hblk, hkd, hty, hsz, -⟩ := hro
      simp only [List.mem_singleton] at hb; subst hb
      cases hst with
      | @mk blkS hres hbS _ hlen =>
        cases hres with
        | blk hb₁ _ _ _ _ =>
          rw [hblk] at hbS; cases hbS
          obtain ⟨blk', hb', hc', hk', ht', hs'⟩ := freeAll_keep k.scopes ((m.commit (.blk b 0 .whole) true).update b
            (C.Mem.setBytes blk 0 bs')) (b := b) (blk := C.Mem.setBytes blk 0 bs') (by simp [update_blocks])
          intro bs'' h''; cases h''
          have hnz : n = blk.size := by rw [hn] at hsz; cases hsz; rfl
          refine ⟨b, blk', rfl, hpt, hb', by rw [hk']; exact hkd, by rw [ht']; exact hty, by rw [hs']; simp [C.Mem.setBytes]; omega, ?_⟩
          apply List.ext_getElem (by simp [C.Mem.getBytes])
          intro j h₁ h₂
          simp [C.Mem.getBytes, hc', C.Mem.setBytes, h₁]
  cases h with
  | retIndetUB hI => exact hI.elim
  | retOut hne => exact absurd rfl (hne _ _ _ _)
  | retOutRefused hne => exact absurd rfl (hne _ _ _ _)
  | retOutUB hne => exact absurd rfl (hne _ _ _ _)
  | retInternal =>
    have h₁ : C.Step (srcL ps) E log (.ret (.agg bs) k a (.internal (W.plug (.hole fp)) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ :: stk₁) m)
        none (.expr (W.plug (.val (.agg bs') fp.settleCall)) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ stk₁ (mS.freeAll k.scopes)) :=
      .retInternalMem hrm hp rfl hn hal hps hst (W.plugRet _ _)
    obtain ⟨n₁, hle, hW'⟩ := hW.done
    refine .inr ⟨meas .skip K₀, _, .inl (cstep_plusD h₁), .inl ?_⟩
    refine .memExpr hA₀ htm₀ hX hV (.done (n := n₁) hle) hW' hval (.inr ⟨hbs, rfl⟩) hk ?_ ?_
      (Nat.le_refl _) hstk hdc
    · simp [cfg, flatS, hK₀]
    · rw [htm, List.append_nil, hsc]; exact (hm.freeAll _).2

/-- **The return of no value into a caller suspended in a call returned
in memory** (`MSAt.ret` at `.void` of a callee with a result object, a
fall through its closing `}`): `Lc`'s `ret` to the caller's
`.internal none K₀` frame, against C's `retInternalMemMissing`. -/
theorem retMissing_internalMem {E : C.EnvSpec} {log : List C.Event} {i l t' k a e c k₀ bs₀ a₀ stk₁ m a' a'' stk₁'
    p K K₀ mL P₀} {X : SCtx} {L B}
    (hrm : C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = true)
    (hp : a.resDest = some p) (htm : a'.tmps = []) (hsc : k.scopes = K.scopes) (hm : MemEq m mL)
    (hA₀ : ActRAt fl ps us P₀ a₀ { a'' with tmps := [] }) (htm₀ : a''.tmps = bs₀) (hbs : bs₀ ≠ [])
    (hX : X.E = (funcCtx Target.x86_64_linux P₀ a₀.body).E) (hV : X.vars = funcVars a₀.body)
    {post} (he : MemHoleAt X.E (a''.ctx us) a''.temps bs₀ e post) (hc : c = .tmps bs₀ .discard) (hk : LowKAt fl X k₀ L B)
    (hK₀ : kflat K₀ = (post ++ .endFull :: L, B))
    (hstk : StkRAt EM ps us fl stk₁ stk₁') (hdc : DstChain a''.fn stk₁')
    (h : Lc.Step us E log (.ret .void K a' (.internal none K₀ a'' :: stk₁') mL) l t') :
    ReachAt fl EM ps us E i (.ret .void k a (.internal e c (k₀.addBases bs₀) a₀ :: stk₁) m, log) l t' := by
  obtain ⟨W, fp, n₀, n₀', rfl, hW, -⟩ := he
  subst hc
  cases h with
  | retIndetUB hI => exact hI.elim
  | retOut hne => exact absurd rfl (hne _ _ _ _)
  | retOutRefused hne => exact absurd rfl (hne _ _ _ _)
  | retOutUB hne => exact absurd rfl (hne _ _ _ _)
  | retInternal =>
    have h₁ : C.Step (srcL ps) E log (.ret .void k a (.internal (W.plug (.hole fp)) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ :: stk₁) m)
        none (.expr (W.plug (.val .void fp.settleCall)) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ stk₁ (m.freeAll k.scopes)) :=
      .retInternalMemMissing hrm hp (W.plugRet _ _)
    obtain ⟨n₁, hle, hW'⟩ := hW.done
    refine .inr ⟨meas .skip K₀, _, .inl (cstep_plusD h₁), .inl ?_⟩
    refine .memExpr hA₀ htm₀ hX hV (.done (n := n₁) hle) hW'
      (memValAt_of_notAgg fun _ h => by cases h) (.inr ⟨hbs, rfl⟩) hk ?_ ?_
      (Nat.le_refl _) hstk hdc
    · simp [cfg, flatS, hK₀]
    · rw [htm, List.append_nil, ← hsc]; exact (hm.freeAll _).2

end VerifiedCC.Proof.Lower
