/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MemStep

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
`endFull` (`retMemRet_internalMem`; with no value, a fall through the
callee's closing `}`, `retMissing_internalMem`). Its `endFull` is
`memExpr_end`'s. At any `mem`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress
open VerifiedCC.Sem VerifiedCC.C.Mem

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
    (he : ∃ fp, e = .hole fp) (hc : c = .tmps bs₀ .discard) (hk : LowKAt fl X k₀ L B)
    (hK₀ : kflat K₀ = (.endFull :: L, B))
    (hstk : StkRAt EM ps us fl stk₁ stk₁') (hdc : DstChain a''.fn.sig.ret stk₁')
    (h : Lc.Step us E log (.ret (.ptr p) K a' (.internal none K₀ a'' :: stk₁') mL) l t') :
    ReachAt fl EM ps us E i (.ret (.agg bs) k a (.internal e c (k₀.addBases bs₀) a₀ :: stk₁) m, log) l t' := by
  obtain ⟨fp, rfl⟩ := he
  subst hc
  cases h with
  | retIndetUB hI => exact hI.elim
  | retOut hne => exact absurd rfl (hne _ _ _ _)
  | retOutRefused hne => exact absurd rfl (hne _ _ _ _)
  | retOutUB hne => exact absurd rfl (hne _ _ _ _)
  | retInternal =>
    have h₁ : C.Step (srcL ps) E log (.ret (.agg bs) k a (.internal (.hole fp) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ :: stk₁) m)
        none (.expr (.val (.agg bs') fp.settleCall) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ stk₁ (mS.freeAll k.scopes)) :=
      .retInternalMem hrm hp rfl hn hal hps hst .here
    refine .inr ⟨meas .skip K₀, _, .inl (cstep_plusD h₁), .inl ?_⟩
    refine .memExpr hA₀ htm₀ hX hV (.done (n := 0) (n' := 0) (Nat.le_refl _)) (.inr ⟨hbs, rfl⟩) hk ?_ ?_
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
    (he : ∃ fp, e = .hole fp) (hc : c = .tmps bs₀ .discard) (hk : LowKAt fl X k₀ L B)
    (hK₀ : kflat K₀ = (.endFull :: L, B))
    (hstk : StkRAt EM ps us fl stk₁ stk₁') (hdc : DstChain a''.fn.sig.ret stk₁')
    (h : Lc.Step us E log (.ret .void K a' (.internal none K₀ a'' :: stk₁') mL) l t') :
    ReachAt fl EM ps us E i (.ret .void k a (.internal e c (k₀.addBases bs₀) a₀ :: stk₁) m, log) l t' := by
  obtain ⟨fp, rfl⟩ := he
  subst hc
  cases h with
  | retIndetUB hI => exact hI.elim
  | retOut hne => exact absurd rfl (hne _ _ _ _)
  | retOutRefused hne => exact absurd rfl (hne _ _ _ _)
  | retOutUB hne => exact absurd rfl (hne _ _ _ _)
  | retInternal =>
    have h₁ : C.Step (srcL ps) E log (.ret .void k a (.internal (.hole fp) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ :: stk₁) m)
        none (.expr (.val .void fp.settleCall) (.tmps bs₀ .discard) (k₀.addBases bs₀) a₀ stk₁ (m.freeAll k.scopes)) :=
      .retInternalMemMissing hrm hp .here
    refine .inr ⟨meas .skip K₀, _, .inl (cstep_plusD h₁), .inl ?_⟩
    refine .memExpr hA₀ htm₀ hX hV (.done (n := 0) (n' := 0) (Nat.le_refl _)) (.inr ⟨hbs, rfl⟩) hk ?_ ?_
      (Nat.le_refl _) hstk hdc
    · simp [cfg, flatS, hK₀]
    · rw [htm, List.append_nil, ← hsc]; exact (hm.freeAll _).2

end VerifiedCC.Proof.Lower
