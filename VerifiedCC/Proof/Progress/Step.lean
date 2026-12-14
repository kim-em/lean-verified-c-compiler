/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Jumps

/-!
# A state satisfying the invariant is not stuck

`SInv.progress`: a state of units of the first slice (`Units`) that
satisfies the progress invariant and the jump invariant (`JInv`) is final, undefined behaviour or an
environment violation, or has a step, by its form: statements,
expressions (`expr_step`) and their values, returns, and the
environment's turn.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open CFrontend CFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec}

/-- A subobject lies inside its object. -/
theorem subobject_bound {T : Target} {ty sty : QualType} {path : List SubobjectStep} {off N : Nat}
    (h : subobject T ty path = some (off, sty)) (hN : C.sizeOf T ty.ty = some N) :
    ∃ n, C.sizeOf T sty.ty = some n ∧ off + n ≤ N := by
  unfold subobject at h
  split at h
  · cases h; exact ⟨N, hN, by omega⟩
  · rename_i n₀ _ _ i
    split at h
    · rename_i hi
      obtain ⟨sz, hsz, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      obtain ⟨t, _, _⟩ := sty
      have hq : C.sizeOf T t = some sz := by
        replace hsz : scalarSize T t = some sz := hsz
        simp only [scalarSize] at hsz
        cases t <;> simp at hsz <;> subst hsz <;> rfl
      replace hsz : scalarSize T t = some sz := hsz
      replace hN : (scalarSize T t).map (n₀ * ·) = some N := hN
      simp only [hsz, Option.map_some, Option.some.injEq] at hN
      refine ⟨sz, hq, ?_⟩
      rw [← hN]
      have : (i + 1) * sz ≤ n₀ * sz := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      exact this
    · cases h
  · cases h

/-- **Progress** of a state satisfying the invariant. -/
theorem SInv.progress (hU : Units L) {log : List Event} {s : State} (hs : SInv L s) (hj : JInv s) :
    (openLTS L E).final (s, log) ∨ (openLTS L E).ub (s, log) ∨ (openLTS L E).envBad (s, log) ∨
      ∃ l s', Step L E log s l s' := by
  cases s with
  | wrong => exact .inr (.inl trivial)
  | envWrong => exact .inr (.inr (.inl trivial))
  | halted => exact .inl trivial
  | wait stk m =>
    refine .inr (.inr (.inr ?_))
    by_cases hc : ContractOK E log stk (.exit 0 [])
    · exact ⟨_, _, .exit hc .nil⟩
    · exact ⟨_, _, .envBad (ev := .exit 0 []) (.inr ⟨m, .nil, hc⟩)⟩
  | ret v k a stk m =>
    refine .inr (.inr (.inr ?_))
    by_cases hi : ∃ e c k' a' stk', stk = .internal e c k' a' :: stk'
    · obtain ⟨e, c, k', a', stk', rfl⟩ := hi
      by_cases hp : Passable m v
      · obtain ⟨-, -, hfr⟩ := hs
        obtain ⟨-, -, -, -, -, h1, -⟩ := hfr _ (List.mem_cons_self ..)
        obtain ⟨fp, hpl⟩ := hole_plug e (by omega)
        obtain ⟨e', hpe⟩ := hpl (.val v fp.settle)
        exact ⟨_, _, .retInternal hp hpe⟩
      · exact ⟨_, _, .retIndetUB hp⟩
    · have hne : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk' := fun e c k' a' stk' h =>
        hi ⟨e, c, k', a', stk', h⟩
      by_cases hr : ∃ m₁ r, ToAbiRet L m a.fn.type.ret.ty v m₁ r
      · obtain ⟨m₁, r, hto⟩ := hr
        obtain ⟨hm₁, -⟩ := MemOK.pres hs (toAbiRet_pres hto)
        obtain ⟨hm₂, -⟩ := MemOK.freeAll (bs := k.scopes) (cur := []) (by simpa using hm₁)
        obtain ⟨m₃, hcl⟩ := exposeClosure_exists [v] hm₂.1
        exact ⟨_, _, .retOut hne hto hcl⟩
      · exact ⟨_, _, .retOutUB hne hr⟩
  | expr e c k a stk m =>
    refine .inr (.inr (.inr ?_))
    obtain ⟨-, -, P, B, -, he, hh, hl, hc, -⟩ := hs
    cases hd : e.done with
    | none => exact expr_step E he hh hd
    | some fp₀ =>
      cases e with
      | val v fp =>
        cases c with
        | discard => exact ⟨_, _, .discardV⟩
        | ite t e' =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .iteV ht⟩
          | none => exact ⟨_, _, .condUB (.inl ⟨_, _, rfl⟩) ht⟩
        | whileCond c' b' =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .whileV ht⟩
          | none => exact ⟨_, _, .condUB (.inr (.inl ⟨_, _, rfl⟩)) ht⟩
        | doCond b' c' =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .doV ht⟩
          | none => exact ⟨_, _, .condUB (.inr (.inr (.inl ⟨_, _, rfl⟩))) ht⟩
        | forCond x y z =>
          cases ht : truth m v with
          | some b => exact ⟨_, _, .forV ht⟩
          | none => exact ⟨_, _, .condUB (.inr (.inr (.inr ⟨_, _, _, rfl⟩))) ht⟩
        | forStep => exact ⟨_, _, .forStepV⟩
        | switchCond _ => exact hc.elim
        | ret =>
          by_cases hv : v = .void
          · subst hv
            cases hvd : isVoid a.fn.type.ret.ty
            · exact ⟨_, _, .retMissingUB hvd⟩
            · exact ⟨_, _, .retV fun _ => hvd⟩
          · exact ⟨_, _, .retV fun h => absurd h hv⟩
        | init b off ty =>
          obtain ⟨⟨c', al⟩, hca⟩ := Option.isSome_iff_exists.1 (show (accessOf L.target ty).isSome = true from hc)
          by_cases hst : ∃ m', m.Initialise c' al (.blk b off) v b off m'
          · obtain ⟨m', hst⟩ := hst
            exact ⟨_, _, .initV hca hst⟩
          · exact ⟨_, _, .initUB hca hst⟩
      | loc p fp =>
        cases c with
        | discard => exact ⟨_, _, .discardL⟩
        | _ => exact False.elim (hl.resolve_left fun h => by cases h)
      | _ => simp [RExpr.done] at hd
  | stmt st k a stk m =>
    refine .inr (.inr (.inr ?_))
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    cases st with
    | expr e => exact ⟨_, _, .exprS⟩
    | init x steps =>
      obtain ⟨hx, ty, hty, -⟩ := hg.init
      obtain ⟨lv, hlv, -⟩ := varTy_localVar hty
      obtain ⟨b, -, hb⟩ := hk.bound x hx
      exact ⟨_, _, .initS hb hlv⟩
    | block xs body =>
      by_cases hal : ∃ a' m' bs, AllocLocals L a m xs.toList a' m' bs
      · obtain ⟨a', m', bs, hal⟩ := hal
        exact ⟨_, _, .block hal⟩
      · refine ⟨_, _, .blockUB (fun x hx => ?_) hal⟩
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (hg.block.2.1 x hx)
        obtain ⟨lv, hlv, -⟩ := varTy_localVar hty
        exact ⟨lv, hlv, hact.sizes lv (localVar_mem hlv)⟩
    | ite c t e => exact ⟨_, _, .iteS⟩
    | «while» c body => exact ⟨_, _, .whileS⟩
    | doWhile body c => exact ⟨_, _, .doS⟩
    | «for» cond step body =>
      cases cond with
      | some c => exact ⟨_, _, .forS⟩
      | none => exact ⟨_, _, .forNone⟩
    | ret e =>
      cases e with
      | some e => exact ⟨_, _, .retSome⟩
      | none => exact ⟨_, _, .retNone⟩
    | null =>
      cases k with
      | stop => exact ⟨_, _, .nullStop⟩
      | seq rest k =>
        cases rest with
        | nil => exact ⟨_, _, .nullSeqEnd⟩
        | cons s rest => exact ⟨_, _, .nullSeq⟩
      | endBlock => exact ⟨_, _, .nullEnd⟩
      | loopWhile => exact ⟨_, _, .nullWhile⟩
      | loopDo => exact ⟨_, _, .nullDo⟩
      | endSwitch => exact ⟨_, _, .nullSwitch⟩
      | loopFor cond step body k =>
        cases step with
        | some e => exact ⟨_, _, .nullForStep⟩
        | none => exact ⟨_, _, .nullFor⟩
      | initRest b ty steps k =>
        cases steps with
        | nil => exact ⟨_, _, .initNil⟩
        | cons st rest =>
          obtain ⟨hsteps, ⟨x, lv, hx, hb, hlv, hty⟩, hk'⟩ := hk
          obtain ⟨h₁, -⟩ := hsteps st (List.mem_cons_self ..)
          cases st with
          | store path e =>
            simp only [Typed1.initStep] at h₁
            split at h₁
            · rename_i off sty hsub
              exact ⟨_, _, .initStore (i := 0) rfl (by rw [hU.target]; exact hsub)⟩
            · cases h₁
          | zero path =>
            simp only [Typed1.initStep] at h₁
            split at h₁
            · rename_i off sty hsub
              replace hsub : subobject L.target ty path.toList = some (off, sty) := by
                rw [hU.target]; exact hsub
              obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hb
              rw [hlv] at hlv'
              cases hlv'
              rw [hty] at hsz
              obtain ⟨n, hn, hle⟩ := subobject_bound hsub hsz
              obtain ⟨b', hb'm, hb'⟩ := GoodK.bound hk' x hx
              rw [hb] at hb'
              cases hb'
              obtain ⟨blk', hblk', hal, -⟩ := hm.2.1.2 b (List.mem_append_left _ hb'm)
              rw [hblk] at hblk'
              cases hblk'
              exact ⟨_, _, .initZero (i := 0) rfl hsub hn hblk hal hle⟩
            · cases h₁
          | string => simp [Typed1.initStep] at h₁
    | «break» =>
      obtain ⟨bs, k', h⟩ := inLoop_breakOut (k := k) (by simpa [Typed1.jumps] using hj.1)
      exact ⟨_, _, .breakS h⟩
    | «continue» =>
      obtain ⟨bs, k', h⟩ := inLoop_continueAt (k := k) (by simpa [Typed1.jumps] using hj.1)
      exact ⟨_, _, .continueS h⟩
    | _ => exact absurd hg.1 (by simp [Typed1.stmt])

end VerifiedCC.Proof.Progress
