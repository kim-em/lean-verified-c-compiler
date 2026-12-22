/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwnMore
import VerifiedCC.Proof.Lower.ExprSteps
import VerifiedCC.Proof.Lower.CallSearch
import VerifiedCC.Proof.Lower.StepPartsProof

/-!
# The expression-step theorem from its parts

`exprMatch_step_of (h : StepPartsAt fl) (hMid : MidStepAt fl)
(hEnter : MidEnterAt fl)` proves the expression-step theorem for
`exprMatchAt fl`, at either flag, from the parts `h` and the two seams
`hMid` and `hEnter`: the heads' typing at the flag is the invariant's
(`InvAt.typed`, `TInvAt ps fl`). `exprMatch_step` supplies the parts
(`stepPartsAt`), leaving the seams, and `exprMatch_step_all`
(`ExprMidEnter.lean`) the seams too (`midStep_holds`, `midEnter_holds`).
Its `false` instance gives `ExprFacts.step`, which takes the `false`
setting (`Setting`); at `true` it is a theorem of its own, for the
assembly. From a matched expression state (`MSAt.expr`) and a target
step from a statement `S` with `NotCall S` (so no step of a call
instruction, `callUB` included, which the calls' proof covers):

* a stuttering target step keeps the match (`exprStep_stutter`);
* the mid-stage of a combined redex (`MidMAt`) is `hMid` (lane A21);
* `FullMAt`'s decided loop condition and ready condition are `h.dec`
  and `h.ready`; with the operand's code all run, `h.done`;
* otherwise the operand's code has a first statement. `MRAt.decomp` finds
  its head: C goes wrong on the way, or reaches the head by
  memory-preserving redex steps. A member designator's `ptrAdd`
  (`OwnLAt`) is C's `Red.member` when its premises hold, and otherwise
  C goes wrong (`ownL_step`; a null base, as in `p->x` with `p` null,
  C17 6.5.2.3p4, 6.5.3.2p4). A combined head's load is `hEnter` (lane
  A21), of `StepOutAt`; its proof `midEnter_holds` reaches `MidMAt`, or
  C silently goes wrong (as for `++*p` with `p` null, 6.5.3.2p4). At `__builtin_trap()`
  the target traps, and C traps too, unless a state on the way, or the
  one with the trap, has conflicting accesses, where C silently goes
  wrong (`RStar.trap`; C17 6.5p2). Every other head has `HeadOKAt`
  (`own_headOK`): the target's step, in the lowered memory, is one in
  C's (`codeStep_memEq`), so C goes wrong, or reaches an expression that
  matches the code after the step, which the decomposition's context
  (`MCtxAt`) lifts to the whole operand. The target's index decreases
  (`codeStep_meas`), so C's steps (`RStar.star`) may be none.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-! ### A statement of an operand's code -/

/-- The first statements of a head's own code: an instruction other than
a volatile access, or an `ite`. -/
def CodeHead : St → Prop
  | .instr i => Cfg.isVol i = false
  | .ite .. => True
  | _ => False

section
variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- A list of statements starting with a non-volatile instruction or an `ite`. -/
def HeadOf : List St → Prop
  | s :: _ => CodeHead s
  | [] => False

theorem HeadOf.cons {c : List St} (h : HeadOf c) : ∃ s rest, c = s :: rest ∧ CodeHead s := by
  cases c with
  | nil => exact h.elim
  | cons s rest => exact ⟨s, rest, rfl, h⟩

theorem headOf_setsFrom (n : Nat) (es : List AExpr) (i : Instr) (hv : Cfg.isVol i = false) :
    HeadOf (Overflow.setsFrom n es ++ [.instr i]) := by
  cases es with
  | nil => exact hv
  | cons e es => obtain ⟨t, e⟩ := e; first | exact rfl | exact trivial

/-- A head of a volatile access (`OwnAt.vload`, `vstore`): its own code is
the one volatile instruction, a `vload` of a volatile lvalue conversion
or a `vstore` of a simple assignment to a volatile lvalue. -/
def VolHead (k : C.RExpr) (c : List St) : Prop :=
  ∃ i, c = [.instr i] ∧ Cfg.isVol i = true ∧
    ((∃ e cf fe rp ty kid, k = .op (.conv .lvalue e cf fe rp) ty [kid] ∧ e.ty.quals.volatile = true ∧
        (∀ q, ty.ty ≠ .composite q) ∧ ∃ t, ∃ x : Temp t, ∃ p al rk, i = .vload x p al rk) ∨
      ∃ lv rv ty kl kr, k = .op (.assign lv rv) ty [kl, kr] ∧ lv.ty.quals.volatile = true ∧
        ∃ t p, ∃ v : Expr t, ∃ al, i = .vstore p v al)

/-- **A head's own code starts with a non-volatile instruction or an
`ite`** (`HeadOf`), or is
the `trap` of `__builtin_trap()`, or is a volatile access's
(`VolHead`); at either flag. -/
theorem OwnAt.headOf {fl : Bool} {k n c r n'} (ho : OwnAt X G ρ m fl k n c r n') :
    HeadOf c ∨ (∃ ty nm fe, k = .op (.builtin .trap ⟨[]⟩ nm fe) ty [] ∧ c = [.trap]) ∨ VolHead k c := by
  cases ho with
  | vload _ hs _ hv => exact .inr (.inr ⟨_, rfl, rfl, .inl ⟨_, _, _, _, _, _, rfl, hv, styOf?_noComp hs, _, _, _, _, _, rfl⟩⟩)
  | vstore _ _ _ _ hv => exact .inr (.inr ⟨_, rfl, rfl, .inr ⟨_, _, _, _, _, rfl, hv, _, _, _, _, rfl⟩⟩)
  | cond h =>
    left
    cases h with
    | logAnd _ hc | logOr _ hc | condVoid _ _ hc | condVal _ _ hc => cases hc <;> first | exact rfl | exact trivial
    | _ => first | exact rfl | exact trivial
  | ptrConv h =>
    left
    cases h with
    | conv _ _ hx => cases hx <;> first | exact rfl | exact trivial
    | neg => first | exact rfl | exact trivial
  | ovf h => left; cases h <;> exact headOf_setsFrom _ _ _ rfl
  | copy h => left; cases h <;> first | exact rfl | exact trivial
  | va h => left; cases h <;> first | exact rfl | exact trivial
  | logNot _ hc | toBool _ hc => left; cases hc <;> first | exact rfl | exact trivial
  | logRight _ _ _ hsb => left; cases hsb <;> first | exact rfl | exact trivial
  | trap => exact .inr (.inl ⟨_, _, _, rfl, rfl⟩)
  | fltConv _ _ _ _ hst _ => left; cases hst <;> first | exact rfl | exact trivial
  | _ => left; first | exact rfl | exact trivial

/-- A step of a statement of an operand's code, in the lowered memory,
is one in a C memory equal to it but for `extDefs`. -/
theorem codeStep_memEq {s s' : St} {ρ' : Cfg.Temps} {mC mL mL' : C.Mem} (hm : MemEq mC mL)
    (h : CodeStep G ρ mL s ρ' mL' s') : ∃ mC', CodeStep G ρ mC s ρ' mC' s' ∧ MemEq mC' mL' := by
  cases h with
  | instr hi =>
    obtain ⟨h₁, h₂⟩ := hi.memEq hm
    exact ⟨_, .instr h₁, h₂⟩
  | ite he hb => exact ⟨mC, .ite he (by rw [← truth_memEq_lc hm]; exact hb), hm⟩

theorem codeStuck_memEq {s : St} {mC mL : C.Mem} (hm : MemEq mC mL) (h : CodeStuck G ρ mL s) :
    CodeStuck G ρ mC s := by
  cases s with
  | instr i => exact ⟨h.1, instrStuck_memEq hm h.2⟩
  | ite c _ _ => exact fun v hv => by rw [← truth_memEq_lc hm]; exact h v hv
  | _ => exact h.elim

/-- A step of a statement setting temporaries from `lo` keeps those below. -/
theorem codeStep_agree {s s' : St} {ρ' : Cfg.Temps} {m' : C.Mem} {lo hi : Nat} (h : CodeStep G ρ m s ρ' m' s')
    (hw : WritesIn lo hi [s]) : AgreeBelow lo ρ ρ' := by
  cases h with
  | instr hi' => exact instrStep_temps hi' fun x hx => (hw _ (List.mem_singleton_self _) x (by simp [stWrites, hx])).1
  | ite => exact AgreeBelow.refl _

/-- The target's index decreases by a step of a statement. -/
theorem codeStep_meas {s s' : St} {ρ' : Cfg.Temps} {m' : C.Mem} (h : CodeStep G ρ m s ρ' m' s') (K : Lc.Cont) :
    meas s' K < meas s K := by
  cases h with
  | instr => simp [meas, stSize]
  | ite => rename_i b _ _; cases b <;> simp [meas, stSize] <;> omega

end

/-- **The target's step at a statement of an operand's code**: a step
of the statement (`CodeStep`), or none, and the target goes wrong. -/
theorem lcStep_code {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {s K a' stk' mL l t'}
    (hs : CodeHead s) (hnc : NotCall s) (hst : Lc.Step us E log (.stmt s K a' stk' mL) l t') :
    l = none ∧ ((∃ ρ' mL' s', CodeStep (a'.ctx us) a'.temps mL s ρ' mL' s' ∧
        t' = .stmt s' K { a' with temps := ρ' } stk' mL') ∨
      (CodeStuck (a'.ctx us) a'.temps mL s ∧ t' = .wrong)) := by
  cases s with
  | instr i =>
    have hi := hnc i rfl
    cases hst with
    | instr h => exact ⟨rfl, .inl ⟨_, _, _, .instr h, rfl⟩⟩
    | instrUB h₁ _ h₂ => exact ⟨rfl, .inr ⟨⟨h₁, h₂⟩, rfl⟩⟩
    | call h => cases h <;> simp [Cfg.isCall] at hi
    | callUB h₁ => rw [hi] at h₁; cases h₁
    | vol hv => have h' := hv.isVol; rw [show Cfg.isVol i = false from hs] at h'; cases h'
    | volUB hv => rw [show Cfg.isVol i = false from hs] at hv; cases hv
  | ite c s₁ s₂ =>
    cases hst with
    | ite he hb => exact ⟨rfl, .inl ⟨_, _, _, .ite he hb, rfl⟩⟩
    | iteUB h => exact ⟨rfl, .inr ⟨h, rfl⟩⟩
  | _ => exact hs.elim

/-! ### The step of a member's offset -/

/-- An offset C's pointer arithmetic adds to a pointer is below `2 ^ 63`
(it stays within a block, `addrBound`). -/
theorem ptrAdd_nat_small {m : C.Mem} (hw : C.MInv m) {q q' : C.Ptr} {k : Nat} (h : m.PtrAdd q k q') : k < 2 ^ 63 := by
  have hb' : C.Mem.addrBound = 2 ^ 47 := rfl
  suffices ∀ j : Int, m.PtrAdd q j q' → j = k → k < 2 ^ 63 from this _ h rfl
  intro j h hj
  cases h with
  | blk hb _ _ _ _ h₂ => have := block_size_le hw hb; omega
  | ambZero => omega
  | ambUp hb _ _ h₂ => have := block_size_le hw hb; omega
  | ambDown _ _ h₁ => omega

/-- A member's `ptrAdd` commits by the structure's size (`memberWhole`),
as `Red.member` does, also when that size is 0 (then by the offset, which
is 0 too). -/
theorem ptrAddCommit_member {cs : Array Ast.Composite} {c sz off : Nat} (hsz : C.compSize cs c = some sz)
    (hle : off ≤ sz) : ptrAddCommit (memberWhole cs c) (off : Int) = sz := by
  by_cases h0 : 0 < sz
  · simp [memberWhole, hsz, Option.filter, h0, ptrAddCommit]
  · have : sz = 0 := by omega
    subst this
    have : off = 0 := by omega
    subst this
    simp [memberWhole, hsz, Option.filter, ptrAddCommit]

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **A member's `ptrAdd`** (the head of a designator, `OwnLAt`): C's
`Red.member` when its premises hold; otherwise C goes wrong (`Wrongs`).
`Red.member` needs two pointer additions to succeed: by the member's
offset, and by the whole aggregate's size (`Mem.PtrAdd`), so that the
base has live object provenance and the aggregate's bytes fit in its
block. Whether an object of the aggregate's type is there is not
checked (`docs/C-SEMANTICS.md`, C17 6.5.2.3p4, a deliberate
difference). It fails on a null base (`p->x` with `p` null, 6.5.3.2p4),
a base whose object's lifetime has ended (6.2.4p2), a member outside
the block, or a block too small for the aggregate (a 4-byte block as
the base of an 8-byte structure); or C's catch-up on the operand goes
wrong first. -/
-- vol := false: generalised by c-2a-iii-2c
theorem ownL_step {fl : Bool} (hA : AtomR X G L a) (hw : C.MInv m) (hcs : L.comps a.unit = X.P.composites)
    {h n c p n'} (ho : OwnLAt X G ρ m fl h n c p n') (hg : GR L a h) (ht : TRAt Y fl false h) :
    ∃ s, c = [s] ∧ WritesIn n n' [s] ∧ CodeHead s ∧ NotCall s ∧
      (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' →
        Wrongs L a h m ∨ ∃ h', RStar L a h m h' m' ∧ MLAt X G ρ' m' fl h' n (flatS s') p n') ∧
      (CodeStuck G ρ m s → Wrongs L a h m) := by
  cases ho with
  | @member e cc i ty k n p₀ n₁ mb hk hmb =>
  obtain ⟨hn, hg', ht'⟩ := kid1 hg ht
  have hn := nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hb := MLAt.bounds hk
  have hK := isCtx_one (.member e cc i) ty
  refine ⟨_, rfl, by simpa using (WritesIn.nil (lo := n) (hi := n₁ + 1)).append (.instr (by simp [Instr.dst]; omega)),
    rfl, fun _ h => by cases h; rfl, ?_⟩
  rcases MLAt.catchUp hA hk rfl hg' ht' with ⟨q, fp, hsk, hq⟩ | hwk
  rotate_left
  · exact ⟨fun _ _ _ _ => .inl (hwk.ctx hK), fun _ => hwk.ctx hK⟩
  have hsk' := hsk.ctx hK
  have hnr : (¬ ∃ r' m'', C.Red ⟨L, a⟩ (.op (.member e cc i) ty [.loc q fp]) m r' m'') →
      Wrongs L a (.op (.member e cc i) ty [k]) m := fun hr =>
    Wrongs.pre hsk' (Wrongs.of_nored (inSlice1 rfl hn) hr)
  refine ⟨fun ρ' m' s' hs => ?_, fun hst => ?_⟩
  · cases hs with
    | instr hi =>
    cases hi with
    | @ptrAdd _ _ _ _ q₁ j q' _ _ hp hj _ hpa =>
    rw [hq] at hp; cases hp
    by_cases hr : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.member e cc i) ty [.loc q fp]) m r' m''
    · obtain ⟨r', m'', hr⟩ := hr
      cases hr with
      | member hmb' hsz hfit hle hpa' =>
        have hmb₂ := hmb'
        have hsz₂ := hsz
        rw [hcs, hmb] at hmb'; cases hmb'
        rw [hcs] at hsz
        have hsm := ptrAdd_nat_small hw hpa'
        rw [eval_constOf_off hsm] at hj; cases hj
        rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one] at hpa ⊢
        rw [ptrAddCommit_member hsz hle]
        cases ptrAdd_det hpa hpa'
        exact .inr ⟨.loc q' fp, hsk'.trans (.single (RStep.red (.member hmb₂ hsz₂ hfit hle hpa'))),
          by simpa [flatS] using MLAt.loc eval_temp_set (.temp (by omega)) (by omega)⟩
      | defer hs => cases hs
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => simp_all
    · exact .inl (hnr hr)
  · refine hnr ?_
    rintro ⟨r', m'', hr⟩
    cases hr with
    | member hmb' hsz hfit hle hpa' =>
      rw [hcs, hmb] at hmb'; cases hmb'
      rw [hcs] at hsz
      exact hst.2 ⟨_, _, .ptrAdd hq (eval_constOf_off (ptrAdd_nat_small hw hpa'))
        (fun _ h => by
          simp only [memberWhole, hsz, Option.filter] at h
          split at h <;> cases h
          rename_i h0
          exact ⟨by simpa using h0, ⟨_, hfit⟩, by simp, by simpa using hle⟩) (by simpa using hpa')⟩
    | defer hs => cases hs
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => simp_all

end

/-! ### The seam of the combined redexes -/

/-- **A combined redex's load** (lane A21): at a head that is a combined
redex (`CombinedHead`), found by the decomposition of the operand, the
target's step (the head's load) is matched (`StepOutAt`). At the flag
`fl` (`OwnAt`, `TRAt`, `MCtxAt`); it holds at either flag
(`midEnter_holds`), whose proof reaches (`ReachAt`) one of two
outcomes: C catches up on the operands, not yet taking the combined
redex, and the match is the mid-stage `MidMAt fl`; or C silently goes
wrong (for example by conflicting accesses, C17 6.5p2, an unscaled index failing
`OffFits`, so no valid addition, 6.5.6p8, or no load, as through a null pointer, 6.5.3.2p4).
A scaled displacement outside the modelled block is the later
`ptrAdd`'s failure, not this seam's.
`StepOutAt` also admits a handoff, which that proof never takes. -/
-- vol := false: generalised by c-2a-iii-2c
def MidEnterAt (fl : Bool) : Prop :=
  ∀ {ps us} [Profiles ps], SettingAt fl ps us → ∀ {E log i S K a' stk' m' e c k a stk m l t' P X n code₀ r n' tail Kx h n₀ c₀ r₀ n₀'
      tail₀},
    ExprAtAt fl ps us i S K a' stk' m' a stk m P X → InvAt fl false ps (.expr e c k a stk m) → NotCall S → NoStutter S K →
    MRAt X.E (a'.ctx us) a'.temps m fl e n code₀ r n' → (cfg S K).1 = code₀ ++ tail →
    FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2 →
    IsCtx Kx → RStar (srcL ps) a e m (Kx h) m → code₀ = c₀ ++ tail₀ → n ≤ n₀ →
    OwnAt X.E (a'.ctx us) a'.temps m fl h n₀ c₀ r₀ n₀' → CombinedHead h →
    GR (srcL ps) a h → TRAt (actY P a) fl false h →
    MCtxAt X.E (a'.ctx us) a'.temps fl Kx n₀ r₀ n₀' (fun ρ' m' e c => MRAt X.E (a'.ctx us) ρ' m' fl e n (c ++ tail₀) r n') →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t'

/-- `MidEnterAt` without the floats slice. -/
abbrev MidEnter := MidEnterAt false

/-! ### The volatile heads, at `vol := false` -/

/-- At `vol := false`, a volatile lvalue conversion whose result is not
composite (`hc`) has no `SrcTAt`: not as a typed expression
(`typed_not_volNode`); the designator and callee alternatives are
ruled out by the outer node, which is no designator or callee node;
and `AggSrcT` by the result type, which is not composite. -/
-- vol := false: generalised by c-2a-iii-2c
theorem srcT_not_vload {Y : Typed.Ctx} {fl : Bool} {e : Ast.Expr} {cf fe rp ty c l}
    (ht : SrcTAt Y fl false (.mk (.conv .lvalue e cf fe rp) ty c l)) (hc : ∀ k, ty.ty ≠ .composite k)
    (hv : e.ty.quals.volatile = true) : False := by
  rcases ht with ht | ht | ht | ⟨_, _, _, _, _, _, _, k, he, hk, -⟩
  · exact typed_not_volNode ht hv
  · cases fl <;> simp [Typed.lvalue] at ht
  · simp [Typed.callee] at ht
  · simp only [Ast.Expr.mk.injEq] at he
    exact hc k (he.2.1 ▸ hk)

/-- The same for a volatile assignment. -/
-- vol := false: generalised by c-2a-iii-2c
theorem srcT_not_vassign {Y : Typed.Ctx} {fl : Bool} {lv rv : Ast.Expr} {ty c l}
    (ht : SrcTAt Y fl false (.mk (.assign lv rv) ty c l)) (hv : lv.ty.quals.volatile = true) : False := by
  rcases ht with ht | ht | ht | ⟨_, _, _, _, _, _, _, _, he, -⟩
  · exact typed_not_volNode ht hv
  · cases fl <;> simp [Typed.lvalue] at ht
  · simp [Typed.callee] at ht
  · simp at he

/-- At `vol := false`, a typed node is no volatile head (`VolHead`): the
one dismissal left of the volatile heads, in `exprCode_step`, which
iii-2c-2 replaces by their simulation: a successful access
(`Lc.Step.vol`, by `C.Step.vol` with the same event) and a failed one
(`Lc.Step.volUB`, by C's `Step.volUB` or C going wrong). -/
-- vol := false: generalised by c-2a-iii-2c
theorem tr_not_volHead {Y : Typed.Ctx} {fl : Bool} {k : C.RExpr} {c : List St} (ht : TRAt Y fl false k)
    (hv : VolHead k c) : False := by
  obtain ⟨_, -, -, ⟨e, cf, fe, rp, ty, kid, rfl, hv, hc, -⟩ | ⟨lv, rv, ty, kl, kr, rfl, hv, -⟩⟩ := hv
  · cases ht with
    | op hst _ => obtain ⟨_, _, hst⟩ := hst; exact srcT_not_vload hst hc hv
  · cases ht with
    | op hst _ => obtain ⟨_, _, hst⟩ := hst; exact srcT_not_vassign hst hv

/-! ### A step of an operand's code -/

section
variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- **A step of an operand's lowered code**: at a combined redex's load,
`hEnter` (its `StepOutAt`; its proof `midEnter_holds` reaches the
mid-stage or C's silent failure); at a member's
`ptrAdd`, `ownL_step` (C's `Red.member`, or C goes wrong); at
`__builtin_trap()`, the trap (C traps, or silently goes wrong on
conflicting accesses, `RStar.trap`); at every other head, its `HeadOKAt`
(`own_headOK`), lifted through the decomposition. -/
-- vol := false: generalised by c-2a-iii-2c
theorem exprCode_step (hP : StepPartsAt fl) (hEnter : MidEnterAt fl) (hS : SettingAt fl ps us)
    {i S K a' stk' m' e c k a stk m l t' P X n code₀ r n' tail}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X) (hinv : InvAt fl false ps (.expr e c k a stk m)) (hnc : NotCall S)
    (hns : NoStutter S K) (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n code₀ r n') (hne : code₀ ≠ [])
    (hcode : (cfg S K).1 = code₀ ++ tail) (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t' := by
  have hAt := hx.act.atomR hS.lower
  rw [← hx.ctx] at hAt
  have hmi : C.MInv m := hinv.sinv.1.1
  rcases hinv.decomp hAt hx.act.prog hmr hne with hw | ⟨Kx, h, n₀, c₀, r₀, n₀', tail₀, hK, hrs, hc, hlo, ho, hgh, hth, hmc⟩ |
    ⟨Kx, h, n₀, c₀, p₀, n₀', tail₀, hK, hrs, hc, hlo, ho, hgh, hth, hmc⟩
  · exact .inl (.inl hw.bad)
  rotate_left
  · have hcs : (srcL ps).comps a.unit = X.E.P.composites := by
      rw [CStep.comps_of_unit hx.act.prog, hx.ctx]; rfl
    obtain ⟨s, rfl, hwr, hsh, -, hok₁, hok₂⟩ := ownL_step hAt hmi hcs ho hgh hth
    rw [hc] at hcode
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    obtain ⟨rfl, hstep | ⟨hstuck, rfl⟩⟩ := lcStep_code hsh hnc hst
    rotate_left
    · exact .inl (.inl (((hok₂ (codeStuck_memEq hx.mem hstuck)).ctx hK).pre hrs).bad)
    obtain ⟨ρ', mL', s', hcs, rfl⟩ := hstep
    obtain ⟨mC', hcs', hmem'⟩ := codeStep_memEq hx.mem hcs
    rcases hok₁ ρ' mC' s' hcs' with hw | ⟨h', hrs', hml'⟩
    · exact .inl (.inl ((hw.ctx hK).pre hrs).bad)
    have hag := codeStep_agree hcs' (lo := n₀) (hi := n₀') fun x hx' => hwr x (by simp_all)
    have hme := hmc ρ' mC' h' (flatS s' ++ []) (by simpa using hml') hag
    rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) (hrs.trans (hrs'.ctx hK)) with
      hstar | hbad
    rotate_left
    · exact .inl (.inl hbad)
    refine .inl (.inr ⟨meas s' K, _, .inr ⟨hstar, by have := codeStep_meas hcs' K; have := hx.meas; omega⟩, .inl ?_⟩)
    refine .expr (hx.act.temps ρ') hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, ?_, hf⟩, hmem'⟩) (Nat.le_refl _)
      hx.stk hx.dst
    simp [cfg, hK₁]
  by_cases hcomb : CombinedHead h
  · exact hEnter hS hx hinv hnc hns hmr hcode hf hK hrs hc hlo ho hcomb hgh hth hmc hst
  rcases ho.headOf with hho | ⟨ty, nm, fe, rfl, rfl⟩ | hvh
  rotate_left
  · -- `__builtin_trap()`: the target traps, and C traps too, or silently
    -- goes wrong on conflicting accesses (`RStar.trap`; C17 6.5p2).
    rw [hc] at hcode
    obtain ⟨rfl, -⟩ := cfg_consD (by simpa using hcode) hns
    cases hst
    rcases RStar.trap (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs with hp | hb
    · exact .inl (.inr ⟨0, _, .inl hp, .inl .trapped⟩)
    · exact .inl (.inl hb)
  · -- A volatile access: no typed node at `vol := false` (`tr_not_volHead`);
    -- c-2a-iii-2c-2 replaces this by the simulation of both `Lc.Step.vol`
    -- and `Lc.Step.volUB`.
    -- vol := false: generalised by c-2a-iii-2c
    exact (tr_not_volHead hth hvh).elim
  obtain ⟨s, rest, rfl, hsh⟩ := hho.cons
  rw [hc] at hcode
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
  have henv : NodeEnv X.E (a'.ctx us) (srcL ps) a h m :=
    ⟨hAt, rfl, hmi, hinv.pos m rfl, by rw [CStep.comps_of_unit hx.act.prog, hx.ctx]; rfl,
      (hinv.volAcc.star hrs).ctx hK⟩
  have hok := own_headOK hP henv hgh hth ho hcomb (by rintro rfl; exact hsh) (fun i hi => by subst hi; exact hsh)
  obtain ⟨-, hwr, -⟩ := MRAt.bounds ho.toMR
  obtain ⟨rfl, hstep | ⟨hstuck, rfl⟩⟩ := lcStep_code hsh hnc hst
  rotate_left
  · exact .inl (.inl (((hok.2 (codeStuck_memEq hx.mem hstuck)).ctx hK).pre hrs).bad)
  obtain ⟨ρ', mL', s', hcs, rfl⟩ := hstep
  obtain ⟨mC', hcs', hmem'⟩ := codeStep_memEq hx.mem hcs
  rcases hok.1 ρ' mC' s' hcs' with hw | ⟨h', hrs', hmr'⟩
  · exact .inl (.inl ((hw.ctx hK).pre hrs).bad)
  have hag := codeStep_agree hcs' (lo := n₀) (hi := n₀') fun x hx' => hwr x (by simp_all)
  obtain ⟨e', hrs'', hse⟩ := hrs'.ctx hK
  have hme := (hmc ρ' mC' h' (flatS s' ++ rest) hmr' hag).seqEq hse
  rcases RStarB.star (E := E) (c := c) (k := k) (stk := stk) (log := log) (hrs''.pre hrs) with
    hstar | hbad
  rotate_left
  · exact .inl (.inl hbad)
  refine .inl (.inr ⟨meas s' K, _, .inr ⟨hstar, by have := codeStep_meas hcs' K; have := hx.meas; omega⟩, .inl ?_⟩)
  refine .expr (hx.act.temps ρ') hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, ?_, hf⟩, hmem'⟩) (Nat.le_refl _)
    hx.stk hx.dst
  simp [cfg, hK₁]


/-- **The expression-step theorem** for the expression match, from its
parts (`StepPartsAt`) and the seams of the combined redexes (`MidStepAt`,
`MidEnterAt`, lane A21), at the flag `fl`. -/
-- vol := false: generalised by c-2a-iii-2c
theorem exprMatch_step_of (hP : StepPartsAt fl) (hMid : MidStepAt fl) (hEnter : MidEnterAt fl) {ps us} [Profiles ps] (hS : SettingAt fl ps us)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt fl false ps (.expr e c k a stk m))
    (hnc : NotCall S) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') := by
  by_cases hstut : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')
  · exact .inl (exprStep_stutter hms hst hstut)
  have hns : NoStutter S K := hstut
  cases hms with
  | expr hA hX hV hcur hi hstk hdc =>
    rcases hcur with ⟨hfm, hmem⟩ | hmid
    · have hx : ExprAtAt fl ps us i S K a' stk' m' a stk m _ _ := ⟨hA, hX, hV, hi, hstk, hdc, hmem⟩
      rcases hfm with ⟨n, code₀, r, n', tail, hmr, hcode, hf⟩ | ⟨v, fp, t, he, ht, hd⟩ |
        ⟨v, fp, r, n, cc, cv, n₁, he, hr, hc, hcond, hf⟩
      · by_cases hne : code₀ = []
        · subst hne
          simp only [List.nil_append] at hcode
          exact hP.done hS hx hinv hnc hns hmr (hcode ▸ hf) hst
        · exact exprCode_step hP hEnter hS hx hinv hnc hns hmr hne hcode hf hst
      · exact hP.dec hS hx hinv hnc hns he ht hd hst
      · exact hP.ready hS hx hinv hnc hns he hr hc hcond hf hst
    · exact hMid hS hA hX hV hi hstk hdc hinv hnc hns hmid hst

end


/-- `exprMatch_step_of` with the proved parts (`stepPartsAt fl`), at the
flag `fl`: the proof components left are the two seams of the combined
redexes, `MidStepAt fl` and `MidEnterAt fl` (lane A21), which
`exprMatch_step_all` discharges (`midStep_holds`, `midEnter_holds`),
besides the theorem's own premises (the setting, the matched state, the
invariant, and a target step from a statement `S` with `NotCall S`). -/
-- vol := false: generalised by c-2a-iii-2c
theorem exprMatch_step {fl : Bool} (hMid : MidStepAt fl) (hEnter : MidEnterAt fl) {ps us} [Profiles ps] (hS : SettingAt fl ps us)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt fl false ps (.expr e c k a stk m))
    (hnc : NotCall S) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step_of (stepPartsAt fl) hMid hEnter hS hms hinv hnc hst

end VerifiedCC.Proof.Lower
