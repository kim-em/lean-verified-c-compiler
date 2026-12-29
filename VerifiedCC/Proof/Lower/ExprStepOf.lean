/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwnMore
import VerifiedCC.Proof.Lower.ExprSteps
import VerifiedCC.Proof.Lower.CallSearch
import VerifiedCC.Proof.Lower.StepPartsProof
import VerifiedCC.Proof.Lower.VolHead
import VerifiedCC.Proof.Lower.AtomStep

/-!
# The expression-step theorem from its parts

`exprMatch_step_of (h : StepPartsAt fl) (hMid : MidStepAt fl)
(hEnter : MidEnterAt fl)` proves the expression-step theorem for
`exprMatchAt fl`, at either flag, from the parts `h` and the two seams
`hMid` and `hEnter`: the heads' typing at the flag is the invariant's
(`InvAt.typed`, `TInvAt ps fl`). `exprMatch_step` supplies the parts
(`stepPartsAt`), leaving the seams, and `exprMatch_step_all`
(`ExprMidEnterAll.lean`) the seams too (`midStep_holds`, `midEnter_holds`).
Its `false` instance gives `ExprFacts.step`, which takes the `false`
setting (`Setting`); at `true` it is a theorem of its own, for the
assembly. From a matched expression state (`MSAt.expr`) and a target
step from a statement `S` with `NotCall S` (so no step of a call
instruction, `callUB` included, which the calls' proof covers):

* a stuttering target step keeps the match (`exprStep_stutter`);
* the mid-stage of a combined redex (`MidMAt`) is `hMid` (lane A21);
* a volatile initialiser whose `vstore` is next (`InitVolMAt`) is
  `initVolM_step` (C's `C.Step.initVol` with the same event, or C's
  undefined initialisation);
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
  wrong (`RStar.trap`; C17 6.5p2). At a volatile load or simple
  assignment (`VolHead`) the target's step is labelled with the access's
  event (`Lc.Step.vol`), and C makes the same access with the same event
  (`C.Step.vol`), or is undefined (`C.Step.volUB`), or goes wrong on the
  way; where the target's access has no step (`Lc.Step.volUB`), neither
  has C's, from the same memory. At an atomic operation (`AtomHead`)
  the target's step is matched by C's atomic transition
  (`exprCode_atomStep`). Every other head has `HeadOKAt`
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
variable {bf : Bool}

/-! ### A statement of an operand's code -/

/-- The first statements of a head's own code: an instruction other than
a volatile access and other than an atomic operation (`Instr.isAtomic`:
an atomic access that hits a volatile bit has an `AtomVolInstrStep`
instead, docs/design/ATOMICS.md's A5-1c-ii; lowering's atomic heads are
`LowRAt`'s own constructors), or an `ite`. -/
def CodeHead : St → Prop
  | .instr i => Cfg.isVol i = false ∧ i.isAtomic = false
  | .ite .. => True
  | _ => False

section
variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- A list of statements starting with a non-volatile, non-atomic
instruction or an `ite` (`CodeHead`). -/
def HeadOf : List St → Prop
  | s :: _ => CodeHead s
  | [] => False

theorem HeadOf.cons {c : List St} (h : HeadOf c) : ∃ s rest, c = s :: rest ∧ CodeHead s := by
  cases c with
  | nil => exact h.elim
  | cons s rest => exact ⟨s, rest, rfl, h⟩

theorem headOf_setsFrom (n : Nat) (es : List AExpr) (i : Instr) (hv : Cfg.isVol i = false)
    (ha : i.isAtomic = false) : HeadOf (Overflow.setsFrom n es ++ [.instr i]) := by
  cases es with
  | nil => exact ⟨hv, ha⟩
  | cons e es => obtain ⟨t, e⟩ := e; first | exact ⟨rfl, rfl⟩ | exact trivial

/-- A head of a volatile access (`OwnAt.vload`, `vstore`): its own code is
the one volatile instruction, a `vload` of a volatile lvalue conversion
or a `vstore` of a simple assignment to a volatile lvalue. -/
def VolHead (k : C.RExpr) (c : List St) : Prop :=
  ∃ i, c = [.instr i] ∧ Cfg.isVol i = true ∧
    ((∃ e cf fe rp ty kid, k = .op (.conv .lvalue e cf fe rp) ty [kid] ∧ e.ty.quals.volatile = true ∧
        (∀ q, ty.ty ≠ .composite q) ∧ ∃ t, ∃ x : Temp t, ∃ p al rk, i = .vload x p al rk) ∨
      ∃ lv rv ty kl kr, k = .op (.assign lv rv) ty [kl, kr] ∧ lv.ty.quals.volatile = true ∧
        ∃ t p, ∃ v : Expr t, ∃ al, i = .vstore p v al)

/-- **A head's own code starts with a non-volatile, non-atomic
instruction or an `ite`** (`HeadOf`), or is
the `trap` of `__builtin_trap()`, or is a volatile access's
(`VolHead`), or the head is an atomic operation (`AtomHead`) whose own
code starts with an instruction other than a volatile access; at either
flag. -/
theorem OwnAt.headOf {fl : Bool} {k n c r n'} (ho : OwnAt X G ρ m fl k n c r n') :
    HeadOf c ∨ (∃ ty nm fe, k = .op (.builtin .trap ⟨[]⟩ nm fe) ty [] ∧ c = [.trap]) ∨ VolHead k c ∨
      (AtomHead k ∧ ∃ i rest, c = .instr i :: rest ∧ Cfg.isVol i = false) := by
  cases ho with
  | aload | astore | axchg | afence | asfence | armwOldArm | armwNewArm =>
    exact .inr (.inr (.inr ⟨trivial, _, _, rfl, rfl⟩))
  | valSets hs => left; cases hs <;> exact ⟨rfl, rfl⟩
  | vload _ hs _ hv => exact .inr (.inr (.inl ⟨_, rfl, rfl, .inl ⟨_, _, _, _, _, _, rfl, hv, styOf?_noComp hs, _, _, _, _, _, rfl⟩⟩))
  | vstore _ _ _ _ hv => exact .inr (.inr (.inl ⟨_, rfl, rfl, .inr ⟨_, _, _, _, _, rfl, hv, _, _, _, _, rfl⟩⟩))
  | cond h =>
    left
    cases h with
    | logAnd _ hc | logOr _ hc | condVoid _ _ hc | condVal _ _ hc => cases hc <;> first | exact ⟨rfl, rfl⟩ | exact trivial
    | _ => first | exact ⟨rfl, rfl⟩ | exact trivial
  | ptrConv h =>
    left
    cases h with
    | conv _ _ hx => cases hx <;> first | exact ⟨rfl, rfl⟩ | exact trivial
    | neg => first | exact ⟨rfl, rfl⟩ | exact trivial
  | ovf h => left; cases h <;> exact headOf_setsFrom _ _ _ rfl rfl
  | copy h => left; cases h <;> first | exact ⟨rfl, rfl⟩ | exact trivial
  | va h => left; cases h <;> first | exact ⟨rfl, rfl⟩ | exact trivial
  | logNot _ hc | toBool _ hc => left; cases hc <;> first | exact ⟨rfl, rfl⟩ | exact trivial
  | logRight _ _ _ hsb => left; cases hsb <;> first | exact ⟨rfl, rfl⟩ | exact trivial
  | trap => exact .inr (.inl ⟨_, _, _, rfl, rfl⟩)
  | fltConv _ _ _ _ hst _ => left; cases hst <;> first | exact ⟨rfl, rfl⟩ | exact trivial
  | _ => left; first | exact ⟨rfl, rfl⟩ | exact trivial

/-- A step of a statement of an operand's code, in the lowered memory,
is one in a C memory equal to it but for `extCalls`. -/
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
  | instr i =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with h₂ | ⟨hva, m₁, hr, hno⟩
    · exact .inl (instrStuck_memEq hm h₂)
    · refine .inr ⟨hva, m₁.withExt mC.extCalls, ?_, instrStuck_memEq (MemEq.of_withExt _ _ _) hno⟩
      have := hr.ext mC.extCalls
      rwa [← hm.eq_withExt] at this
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

/-- **The target's step at a statement of an operand's code**, for a
head that is a non-volatile, non-atomic instruction or an `ite`
(`CodeHead`) and no
call (`NotCall`): a step of the statement (`CodeStep`), or the
statement is stuck (`CodeStuck`: no step at the memory, or, for a
`va_arg`, none once some addresses not yet revealed are fixed, so a
`CodeStep` may still exist at the memory) and the target goes wrong
(`Lc.Step.instrUB`, `Lc.Step.vaArgPlacedUB`, `Lc.Step.iteUB`). -/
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
    | instrUB h₁ _ h₂ => exact ⟨rfl, .inr ⟨⟨h₁, .inl h₂⟩, rfl⟩⟩
    | vaArgPlacedUB hva hr hno => exact ⟨rfl, .inr ⟨⟨hi, .inr ⟨hva, _, hr, hno⟩⟩, rfl⟩⟩
    | call h => cases h <;> simp [Cfg.isCall] at hi
    | callUB h₁ => rw [hi] at h₁; cases h₁
    | vol hv => have h' := hv.isVol; rw [show Cfg.isVol i = false from hs.1] at h'; cases h'
    | volUB hv => rw [show Cfg.isVol i = false from hs.1] at hv; cases hv
    | atomVol hv => have h' := hv.isAtomic; rw [hs.2] at h'; cases h'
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
theorem ownL_step {am mem : Bool} {fl : Bool} {vo : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) (hw : C.MInv m) (hcs : L.comps a.unit = X.P.composites)
    {h n c p n'} (ho : OwnLAt X G ρ m fl h n c p n') (hg : GRAt L a bf h) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ h bf) :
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
    ⟨rfl, rfl⟩, fun _ h => by cases h; rfl, ?_⟩
  rcases MLAt.catchUp hA hE hk rfl hg' ht' with ⟨q, fp, hsk, hq⟩ | hwk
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
      exact hst.2.of_not_va rfl ⟨_, _, .ptrAdd hq (eval_constOf_off (ptrAdd_nat_small hw hpa'))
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
def MidEnterAt (fl bf : Bool) : Prop :=
  ∀ {vo am : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, false⟩ ps us bf → ∀ {E log i S K a' stk' m' e c k a stk m l t' P X n code₀ r n'
      tail Kx h n₀ c₀ r₀ n₀' tail₀},
    ExprAtAt fl ps us i S K a' stk' m' a stk m P X c → InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf →
    (bf = true → BfVolAt (srcL ps) (.expr e c k a stk m)) → NotCall S → NoStutter S K →
    MRAt X.E (a'.ctx us) a'.temps m fl e n code₀ r n' → (cfg S K).1 = code₀ ++ tail →
    FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2 →
    IsCtx Kx → RStar (srcL ps) a e m (Kx h) m → code₀ = c₀ ++ tail₀ → n ≤ n₀ →
    OwnAt X.E (a'.ctx us) a'.temps m fl h n₀ c₀ r₀ n₀' → CombinedHead h →
    GRAt (srcL ps) a bf h → TRAt (actY P a) ⟨fl, vo, false, am, false⟩ h bf →
    MCtxAt X.E (a'.ctx us) a'.temps fl Kx n₀ r₀ n₀' (fun ρ' m' e c => MRAt X.E (a'.ctx us) ρ' m' fl e n (c ++ tail₀) r n') →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t'

/-- `MidEnterAt` without the floats slice. -/
abbrev MidEnter := MidEnterAt false false

/-! ### The volatile heads

A volatile load or simple assignment (`OwnAt.vload`, `vstore`, `VolHead`)
is one volatile instruction, whose step is labelled: `Lc.Step.vol` with
the access's event, or `Lc.Step.volUB` when it has none. C makes the
same access with the same event (`C.Step.vol`, by `vload_sim`,
`vstore_sim`, `vload_bool_sim`), or is undefined (`C.Step.volUB`), or
goes wrong on the way (`ExprConflict`). C can be undefined after a
target success too (`rstar_volUB`): a `_Bool` byte other than 0 or 1
(the x86-64 profile's representation, C17 6.2.6.1p5), no C value for the
event, a write clash, or, for a store, a conflict between its own
operands (`NoConflict`, C17 6.5p2). `VolUBAt` fixes a placement or pick
(`RevealPick`), so C's failure can be relative to that choice. -/

section
variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **The data of a volatile head** (`OwnAt.vload`, `vstore`): an own
code of one volatile instruction is one of them. -/
theorem OwnAt.volCases {fl : Bool} {k n i r n'} (ho : OwnAt X G ρ m fl k n [.instr i] r n')
    (hi : Cfg.isVol i = true) :
    (∃ e cf fe rp ty kid a n₁ t al, k = .op (.conv .lvalue e cf fe rp) ty [kid] ∧ MLAt X G ρ m fl kid n [] a n₁ ∧
      styOf? X.P.enums X.T ty.ty fl = some t ∧ C.alignOf X.T X.P.enums e.ty.ty = some al ∧ e.ty.quals.volatile = true ∧
      volOk t (readKind X.T X.P.enums e.ty) = true ∧ i = .vload (⟨n₁⟩ : Temp t) a al (readKind X.T X.P.enums e.ty) ∧
      r = some ⟨t, .temp ⟨n₁⟩⟩ ∧ n' = n₁ + 1) ∨
    (∃ lv rv ty kl kr a n₁ t v n₂ al, k = .op (.assign lv rv) ty [kl, kr] ∧ MLAt X G ρ m fl kl n [] a n₁ ∧
      styOf? X.P.enums X.T lv.ty.ty fl = some t ∧ MRAt X G ρ m fl kr n₁ [] (some ⟨t, v⟩) n₂ ∧
      C.alignOf X.T X.P.enums lv.ty.ty = some al ∧ lv.ty.quals.volatile = true ∧ volOk t (readKind X.T X.P.enums lv.ty) = true ∧
      i = .vstore a v al ∧ r = some ⟨t, v⟩ ∧ n' = n₂) := by
  rcases ho.headOf with hh | ⟨_, _, _, -, hct⟩ | ⟨i', hi', -, hk⟩ | ⟨-, i', _, hc', hv'⟩
  · exact absurd hi (by simp only [HeadOf, CodeHead] at hh; simp [hh.1])
  · cases hct
  rotate_left
  · simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc'; obtain ⟨rfl, -⟩ := hc'; rw [hv'] at hi; cases hi
  simp only [List.cons.injEq, and_true] at hi'; cases hi'
  rcases hk with ⟨e, cf, fe, rp, ty, kid, rfl, -, -, t, x, p, al, rk, rfl⟩ | ⟨lv, rv, ty, kl, kr, rfl, -, t, p, v, al, rfl⟩
  · generalize hc : [Lc.Stmt.instr (.vload x p al rk)] = c at ho
    cases ho with
    | vload hl hs hal hv hk =>
      cases hc
      exact .inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, hl, hs, hal, hv, hk, rfl, rfl, rfl⟩
    | cond h | ptrConv h | ovf h | copy h | va h =>
      exfalso; subst hc
      cases h <;> (try (rename_i hx; cases hx)) <;> simp_all
    | _ => exfalso; simp_all
  · generalize hc : [Lc.Stmt.instr (.vstore p v al)] = c at ho
    cases ho with
    | vstore hl hs hr hal hv hk =>
      cases hc
      exact .inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hl, hs, hr, hal, hv, hk, rfl, rfl, rfl⟩
    | cond h | ptrConv h | ovf h | copy h | va h =>
      exfalso; subst hc
      cases h <;> (try (rename_i hx; cases hx)) <;> simp_all
    | _ => exfalso; simp_all

end

section
variable {L : C.Linked} {a : C.Act}

/-- A volatile lvalue conversion admitted by the progress invariant is a
volatile access of it (`VolOK`): the other alternatives of `NodeOK`
read only non-volatile lvalues. -/
theorem gr_volOK_load {e cf fe rp ty kids} (hg : GRAt L a bf (.op (.conv .lvalue e cf fe rp) ty kids))
    (hv : e.ty.quals.volatile = true) : VolOK L.target (L.enums a.unit) (.conv .lvalue e cf fe rp) ty := by
  rcases (gr_op hg).1 with h | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h⟩ | h | h | h
  · simp [C.NodeInSlice, hv] at h
  · cases h
  · cases h
  · simp [AggOK, hv] at h
  · exact h
  · simp [AtomOK] at h

/-- The same for a simple assignment to a volatile lvalue. -/
theorem gr_volOK_assign {lv rv ty kids} (hg : GRAt L a bf (.op (.assign lv rv) ty kids))
    (hv : lv.ty.quals.volatile = true) : VolOK L.target (L.enums a.unit) (.assign lv rv) ty := by
  rcases (gr_op hg).1 with h | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h⟩ | h | h | h
  · simp [C.NodeInSlice, hv] at h
  · cases h
  · cases h
  · simp [AggOK, hv] at h
  · exact h
  · simp [AtomOK] at h

variable {E : C.EnvSpec}

/-- **A volatile access reached by redex steps** at an evaluable
position: C makes it (`Step.vol`), with its event, unless a state on the
way, or the one with the access, has conflicting accesses. -/
theorem rstar_vol {x r r' : C.RExpr} {K : C.RExpr → C.RExpr} (hK : IsCtx K) {m m₁ m' : C.Mem} {ev : C.Event}
    {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame} {log : List C.Event}
    (h : RStar L a x m (K r) m₁) (hv : C.VolStep L a r m₁ ev r' m') :
    Plus (C.openLTS L E) (.expr x c k a stk m, log) [ev]
        (.expr (K r') c k a (C.recordEv stk ev) m', log ++ [ev]) ∨
      SilentBad (C.openLTS L E) (.expr x c k a stk m, log) := by
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · by_cases hc : C.ExprConflict (K r)
    · exact .inr (silentBad_of_star h (silentBad_of_conflict hc))
    · have hs : (C.openLTS L E).step (.expr (K r) c k a stk m₁, log) (some ev)
          (.expr (K r') c k a (C.recordEv stk ev) m', log ++ [ev]) := ⟨C.Step.vol hc (hK r r') hv, by simp⟩
      exact .inl (by simpa using Star.trans_plus h (Plus.step hs (.refl _)))
  · exact .inr h

/-- **An undefined volatile access reached by redex steps** at an
evaluable position: C silently goes wrong (`Step.volUB`). -/
theorem rstar_volUB {x r : C.RExpr} {K : C.RExpr → C.RExpr} (hK : IsCtx K) {m m₁ : C.Mem}
    {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame} {log : List C.Event}
    (h : RStar L a x m (K r) m₁) (hv : VolUBAt L a r m₁) :
    SilentBad (C.openLTS L E) (.expr x c k a stk m, log) := by
  obtain ⟨hr, m₂, hp, hn⟩ := hv
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · exact ⟨(.wrong, log), h.trans (Star.single (l := none) ⟨C.Step.volUB (hK r r) hr hp hn, by simp⟩), .inl trivial⟩
  · exact h

end

/-- The value a volatile load reads has the lowered type (`TyOK`), at
the read kinds the lowering admits (`volOk`). -/
theorem vload_tyOK {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {t : Sty} {x : Nat} {pa : Expr .ptr} {al : Nat} {ch : LoadKind}
    {m m' : C.Mem} {ev : C.Event} {v : C.Val} (hk : volOk t ch = true)
    (h : VolInstrStep G ρ (.vload (⟨x⟩ : Temp t) pa al ch) m ev ρ' m') (hρ : ρ' = ρ.set ⟨t, ⟨x⟩⟩ v) : TyOK t v := by
  cases h with
  | load hke _ hl _ _ =>
    have h1 := congrArg (fun ρ => (Expr.temp (⟨x⟩ : Temp t)).eval G ρ) hρ
    simp only [eval_temp_set] at h1
    cases h1
    cases ch with
    | char => exact loadV_tyOK hl
    | entry => exact absurd rfl hke
    | plain => exact load_tyOK hl
    | fnPtr => cases t <;> simp [volOk] at hk

/-! ### A step of an operand's code -/

section
variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- **A volatile access, from the atoms.** The labelled step of a
volatile load or store head (`OwnAt.vload`, `OwnAt.vstore`) at the
decomposition's context `Kx`: `Lc.Step.vol` with event `ev` matches
`C.Step.vol` with the same event; `Lc.Step.vol` can also meet C's
`Step.volUB` (a `_Bool` byte other than 0 or 1, the x86-64 profile's
representation, C17 6.2.6.1p5; no C value for the event; a write clash;
or, for a store, a conflict between its own operands, `NoConflict`, C17
6.5p2), relative to the placement or pick `VolUBAt` fixes (`RevealPick`);
`Lc.Step.volUB` meets C's `Step.volUB`; and C can go wrong silently on
the way (in the catch-up, or on a conflict in the enclosing
expression). It takes the evaluation
context's atoms `hAt` rather than the whole setting, so it does not need
the units to lower at `vol := false`; `exprCode_step` supplies `hAt` from
`SettingAt`. -/
theorem exprCode_volStep {am mem : Bool} {vo : Bool}
    {i S K a' stk' m' e c k a stk m l t' P X n r n' tail Kx h n₀ iv r₀ n₀' tail₀}
    (hAt : AtomR X.E (a'.ctx us) (srcL ps) a)
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m) bf)
    (hnc : NotCall S) (hns : NoStutter S K) (hcode : (cfg S K).1 = [.instr iv] ++ tail₀ ++ tail)
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2)
    (hK : IsCtx Kx) (hrs : RStar (srcL ps) a e m (Kx h) m)
    (ho : OwnAt X.E (a'.ctx us) a'.temps m fl h n₀ [.instr iv] r₀ n₀') (hiv : Cfg.isVol iv = true)
    (hgh : GRAt (srcL ps) a bf h) (hth : TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ h bf)
    (hmc : MCtxAt X.E (a'.ctx us) a'.temps fl Kx n₀ r₀ n₀'
      (fun ρ' m' e c => MRPAt X.E (a'.ctx us) fl n r n' ρ' m' e (c ++ tail₀)))
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t' := by
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hx.ctx]; rfl
  have hmi : C.MInv m := hinv.sinv.1.1
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
  have hTL : X.E.T = (srcL ps).target := hAt.T.trans hAt.LT.symm
  have hpos := hinv.pos m rfl
  rcases ho.volCases hiv with ⟨e', cf, fe, rp, ty, kid, pa, n₁, t, al, rfl, hl, hs, hal, hv, hk, rfl, rfl, rfl⟩ |
    ⟨lv, rv, ty, kl, kr, pa, n₁, t, v, n₂, al, rfl, hl, hs, hr, hal, hv, hk, rfl, rfl, rfl⟩
  · -- A volatile load.
    have bl := MLAt.bounds hl
    obtain ⟨-, hτ, hacc, hcx⟩ := gr_volOK_load hgh hv
    rw [hTL] at hs hal hk hst
    rw [← hAt.enums] at hs hal hk hst
    obtain ⟨hs', hch⟩ := volOK_access hτ hacc hs hal hk
    obtain ⟨c₀, hacc₀, hcr₀⟩ : ∃ c, C.accessOf (srcL ps).target ((srcL ps).enums a.unit) e'.ty = some (c, al) ∧ ChunkR c t := by
      rcases hch with ⟨-, h⟩ | ⟨-, rfl, h⟩
      · exact ⟨_, h, .refl _⟩
      · exact ⟨_, h, .inr (.inl ⟨rfl, rfl⟩)⟩
    rcases MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨q, fp, hsk, hpq⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_one _ _)).ctx hK).pre hrs).bad)
    have hrs₁ := hrs.trans ((hsk.ctx (isCtx_one _ _)).ctx hK)
    rcases lcStep_vol rfl rfl hst with ⟨ev, ρ', mL', hvi, rfl, rfl⟩ | ⟨hnv, rfl, rfl⟩
    · obtain ⟨hvi', hmem'⟩ := hvi.memEq hx.mem
      have hsim : (∃ v fp', ρ' = a'.temps.set ⟨t, ⟨n₁⟩⟩ v ∧
          C.VolStep (srcL ps) a (.op (.conv .lvalue e' cf fe rp) ty [.loc q fp]) m ev (.val v fp')
            (mL'.withExt m.extCalls)) ∨
          VolUBAt (srcL ps) a (.op (.conv .lvalue e' cf fe rp) ty [.loc q fp]) m := by
        rcases hch with ⟨-, h⟩ | ⟨-, rfl, h⟩
        · rcases vload_sim (cst := cf) (fe := fe) (rp := rp) (ty := ty) (fp := fp) hmi hpos hv h hs' hk hpq hvi' with
            ⟨v, _, _, hρ, hvs⟩ | hub
          · exact .inl ⟨v, _, hρ, hvs⟩
          · exact .inr hub
        · rcases vload_bool_sim (cst := cf) (fe := fe) (rp := rp) (ty := ty) (fp := fp) hmi hpos hv h hs' hpq hvi' with
            ⟨v, _, _, hρ, hvs⟩ | hub
          · exact .inl ⟨v, _, hρ, hvs⟩
          · exact .inr hub
      rcases hsim with ⟨v, fp', rfl, hvs⟩ | hub
      · have hty := vload_tyOK hk hvi rfl
        have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨t, ⟨n₁⟩⟩ v) (mL'.withExt m.extCalls) fl (.val v fp') n₀ []
            (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1) := .val (valR_set hty) (rb_temp (by omega)) (by omega)
        have hme := hmc _ _ _ [] hval (agree_set bl.1 v)
        rcases rstar_vol (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hvs with hp | hb
        · refine .inl (.inr ⟨meas .skip K, _, .inl hp, .inl ?_⟩)
          refine .expr (hx.stepActNC hnc (by rw [hTL, ← hAt.enums]; exact hst)) hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, ?_, hf⟩, hmem'⟩)
            (Nat.le_refl _) (hx.stk.recordEv _) (hx.dst.recordEv _) hx.retRes
          simp [cfg, flatS, hK₁]
        · exact .inl (.inl hb)
      · exact .inl (.inl (rstar_volUB hK hrs₁ hub))
    · -- No volatile step of the target: none of C's either, from the
      -- same memory.
      refine .inl (.inl (rstar_volUB hK hrs₁ ⟨⟨hv, by rw [hacc₀]; rfl, hcx⟩, m, .reveal .refl, ?_⟩))
      rintro ⟨_, _, _, hcs⟩
      cases hcs with
      | load _ hacc' hlv _ hrv ha =>
        rw [hacc₀] at hacc'; cases hacc'
        obtain ⟨-, _, -, hvv⟩ := volVal_of_volAbi hs' hk ha
        exact hnv ⟨_, _, _, ((VolInstrStep.load (readKind_ne_entry _ _ _) hpq (hcr₀.loadAt hacc₀ hlv) hrv hvv).memEq hx.mem.symm).1⟩
  · -- A volatile simple assignment.
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    obtain ⟨-, ⟨τ, -, hτ⟩, hacc, hcx⟩ := gr_volOK_assign hgh hv
    rw [hTL] at hs hal hk
    rw [← hAt.enums] at hs hal hk
    obtain ⟨hs', hch⟩ := volOK_access (ty := lv.ty) ⟨τ, hτ, hτ⟩ hacc hs hal hk
    obtain ⟨c₀, hacc₀, hcr₀⟩ : ∃ c, C.accessOf (srcL ps).target ((srcL ps).enums a.unit) lv.ty = some (c, al) ∧ ChunkR c t := by
      rcases hch with ⟨-, h⟩ | ⟨-, rfl, h⟩
      · exact ⟨_, h, .refl _⟩
      · exact ⟨_, h, .inr (.inl ⟨rfl, rfl⟩)⟩
    rcases MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨q, f₁, hskl, hpq⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_left _ _ _)).ctx hK).pre hrs).bad)
    have hrsl := hrs.trans ((hskl.ctx (isCtx_two_left _ _ _)).ctx hK)
    rcases MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨v₀, f₂, hskr, hvr⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_right _ _ _)).ctx hK).pre hrsl).bad)
    have hrs₁ := hrsl.trans ((hskr.ctx (isCtx_two_right _ _ (.loc q f₁))).ctx hK)
    rcases lcStep_vol rfl rfl hst with ⟨ev, ρ', mL', hvi, rfl, rfl⟩ | ⟨hnv, rfl, rfl⟩
    · obtain ⟨hvi', hmem'⟩ := hvi.memEq hx.mem
      obtain ⟨rfl, hsim⟩ := vstore_sim (r := rv) (ty := ty) (f₁ := f₁) (f₂ := f₂) hv hacc₀ hcr₀ hs' hk hpq hvr.1 hvi'
      rcases hsim with ⟨b, off, hvs⟩ | hub
      · have hval : MRAt X.E (a'.ctx us) a'.temps (mL'.withExt m.extCalls) fl
            (.val v₀ (f₁ ++ f₂ ++ [⟨true, b, off, c₀.size, false, false, C.MemberRepr m b off lv, C.touchKindAt m b off c₀ lv⟩]))
            n₀ [] (some ⟨t, v⟩) _ :=
          .val hvr br.2.2 (by omega)
        have hme := hmc _ _ _ [] hval (AgreeBelow.refl _)
        rcases rstar_vol (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hvs with hp | hb
        · refine .inl (.inr ⟨meas .skip K, _, .inl hp, .inl ?_⟩)
          refine .expr (hx.stepActNC hnc (by first | exact hst | (rw [hTL]; exact hst))) hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, ?_, hf⟩, hmem'⟩)
            (Nat.le_refl _) (hx.stk.recordEv _) (hx.dst.recordEv _) hx.retRes
          simp [cfg, flatS, hK₁]
        · exact .inl (.inl hb)
      · exact .inl (.inl (rstar_volUB hK hrs₁ hub))
    · refine .inl (.inl (rstar_volUB hK hrs₁ ⟨⟨hv, by rw [hacc₀]; rfl, hcx⟩, m, .reveal .refl, ?_⟩))
      rintro ⟨_, _, _, hcs⟩
      cases hcs with
      | store _ hacc' _ hst' _ hrv ha =>
        rw [hacc₀] at hacc'; cases hacc'
        obtain ⟨-, _, -, hvv⟩ := volVal_of_volAbi hs' hk ha
        exact hnv ⟨_, _, _, ((VolInstrStep.store hpq hvr.1 (hcr₀.store_iff.mp hst') hrv hvv).memEq
          hx.mem.symm).1⟩

/-- **A step of an operand's lowered code**: at a combined redex's load,
`hEnter` (its `StepOutAt`; its proof `midEnter_holds` reaches the
mid-stage or C's silent failure); at a member's
`ptrAdd`, `ownL_step` (C's `Red.member`, or C goes wrong); at
`__builtin_trap()`, the trap (C traps, or silently goes wrong on
conflicting accesses, `RStar.trap`); at a volatile access, its labelled
step (`exprCode_volStep`: C's `Step.vol` with the same event, or C is
undefined, `Step.volUB`, after the target's success or its failure, or C
goes wrong silently in the catch-up or the surrounding expression); at an atomic
operation, its step (`exprCode_atomStep`: C's atomic transition, silent or
with the event of a volatile hit; a stutter at the conversion before a
read-modify-write's `armw`; or C's operation undefined, after the
target's success or its failure; or C goes wrong silently on conflicting
accesses in the catch-up); at every other head, its `HeadOKAt` (`own_headOK`),
lifted through the decomposition. -/
theorem exprCode_step {am : Bool} {vo : Bool} (hP : StepPartsAt fl bf) (hEnter : MidEnterAt fl bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf)
    {i S K a' stk' m' e c k a stk m l t' P X n code₀ r n' tail}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hbs : bf = true → BfVolAt (srcL ps) (.expr e c k a stk m) ∧ BfIndetAt (srcL ps) (.expr e c k a stk m)) (hnc : NotCall S)
    (hns : NoStutter S K) (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n code₀ r n') (hne : code₀ ≠ [])
    (hcode : (cfg S K).1 = code₀ ++ tail) (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t' := by
  have hAt := hx.act.atomR hS.lower
  rw [← hx.ctx] at hAt
  have hmi : C.MInv m := hinv.sinv.1.1
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hx.ctx]; rfl
  rcases hinv.decomp hAt hx.act.prog hmr hne with hw | ⟨Kx, h, n₀, c₀, r₀, n₀', tail₀, hK, hrs, hc, hlo, ho, hgh, hth, hmc⟩ |
    ⟨Kx, h, n₀, c₀, p₀, n₀', tail₀, hK, hrs, hc, hlo, ho, hgh, hth, hmc⟩
  · exact .inl (.inl hw.bad)
  rotate_left
  · have hcs : (srcL ps).comps a.unit = X.E.P.composites := by
      rw [CStep.comps_of_unit hx.act.prog, hx.ctx]; rfl
    obtain ⟨s, rfl, hwr, hsh, -, hok₁, hok₂⟩ := ownL_step hAt hE hmi hcs ho hgh hth
    rw [hc] at hcode
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    obtain ⟨rfl, hstep | ⟨hstuck, -⟩⟩ := lcStep_code hsh hnc hst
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
    refine .expr (hx.stepAct hst) hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, ?_, hf⟩, hmem'⟩) (Nat.le_refl _)
      hx.stk hx.dst hx.retRes
    simp [cfg, hK₁]
  by_cases hcomb : CombinedHead h
  · exact hEnter hS hx hinv (fun hb => (hbs hb).1) hnc hns hmr hcode hf hK hrs hc hlo ho hcomb hgh hth hmc hst
  by_cases hatom : AtomHead h
  · -- An atomic operation (`exprCode_atomStep`).
    rw [hc] at hcode
    exact exprCode_atomStep hAt hx hinv hnc hns hcode hf hK hrs ho hatom hgh hth hmc hst
  rcases ho.headOf with hho | ⟨ty, nm, fe, rfl, rfl⟩ | hvh | ⟨hat, -⟩
  rotate_left
  · -- `__builtin_trap()`: the target traps, and C traps too, or silently
    -- goes wrong on conflicting accesses (`RStar.trap`; C17 6.5p2).
    rw [hc] at hcode
    obtain ⟨rfl, -⟩ := cfg_consD (by simpa using hcode) hns
    cases hst
    rcases RStar.trap (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs with hp | hb
    · exact .inl (.inr ⟨0, _, .inl hp, .inl .trapped⟩)
    · exact .inl (.inl hb)
  · -- A volatile access (`exprCode_volStep`), from the setting's atoms.
    obtain ⟨iv, rfl, hiv, -⟩ := hvh
    rw [hc] at hcode
    exact exprCode_volStep hAt hx hinv hnc hns hcode hf hK hrs ho hiv hgh hth hmc hst
  · exact (hatom hat).elim
  obtain ⟨s, rest, rfl, hsh⟩ := hho.cons
  rw [hc] at hcode
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
  have henv : NodeEnv X.E (a'.ctx us) (srcL ps) a h m :=
    ⟨hAt, rfl, hmi, hinv.pos m rfl, by rw [CStep.comps_of_unit hx.act.prog, hx.ctx]; rfl,
      by rw [CStep.enums_of_unit hx.act.prog, hx.ctx]; rfl, ((hinv.volAcc hS.novol).star hrs).ctx hK, hinv.expAddr m rfl,
      hS.novol.volParam hinv.acts.1⟩
  have hok := own_headOK hP henv hE hgh hth ho hcomb (by rintro rfl; exact hsh) (fun i hi => by subst hi; exact hsh.1) hatom
    (fun hb {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hh _ =>
      ((hbs hb).1 Kx _ _ _ _ _ _ _ [] hK (by rw [← hh]; exact hrs)).loadVolOK _ _ _ _)
    (fun hb {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} {_} hh _ =>
      ⟨((hbs hb).1 Kx _ _ _ _ _ _ _ [_] hK (by rw [← hh]; exact hrs)).loadVolOK _ _ _ _,
        fun _ _ hkr => (hbs hb).2 Kx _ _ _ _ _ _ _ _ _ _ _ _ hK (by rw [← hh]; exact hrs) hkr⟩)
  obtain ⟨-, hwr, -⟩ := MRAt.bounds ho.toMR
  obtain ⟨rfl, hstep | ⟨hstuck, -⟩⟩ := lcStep_code hsh hnc hst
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
  refine .expr (hx.stepAct hst) hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, ?_, hf⟩, hmem'⟩) (Nat.le_refl _)
    hx.stk hx.dst hx.retRes
  simp [cfg, hK₁]


/-- **The expression-step theorem** for the expression match, from its
parts (`StepPartsAt`) and the seams of the combined redexes (`MidStepAt`,
`MidEnterAt`, lane A21), at the flag `fl`. -/
theorem exprMatch_step_of {am vo : Bool} (hP : StepPartsAt fl bf) (hMid : MidStepAt fl bf) (hEnter : MidEnterAt fl bf) {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hbs : bf = true → BfVolAt (srcL ps) (.expr e c k a stk m) ∧ BfIndetAt (srcL ps) (.expr e c k a stk m))
    (hnc : NotCall S) (hlr : LcRes (.stmt S K a' stk' m')) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') := by
  by_cases hstut : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')
  · exact .inl (exprStep_stutter hms hst hstut)
  have hns : NoStutter S K := hstut
  cases hms with
  | expr hA hX hV hcur hi hstk hdc hrn =>
    rcases hcur with ⟨hfm, hmem⟩ | hmid | hiv
    · have hx : ExprAtAt fl ps us i S K a' stk' m' a stk m _ _ _ := ⟨hA, hX, hV, hi, hstk, hdc, hmem, hlr.1, hrn⟩
      rcases hfm with ⟨n, code₀, r, n', tail, hmr, hcode, hf⟩ | ⟨v, fp, t, he, ht, hd⟩ |
        ⟨v, fp, r, n, cc, cv, n₁, he, hr, hc, hcond, hf⟩
      · by_cases hne : code₀ = []
        · subst hne
          simp only [List.nil_append] at hcode
          exact hP.done hS hx hinv hnc hns hmr (hcode ▸ hf) hst
        · exact exprCode_step hP hEnter hS hx hinv hbs hnc hns hmr hne hcode hf hst
      · exact hP.dec hS hx hinv hnc hns he ht hd hst
      · exact hP.ready hS hx hinv hnc hns he hr hc hcond hf hst
    · exact hMid hS hA hX hV hi hstk hdc hrn hinv hnc hns hlr.1 hmid hst
    · -- A volatile initialiser between its address and its `vstore`
      -- (`InitVolMAt`, iii-2d-2c).
      exact .inl (initVolM_step hS ⟨hA, hX, hV, hi, hstk, hdc, hiv.mem, hlr.1, hrn⟩ hinv hnc hns hiv hst)

end


/-- `exprMatch_step_of` with the proved parts (`stepPartsAt fl`), at the
flag `fl`: the proof components left are the two seams of the combined
redexes, `MidStepAt fl bf` and `MidEnterAt fl bf` (lane A21), which
`exprMatch_step_all` discharges (`midStep_holds`, `midEnter_holds`),
besides the theorem's own premises (the setting, the matched state, the
source invariant, at `bf := true` the state's `BfVolAt` and `BfIndetAt`
(`hbs`, BfSafe.lean), the target invariant `LcRes`, and a target step
from a statement `S` with `NotCall S`). -/
theorem exprMatch_step {fl : Bool} {am vo : Bool} (hMid : MidStepAt fl bf) (hEnter : MidEnterAt fl bf) {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hbs : bf = true → BfVolAt (srcL ps) (.expr e c k a stk m) ∧ BfIndetAt (srcL ps) (.expr e c k a stk m))
    (hnc : NotCall S) (hlr : LcRes (.stmt S K a' stk' m')) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step_of (stepPartsAt fl) hMid hEnter hS hms hinv hbs hnc hlr hst

end VerifiedCC.Proof.Lower
