/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprFacts
import VerifiedCC.Proof.Lower.MatchFull
import VerifiedCC.Proof.Lower.RetTy
import VerifiedCC.Proof.Lower.MidStage

/-!
# The expression match, as the overall relation takes it

`exprMatch us : EMatch` (`Frame.lean`), the `EM` of `ExprFacts`:

* `cur X e c k a m mL code B a'` (`FullM`, with the C memory `m` equal to
  the lowered one `mL` but for `extCalls`; or `MidM`): the code still to run is that of
  the operand match (`MR`, in the lowered activation's evaluation context
  and temporaries, and the C memory), then the code of the full
  expression's use and of the continuation (`FullR`). Or a condition of a
  loop has been decided (`DecR`): C has its value, of truth value `t`
  in `m`, and the lowered code has branched on it, `skip` when true and
  `exit 0` when false, and runs the body's `block` (and the `for` step)
  in the loop's `loop` before C takes its loop step. Or a condition's
  truth value is ready (`Ready`): C has its value, the lowered code of its
  truth value (`CondR`: for a pointer, its `ptrTruth`) has run, and the
  test's branch follows (`FullR` of the code before the truth value).
  Or (`InitVolM`, with `m` equal to `mL` but for `extCalls`) a volatile
  initialiser's address has been computed and its `vstore` is next: C has
  caught up on the value, and waits for the store's event.
* `susp X e c k a dst code B a'`: whatever value fits the destination
  (`DstOK`) fills the call's hole, the expression matches the code after
  the call, with the value in the destination. So both resumes hold by
  definition (`resumesExt`, `resumesInt`); the call's step lemma proves
  `susp`.
* `start` (`exprMatch_start`): every way a statement starts a full
  expression matches, its source not yet evaluated (`MRAt.src`); a
  `return`'s result has the function's result type (`RetR`, from the
  typing invariant).

Each is indexed by the flag `fl` of the lowering (`DecRAt`, `FullMAt`,
`MidMAt`, `InitVolMAt`, `exprMatchAt`); `exprMatch_start` holds at either flag, from
`TInvAt ps ⟨fl, vo, false, am, mem⟩` and an activation of the function lowered at `fl`
(`ActRAt`). The names without `At` are the `false` instances.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {fl : Bool}

/-- **A decided loop condition**, of truth value `t`: the code after the
lowered test's branch (`skip` when true, `exit 0` when false) in the
loop's `loop`. -/
inductive DecRAt (fl : Bool) : SCtx → C.ExprCont → C.Cont → Bool → List St → Lc.Cont → Prop
  | whileCond {X c body k n₀ code v n cc cv n₁ b n₂ K t} : LowRAt X.E fl c n₀ code (some v) n → CondRAt fl v n cc cv n₁ →
      LowSAt fl X.loopBody body n₁ b n₂ → LowKAt fl X k (kflat K).1 (kflat K).2 →
      DecRAt fl X.loopBody (.whileCond c body) k t ((if t then [] else [.exit 0]) ++ [.block b])
        (.loop (.seq (.seq (seqList (code ++ cc)) (testIte cv)) (.block b)) K)
  | doCond {X body c k n₀ b n code v n₁ cc cv n₂ K t} : LowSAt fl X.loopBody body n₀ b n →
      LowRAt X.E fl c n code (some v) n₁ → CondRAt fl v n₁ cc cv n₂ → LowKAt fl X k (kflat K).1 (kflat K).2 →
      DecRAt fl X.loopBody (.doCond body c) k t (if t then [] else [.exit 0])
        (.loop (.seq (.block b) (.seq (seqList (code ++ cc)) (testIte cv))) K)
  | forCond {X c step body k n₀ code v n cc cv n₁ b n₂ st n₃ K t fi} : LowRAt X.E fl c n₀ code (some v) n →
      CondRAt fl v n cc cv n₁ → LowSAt fl X.loopBody body n₁ b n₂ → LowStepAt fl X step n₂ st n₃ →
      LowKAt fl X k (kflat K).1 (kflat K).2 →
      DecRAt fl X.loopBody (.forCond (some c) step body fi) k t ((if t then [] else [.exit 0]) ++ [.block b] ++ flatS st)
        (.loop (.seq (.seq (seqList (code ++ cc)) (testIte cv)) (.seq (.block b) st)) K)

/-- `DecRAt` without the floats slice. -/
abbrev DecR := DecRAt false
abbrev DecR.whileCond := @DecRAt.whileCond false
abbrev DecR.doCond := @DecRAt.doCond false
abbrev DecR.forCond := @DecRAt.forCond false

/-- **The match of a full expression in mid-evaluation.** -/
def FullMAt (fl : Bool) (us : List Lc.Unit) (X : SCtx) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (m : C.Mem)
    (code : List St) (B : Lc.Cont) (a' : Lc.Act) : Prop :=
  (∃ n code₀ r n' tail, MRAt X.E (a'.ctx us) a'.temps m fl e n code₀ r n' ∧ code = code₀ ++ tail ∧
    FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail B) ∨
  (∃ v fp t, e = .val v fp ∧ C.truth m v = some t ∧ DecRAt fl X c k t code B) ∨
  ∃ v fp r n cc cv n₁, e = .val v fp ∧ Ready (a'.ctx us) a'.temps m v cv ∧ CondRAt fl r n cc cv n₁ ∧ IsCond c ∧
    FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k (some r) n (cc ++ code) B

/-- `FullMAt` without the floats slice. -/
abbrev FullM := FullMAt false

/-- **A combined redex between its lowered load and its lowered store**
(`compoundAssign`, `incDec`, `ptrCompoundAssign`, `ptrIncDec`): the
operand match is a `MidR` (`MidStage.lean`), with the C memory `m` the
one before the combined step and the lowered memory `mL` the one of the
stage; then the code of the full expression's use and of the
continuation (`FullR`). -/
def MidMAt (fl : Bool) (us : List Lc.Unit) (X : SCtx) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (m mL : C.Mem)
    (code : List St) (B : Lc.Cont) (a' : Lc.Act) : Prop :=
  ∃ n code₀ r n' tail, MidRAt X.E (a'.ctx us) a'.temps m mL fl e n code₀ r n' ∧ code = code₀ ++ tail ∧
    FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail B

/-- `MidMAt` without the floats slice. -/
abbrev MidM := MidMAt false

/-- In a combined redex's in-between states the code still to run starts
with an instruction that is not a call. -/
theorem MidMAt.head {us : List Lc.Unit} {X : SCtx} {e : C.RExpr} {c k m mL code B a'}
    (h : MidMAt fl us X e c k m mL code B a') : ∃ i rest, code = .instr i :: rest ∧ Cfg.isCall i = false := by
  obtain ⟨_, _, _, _, tail, hm, rfl, -⟩ := h
  obtain ⟨i, rest, rfl, hi, -, -⟩ := hm.head
  exact ⟨i, rest ++ tail, rfl, hi⟩

theorem MidM.head {us : List Lc.Unit} {X : SCtx} {e : C.RExpr} {c k m mL code B a'}
    (h : MidM us X e c k m mL code B a') : ∃ i rest, code = .instr i :: rest ∧ Cfg.isCall i = false :=
  MidMAt.head h

/-- **A volatile initialiser whose `vstore` is next** (iii-2d-2c): C has
caught up on the initialiser's value `x`; the address of the volatile
subobject at `off` of the object in slot `s` (whose block is `b`) is
`addr`'s value, the `vstore` of `v` to it comes next, then the object's
remaining initialisation steps (`LowIsAt`) and the continuation; the
memories are equal but for `extCalls`. The predicate does not fix the
offset or how `addr` was computed. `done_init` builds it only at a
nonzero offset, after `Initialise` succeeds in C, when the target has
taken the silent `ptrAdd` of the address (`OffR.pos`) into a temporary
and C waits for the store's event (`C.Step.initVol`); its step is
`initVolM_step`. -/
def InitVolMAt (fl : Bool) (us : List Lc.Unit) (X : SCtx) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (m mL : C.Mem)
    (code : List St) (B : Lc.Cont) (a' : Lc.Act) : Prop :=
  ∃ x fp b off ty s t al, ∃ (addr : Expr .ptr) (v : Expr t), ∃ ty₀ rest n sts n₁ k' L,
    e = .val x fp ∧ c = .init b off ty ∧ k = .initRest b ty₀ rest k' ∧ ty.quals.volatile = true ∧
    (a'.ctx us).slot s = some b ∧ styOf? X.E.P.enums X.E.T ty.ty fl = some t ∧ C.alignOf X.E.T X.E.P.enums ty.ty = some al ∧
    initTy X.E.P.enums fl ty = true ∧ addr.eval (a'.ctx us) a'.temps = some (.ptr (.blk b off .whole)) ∧
    v.eval (a'.ctx us) a'.temps = some x ∧ LowIsAt fl X s ty₀ rest n sts n₁ ∧ LowKAt fl X k' L B ∧
    code = .instr (.vstore addr v al) :: (sts.flatMap flatS ++ L) ∧ MemEq m mL

/-- A volatile initialiser's code still to run starts with its `vstore`,
not a call. -/
theorem InitVolMAt.head {us : List Lc.Unit} {X : SCtx} {e : C.RExpr} {c k m mL code B a'}
    (h : InitVolMAt fl us X e c k m mL code B a') : ∃ i rest, code = .instr i :: rest ∧ Cfg.isCall i = false := by
  obtain ⟨_, _, _, _, _, _, _, _, addr, v, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, hc, -⟩ := h
  exact ⟨_, _, hc, rfl⟩

theorem InitVolMAt.mem {us : List Lc.Unit} {X : SCtx} {e : C.RExpr} {c k m mL code B a'}
    (h : InitVolMAt fl us X e c k m mL code B a') : MemEq m mL := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := h
  exact hm

/-- **The expression match**, at the flag `fl`, one of three cases:
`FullMAt` with the memories equal but for `extCalls` (`MemEq`); a
combined redex in between its lowered load and store (`MidMAt`, whose
memories differ by the stage); or a volatile initialiser whose `vstore`
is next (`InitVolMAt`, which includes `MemEq`). -/
def exprMatchAt (fl : Bool) (us : List Lc.Unit) : EMatch where
  cur X e c k _ m mL code B a' := (FullMAt fl us X e c k m code B a' ∧ MemEq m mL) ∨ MidMAt fl us X e c k m mL code B a' ∨
    InitVolMAt fl us X e c k m mL code B a'
  susp X e c k _ dst code B a' := ∀ fp e' v m, C.PlugRet e (.hole fp) (.val v fp.settleCall) e' → DstOK dst v →
    FullMAt fl us X e' c k m code B (a'.setDst dst v)

/-- `exprMatchAt` without the floats slice. -/
abbrev exprMatch := exprMatchAt false

theorem exprMatch_resumesExt (us : List Lc.Unit) : ResumesExt (exprMatchAt fl us) :=
  fun _ _ _ _ _ _ _ _ _ _ fp e' v m _ hs hp hv hd hm => .inl ⟨hs fp e' v m hp (dstOK_of hd hv), hm⟩

theorem exprMatch_resumesInt (us : List Lc.Unit) : ResumesInt (exprMatchAt fl us) :=
  fun _ _ _ _ _ _ _ _ _ fp e' v m _ hs hp _ hd hm => .inl ⟨hs fp e' v m hp hd, hm⟩

/-! ### Starting a full expression -/

theorem flatS_condS {X : SCtx} {c n sc cv n₁} (h : CondSAt fl X c n sc cv n₁) :
    ∃ n' code v cc, LowRAt X.E fl c n code (some v) n' ∧ CondRAt fl v n' cc cv n₁ ∧ sc = seqList (code ++ cc) ∧
      flatS sc = code ++ cc := by
  cases h with
  | mk hl hc => exact ⟨_, _, _, _, hl, hc, rfl, ((lowR_atoms hl).append (condR_atoms hc)).seqList⟩

theorem start_mr {us : List Lc.Unit} {X : SCtx} {e : Ast.Expr} {c k m code B a'} {n code₀ r n' tail}
    (hl : LowRAt X.E fl e n code₀ r n') (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail B) (hc : code = code₀ ++ tail) :
    FullMAt fl us X (.src e) c k m code B a' :=
  .inl ⟨n, code₀, r, n', tail, .src hl, hc, hf⟩

/-- **Every way a statement starts a full expression matches**, at the
flag `fl`. For `return e`, the typing invariant ties the lowered result
to the function's lowered result type (`retR_start`). -/
theorem exprMatch_start {am : Bool} {vo : Bool} {ps : List Program} {us : List Lc.Unit} {P : Program} {X : SCtx} {e : Ast.Expr}
    {c k a stk m code B a'} {mem : Bool} (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hinv : TInvAt ps ⟨fl, vo, false, am, mem⟩ (.expr (.src e) c k a stk m))
    (h : StartAt fl (a'.ctx us) X e c k code B) : FullMAt fl us X (.src e) c k m code B a' := by
  cases h with
  | discard hl hk => exact start_mr hl (.discard hk) rfl
  | ite hc ht he hk =>
    obtain ⟨_, _, _, _, hl, hcr, -, hf⟩ := flatS_condS hc
    exact start_mr hl (.ite hcr ht he hk) (by rw [hf]; simp)
  | whileCond ht hb hk =>
    cases ht with
    | mk hc =>
      obtain ⟨_, _, _, _, hl, hcr, rfl, hf⟩ := flatS_condS hc
      exact start_mr hl (.whileCond hl hcr hb hk) (by simp [flatS, hf, testIte])
  | doCond hb ht hk =>
    cases ht with
    | mk hc =>
      obtain ⟨_, _, _, _, hl, hcr, rfl, hf⟩ := flatS_condS hc
      exact start_mr hl (.doCond hb hl hcr hk) (by simp [flatS, hf, testIte])
  | forCond ht hb hs hk =>
    cases ht with
    | mk hc =>
      obtain ⟨_, _, _, _, hl, hcr, rfl, hf⟩ := flatS_condS hc
      exact start_mr hl (.forCond hl hcr hb hs hk) (by simp [flatS, hf, testIte])
  | forStep hl hs hk => exact start_mr hl (.forStep hs hk) (by simp)
  | ret hnc hl hk => exact start_mr hl (.ret (retR_start hA hX hinv hnc hl).1 (retR_start hA hX hinv hnc hl).2 hk) rfl
  | init hb _ ht hal hl ho his hk hsl hav =>
    exact start_mr hl (.init hb ht hal ho his hk hsl hav) (by simp)
  | switchCond hl hb hk => exact start_mr hl (.switchCond hb hk) rfl

end VerifiedCC.Proof.Lower
