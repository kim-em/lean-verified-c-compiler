/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbKeep
import TrackerTheorems.VCG.AmbMono
import TrackerTheorems.VCG.SizeKeep
import TrackerTheorems.VCG.Frame
import TrackerTheorems.VCG.Spec
import TrackerTheorems.Logic.Frame

/-!
# The pointer fragments of the caller's objects, kept along a run

The state form of `AmbKeep.lean`'s invariant (`RK`), kept by every step of
the fragment from a statement or expression state (`rk_step`; a return
leaves the leaf, and the simulation stops there), and the store check of
a state (`SStoreS`), kept by the same steps (`sStoreS_step`), the ambiguity state
grown only from the caller's (`AMK`, `AmbMono.lean`; `amk_step`) and the
frames kept the caller's internal ones (`StkK`; `stkK_step`, which rests
on `Internal stk` for the steps that record an event in the frames), and
the sizes of the caller's blocks (`SzK`; `szK_step`), which keep a
protected block's bytes in range the same bytes along the run;
`reach_of_view'` is `reach_of_view` (AmbRun.lean) with all five carried
along (`SimRK`).

A step "of the fragment" in the lemmas below is one from a state of the
fragment's forms (`SFragS`) that is typed: a statement's continuation by
`ContTy`, an expression's by `ECTy`, with held bytes of their lengths
(`HeldLen`); the lemmas over a state take these from `StInv`, and every
state of the simulation has them (`SimR`).

`RK B M₀ s`: the memory of `s` holds, below `B`, only fragments `M₀` holds
at the same place (`FragKeep`), and `B ≤ next`; every local of the
activation is at or above `B` (`LocNew`), and so is every object an
initialisation of the continuation writes (`ContNew`, `ECNew`); and the
expression's stores that may write fragments designate objects at or
above `B`, or are to a local variable not yet evaluated, and its pending
stores are to such objects or hold no fragment (`ENew`). For a leaf called from a memory `M₀`, `B` is
`M₀.next`: the leaf's parameters and locals are its own new blocks.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress

section
variable {B : Nat}

/-! ### The objects of the leaf's frame -/

/-- Every object an initialisation of the continuation writes is at or
above `B` (and the continuation is of the fragment's forms). -/
def ContNew (B : Nat) : Cont → Prop
  | .stop => True
  | .seq _ k | .endBlock _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k => ContNew B k
  | .initRest b _ _ k => B ≤ b ∧ ContNew B k
  | _ => False

/-- The object an expression continuation initialises is at or above `B`. -/
def ECNew (B : Nat) : ExprCont → Prop
  | .init b _ _ => B ≤ b
  | _ => True

/-- The syntactic part of `RK`. -/
def SynNew (B : Nat) : State → Prop
  | .stmt _ k a _ _ => LocNew B a ∧ ContNew B k
  | .expr e c k a _ _ => LocNew B a ∧ ContNew B k ∧ ECNew B c ∧ ENew B e
  | _ => True

/-- **The store-location invariant** (module documentation). -/
def RK (B : Nat) (M₀ : Mem) (s : State) : Prop :=
  (∀ m, VerifiedCC.Proof.CStep.memOf s = some m → FragKeep B M₀ m ∧ B ≤ m.next) ∧ SynNew B s

/-- The expression of a state holds no `mixed` value with fragments. -/
def MixAt : State → Prop
  | .expr e .. => MixFree e
  | _ => True

theorem contNew_breakOut : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.breakOut = some (bs, k') →
    ContNew B k → ContNew B k'
  | .stop, _, _, h, _ => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, h, hk => contNew_breakOut (k := k) h hk
  | .initRest _ _ _ k, _, _, h, hk => contNew_breakOut (k := k) h hk.2
  | .endBlock _ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact contNew_breakOut h' hk
  | .loopWhile .., _, _, h, hk | .loopDo .., _, _, h, hk | .loopFor .., _, _, h, hk => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk
  | .initSlots .., _, _, _, hk | .endSwitch _, _, _, _, hk | .stmtExpr .., _, _, _, hk => by
    simp [ContNew] at hk

theorem contNew_continueAt : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.continueAt = some (bs, k') →
    ContNew B k → ContNew B k'
  | .stop, _, _, h, _ => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, h, hk => contNew_continueAt (k := k) h hk
  | .initRest _ _ _ k, _, _, h, hk => contNew_continueAt (k := k) h hk.2
  | .endBlock _ k, _, _, h, hk => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact contNew_continueAt h' hk
  | .loopWhile .., _, _, h, hk | .loopDo .., _, _, h, hk | .loopFor .., _, _, h, hk => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk
  | .initSlots .., _, _, _, hk | .endSwitch _, _, _, _, hk | .stmtExpr .., _, _, _, hk => by
    simp [ContNew] at hk

/-! ### Memories -/

/-- A block at or above `B` changed. -/
theorem fragKeep_update_high_of {m m₁ : Mem} (h : FragKeep B m m₁) {x : BlockId} (hx : B ≤ x) (blk' : Block) :
    FragKeep B m (m₁.update x blk') := by
  intro y B' hy hb j p k hj
  by_cases e : y = x
  · subst e; omega
  · simp only [Mem.update, e, ite_false] at hb; exact h y B' hy hb j p k hj

theorem fragKeep_alloc {m : Mem} (hB : B ≤ m.next) (n al : Nat) (ty : DeclTy) (kd : BlockKind) (ow : Owner)
    (rl : Bool) : FragKeep B m (m.alloc n al ty kd ow rl).1 := by
  intro y B' hy hb j p k hj
  by_cases e : y = m.next
  · subst e; omega
  · simp only [Mem.alloc, Mem.update, e, ite_false] at hb; exact ⟨B', hb, hj⟩

/-- **An allocation of locals** keeps the fragments below `B` and puts the
locals at or above `B`. -/
theorem allocLocals_keep {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : AllocLocals L a m xs a' m' bs) :
    B ≤ m.next → LocNew B a → FragKeep B m m' ∧ LocNew B a' := by
  induction h with
  | nil => exact fun _ hl => ⟨.refl _, hl⟩
  | cons _ _ _ _ ih =>
    intro hB hl
    obtain ⟨h₁, h₂⟩ := ih (by simp only [Mem.alloc]; omega) (fun y b hy => by
      simp only [Act.bind] at hy
      split at hy
      · cases hy; exact hB
      · exact hl y b hy)
    exact ⟨(fragKeep_alloc hB _ _ _ _ _ _).trans h₁, h₂⟩

theorem nofrags_replicate {o : AByte} (ho : ∀ p k, o ≠ .frag p k) (n : Nat) : NoFrags (List.replicate n o) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; exact ho

/-- `RK` of a successor, from `FragKeep` of the step's memories. -/
theorem rk_of {M₀ m : Mem} {s' : State} (hm : FragKeep B M₀ m) (hB : B ≤ m.next)
    (hk : ∀ m', VerifiedCC.Proof.CStep.memOf s' = some m' → FragKeep B m m' ∧ m.next ≤ m'.next) (hs : SynNew B s') : RK B M₀ s' :=
  ⟨fun m' h => let ⟨a, b⟩ := hk m' h; ⟨hm.trans a, Nat.le_trans hB b⟩, hs⟩

/-! ### A step -/

variable {L : Linked} {E : EnvSpec} {log : List Event} {M₀ : Mem}

set_option maxHeartbeats 1000000 in
/-- **A statement step of the fragment keeps `RK`**, at a typed
continuation (`ContTy`). -/
theorem rk_stmt {st : Stmt} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s' : State}
    (hs : Step L E log (.stmt st k a stk m) l s') (hf : sfragOK st = true ∧ ContOK k = true)
    (hty : ContTy (TyOK L a.unit) k) (hr : RK B M₀ (.stmt st k a stk m)) : RK B M₀ s' := by
  have hnx : ∀ m', VerifiedCC.Proof.CStep.memOf s' = some m' → m.next ≤ m'.next := fun m' h => (shapeKeep_step hs m m' rfl h).next_le
  obtain ⟨hm, hB⟩ := hr.1 m rfl
  obtain ⟨hl, hk⟩ := hr.2
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  case initZeroVol =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroVolUB =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroSplit =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initStoreBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBFUB =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initEarly =>
    exfalso; simp only [ContOK, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hf; omega
  case blockUB => exact ⟨fun _ e => by simp [VerifiedCC.Proof.CStep.memOf] at e, trivial⟩
  case block =>
    obtain ⟨h₁, h₂⟩ := allocLocals_keep ‹_› hB hl
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨h₁, hnx _ rfl⟩) ⟨h₂, hk⟩
  case nullEnd =>
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨(cback_freeAll _ _).fragKeep, hnx _ rfl⟩) ⟨hl, hk⟩
  case breakS =>
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨(cback_freeAll _ _).fragKeep, hnx _ rfl⟩)
      ⟨hl, contNew_breakOut ‹_› hk⟩
  case continueS =>
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨(cback_freeAll _ _).fragKeep, hnx _ rfl⟩)
      ⟨hl, contNew_continueAt ‹_› hk⟩
  case initS => exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨.refl _, hnx _ rfl⟩) ⟨hl, hl _ _ ‹_›, hk⟩
  case initAgg =>
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e
      exact ⟨(writeKeep_setBytes ‹_› (.inr (nofrags_replicate (fun _ _ e => by cases e) _)) rfl).fragKeep,
        hnx _ rfl⟩) ⟨hl, hl _ _ ‹_›, hk⟩
  case initZero =>
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e
      exact ⟨(writeKeep_setBytes ‹_› (.inr (nofrags_replicate (fun _ _ e => by cases e) _)) rfl).fragKeep,
        hnx _ rfl⟩) ⟨hl, hk⟩
  case initIndet =>
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e
      exact ⟨(writeKeep_setBytes ‹_› (.inr (nofrags_replicate (fun _ _ e => by cases e) _)) rfl).fragKeep,
        hnx _ rfl⟩) ⟨hl, hk⟩
  case initStore => exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨.refl _, hnx _ rfl⟩) ⟨hl, hk, hk.1, trivial⟩
  all_goals refine rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨.refl _, hnx _ rfl⟩) ?_
  all_goals first
    | exact ⟨hl, hk⟩
    | exact ⟨hl, hk, trivial, trivial⟩
    | exact ⟨hl, hk.2⟩
    | trivial

set_option maxHeartbeats 1000000 in
/-- **An expression step of the fragment keeps `RK`**, of an expression
whose stores pass the store check (`rstoreOK`) and that holds no `mixed`
value with fragments, at a typed continuation (`ECTy`) with held bytes of
their lengths (`HeldLen`). -/
theorem rk_expr {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event}
    {s' : State} (hs : Step L E log (.expr e c k a stk m) l s')
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (hst : rstoreOK e = true) (hc : ECTy c)
    (hhl : HeldLen ⟨L, a⟩ e) (hmix : MixFree e) (hr : RK B M₀ (.expr e c k a stk m)) : RK B M₀ s' := by
  have hnx : ∀ m', VerifiedCC.Proof.CStep.memOf s' = some m' → m.next ≤ m'.next := fun m' h => (shapeKeep_step hs m m' rfl h).next_le
  obtain ⟨hm, hB⟩ := hr.1 m rfl
  obtain ⟨hl, hk, hce, hn⟩ := hr.2
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  case exprStep =>
    have hred := ‹Red _ _ _ _ _›
    have hp := plugRed_plug hf.1 ‹PlugRed _ _ _ _›
    have hfr := (Plug.frag hp hf.1).1
    obtain ⟨hfk, hn'⟩ := red_keep hred hfr (rstoreOK.of_plug hp hst) (ENew.of_plug hp hn) (MixFree.of_plug hp hmix)
      (hhl.of_plug hp)
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨hfk, hnx _ rfl⟩)
      ⟨hl, hk, hce, ENew.plug hp hn (fun _ => hn') (fun h => LhsNew.red hred h hl)⟩
  case initV =>
    have hi := ‹m.Initialise _ _ _ _ _ _ _›
    cases hi
    exact rk_of hm hB (fun m' e => by
      simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e
      exact ⟨fragKeep_update_high_of (cback_of_blocks rfl).fragKeep hce _, hnx _ rfl⟩) ⟨hl, hk⟩
  case initVol => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolCplxUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initAggV => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initAggUB => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initNullptr => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  case initNullptrUB => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  all_goals first
    | (refine ⟨fun _ e => ?_, trivial⟩; simp [VerifiedCC.Proof.CStep.memOf] at e; done)
    | skip
  all_goals refine rk_of hm hB (fun m' e => ⟨?_, hnx _ e⟩) ?_
  all_goals first
    | (simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact .refl _)
    | (split at e <;> (simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact .refl _))
    | skip
  all_goals first
    | exact ⟨hl, hk⟩
    | trivial
    | (split <;> exact ⟨hl, hk⟩)


/-! ### The store check of a state -/

open VerifiedCC.Frontend in
/-- The store check of a continuation of the fragment's forms. -/
def ContStoreOK : Cont → Bool
  | .stop => true
  | .seq rest k => !Slice.Stmt.anyList BadStore rest && ContStoreOK k
  | .endBlock _ k => ContStoreOK k
  | .loopWhile c body k => ExprStoreOK c && StmtStoreOK body && ContStoreOK k
  | .loopDo body c k => StmtStoreOK body && ExprStoreOK c && ContStoreOK k
  | .loopFor c st body _ k =>
      !Slice.Expr.anyOpt BadStore c && !Slice.Expr.anyOpt BadStore st && StmtStoreOK body && ContStoreOK k
  | .initRest _ _ steps k => !Slice.Expr.anyStepList BadStore steps && ContStoreOK k
  | _ => false

open VerifiedCC.Frontend in
/-- The store check of an expression continuation of the fragment's forms. -/
def ECStoreOK : ExprCont → Bool
  | .discard | .ret | .init .. => true
  | .ite t e => StmtStoreOK t && StmtStoreOK e
  | .whileCond c body => ExprStoreOK c && StmtStoreOK body
  | .doCond body c => StmtStoreOK body && ExprStoreOK c
  | .forCond c st body _ | .forStep c st body _ =>
      !Slice.Expr.anyOpt BadStore c && !Slice.Expr.anyOpt BadStore st && StmtStoreOK body
  | _ => false

/-- **The store check of a state** (`StmtStoreOK`, LeafFrag.lean): of its
statement or expression, as far as evaluated (`rstoreOK`), and its
continuations. -/
def SStoreS : State → Prop
  | .stmt s k _ _ _ => StmtStoreOK s = true ∧ ContStoreOK k = true
  | .expr e c k _ _ _ => rstoreOK e = true ∧ ECStoreOK c = true ∧ ContStoreOK k = true
  | .ret _ k _ _ _ => ContStoreOK k = true
  | _ => True

theorem contStoreOK_breakOut : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.breakOut = some (bs, k') →
    ContStoreOK k = true → ContStoreOK k' = true
  | .stop, _, _, h, _ => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, h, hk => contStoreOK_breakOut (k := k) h (by simp only [ContStoreOK, Bool.and_eq_true] at hk; exact hk.2)
  | .initRest _ _ _ k, _, _, h, hk =>
    contStoreOK_breakOut (k := k) h (by simp only [ContStoreOK, Bool.and_eq_true] at hk; exact hk.2)
  | .endBlock _ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact contStoreOK_breakOut h' hk
  | .loopWhile .., _, _, h, hk | .loopDo .., _, _, h, hk | .loopFor .., _, _, h, hk => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    simp only [ContStoreOK, Bool.and_eq_true] at hk; simp [hk]
  | .initSlots .., _, _, _, hk | .endSwitch _, _, _, _, hk | .stmtExpr .., _, _, _, hk => by
    simp [ContStoreOK] at hk

theorem contStoreOK_continueAt : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.continueAt = some (bs, k') →
    ContStoreOK k = true → ContStoreOK k' = true
  | .stop, _, _, h, _ => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, h, hk =>
    contStoreOK_continueAt (k := k) h (by simp only [ContStoreOK, Bool.and_eq_true] at hk; exact hk.2)
  | .initRest _ _ _ k, _, _, h, hk =>
    contStoreOK_continueAt (k := k) h (by simp only [ContStoreOK, Bool.and_eq_true] at hk; exact hk.2)
  | .endBlock _ k, _, _, h, hk => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact contStoreOK_continueAt h' hk
  | .loopWhile .., _, _, h, hk | .loopDo .., _, _, h, hk | .loopFor .., _, _, h, hk => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk
  | .initSlots .., _, _, _, hk | .endSwitch _, _, _, _, hk | .stmtExpr .., _, _, _, hk => by
    simp [ContStoreOK] at hk

theorem anySteps_toList (f : ExprNode → Bool) (steps : Array InitStep) :
    VerifiedCC.Frontend.Slice.Expr.anySteps f steps = VerifiedCC.Frontend.Slice.Expr.anyStepList f steps.toList := by
  cases steps; rfl

theorem anyArr_toList (f : ExprNode → Bool) (ss : Array Stmt) :
    VerifiedCC.Frontend.Slice.Stmt.anyArr f ss = VerifiedCC.Frontend.Slice.Stmt.anyList f ss.toList := by
  cases ss; rfl

set_option maxHeartbeats 1000000 in
/-- **A statement step of the fragment keeps the store check**, at a
typed continuation (`ContTy`). -/
theorem sStoreS_stmt {st : Stmt} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s' : State}
    (hs : Step L E log (.stmt st k a stk m) l s') (hf : sfragOK st = true ∧ ContOK k = true)
    (hty : ContTy (TyOK L a.unit) k) (h : SStoreS (.stmt st k a stk m)) : SStoreS s' := by
  obtain ⟨h₁, h₂⟩ := h
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  case initZeroSplit =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initStoreBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initEarly =>
    exfalso; simp only [ContOK, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hf; omega
  case breakS => exact ⟨rfl, contStoreOK_breakOut ‹_› h₂⟩
  case continueS => exact ⟨rfl, contStoreOK_continueAt ‹_› h₂⟩
  all_goals first
    | trivial
    | (simp_all [SStoreS, StmtStoreOK, ContStoreOK, ECStoreOK, rstoreOK, ExprStoreOK,
        VerifiedCC.Frontend.Slice.Stmt.anyNode, VerifiedCC.Frontend.Slice.Stmt.anyList,
        VerifiedCC.Frontend.Slice.Expr.anyOpt, VerifiedCC.Frontend.Slice.Expr.anyStepList, anySteps_toList,
        anyArr_toList]; done)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
/-- **An expression step of the fragment keeps the store check.** -/
theorem sStoreS_expr {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s')
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (h : SStoreS (.expr e c k a stk m)) :
    SStoreS s' := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  case exprStep =>
    have hred := ‹Red _ _ _ _ _›
    have hp := plugRed_plug hf.1 ‹PlugRed _ _ _ _›
    have hfr := (Plug.frag hp hf.1).1
    exact ⟨rstoreOK.plug hp h₁ (Red.storeOK hred hfr (rstoreOK.of_plug hp h₁)), h₂, h₃⟩
  all_goals first
    | trivial
    | exact h₃
    | (simp_all [SStoreS, StmtStoreOK, ContStoreOK, ECStoreOK, ExprStoreOK,
        VerifiedCC.Frontend.Slice.Stmt.anyNode]; done)
    | (split <;> simp_all [SStoreS, StmtStoreOK, ContStoreOK, ECStoreOK, ExprStoreOK,
        VerifiedCC.Frontend.Slice.Stmt.anyNode]; done)


/-! ### Every step -/

/-- A statement or expression state. -/
def StmtOrExpr : State → Prop
  | .stmt .. | .expr .. => True
  | _ => False

/-- **`RK` is kept by every step of the fragment** from a statement or
expression state with the state invariant (`StInv`) and held bytes of
their lengths (`HeldLenAt`), whose stores pass the store check (`SStoreS`)
and whose expression holds no `mixed` value with fragments (`MixAt`). -/
theorem rk_step {s s' : State} {l : Option Event} (hs : Step L E log s l s') (hse : StmtOrExpr s)
    (hf : SFragS s) (hst : SStoreS s) (hi : StInv L s) (hhl : HeldLenAt L s) (hmix : MixAt s)
    (hr : RK B M₀ s) : RK B M₀ s' := by
  cases s with
  | stmt => exact rk_stmt hs hf hi.2.1 hr
  | expr => exact rk_expr hs hf hst.1 hi.2.2.2 hhl hmix hr
  | _ => exact hse.elim

/-- **The store check is kept by every step of the fragment** from a
statement or expression state with the state invariant (`StInv`;
`sStoreS_stmt`, `sStoreS_expr`). -/
theorem sStoreS_step {s s' : State} {l : Option Event} (hs : Step L E log s l s') (hse : StmtOrExpr s)
    (hf : SFragS s) (hi : StInv L s) (hst : SStoreS s) : SStoreS s' := by
  cases s with
  | stmt => exact sStoreS_stmt hs hf hi.2.1 hst
  | expr => exact sStoreS_expr hs hf hst
  | _ => exact hse.elim

/-- `RK` at a leaf's entry, from its memory's. -/
theorem rk_entry {st : Stmt} {bs : List BlockId} {a : Act} {stk : List Frame} {m : Mem}
    (hm : FragKeep B M₀ m) (hB : B ≤ m.next) (hl : LocNew B a) : RK B M₀ (.stmt st (.endBlock bs .stop) a stk m) :=
  ⟨fun m' e => by simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e; exact ⟨hm, hB⟩,
    hl, trivial⟩

theorem locNew_bindFrom : ∀ {a : Act} (xs : List String) {b : BlockId}, LocNew B a → B ≤ b →
    LocNew B (bindFrom a xs b)
  | _, [], _, hl, _ => hl
  | _, _ :: xs, _, hl, hb => locNew_bindFrom xs (fun y c hy => by
      simp only [Act.bind] at hy
      split at hy
      · cases hy; exact hb
      · exact hl y c hy) (Nat.le_succ_of_le hb)

/-- **`RK` at a leaf's entry state** (`entryState`), `B` the caller's
`next`: the caller's blocks are as they were, the parameters' new. -/
theorem rk_entryState {T : Target} {L : Linked} {u : Nat} {d : FunctionDecl} {b : FunctionBody} {M : Mem}
    {args : List Val} {stk : List Frame} (h : ArgsFit T b.params.toList args) :
    RK M.next M (entryState L u d b M args stk) := by
  refine rk_entry (fun x blk' hx hb j p k hj => ⟨blk', ?_, hj⟩) ?_ (locNew_bindFrom _ (fun _ _ e => by cases e) (Nat.le_refl _))
  · rw [← pushArgs_blocks_lt h hx]; exact hb
  · rw [pushArgs_next h]; omega

/-- The store check at a leaf's entry, from `LeafStoreOK`. -/
theorem sStoreS_entry {P : Program} {f : String} {body : FunctionBody} {bs : List BlockId} {a : Act}
    {stk : List Frame} {m : Mem} (hb : defBody? P f = some body) (h : LeafStoreOK P f = true) :
    SStoreS (.stmt body.body (.endBlock bs .stop) a stk m) := by
  simp only [LeafStoreOK, hb] at h
  exact ⟨h, rfl⟩

/-! ### The ambiguity state along the run -/

/-- **The ambiguity state has only grown from `M₀`'s** (`AmbMono`). -/
def AMK (M₀ : Mem) (s : State) : Prop := ∀ m, VerifiedCC.Proof.CStep.memOf s = some m → AmbMono M₀ m

theorem allocLocals_same {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : AllocLocals L a m xs a' m' bs) : AmbSame m m' := by
  induction h with
  | nil => exact .refl _
  | cons _ _ _ _ ih => exact (ambSame_alloc _ _ _ _ _ _ _).trans ih

set_option maxHeartbeats 1000000 in
/-- **A statement step of the fragment only grows the ambiguity state**,
at a typed continuation (`ContTy`). -/
theorem ambMono_stmt {st : Stmt} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event}
    {s' : State} (hs : Step L E log (.stmt st k a stk m) l s') (hf : sfragOK st = true ∧ ContOK k = true)
    (hty : ContTy (TyOK L a.unit) k) : ∀ m', VerifiedCC.Proof.CStep.memOf s' = some m' → AmbMono m m' := by
  intro m' e
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  case initZeroVol =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroVolUB =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroSplit =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initStoreBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBFUB =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initEarly =>
    exfalso; simp only [ContOK, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hf; omega
  all_goals simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq, reduceCtorEq] at e
  all_goals (try subst e)
  case block => exact .of_same (allocLocals_same ‹_›)
  case nullEnd => exact .of_same (ambSame_freeAll _ _)
  case breakS => exact .of_same (ambSame_freeAll _ _)
  case continueS => exact .of_same (ambSame_freeAll _ _)
  all_goals first
    | exact .refl _
    | exact .of_same (ambSame_update _ _ _)

set_option maxHeartbeats 1000000 in
/-- **An expression step of the fragment only grows the ambiguity state**,
at a typed continuation (`ECTy`). -/
theorem ambMono_expr {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s')
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (hc : ECTy c) :
    ∀ m', VerifiedCC.Proof.CStep.memOf s' = some m' → AmbMono m m' := by
  intro m' e'
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  case exprStep =>
    have hp := plugRed_plug hf.1 ‹PlugRed _ _ _ _›
    simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e'; subst e'
    exact red_mono ‹_› (Plug.frag hp hf.1).1
  case initV =>
    simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e'; subst e'
    exact ambMono_initialise ‹_›
  case initVol => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolCplxUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initAggV => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initAggUB => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initNullptr => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  case initNullptrUB => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  all_goals first
    | (simp [VerifiedCC.Proof.CStep.memOf] at e'; done)
    | (simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e'; subst e'; exact .refl _)
    | (split at e' <;> (simp only [VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e'; subst e'; exact .refl _))

/-- **`AMK` is kept by every step of the fragment** from a statement or
expression state with the state invariant (`StInv`). -/
theorem amk_step {s s' : State} {l : Option Event} (hs : Step L E log s l s') (hse : StmtOrExpr s)
    (hf : SFragS s) (hi : StInv L s) (hr : AMK M₀ s) : AMK M₀ s' := by
  cases s with
  | stmt => exact fun m' e => (hr _ rfl).trans (ambMono_stmt hs hf hi.2.1 m' e)
  | expr => exact fun m' e => (hr _ rfl).trans (ambMono_expr hs hf hi.2.2.2 m' e)
  | _ => exact hse.elim

/-- **`AMK` at a leaf's entry state**: pushing the arguments leaves the
ambiguity state as it was. -/
theorem amk_entryState {L : Linked} {u : Nat} {d : FunctionDecl} {b : FunctionBody} {M : Mem}
    {args : List Val} {stk : List Frame} : AMK M (entryState L u d b M args stk) := by
  intro m e
  simp only [entryState, VerifiedCC.Proof.CStep.memOf, Option.some.injEq] at e; subst e
  have h := stepRest_pushArgs (L.declTy u) M b.params.toList args
  have h₁ := congrArg Mem.ambChoice h
  have h₂ := congrArg Mem.ambRep h
  have h₃ := congrArg Mem.constraints h
  simp only [stepRest] at h₁ h₂ h₃
  exact .of_same ⟨h₁, h₂, h₃⟩

/-! ### The caller's frames along the run -/

/-- The frames of a statement, expression or return state. -/
def stkOf : State → Option (List Frame)
  | .stmt _ _ _ stk _ | .expr _ _ _ _ stk _ | .ret _ _ _ stk _ => some stk
  | _ => none

/-- **The frames are still the caller's `stk`**, all internal calls
(`Internal`). `Internal stk` is what lets a step that records an event in
the frames (`recordEv`, a volatile access) leave them as they were
(`recordEv_internal`); the fragment makes no call. -/
def StkK (stk : List Frame) (s : State) : Prop := Internal stk ∧ ∀ stk', stkOf s = some stk' → stk' = stk

set_option maxHeartbeats 1000000 in
/-- **A statement step of the fragment keeps the frames.** -/
theorem stkK_stmt {st : Stmt} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event}
    {s' : State} (hs : Step L E log (.stmt st k a stk m) l s') (hf : sfragOK st = true ∧ ContOK k = true)
    (hI : Internal stk) : ∀ stk', stkOf s' = some stk' → stk' = stk := by
  intro stk' e
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  all_goals (simp only [stkOf, Option.some.injEq, reduceCtorEq, recordEv_internal hI] at e)
  all_goals first
    | exact e.symm
    | (split at e <;> simp only [stkOf, Option.some.injEq, reduceCtorEq] at e <;> exact e.symm)

set_option maxHeartbeats 1000000 in
/-- **An expression step of the fragment keeps the frames.** -/
theorem stkK_expr {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s')
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (hI : Internal stk) :
    ∀ stk', stkOf s' = some stk' → stk' = stk := by
  intro stk' e'
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  all_goals (simp only [stkOf, Option.some.injEq, reduceCtorEq, recordEv_internal hI] at e')
  all_goals first
    | exact e'.symm
    | (rename_i b _; cases b <;> simp at e' <;> exact e'.symm)

/-- **`StkK` is kept by every step of the fragment** from a statement or
expression state; it rests on `Internal stk` for the steps that record an
event in the frames (`StkK`). -/
theorem stkK_step {stk : List Frame} {s s' : State} {l : Option Event} (hs : Step L E log s l s')
    (hse : StmtOrExpr s) (hf : SFragS s) (hr : StkK stk s) : StkK stk s' := by
  refine ⟨hr.1, ?_⟩
  cases s with
  | stmt => obtain rfl := hr.2 _ rfl; exact stkK_stmt hs hf hr.1
  | expr => obtain rfl := hr.2 _ rfl; exact stkK_expr hs hf hr.1
  | _ => exact hse.elim

/-- **`StkK` at a leaf's entry state**, called from internal frames. -/
theorem stkK_entryState {L : Linked} {u : Nat} {d : FunctionDecl} {b : FunctionBody} {M : Mem}
    {args : List Val} {stk : List Frame} (h : Internal stk) : StkK stk (entryState L u d b M args stk) :=
  ⟨h, fun _ e => by simp only [entryState, stkOf, Option.some.injEq] at e; exact e.symm⟩

/-! ### The sizes of the caller's blocks along the run -/

/-- **The blocks of `M₀` below its `next` keep their sizes** in the memory
of `s` (`Size.SzKeep`). -/
def SzK (M₀ : Mem) (s : State) : Prop := ∀ m, Size.memOf s = some m → Size.SzKeep M₀ m

/-- **`SzK` is kept by every step** (`Size.szKeep_step`) from a state
with a memory. -/
theorem szK_step {m : Mem} {s s' : State} {l : Option Event} (hs : Step L E log s l s')
    (hm : Size.memOf s = some m) (hr : SzK M₀ s) : SzK M₀ s' :=
  fun m' hm' => (hr m hm).trans (Size.szKeep_step hs m m' hm hm')

/-- **`SzK` at a leaf's entry state**: the parameters' cells are new blocks. -/
theorem szK_entryState {T : Target} {L : Linked} {u : Nat} {d : FunctionDecl} {b : FunctionBody} {M : Mem}
    {args : List Val} {stk : List Frame} (h : ArgsFit T b.params.toList args) :
    SzK M (entryState L u d b M args stk) := by
  intro m hm
  simp only [entryState, Size.memOf, Option.some.injEq] at hm; subst hm
  refine ⟨by rw [pushArgs_next h]; exact Nat.le_add_right _ _, fun x blk hx hb => ⟨blk, ?_, rfl, rfl⟩⟩
  rw [pushArgs_blocks_lt h hx]; exact hb

end

/-! ### Along a run -/

section
variable {fl vo va am : Bool} {L : Linked} {E : EnvSpec}

/-- **`SimR` with `RK`, the store check, `AMK`, `StkK` and `SzK`.** -/
def SimRK (F : Flags) (L : Linked) (B : Nat) (M₀ : Mem) (stk : List Frame) (s sv : State × List Event) : Prop :=
  SimR F L s sv ∧ RK B M₀ s.1 ∧ SStoreS s.1 ∧ AMK M₀ s.1 ∧ StkK stk s.1 ∧ SzK M₀ s.1

theorem simRK_step (hU : UnitsAt ⟨fl, vo, va, am⟩ L) (hvv : va = true → vo = false ∧ am = false)
    {B : Nat} {M₀ : Mem} {stk : List Frame} {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c) (hQ : ∀ c, Q c → LiveSt c.1)
    {s sv s' : State × List Event} {l : Option Event} (hr : SimRK ⟨fl, vo, va, am⟩ L B M₀ stk s sv)
    (hall : ∀ l sv', (openLTS L E).step sv l sv' → Reach (openLTS L E) I W Q sv')
    (hsafe : ∀ l sv', (openLTS L E).step sv l sv' → ¬ (openLTS L E).ub sv')
    (hex : ∃ l sv', (openLTS L E).step sv l sv') (hs : (openLTS L E).step s l s') :
    ∃ sv', (openLTS L E).step sv l sv' ∧ SimRK ⟨fl, vo, va, am⟩ L B M₀ stk s' sv' := by
  obtain ⟨sv', hsv, hr'⟩ := simR_step hU hvv hW hQ hr.1 hall hsafe hex hs
  refine ⟨sv', hsv, hr', ?_⟩
  obtain ⟨⟨K, ⟨ht, hst⟩, hfr, hi, -, hv⟩, hk, hso, hab, hsk, hsz⟩ := hr
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv; obtain ⟨s₁', t'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  simp only at ht hst hfr hi hv hs hk hso hab hsk hsz ⊢
  cases hst with
  | stmt =>
    exact ⟨rk_step hs trivial hfr hso hi.1 hi.2.2.2.1 trivial hk, sStoreS_step hs trivial hfr hi.1 hso,
      amk_step hs trivial hfr hi.1 hab, stkK_step hs trivial hfr hsk, szK_step hs rfl hsz⟩
  | expr _ he =>
    exact ⟨rk_step hs trivial hfr hso hi.1 hi.2.2.2.1 (ERel.mixFree he) hk, sStoreS_step hs trivial hfr hi.1 hso,
      amk_step hs trivial hfr hi.1 hab, stkK_step hs trivial hfr hsk, szK_step hs rfl hsz⟩
  | ret =>
    simp only [ViewOK] at hv; subst hv; subst ht
    exact (view_ret_dead hW hQ hall hex).elim
  | _ => cases hs

/-- **`reach_of_view` with `RK`, the store check, `AMK`, `StkK` and `SzK` carried along**: from
a derivation of the view with no waiting state, ending at statement,
expression or return states, one of every real state it simulates, each
of whose states keeps the fragments of the blocks below `B` (`RK`). -/
theorem reach_of_view' (hU : UnitsAt ⟨fl, vo, va, am⟩ L) (hvv : va = true → vo = false ∧ am = false)
    {B : Nat} {M₀ : Mem} {stk : List Frame} {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c) (hQ : ∀ c, Q c → LiveSt c.1)
    {sv : State × List Event} (h : Reach (openLTS L E) I W Q sv) :
    ∀ s, SimRK ⟨fl, vo, va, am⟩ L B M₀ stk s sv →
      Reach (openLTS L E) (Lift (SimRK ⟨fl, vo, va, am⟩ L B M₀ stk) I) (Lift (SimRK ⟨fl, vo, va, am⟩ L B M₀ stk) W)
        (Lift (SimRK ⟨fl, vo, va, am⟩ L B M₀ stk) Q) s :=
  Reach.sim (SimRK ⟨fl, vo, va, am⟩ L B M₀ stk) (fun _ _ _ hw => hW _ hw) (fun _ _ h hu => simR_ub h.1 hu)
    (fun _ _ h hf => simR_final h.1 hf) (fun _ _ h hb => simR_envBad h.1 hb) (fun _ _ h ht => simR_trap h.1 ht)
    (fun _ _ h hf => simR_fault h.1 hf) (fun c hq hu => by
      have e := hQ c hq; obtain ⟨c₁, t⟩ := c; simp only [openLTS] at hu e; split at hu <;> simp_all [LiveSt])
    (fun _ _ hr _ hall _ hex => simR_prog hU hW hQ hr.1 hall hex)
    (fun _ _ _ _ hr _ hall hsafe hex hs => simRK_step hU hvv hW hQ hr hall hsafe hex hs) h

/-- **`RK` at a state of a derivation of `reach_of_view'`**: its memory
keeps the fragments of the blocks below `B`. -/
theorem Lift.fragKeep {B : Nat} {M₀ : Mem} {stk : List Frame} {P : State × List Event → Prop} {c : State × List Event}
    (h : Lift (SimRK ⟨fl, vo, va, am⟩ L B M₀ stk) P c) {m : Mem} (hm : VerifiedCC.Proof.CStep.memOf c.1 = some m) :
    FragKeep B M₀ m :=
  let ⟨_, hr, _⟩ := h; (hr.2.1.1 m hm).1

/-- **`AMK` at a state of a derivation of `reach_of_view'`.** -/
theorem Lift.ambMono {B : Nat} {M₀ : Mem} {stk : List Frame} {P : State × List Event → Prop} {c : State × List Event}
    (h : Lift (SimRK ⟨fl, vo, va, am⟩ L B M₀ stk) P c) {m : Mem} (hm : VerifiedCC.Proof.CStep.memOf c.1 = some m) :
    AmbMono M₀ m :=
  let ⟨_, hr, _⟩ := h; hr.2.2.2.1 m hm

/-- **`StkK` at a state of a derivation of `reach_of_view'`**: its frames
are the caller's. -/
theorem Lift.stk {B : Nat} {M₀ : Mem} {stk : List Frame} {P : State × List Event → Prop} {c : State × List Event}
    (h : Lift (SimRK ⟨fl, vo, va, am⟩ L B M₀ stk) P c) {stk' : List Frame} (hs : stkOf c.1 = some stk') :
    stk' = stk :=
  let ⟨_, hr, _⟩ := h; hr.2.2.2.2.1.2 _ hs

end


end VerifiedCC.Logic.VCG
