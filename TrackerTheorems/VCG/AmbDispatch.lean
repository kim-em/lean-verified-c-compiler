/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRedA
import TrackerTheorems.VCG.AmbRedB
import TrackerTheorems.VCG.AmbExprInv

/-!
# The redex rules, real against view, dispatched

`red_sim`, `red_prog` and `redUB_sim`: `RedSim`, `RedProg` and
`RedUBSim` for every `Red` and `RedUB` rule, by the rule's lemma or, for
a rule whose redex is outside the fragment (`rfragOK`), vacuously. The
side conditions of the rules' lemmas are hypotheses, each about the
redexes it concerns.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- A pointer equality redex (`Red.ptrEq`'s form). -/
def PtrCmpRedex (r : RExpr) : Prop :=
  ∃ o a b fe ty p q f₁ f₂, r = .op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]

/-- A relational pointer comparison or a pointer difference of `p` and `q`
(`Red.ptrRel`, `Red.ptrDiff`). -/
def PtrRelRedex (r : RExpr) (p q : Ptr) : Prop :=
  ∃ n ty f₁ f₂, r = .op n ty [.val (.ptr p) f₁, .val (.ptr q) f₂] ∧
    ((∃ o a b fe, n = .cmp o .pointer a b fe ∧ (o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)) ∨ ∃ a b sz, n = .ptrDiff a b sz)

/-- Two ambiguities of `p` and `q` with the same blocks and different
classes are both outside `K` (`RedSim.ptrRel`'s `hlink`). -/
def LinkOK (K : List Nat) (m : Mem) (p q : Ptr) : Prop :=
  ∀ b₁ b₂ i j s₁ s₂, m.norm p = .amb b₁ b₂ i s₁ → m.norm q = .amb b₁ b₂ j s₂ → i ≠ j → ¬ InK m K i ∧ ¬ InK m K j

/-- A load, store or cast of a structure or union (`Red.loadAgg`,
`Red.assignAgg`, `Red.castAgg`): a redex `NodeOK` admits, with no lemma
yet. -/
def AggRedex (r : RExpr) : Prop :=
  (∃ e cst fe rp ty p fp c, r = .op (.conv .lvalue e cst fe rp) ty [.loc p fp] ∧ e.ty.ty = .composite c) ∨
  (∃ l r₀ ty p f₁ bs f₂ c, r = .op (.assign l r₀) ty [.loc p f₁, .val (.agg bs) f₂] ∧ l.ty.ty = .composite c) ∨
  (∃ e cst fe rp ty bs fp c, r = .op (.conv .cast e cst fe rp) ty [.val (.agg bs) fp] ∧ e.ty.ty = .composite c)

/-- PENDING (sim-red-a): the redexes of `Red.defer`, `Red.compoundRead`
and `Red.compoundHeld`, whose lemmas are not in yet. The hypotheses
about them go when the lemmas land. -/
def PendRedex (r : RExpr) : Prop :=
  (∃ n ty p f ks l, r = .op n ty (.loc p f :: ks) ∧ storeLhs n = some l) ∨
  (∃ n ty p f₁ r₀ l, r = .op n ty [.loc p f₁, r₀] ∧ compoundLhs n = some l) ∨
  (∃ n ty p f₁ y f₂ bs l, r = .op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []] ∧ compoundLhs n = some l)

/-! ### Kinds outside the fragment -/

theorem intArith_of_flt {T : Target} {k : ArithKind} {f} (h : arithFltOf T k = some f) : IntArith k = false := by
  cases k <;> simp_all [arithFltOf, IntArith]

theorem intArith_of_cplx {T : Target} {k : ArithKind} {f} (h : cplxArithOf T k = some f) : IntArith k = false := by
  cases k <;> simp_all [cplxArithOf, IntArith]

theorem cmpOK_of_flt {T : Target} {k : CmpKind} {f} (h : cmpFltOf T k = some f) : CmpOK k = false := by
  cases k <;> simp_all [cmpFltOf, CmpOK]

theorem cmpOK_of_cplx {T : Target} {k : CmpKind} {f} (h : cmpCplxOf T k = some f) : CmpOK k = false := by
  cases k <;> simp_all [cmpCplxOf, CmpOK]

theorem nodeOK_of_vmKids {n : ExprNode} {es} (h : vmKids n = some es) : NodeOK n = false := by
  cases n <;> simp_all [vmKids, NodeOK]

/-- Close a goal whose redex is at a node of a kind outside the fragment:
floating or complex arithmetic and comparisons, variably modified
operands. -/
macro "kind_vac" : tactic =>
  `(tactic| (exfalso; first
    | (have hn := nodeOK_of_frag ‹rfragOK _ = true›
       first
       | (have := intArith_of_flt ‹_›; simp_all [NodeOK])
       | (have := intArith_of_cplx ‹_›; simp_all [NodeOK])
       | (have := cmpOK_of_flt ‹_›; simp_all [NodeOK])
       | (have := cmpOK_of_cplx ‹_›; simp_all [NodeOK])
       | (have := vmStride_frag hn; simp_all))
    | (have := nodeOK_of_vmKids ‹_›
       simp_all [rfragOK, ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode])))

section
variable {K : List Nat} {X : Ctx}

macro "red_vac" : tactic =>
  `(tactic| (exfalso; simp_all [rfragOK, rfragList, NodeOK', NodeOK, ExprOK, ConvOK, IntArith, CmpOK,
      VerifiedCC.Frontend.Slice.Expr.anyNode, VerifiedCC.Frontend.Slice.ExprNode.anyKid]; done))

set_option maxHeartbeats 4000000 in
/-- **Every real redex step of the fragment is one of the view's.** -/
theorem red_sim {r M r' M'} (hs : Red X r M r' M')
    (hplex : PtrCmpRedex r → ∃ pl, Placement M pl)
    (hlink : ∀ p q, PtrRelRedex r p q → LinkOK K M p q)
    (hagg : AggRedex r → False)
    (hpend : PendRedex r → RedSim K X r M r' M') :
    RedSim K X r M r' M' := by
  cases hs
  case loadAgg => exact (hagg (.inl ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩)).elim
  case assignAgg => exact (hagg (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩))).elim
  case castAgg => exact (hagg (.inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩))).elim
  case defer => exact hpend (.inl ⟨_, _, _, _, _, _, rfl, ‹_›⟩)
  case compoundRead => exact hpend (.inr (.inl ⟨_, _, _, _, _, _, rfl, ‹_›⟩))
  case compoundHeld => exact hpend (.inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩))
  case arrayDecay => apply RedSim.arrayDecay <;> assumption
  case localVar => apply RedSim.localVar <;> assumption
  case globalVar => apply RedSim.globalVar <;> assumption
  case intConst => apply RedSim.intConst <;> assumption
  case sizeofType => apply RedSim.sizeofType <;> assumption
  case alignofType => apply RedSim.alignofType <;> assumption
  case unfold => apply RedSim.unfold <;> assumption
  case load => apply RedSim.load <;> assumption
  case conv => apply RedSim.conv <;> assumption
  case convQualImplicit => apply RedSim.convQualImplicit <;> assumption
  case unary => apply RedSim.unary <;> assumption
  case logNot => apply RedSim.logNot <;> assumption
  case arith => apply RedSim.arith <;> assumption
  case cmpInt => apply RedSim.cmpInt <;> assumption
  case ptrEq => apply RedSim.ptrEq <;> first | assumption | exact hplex ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  case ptrRel => apply RedSim.ptrRel <;> first | assumption | exact hlink _ _ ⟨_, _, _, _, rfl, .inl ⟨_, _, _, _, rfl, ‹_›⟩⟩
  case ptrAdd => apply RedSim.ptrAdd <;> assumption
  case ptrDiff => apply RedSim.ptrDiff <;> first | assumption | exact hlink _ _ ⟨_, _, _, _, rfl, .inr ⟨_, _, _, rfl⟩⟩
  case logAndL => apply RedSim.logAndL <;> assumption
  case logOrL => apply RedSim.logOrL <;> assumption
  case condL => apply RedSim.condL <;> assumption
  case commaL => apply RedSim.commaL <;> assumption
  case logR => apply RedSim.logR <;> assumption
  case valR => apply RedSim.valR <;> assumption
  case deref => apply RedSim.deref <;> assumption
  case addrOf => apply RedSim.addrOf <;> assumption
  case assign => apply RedSim.assign <;> assumption
  case compound => apply RedSim.compound <;> assumption
  case ptrCompound => apply RedSim.ptrCompound <;> assumption
  case incDec => apply RedSim.incDec <;> assumption
  case ptrIncDec => apply RedSim.ptrIncDec <;> assumption
  case loadNullptr => apply RedSim.loadNullptr <;> assumption
  case assignNullptr => apply RedSim.assignNullptr <;> assumption
  case cmpNullptr => apply RedSim.cmpNullptr <;> assumption
  case pendFire => apply RedSim.pendFire <;> assumption
  case pendLift => apply RedSim.pendLift <;> assumption
  case pendLiftSeqd => apply RedSim.pendLiftSeqd <;> assumption
  case compoundDrop => apply RedSim.compoundDrop <;> assumption
  all_goals (intro V rv _ _ hf; first | red_vac | kind_vac)

set_option maxHeartbeats 4000000 in
/-- **Every view redex step of the fragment has a real one.** -/
theorem red_prog {rv V rv' V'} (hs : Red X rv V rv' V')
    (hplex : PtrCmpRedex rv → ∃ pl, Placement V pl)
    (hamb : ∀ p q, PtrRelRedex rv p q → AmbPair K V p q)
    (hagg : AggRedex rv → False)
    (hpend : PendRedex rv → RedProg K X rv V) :
    RedProg K X rv V := by
  cases hs
  case loadAgg => exact (hagg (.inl ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩)).elim
  case assignAgg => exact (hagg (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩))).elim
  case castAgg => exact (hagg (.inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩))).elim
  case defer => exact hpend (.inl ⟨_, _, _, _, _, _, rfl, ‹_›⟩)
  case compoundRead => exact hpend (.inr (.inl ⟨_, _, _, _, _, _, rfl, ‹_›⟩))
  case compoundHeld => exact hpend (.inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, ‹_›⟩))
  case arrayDecay => apply RedProg.arrayDecay <;> assumption
  case localVar => apply RedProg.localVar <;> assumption
  case globalVar => apply RedProg.globalVar <;> assumption
  case intConst => apply RedProg.intConst <;> assumption
  case sizeofType => apply RedProg.sizeofType <;> assumption
  case alignofType => apply RedProg.alignofType <;> assumption
  case unfold => apply RedProg.unfold <;> assumption
  case load => apply RedProg.load <;> assumption
  case conv => apply RedProg.conv <;> assumption
  case convQualImplicit => apply RedProg.convQualImplicit <;> assumption
  case unary => apply RedProg.unary <;> assumption
  case logNot => apply RedProg.logNot <;> assumption
  case arith => apply RedProg.arith <;> assumption
  case cmpInt => apply RedProg.cmpInt <;> assumption
  case ptrEq => apply RedProg.ptrEq <;> first | assumption | exact hplex ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  case ptrRel => apply RedProg.ptrRel <;> first | assumption | exact hamb _ _ ⟨_, _, _, _, rfl, .inl ⟨_, _, _, _, rfl, ‹_›⟩⟩
  case ptrAdd => apply RedProg.ptrAdd <;> assumption
  case ptrDiff => apply RedProg.ptrDiff <;> first | assumption | exact hamb _ _ ⟨_, _, _, _, rfl, .inr ⟨_, _, _, rfl⟩⟩
  case logAndL => apply RedProg.logAndL <;> assumption
  case logOrL => apply RedProg.logOrL <;> assumption
  case condL => apply RedProg.condL <;> assumption
  case commaL => apply RedProg.commaL <;> assumption
  case logR => apply RedProg.logR <;> assumption
  case valR => apply RedProg.valR <;> assumption
  case deref => apply RedProg.deref <;> assumption
  case addrOf => apply RedProg.addrOf <;> assumption
  case assign => apply RedProg.assign <;> assumption
  case compound => apply RedProg.compound <;> assumption
  case ptrCompound => apply RedProg.ptrCompound <;> assumption
  case incDec => apply RedProg.incDec <;> assumption
  case ptrIncDec => apply RedProg.ptrIncDec <;> assumption
  case loadNullptr => apply RedProg.loadNullptr <;> assumption
  case assignNullptr => apply RedProg.assignNullptr <;> assumption
  case cmpNullptr => apply RedProg.cmpNullptr <;> assumption
  case pendFire => apply RedProg.pendFire <;> assumption
  case pendLift => apply RedProg.pendLift <;> assumption
  case pendLiftSeqd => apply RedProg.pendLiftSeqd <;> assumption
  case compoundDrop => apply RedProg.compoundDrop <;> assumption
  all_goals (intro M r _ hE hf; have hf := hE.frag ▸ hf; first | red_vac | kind_vac)

set_option maxHeartbeats 4000000 in
/-- **A real redex of the fragment undefined is undefined in the view.** -/
theorem redUB_sim {r M} (hub : RedUB X r M)
    (hprog : ∀ rv V rv' V', Red X rv V rv' V' → RedProg K X rv V) :
    RedUBSim K X r M := by
  induction hub
  case ptrToIntRange => apply RedUBSim.ptrToIntRange <;> assumption
  case placed => apply RedUBSim.placed <;> assumption
  case picked => apply RedUBSim.picked <;> assumption
  case volCplxLoad => apply RedUBSim.volCplxLoad <;> assumption
  case volCplxStore => apply RedUBSim.volCplxStore <;> assumption
  case fcompoundBack => apply RedUBSim.fcompoundBack <;> assumption
  case nullptrAccess => apply RedUBSim.nullptrAccess <;> assumption
  case bfFcompoundBack => apply RedUBSim.bfFcompoundBack <;> assumption
  case bitField => apply RedUBSim.bitField <;> assumption
  case bitFieldAt => apply RedUBSim.bitFieldAt <;> assumption
  case held => apply RedUBSim.held <;> assumption
  case earlyRead => apply RedUBSim.earlyRead <;> assumption
  case litStoreUB => apply RedUBSim.litStoreUB <;> assumption
  case litStoreBFUB => apply RedUBSim.litStoreBFUB <;> assumption
  case litZeroBFUB => apply RedUBSim.litZeroBFUB <;> assumption
  case sqrtOperand => apply RedUBSim.sqrtOperand <;> assumption
  case volObj => apply RedUBSim.volObj <;> assumption
  case earlyVolObj => apply RedUBSim.earlyVolObj <;> assumption
  case volCopy => apply RedUBSim.volCopy <;> assumption
  case volBitField => apply RedUBSim.volBitField <;> assumption
  case volVa => apply RedUBSim.volVa <;> assumption
  case volVaArg => apply RedUBSim.volVaArg <;> assumption
  case vaArgBad => apply RedUBSim.vaArgBad <;> assumption
  case volAgg => apply RedUBSim.volAgg <;> assumption
  all_goals (intro V rv _ _ hf; first | red_vac | kind_vac)

end

end VerifiedCC.Logic.VCG
