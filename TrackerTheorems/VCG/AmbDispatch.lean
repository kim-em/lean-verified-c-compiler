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

/-- The redex of `Red.compoundRead`, its right operand not evaluated. Its
view-to-real case is made at the `Step` level: the real read may commit
an ambiguity the view's has fixed, and then the real expression steps
inside the operand instead. -/
def PendRedex (r : RExpr) : Prop :=
  ∃ n ty p f₁ r₀ l, r = .op n ty [.loc p f₁, r₀] ∧ compoundLhs n = some l ∧ r₀.done = none

/-- A view memory a redex's undefined behaviour is judged over
(`RedUB.placed`, `RedUB.nullptrAccess`, `RedUB.picked`): more addresses
revealed, and perhaps then some bytes picked. -/
def ViewPick (V V₁ : Mem) : Prop :=
  RevealMore V V₁ ∨ ∃ V₀ b off xs, RevealMore V V₀ ∧ PickAt V₀ b off xs V₁

theorem NoEmptyLive.viewPick {V V₁ : Mem} (h : NoEmptyLive V) (hv : ViewPick V V₁) : NoEmptyLive V₁ := by
  rcases hv with hr | ⟨V₀, b, off, xs, hr, hp⟩
  · exact h.revealMore hr
  · exact (h.revealMore hr).pickAt hp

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
variable {K : KG} {X : Ctx}

macro "red_vac" : tactic =>
  `(tactic| (exfalso; simp_all [rfragOK, rfragList, NodeOK', NodeOK, NotComposite, ExprOK, ConvOK, IntArith, CmpOK,
      VerifiedCC.Frontend.Slice.Expr.anyNode, VerifiedCC.Frontend.Slice.ExprNode.anyKid]; done))

/-- The bytes a compound assignment holds (`Red.compoundRead`) are as many
as its access chunk's. -/
def HeldSize (X : Ctx) (r : RExpr) : Prop :=
  ∀ n ty p f₁ y f₂ bs l c al, r = .op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []] → compoundLhs n = some l →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → bs.length = c.size

set_option maxHeartbeats 4000000 in
/-- **Every real redex step of the fragment is one of the view's.** -/
theorem red_sim {r M r' M'} (hs : Red X r M r' M')
    (hplex : PtrCmpRedex r → ∃ pl, Placement M pl)
    (hheld : ∀ n ty p f ks v fp m₂ t, r = .op n ty (.loc p f :: ks) → Red X r M (.val v fp) m₂ →
      fp.getLast? = some t → ∀ y f₂ bs, ks = [.val y f₂, .val (.agg bs) []] → bs.length = t.size)
    (hheldC : HeldSize X r) (hz : NoEmptyLive M) :
    RedSim K X r M r' M' := by
  cases hs
  case defer => apply RedSim.defer <;> first | assumption | exact hheld _ _ _ _ _ _ _ _ _ rfl ‹_› ‹_›
  case compoundRead => apply RedSim.compoundRead <;> assumption
  case compoundHeld => apply RedSim.compoundHeld <;> first | assumption | exact hheldC _ _ _ _ _ _ _ _ _ _ rfl ‹_› ‹_›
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
  case ptrRel => apply RedSim.ptrRel <;> assumption
  case ptrAdd => apply RedSim.ptrAdd <;> assumption
  case ptrDiff => apply RedSim.ptrDiff <;> assumption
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
    (hheld : ∀ n ty p f ks v fp m₂ t, rv = .op n ty (.loc p f :: ks) → Red X rv V (.val v fp) m₂ →
      fp.getLast? = some t → ∀ y f₂ bs, ks = [.val y f₂, .val (.agg bs) []] → bs.length = t.size)
    (hheldC : HeldSize X rv)
    (hpend : PendRedex rv → RedProg K X rv V) (hz : NoEmptyLive V) :
    RedProg K X rv V := by
  cases hs
  case defer => apply RedProg.defer <;> first | assumption | exact hheld _ _ _ _ _ _ _ _ _ rfl ‹_› ‹_›
  case compoundRead => exact hpend ⟨_, _, _, _, _, _, rfl, ‹_›, ‹_›⟩
  case compoundHeld => apply RedProg.compoundHeld <;> first | assumption | exact hheldC _ _ _ _ _ _ _ _ _ _ rfl ‹_› ‹_›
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
theorem redUB_sim {r M V rv} (hub : RedUB X r M) (hM : MRel K M V) (hE : ERel K M r rv) (hf : rfragOK r = true)
    (hprog : ∀ V₁ rv' V', ViewPick V V₁ → (RedInSlice X.L.target (X.L.enums X.act.unit) rv ∨ NullptrRedex rv) →
      Red X rv V₁ rv' V' → RedProg K X rv V₁)
    (hheld : HeldSize X r) (hz : NoEmptyLive M) :
    RedUB X rv V := by
  cases hub with
  | placed h₁ h₂ h₃ =>
    obtain ⟨V₁, hR, hM₁, hk⟩ := hM.revealMore h₁
    have hsl := hE.redInSlice h₂
    exact .placed hR hsl (fun ⟨_, _, hst⟩ => h₃ (hprog _ _ _ (.inl hR) (.inl hsl) hst _ _ hM₁ (hE.pkeep hk.pkeep) hf))
  | nullptrAccess h₁ h₂ h₃ =>
    obtain ⟨V₁, hR, hM₁, hk⟩ := hM.revealMore h₂
    have hn := hE.nullptrRedex h₁
    exact .nullptrAccess hn hR (fun ⟨_, _, hst⟩ => h₃ (hprog _ _ _ (.inl hR) (.inr hn) hst _ _ hM₁ (hE.pkeep hk.pkeep) hf))
  | picked h₁ h₂ h₃ h₄ h₅ =>
    obtain ⟨V₀, hR, hM₀, hk₀⟩ := hM.revealMore h₁
    have hE₀ := hE.pkeep hk₀.pkeep
    obtain ⟨t, p, c, al, ht, hacc, hpk, hsz, hres⟩ := h₂
    obtain ⟨pv, ht', hp⟩ := erel_readTarget hE₀ hf ht
    obtain ⟨V₁, hpv, hM₁, hk₁⟩ := hM₀.pickAt h₃
    have hsl := hE.redInSlice h₄
    exact .picked hR ⟨t, pv, c, al, ht', hacc, hpk, hsz, hM₀.resolve₀ hp hres⟩ hpv hsl
      (fun ⟨_, _, hst⟩ => h₅ (hprog _ _ _ (.inr ⟨_, _, _, _, hR, hpv⟩) (.inl hsl) hst _ _ hM₁ (hE₀.pkeep hk₁.pkeep) hf))
  | held h₁ h₂ h₃ h₄ h₅ =>
    exact RedUBSim.held h₁ h₂ h₃ h₄ h₅ (hheld _ _ _ _ _ _ _ _ _ _ rfl h₁ h₂) hz V rv hM hE hf
  | _ =>
    refine (?_ : RedUBSim K X _ M) V rv hM hE hf
    first
      | (apply RedUBSim.ptrToIntRange <;> assumption)
      | (apply RedUBSim.volCplxLoad <;> assumption)
      | (apply RedUBSim.volCplxStore <;> assumption)
      | (apply RedUBSim.fcompoundBack <;> assumption)
      | (apply RedUBSim.bfFcompoundBack <;> assumption)
      | (apply RedUBSim.bitField <;> assumption)
      | (apply RedUBSim.bitFieldAt <;> assumption)
      | (apply RedUBSim.earlyRead <;> assumption)
      | (apply RedUBSim.litStoreUB <;> assumption)
      | (apply RedUBSim.litStoreBFUB <;> assumption)
      | (apply RedUBSim.litZeroBFUB <;> assumption)
      | (apply RedUBSim.sqrtOperand <;> assumption)
      | (apply RedUBSim.volObj <;> assumption)
      | (apply RedUBSim.earlyVolObj <;> assumption)
      | (apply RedUBSim.volCopy <;> assumption)
      | (apply RedUBSim.volBitField <;> assumption)
      | (apply RedUBSim.volVa <;> assumption)
      | (apply RedUBSim.volVaArg <;> assumption)
      | (apply RedUBSim.vaArgBad <;> assumption)
      | (apply RedUBSim.volAgg <;> assumption)
      | (intro V rv _ _ hf; first | red_vac | kind_vac)

end

end VerifiedCC.Logic.VCG
