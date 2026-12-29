/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprSteps
import VerifiedCC.Proof.Lower.ExprPtr
import VerifiedCC.Proof.Lower.CombinedPtr
import VerifiedCC.Proof.Lower.PathTypedRed

/-!
# The parts of the expression-step theorem proved apart

`exprMatch_step_of (h : StepPartsAt fl) (hMid : MidStepAt fl)
(hEnter : MidEnterAt fl)` (lane A11) proves the expression-step theorem
for `exprMatchAt fl` (at `false`, `ExprFacts.step` for `exprMatch`, with
the `false` setting). It finds the node of the expression that the
target's next statement belongs to and rebuilds the match around it.
Its three proof components are proved separately (its other premises
are the setting, the matched state, the invariant, and a target step
from a statement `S` with `NotCall S`): the fields of
`StepPartsAt` (lane A12, `stepPartsAt`), and the seams `MidStepAt` and
`MidEnterAt` (lane A21, `midStep_holds`, `midEnter_holds`; all three
together in `exprMatch_step_all`). The fields of `StepPartsAt` are:

* the full-expression steps, once the expression's lowered code has run
  (`done`: `FullMAt`'s first case with no code left for the operand
  match), a decided loop condition (`dec`, `FullMAt`'s second case) and
  a condition whose truth value is ready (`ready`, its third case). Each
  is matched (`ReachAt`) or hands off to the statements (`HandoffAt`);
* the own code of the nodes of `&&`, `||` and `?:` once their first
  operand's code has run (`CondHeadAt`: the pointer truth value of
  `CondRAt` and the lowered `ite`), and the offset conversion and
  negation of pointer arithmetic (`PtrConvHeadAt`), with the
  `__builtin_*_overflow` and `__builtin_memcpy` heads (`ovf`, `copy`).
  One step of that
  code gives an `AdvAt`; a statement with no step makes C go wrong
  (`HeadStepsAt`);
* the forms with no lowered step of loads, `-`/`~`, comparisons,
  integer to pointer conversions and assignments: C goes wrong
  (`Wrongs`).

The node-level statements are in one memory, C's. The lowered memory
equals it but for `extCalls` (`MemEq`), which no instruction reads.

The head shapes are indexed by the flag of the lowering (`CondHeadAt`,
`PtrConvHeadAt`, `OvfHeadAt`, `CopyHeadAt`), for the decomposition at
either flag (`MRAt.decomp`); the head parts (`cond`, `ptrConv`, `ovf`,
`copy`) are at either flag (`HeadStepsAt`), the stuck parts flag-free.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend
variable {bf : Bool}

/-! ### One statement of an operand's lowered code -/

/-- One step of a statement of an operand's lowered code: an instruction
other than a call (`Lc.Step.instr`), or an `ite` on the truth value of
its condition (`Lc.Step.ite`). -/
inductive CodeStep (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) : St → Cfg.Temps → C.Mem → St → Prop
  | instr {i ρ' m'} : InstrStep G ρ i m ρ' m' → CodeStep G ρ m (.instr i) ρ' m' .skip
  | ite {w s} {c : Expr (.int w s)} {s₁ s₂ : St} {v : C.Val} {b : Bool} : c.eval G ρ = some v →
      C.truth m v = some b → CodeStep G ρ m (.ite c s₁ s₂) ρ m (if b then s₁ else s₂)

/-- An instruction with no ordinary step: it has no `InstrStep`, or it
is a `va_arg` with no step once some addresses not yet revealed are
fixed (`Lc.Step.vaArgPlacedUB`). The target takes it to `.wrong` when it
is also no volatile access and has no `AtomVolInstrStep`
(`Lc.Step.instrUB`), as for a `CodeHead`, which is neither volatile nor
atomic (`lcStep_code`); an atomic access that hits a volatile bit can
have this and still make its event (`Lc.Step.atomVol`). -/
def InstrStuck (G : Cfg.Ctx) (ρ : Cfg.Temps) (i : Instr) (m : C.Mem) : Prop :=
  (¬ ∃ ρ' m', InstrStep G ρ i m ρ' m') ∨
    (i.isVaArg = true ∧ ∃ m₁, C.Mem.RevealMore m m₁ ∧ ¬ ∃ ρ' m', InstrStep G ρ i m₁ ρ' m')

/-- An instruction other than a `va_arg` is stuck only with no step. -/
theorem InstrStuck.of_not_va {G : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : C.Mem} (h : InstrStuck G ρ i m)
    (hv : i.isVaArg = false) : ¬ ∃ ρ' m', InstrStep G ρ i m ρ' m' := by
  rcases h with h | ⟨h, -⟩
  · exact h
  · rw [hv] at h; cases h

/-- A stuck statement of an operand's lowered code: an instruction that
is no call and is stuck (`InstrStuck`: it has no `InstrStep` at the
memory, a volatile access, which has a `VolInstrStep` instead, and an
atomic access that hits a volatile bit, which may have an
`AtomVolInstrStep`, included; or it is a `va_arg` with no `InstrStep`
once some addresses not yet revealed are fixed, though it may have one
at the memory), or an `ite` whose condition has no truth value. For a
non-volatile, non-atomic head (`CodeHead`),
`lcStep_code` gives the target's outcome: it goes wrong
(`Lc.Step.instrUB`, `Lc.Step.vaArgPlacedUB`, `Lc.Step.iteUB`). -/
def CodeStuck (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) : St → Prop
  | .instr i => Cfg.isCall i = false ∧ InstrStuck G ρ i m
  | .ite c _ _ => ∀ v, c.eval G ρ = some v → C.truth m v = none
  | _ => False

/-- **What a node gives for one step of its own lowered code**: C goes
wrong from it, or reaches by redex steps (the last perhaps a builtin's,
`RStarB`), from the memory before the step to the one after it, an
expression that matches the code that follows (in the temporaries after
the step). With `floats` (`fl`), the match is `MRAt` at the flag. -/
def AdvAt (X : ECtx) (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (fl : Bool) (ρ' : Cfg.Temps) (k : C.RExpr)
    (m m' : C.Mem) (n : Nat) (code : List St) (r : Option AExpr) (n' : Nat) : Prop :=
  Wrongs L a k m ∨ ∃ k', RStarB L a k m k' m' ∧ MRAt X G ρ' m' fl k' n code r n'

/-- `AdvAt` without `floats`. -/
abbrev Adv (X : ECtx) (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) := AdvAt X L a G false

/-- The setting of a node-level step at the node `k`: the lowered
activation's slots and symbols are C's (`AtomR`), the memory has the
invariants, the target is the slice's. -/
structure NodeEnv (X : ECtx) (G : Cfg.Ctx) (L : C.Linked) (a : C.Act) (k : C.RExpr) (m : C.Mem) : Prop where
  atom : AtomR X G L a
  T : L.target = Target.x86_64_linux
  minv : C.MInv m
  pos : ObjPos m
  /-- The unit's table of structures and unions is the lowering's. -/
  comps : L.comps a.unit = X.P.composites
  /-- And its enum table. -/
  enums : L.enums a.unit = X.P.enums
  /-- The ordinary accesses of the redexes C reaches from the node hit
  no volatile byte where the redex is not undefined (`InvAt.volAcc`),
  for `Lc`'s accesses (`NoVolHit`). -/
  volAcc : VolAccAt L a k m
  /-- Every exposed block has an address (`InvAt.expAddr`). -/
  expAddr : ExpAddr m
  /-- A volatile parameter of the activation is an integer other than
  `_Bool` (`ObjsVolOK.volParam`): an `entry` load reads at `Cfg`'s chunk
  of its type, C's (`head_load`). -/
  volParam : ∀ p ∈ a.body.params.toList, p.var.type.quals.volatile = true →
    ∃ k q w, p.var.type = .mk (.int k) q w ∧ k ≠ .bool

/-- The setting at the expression C's steps from the node reach. -/
theorem NodeEnv.star {X : ECtx} {G : Cfg.Ctx} {L : C.Linked} {a : C.Act} {k k' : C.RExpr} {m : C.Mem}
    (h : NodeEnv X G L a k m) (hs : RStar L a k m k' m) : NodeEnv X G L a k' m :=
  { h with volAcc := h.volAcc.star hs }

/-- **The steps of a node's own code**, for the node shapes `H`: every
step of the first statement gives an `AdvAt`, and a first statement
with no step makes C go wrong. The expression and its subexpressions
are in the modelled domain (`GRAt`; a rule may still have no result, as
`&&` with an indeterminate floating first operand) and the node is
typed and matched at the flag `fl` (`TRAt`, `AdvAt`). The `GRAt` and
`TRAt` premises are at any `bf` (BF-4b-iii-a-2); `H` and `AdvAt` have no
`bf`. None of the five current providers' shapes (`cond_headsAt`,
`copy_headsAt`, `ovf_headsAt`, `ptrConv_headsAt`, `va_headsAt`) is a
bit-field access. -/
def HeadStepsAt (fl : Bool)
    (H : ECtx → Cfg.Ctx → Cfg.Temps → C.Mem → C.RExpr → Nat → List St → Option AExpr → Nat → Prop) : Prop :=
  ∀ {bf vo am mem : Bool} {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    {k : C.RExpr} {n : Nat} {s : St} {rest : List St} {r : Option AExpr} {n' : Nat},
    NodeEnv X G L a k m → X.P.enums = Y.P.enums → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → H X G ρ m k n (s :: rest) r n' →
    (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' → AdvAt X L a G fl ρ' k m m' n (flatS s' ++ rest) r n') ∧
      (CodeStuck G ρ m s → Wrongs L a k m)

/-- `HeadStepsAt` without `floats`. -/
abbrev HeadSteps := HeadStepsAt false

section
variable (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) (fl : Bool)

/-- **`&&`, `||`, `?:` at their own code**: the first operand's code has
run (in `MRAt.logAnd`, `MRAt.logOr`, `MRAt.condVoid`, `MRAt.condVal`: the
truth value's `CondRAt` code, then the `ite`), or the node is ready for
its `ite` (`MRAt.logAndReady`, …). -/
inductive CondHeadAt : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | logAnd {a b ty ka n va n₁ cc cv n₂ cb vb n₃ sb} : MRAt X G ρ m fl ka n [] (some va) n₁ → CondRAt fl va n₁ cc cv n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      CondHeadAt (.op (.logAnd a b) ty [ka]) n
        (cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logAndReady {a b ty w fp n cv n₂ cb vb n₃ sb} : Ready G ρ m w cv → n ≤ n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      CondHeadAt (.op (.logAnd a b) ty [.val w fp]) n
        [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOr {a b ty ka n va n₁ cc cv n₂ cb vb n₃ sb} : MRAt X G ρ m fl ka n [] (some va) n₁ → CondRAt fl va n₁ cc cv n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      CondHeadAt (.op (.logOr a b) ty [ka]) n
        (cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOrReady {a b ty w fp n cv n₂ cb vb n₃ sb} : Ready G ρ m w cv → n ≤ n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      CondHeadAt (.op (.logOr a b) ty [.val w fp]) n
        [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | condVoid {cnd a b ty kc n vc n₁ ct cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void →
      MRAt X G ρ m fl kc n [] (some vc) n₁ → CondRAt fl vc n₁ ct cv n₂ → LowRAt X fl a n₂ ca ra n₃ → LowRAt X fl b n₃ cb rb n₄ →
      CondHeadAt (.op (.cond cnd a b) ty [kc]) n (ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)]) none n₄
  | condVoidReady {cnd a b ty w fp n cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void → Ready G ρ m w cv → n ≤ n₂ →
      LowRAt X fl a n₂ ca ra n₃ → LowRAt X fl b n₃ cb rb n₄ →
      CondHeadAt (.op (.cond cnd a b) ty [.val w fp]) n [.ite cv.2.2 (seqList ca) (seqList cb)] none n₄
  | condVal {cnd a b ty kc n vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void →
      MRAt X G ρ m fl kc n [] (some vc) n₁ → CondRAt fl vc n₁ ct cv n₂ → styOf? X.P.enums X.T ty.ty fl = some t →
      LowRAt X fl a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowRAt X fl b n₃ cb (some ⟨t, eb⟩) n₄ →
      CondHeadAt (.op (.cond cnd a b) ty [kc]) n
        (ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | condValReady {cnd a b ty w fp n cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void → Ready G ρ m w cv → n ≤ n₂ →
      styOf? X.P.enums X.T ty.ty fl = some t → LowRAt X fl a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowRAt X fl b n₃ cb (some ⟨t, eb⟩) n₄ →
      CondHeadAt (.op (.cond cnd a b) ty [.val w fp]) n
        [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))]
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄

/-- The index of typed pointer arithmetic is an `int` operand of `Typed`. -/
theorem ptrAdd_idx {am bf mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {p i : Ast.Expr} {sz sub ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.ptrAdd p i sz sub) ty c l) bf) : Typed.expr Y i fl false vo am bf = true ∧ Typed.isIntTy Y.P.enums i vo = true := by
  rcases h with h | h | h | h | h
  · cases fl <;>
      simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true, ite_false] at h <;>
      exact ⟨h.1.1.1.1.2, h.1.1.2⟩
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h
  · simp [Typed.bfLvalue] at h

/-- The element size of typed pointer arithmetic is positive. -/
theorem ptrAdd_sz {am bf mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {p i : Ast.Expr} {sz sub ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.ptrAdd p i sz sub) ty c l) bf) : 0 < sz := by
  rcases h with h | h | h | h | h
  · cases fl <;> simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true, ite_false] at h <;> exact h.2
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h
  · simp [Typed.bfLvalue] at h

/-- The lowered index of typed pointer arithmetic has the lowered type of
its slice type (`lowR_valOkAt`; `lowR_valOkTAt` with the flag), for
`MRAt.ptrAdd`. -/
theorem ptrAdd_idx_valOk {am bf mem : Bool} {vo : Bool} {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums)
    {p i : Ast.Expr} {sz sub ty c l n code vi n'} : ∀ {fl : Bool}, LowRAt X fl i n code (some vi) n' →
      SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.ptrAdd p i sz sub) ty c l) bf → ValOkAt Y.P.enums true i.ty (some vi)
  | false, hb, h => (lowR_valOkAt hT hE i hb (ptrAdd_idx h).1).toTrue (intTyAt_of (ptrAdd_idx h).2).choose_spec
  | true, hb, h => (lowR_valOkTAt hT hE i hb (ptrAdd_idx h).1).1.toTrue (intTyAt_of (ptrAdd_idx h).2).choose_spec

/-- The operand of a typed value conversion is typed. -/
theorem conv_kid {am bf mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {ck e cf fe rp ty c l}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.conv ck e cf fe rp) ty c l) bf) : Typed.expr Y e fl false vo am bf = true := by
  rcases h with h | h | h | h | h <;> rcases hck with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (simp [Typed.bfLvalue] at h; done)
    | (simp [Typed.lvalue] at h; done)
    | (simp [Typed.callee] at h; done)
    | (simp [AggSrcT] at h; done)
    | (cases fl
       · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h; simp_all
       · simp only [Typed.expr, Typed.fltNode] at h
         cases hx : (Typed.isFlt e || (Slice.QualType.flt? ty).isSome) <;> simp_all [Typed.nodeF, Typed.node'])

/-- The operand of a typed conversion, with the floats flag, has a slice
type at the flag `vol` or a floating type. -/
theorem conv_src_tyAt {am bf mem : Bool} {vo : Bool} {Y : Typed.Ctx} {ck e cf fe rp ty c l}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (h : SrcTAt Y ⟨true, vo, false, am, mem⟩ (.mk (.conv ck e cf fe rp) ty c l) bf) :
    (∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ) ∨ ∃ k, Slice.QualType.flt? e.ty = some k := by
  cases hfl : Slice.QualType.flt? e.ty with
  | some fk => exact .inr ⟨fk, rfl⟩
  | none =>
    left
    refine Classical.byContradiction fun hn => ?_
    have hsa : Slice.QualType.sliceAt? Y.P.enums vo e.ty = none := by
      cases h' : Slice.QualType.sliceAt? Y.P.enums vo e.ty with
      | none => rfl
      | some τ => exact absurd ⟨τ, h'⟩ hn
    have hsl : Slice.QualType.slice? Y.P.enums e.ty = none := by
      cases h' : Slice.QualType.slice? Y.P.enums e.ty with
      | none => rfl
      | some τ => rw [sliceAt_of_slice h'] at hsa; cases hsa
    have hi : Typed.isIntTy Y.P.enums e vo = false := by
      cases vo <;> simp only [Typed.isIntTy, Typed.qIsIntTy] <;>
        simp only [Slice.QualType.sliceAt?] at hsa <;> rw [hsa]
    have hid : Typed.isPtr Y.P.enums e vo = false := by
      cases vo <;> simp only [Typed.isPtr, Typed.tyOf] <;>
        simp only [Slice.QualType.sliceAt?] at hsa <;> rw [hsa]
    have hc : Slice.fltConvOk Y.P.enums ck e.ty ty = false := by
      simp [Slice.fltConvOk, hfl, hsl]
    rcases h with h | h | h | h | h <;> rcases hck with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (simp [Typed.bfLvalue] at h; done)
      | (simp [Typed.lvalue] at h; done)
      | (simp [Typed.callee] at h; done)
      | (simp [AggSrcT] at h; done)
      | (simp only [Typed.expr, Typed.fltNode] at h
         cases hx : (Typed.isFlt e || (Slice.QualType.flt? ty).isSome) <;> simp_all [Typed.nodeF, Typed.node'])

/-- The lowered value of a floating conversion's operand has its type's
scalar type, or its floating type's format (`lowR_valOkTAt`); `ValOkAt
true`, its type being of `sliceAt? vol` or floating (`conv_src_tyAt`). -/
theorem fltConv_valOk {am bf mem : Bool} {vo : Bool} {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums)
    {ck e cf fe rp ty c l n code v n'}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hb : LowRAt X true e n code (some v) n') (h : SrcTAt Y ⟨true, vo, false, am, mem⟩ (.mk (.conv ck e cf fe rp) ty c l) bf) :
    ValOkAt Y.P.enums true e.ty (some v) ∧ FltOk X.P.enums e.ty (some v) :=
  let hv := lowR_valOkTAt hT hE e hb (conv_kid hck h)
  ⟨hv.1.toTrue' ((conv_src_tyAt hck h).imp_right fun ⟨k, hk⟩ => ⟨k, flt?_ty hk⟩), hE ▸ hv.2⟩

/-- **Pointer arithmetic at the conversion of its offset** (both
operands' code has run, `MRAt.ptrAdd`; the conversion of the integer
operand to `ptrdiff_t` is next) **or at its negation** (`MRAt.ptrAddTail`
with `PtrTail.neg`). -/
inductive PtrConvHeadAt : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | conv {p i sz sub ty kp ki n vp n₁ vi n₂ cx x n₃} : MRAt X G ρ m fl kp n [] (some ⟨.ptr, vp⟩) n₁ →
      MRAt X G ρ m fl ki n₁ [] (some vi) n₂ → PtrAddR vp sz vi sub n₂ cx x n₃ → ValOkAt X.P.enums true i.ty (some vi) →
      PtrConvHeadAt (.op (.ptrAdd p i sz sub) ty [kp, ki]) n cx (some ⟨.ptr, x⟩) n₃
  | neg {p i sz sub ty q f₁ j f₂ n n₀ vp o x n₃} : vp.eval G ρ = some (.ptr q) → n ≤ n₀ → ReadsBelow n₀ vp →
      sub = true → (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int j) → C.FitsSigned 64 (-j) → n₀ ≤ n₃ →
      WritesIn n₀ n₃ [.instr (.set (⟨o + 1⟩ : Temp .offset) (.un .neg (.temp ⟨o⟩))),
        .instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o + 1⟩) sz none)] →
      ReadsBelow n₃ (.temp (⟨x⟩ : Temp .ptr)) →
      PtrConvHeadAt (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n
        [.instr (.set (⟨o + 1⟩ : Temp .offset) (.un .neg (.temp ⟨o⟩))), .instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o + 1⟩) sz none)]
        (some ⟨.ptr, .temp ⟨x⟩⟩) n₃

/-- **An overflow-checking builtin at its own code**: its operands' code
has run (`MRAt.overflow`), or some of its `set`s have (`MRAt.ovfTail`). -/
inductive OvfHeadAt : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | start {o a b p ty ks n wa sa ea wb sb eb ep n₁ k pq wk sk al es} :
      C.ovfTarget [a, b, p] = some (k, pq) →
      MArgsAt X G ρ m fl ks n [] [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁ →
      styOf? X.P.enums X.T pq.ty fl = some (.int wk sk) → C.alignOf X.T X.P.enums pq.ty = some al →
      Overflow.sets o ea eb wk sk n₁ = some es →
      OvfHeadAt (.op (.builtin (.overflow o) ⟨[a, b, p]⟩ _ _) ty ks) n (Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
        (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)
  | tail {o args ty x y q f₁ f₂ f₃ n n₀ wa sa wb sb ep k pq wk sk al es i}
      {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} :
      C.ovfTarget args.toList = some (k, pq) → styOf? X.P.enums X.T pq.ty fl = some (.int wk sk) →
      C.alignOf X.T X.P.enums pq.ty = some al → OvfTail G ρ o x y q n n₀ ea eb ep wk sk es i →
      OvfHeadAt (.op (.builtin (.overflow o) args _ _) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃]) n
        (Overflow.setsFrom (n₀ + i) (es.drop i) ++
          [.instr (.store ep (.temp (⟨n₀ + Overflow.rkOff o⟩ : Temp (.int wk sk))) al)])
        (some ⟨.int .b8 false, .temp ⟨n₀ + es.length - 1⟩⟩) (n₀ + es.length)

/-- **`__builtin_memcpy` and a structure assignment at their own code**:
the operands' code has run (`MRAt.memcpy`, `MRAt.assignAgg`,
`MRAt.assignAggOp`), and the `copy` is next. -/
inductive CopyHeadAt : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | start {d s k ty ks n pd ps v n₁ nm fe} : Frontend.Slice.memcpyLen? X.P.enums k = some v →
      MArgsAt X G ρ m fl ks n [] [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁ →
      CopyHeadAt (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) n [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])]
        (some ⟨.ptr, pd⟩) n₁
  /-- A structure assignment's operands' code has run (`MRAt.assignAgg`
  with no code before the `copy`). -/
  | agg {lv e cf fe rp rty c' l' ty kl n a n₁ b n₂ k sz} : lv.ty.ty = .composite k →
      MLAt X G ρ m fl kl n [] a n₁ → LowLAt X fl e n₁ [] b n₂ → AggCopy X k sz →
      CopyHeadAt (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')])
        n [.instr (.copy a b sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))] none n₂
  /-- The same, the right operand unfolded (`MRAt.assignAggOp`). -/
  | aggOp {lv e cf fe rp rty c' l' ty kl ke n a n₁ b n₂ k sz} : lv.ty.ty = .composite k →
      MLAt X G ρ m fl kl n [] a n₁ → MLAt X G ρ m fl ke n₁ [] b n₂ → AggCopy X k sz →
      CopyHeadAt (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]])
        n [.instr (.copy a b sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))] none n₂

/-- **`va_start` and `va_end` at their own code**: the operand's code
has run (`MRAt.vaStart`, `MRAt.vaEnd`), and the `vaStart` or `vaEnd` is
next. -/
inductive VaHeadAt : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | start {e ty k n p n₁ nm fe} : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁ →
      VaHeadAt (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) n [.instr (.vaStart p)] none n₁
  | end_ {e ty k n p n₁ nm fe} : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁ →
      VaHeadAt (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) n [.instr (.vaEnd p)] none n₁
  | arg {e ty k n p n₁ t} : styOf? X.P.enums X.T ty.ty fl = some t → vaArgTyOk (C.vaTy X.P.enums ty.ty) = true →
      MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁ →
      VaHeadAt (.op (.vaArg e) ty [k]) n [.instr (.vaArg (⟨n₁⟩ : Temp t) p (isFnPtr ty.ty))]
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | copy {d s ty ks n pd ps n₁ nm fe} : MArgsAt X G ρ m fl ks n [] [⟨.ptr, pd⟩, ⟨.ptr, ps⟩] n₁ →
      VaHeadAt (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks) n [.instr (.vaCopy pd ps)] none n₁

end

/-- `CondHeadAt` without the flag. -/
abbrev CondHead (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) := CondHeadAt X G ρ m false
/-- `PtrConvHeadAt` without the flag. -/
abbrev PtrConvHead (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) := PtrConvHeadAt X G ρ m false
/-- `OvfHeadAt` without the flag. -/
abbrev OvfHead (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) := OvfHeadAt X G ρ m false
/-- `CopyHeadAt` without the flag. -/
abbrev CopyHead (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) := CopyHeadAt X G ρ m false
/-- `VaHeadAt` without the flag. -/
abbrev VaHead (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) := VaHeadAt X G ρ m false

/-! ### The full-expression steps -/

/-- The target's statement is not a stuttering step (`exprStep_stutter`). -/
def NoStutter (S : St) (K : Lc.Cont) : Prop :=
  ¬ ((∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k'))

/-- The parts of a matched expression state (`MSAt.expr` with
`exprMatchAt`) other than the expression match itself, with the memories
equal but for `extCalls`, at the flag `fl` (`ActRAt`, `StkRAt`,
`exprMatchAt`). -/
structure ExprAtAt (fl : Bool) (ps : List Program) (us : List Lc.Unit) (i : Nat) (S : St) (K : Lc.Cont) (a' : Lc.Act)
    (stk' : List Lc.Frame) (m' : C.Mem) (a : C.Act) (stk : List C.Frame) (m : C.Mem) (P : Program) (X : SCtx)
    (c : C.ExprCont) : Prop where
  act : ActRAt fl ps us P a a'
  ctx : X.E = (funcCtx Target.x86_64_linux P a.body).E
  vars : X.vars = funcVars a.body
  meas : meas S K ≤ i
  stk : StkRAt (exprMatchAt fl us) ps us fl stk stk'
  dst : DstChain a'.fn.sig.ret stk'
  mem : MemEq m m'
  /-- When the function is `MemBody`, the code sets no `resTemp`
  (`ActRes`, the statement part of `LcRes`). -/
  res : ActRes a'.fn S K
  /-- A full expression returning its value is of an activation with no
  result object (`MSAt.expr`). -/
  retRes : c = .ret → a.resDest = none

/-- The activation after a target step that keeps the stack is related
(`ActRAt.temps`): when the C activation has a result object, the step
keeps `resTemp` (`ActRAt.stepStk_resTemp`). -/
theorem ExprAtAt.stepAct {fl ps us i S K a' stk' m' a stk m P X c} [Profiles ps] (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c)
    {us' : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {l S' K' ρ m''}
    (hst : Lc.Step us' E log (.stmt S K a' stk' m') l (.stmt S' K' { a' with temps := ρ } stk' m'')) :
    ActRAt fl ps us P a { a' with temps := ρ } :=
  hx.act.temps ρ (hx.act.stepStk_resTemp hx.res hst)

/-- So is the activation after a step that is not a call
(`ActRAt.step_resTemp`). -/
theorem ExprAtAt.stepActNC {fl ps us i S K a' stk' m' a stk m P X c} [Profiles ps] (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c)
    (hnc : ∀ i, S = .instr i → Cfg.isCall i = false)
    {us' : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {l S' K' ρ stk'' m''}
    (hst : Lc.Step us' E log (.stmt S K a' stk' m') l (.stmt S' K' { a' with temps := ρ } stk'' m''))
    (hcm : ∀ d f sg n al args, S ≠ .callMem d f sg n al args := by intro _ _ _ _ _ _; nofun) :
    ActRAt fl ps us P a { a' with temps := ρ } :=
  hx.act.temps ρ (hx.act.step_resTemp hx.res hst hnc hcm)

/-- `ExprAtAt` without the floats slice. -/
abbrev ExprAt := ExprAtAt false

/-- The match of the state, from its parts and `FullMAt`. -/
theorem ExprAtAt.ms {fl ps us i S K a' stk' m' a stk m P X c} [Profiles ps] (h : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c)
    {e k} (hf : FullMAt fl us X e c k m (cfg S K).1 (cfg S K).2 a') :
    MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m) :=
  .expr h.act h.ctx h.vars (.inl ⟨hf, h.mem⟩) h.meas h.stk h.dst h.retRes

/-- What a full-expression step concludes, at the flag `fl`. -/
abbrev StepOutAt (fl : Bool) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) (i : Nat) (e : C.RExpr) (c : C.ExprCont)
    (k : C.Cont) (a : C.Act) (stk : List C.Frame) (m : C.Mem) (log : List C.Event) (S : St) (K : Lc.Cont)
    (a' : Lc.Act) (stk' : List Lc.Frame) (m' : C.Mem) (l : Option C.Event) (t' : Lc.State) : Prop :=
  ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
    HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m')

/-- `StepOutAt` without the floats slice. -/
abbrev StepOut := StepOutAt false

/-! ### The parts -/

/-- **The parts of the expression-step theorem proved apart** (lane A12),
with the expression's own parts (`done`, `dec`, `ready`) at the flag
`fl`. They hold at either flag (`stepPartsAt`). -/
structure StepPartsAt (fl bf : Bool) : Prop where
  /-- The expression's lowered code has run: C catches up, then uses the
  value (`FullRAt`). -/
  done : ∀ {vo am : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, false⟩ ps us bf → ∀ {E log i S K a' stk' m' e c k a stk m l t' P X n r n'},
    ExprAtAt fl ps us i S K a' stk' m' a stk m P X c → InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf → NotCall S → NoStutter S K →
    MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n' → FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' (cfg S K).1 (cfg S K).2 →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t'
  /-- A decided loop condition (`DecRAt`). -/
  dec : ∀ {vo am : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, false⟩ ps us bf → ∀ {E log i S K a' stk' m' e c k a stk m l t' P X v fp t},
    ExprAtAt fl ps us i S K a' stk' m' a stk m P X c → InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf → NotCall S → NoStutter S K →
    e = .val v fp → C.truth m v = some t → DecRAt fl X c k t (cfg S K).1 (cfg S K).2 →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t'
  /-- A condition whose truth value is ready (`FullMAt`'s third case). -/
  ready : ∀ {vo am : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, false⟩ ps us bf → ∀ {E log i S K a' stk' m' e c k a stk m l t' P X v fp r n cc cv n₁},
    ExprAtAt fl ps us i S K a' stk' m' a stk m P X c → InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf → NotCall S → NoStutter S K →
    e = .val v fp → Ready (a'.ctx us) a'.temps m v cv → CondRAt fl r n cc cv n₁ → IsCond c →
    FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k (some r) n (cc ++ (cfg S K).1) (cfg S K).2 →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t'
  /-- The own code of `&&`, `||`, `?:`. -/
  cond : ∀ fl, HeadStepsAt fl (fun X G ρ m => CondHeadAt X G ρ m fl)
  /-- The offset conversion and negation of pointer arithmetic. -/
  ptrConv : ∀ fl, HeadStepsAt fl (fun X G ρ m => PtrConvHeadAt X G ρ m fl)
  /-- The `set`s and the store of the overflow-checking builtins. -/
  ovf : ∀ fl, HeadStepsAt fl (fun X G ρ m => OvfHeadAt X G ρ m fl)
  /-- The `copy` of `__builtin_memcpy`. -/
  copy : ∀ fl, HeadStepsAt fl (fun X G ρ m => CopyHeadAt X G ρ m fl)
  /-- The `vaStart` and `vaEnd` of `va_start` and `va_end`. -/
  va : ∀ fl, HeadStepsAt fl (fun X G ρ m => VaHeadAt X G ρ m fl)
  /-- A load with no lowered step. -/
  loadStuck : ∀ {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {e : Ast.Expr} {ty : QualType}
    {k : C.RExpr} {t : Sty} {n₁ al : Nat} {pa : Expr .ptr} {c : C.Chunk} {cf fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind}, e.ty.quals.volatile = false →
    C.accessOf L.target (L.enums a.unit) e.ty = some (c, al) → ChunkR c t →
    CUL L a G ρ k m pa → (¬ ∃ ρ' m', InstrStep G ρ (.load (⟨n₁⟩ : Temp t) pa al (readKind L.target (L.enums a.unit) e.ty)) m ρ' m') →
    (∀ q fp, ¬ C.EntryRead ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) ty [.loc q fp])) →
    VolAccAt L a (.op (.conv .lvalue e cf fe rp) ty [k]) m → Wrongs L a (.op (.conv .lvalue e cf fe rp) ty [k]) m
  /-- An `entry` load of a slot with no lowered step (`IR.LoadOk`'s slot
  condition holds of a slot's block). -/
  entryStuck : ∀ {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {e : Ast.Expr} {ty : QualType}
    {k : C.RExpr} {t : Sty} {n₁ al : Nat} {s : SlotId} {cf fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind},
    e.ty.quals.volatile = false → C.accessOf L.target (L.enums a.unit) e.ty = some (Cfg.chunkOf t, al) →
    CUL L a G ρ k m (.slot s) → (¬ ∃ ρ' m', InstrStep G ρ (.load (⟨n₁⟩ : Temp t) (.slot s) al .entry) m ρ' m') →
    Wrongs L a (.op (.conv .lvalue e cf fe rp) ty [k]) m
  /-- `-e`, `~e` with no lowered step. -/
  unaryStuck : ∀ {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {op : UnaryArith}
    {ak : ArithKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s} {v : Expr (.int w s)} {n₁ : Nat},
    C.NodeInSlice L.target (L.enums a.unit) (.unary op ak e) ty → KindR ak (.int w s) → CU L a G ρ k m (some ⟨.int w s, v⟩) →
    (¬ ∃ ρ' m', InstrStep G ρ
      (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v)) m ρ' m') →
    Wrongs L a (.op (.unary op ak e) ty [k]) m
  /-- An integer comparison with no lowered step. -/
  cmpIntStuck : ∀ {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {op : CmpOp} {ck : CmpKind}
    {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {w s} {ea eb : Expr (.int w s)} {n₂ : Nat} {fe : Bool},
    C.cmpIsInt ck = true → C.NodeInSlice L.target (L.enums a.unit) (.cmp op ck x y fe) ty →
    CU L a G ρ ka m (some ⟨.int w s, ea⟩) → CU L a G ρ kb m (some ⟨.int w s, eb⟩) →
    (¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb)) m ρ' m') →
    Wrongs L a (.op (.cmp op ck x y fe) ty [ka, kb]) m
  /-- A pointer comparison with no lowered step. -/
  cmpPtrStuck : ∀ {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {op : CmpOp}
    {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr} {n₂ : Nat} {fe : Bool},
    C.NodeInSlice L.target (L.enums a.unit) (.cmp op .pointer x y fe) ty →
    CU L a G ρ ka m (some ⟨.ptr, pa⟩) → CU L a G ρ kb m (some ⟨.ptr, pb⟩) →
    (¬ ∃ ρ' m', InstrStep G ρ (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb) m ρ' m') →
    Wrongs L a (.op (.cmp op .pointer x y fe) ty [ka, kb]) m
  /-- An integer to pointer conversion with no lowered step. -/
  intToPtrStuck : ∀ {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {e : Ast.Expr}
    {ty : QualType} {k : C.RExpr} {w s} {v : Expr (.int w s)} {n₁ : Nat} {q : QualType} {cf fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind},
    ty.ty = .pointer q → (∀ f, q.ty ≠ .function f) →
    C.NodeInSlice L.target (L.enums a.unit) (.conv .intToPointer e cf fe rp) ty → CU L a G ρ k m (some ⟨.int w s, v⟩) →
    (¬ ∃ ρ' m', InstrStep G ρ (.intToPtr ⟨n₁⟩ v) m ρ' m') →
    Wrongs L a (.op (.conv .intToPointer e cf fe rp) ty [k]) m
  /-- An assignment with no lowered step. -/
  assignStuck : ∀ {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {lv rv : Ast.Expr}
    {ty : QualType} {kl kr : C.RExpr} {t : Sty} {pa : Expr .ptr} {v : Expr t} {al : Nat} {c : C.Chunk},
    lv.ty.quals.volatile = false → C.accessOf L.target (L.enums a.unit) lv.ty = some (c, al) → ChunkR c t →
    CUL L a G ρ kl m pa → CU L a G ρ kr m (some ⟨t, v⟩) →
    (¬ ∃ ρ' m', InstrStep G ρ (.store pa v al) m ρ' m') →
    VolAccAt L a (.op (.assign lv rv) ty [kl, kr]) m → Wrongs L a (.op (.assign lv rv) ty [kl, kr]) m

/-- `StepPartsAt` without the floats slice. -/
abbrev StepParts := StepPartsAt false false

/-! ### The mid-stage of a combined redex -/

/-- **The step of a combined redex between its lowered load and store**
(`MidMAt`, lane A21): the parts of a matched expression state
(`MSAt.expr`) but for `MemEq`, the expression match being `MidMAt`, at
the flag `fl`. It holds at either flag (`midStep_holds`). -/
def MidStepAt (fl bf : Bool) : Prop :=
  ∀ {vo am : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, false⟩ ps us bf → ∀ {E log i S K a' stk' m' e c k a stk m l t' P X},
    ActRAt fl ps us P a a' → X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body →
    meas S K ≤ i → StkRAt (exprMatchAt fl us) ps us fl stk stk' → DstChain a'.fn.sig.ret stk' →
    (c = .ret → a.resDest = none) →
    InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf → NotCall S → NoStutter S K → ActRes a'.fn S K →
    MidMAt fl us X e c k m m' (cfg S K).1 (cfg S K).2 a' →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t'

/-- `MidStepAt` without the floats slice. -/
abbrev MidStep := MidStepAt false false

end VerifiedCC.Proof.Lower
