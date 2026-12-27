/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.CmpBranchCode
import VerifiedCC.Proof.Opt.Fold
import VerifiedCC.Proof.Ssa.Rename

/-!
# Compare-and-branch refines its input

docs/design/OPT.md, sections 2.3 and 3.3 (*B3*). Compare-and-branch
(`Compile/Opt/CmpBranch.lean`) refines its input with no escape at all
(`Opt.MxBSim`, so `Opt.Refines MO` for every marking `MO`):
`cmpbr_correct`.

The simulation relates each state of the input to the state that runs
the input's code rewritten (`cbC`, `CodeIn`), whose activations are the
input's with their functions rewritten (`tAct`) and temporaries that
agree with the input's on every temporary the output function reads
(`Agree`, `Read`). The two take the same steps, with the same events,
but at a rewritten block's end: the input's `x := cmp op a b` then
`branch x` is the output's one `branch (cmp op a b)` (`step_back`, the
stutter). There the comparison reads the same temporaries in both
(they are read by the output's branch, so they agree), the input's
branch reads the value its assignment gave `x`, so the two branch alike
(or both are undefined: a comparison that does not evaluate makes the
input's assignment undefined, `Cfg.Step.opUB`, and the output's branch,
`Cfg.Step.branchUB`), and the input's assignment changes only `x`,
which the output reads nowhere (`not_read`): agreement is kept. Every
other step reads only temporaries the output's code reads, and writes
the same values to the same temporaries in both (`Proof.Ssa.step_ren`,
with the identity renaming).

Progress (`CbOk.sim`'s progress field): away from a rewritten block's
end the output steps wherever the input does (`term_fwd`, `inst_fwd`,
`wait_fwd`). At one (`stutter_fwd`) the output's branch steps when the
comparison does not evaluate (`branchUB`), and when the input's branch
on the assigned temporary steps; otherwise the input takes its
assignment, one silent step, and is then stuck on its branch (a missing
or ill-shaped target), as the output already is.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt VerifiedCC.Sem
open VerifiedCC.Proof.Ssa (eval_congr step_ren step_ren' vstep_ren vstep_ren' avstep_ren avstep_ren' WRel rmap)

/-! The proof's own names (`Agree`, `FrRel`, `StkRel`, ...) live in `CmpBr`, apart from
the other passes' relations in this namespace. -/
namespace CmpBr

/-! ## The identity renaming -/

/-- The renaming that keeps every temporary. -/
def idR (x : ATemp) : Nat := x.2.idx

@[simp] theorem rmap_idR (x : ATemp) : rmap idR x = x := rfl

theorem renE_idR : ∀ {t : Sty} (e : Expr t), Compile.Ssa.renE idR e = e
  | _, .temp _ => rfl
  | _, .const _ => rfl
  | _, .bin _ a b => by simp only [Compile.Ssa.renE, renE_idR a, renE_idR b]
  | _, .shift _ a b => by simp only [Compile.Ssa.renE, renE_idR a, renE_idR b]
  | _, .un _ a => by simp only [Compile.Ssa.renE, renE_idR a]
  | _, .cmp _ a b => by simp only [Compile.Ssa.renE, renE_idR a, renE_idR b]
  | _, .lnot a => by simp only [Compile.Ssa.renE, renE_idR a]
  | _, .conv a => by simp only [Compile.Ssa.renE, renE_idR a]
  | _, .sym _ => rfl
  | _, .slot _ => rfl
  | _, .null => rfl
  | _, .fconst _ => rfl
  | _, .fneg a => by simp only [Compile.Ssa.renE, renE_idR a]
  | _, .fcmp _ a b => by simp only [Compile.Ssa.renE, renE_idR a, renE_idR b]
  | _, .ftruth a => by simp only [Compile.Ssa.renE, renE_idR a]
  | _, .itof a => by simp only [Compile.Ssa.renE, renE_idR a]
  | _, .ftoi a => by simp only [Compile.Ssa.renE, renE_idR a]

theorem renI_idR (i : Instr) : Compile.Ssa.renI idR idR i = i := by
  cases i with
  | call dst f sig args =>
    have hd : (dst.map fun x => (⟨x.1, ⟨idR x⟩⟩ : ATemp)) = dst := by cases dst <;> rfl
    have ha : args.map (Compile.Ssa.renA idR) = args := by
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a _ => by simp [Compile.Ssa.renA, renE_idR]
    cases f <;> simp only [Compile.Ssa.renI, Compile.Ssa.renCallee, hd, ha, renE_idR]
  | _ => simp only [Compile.Ssa.renI, Compile.Ssa.renT, renE_idR] <;> rfl

/-! ## Agreeing temporaries -/

section
variable {X : Ctx} {ρ ρ' : Temps}

theorem evalList_congr : ∀ {es : List AExpr}, (∀ x ∈ es.flatMap (fun a => exprVars a.2), ρ x = ρ' x) →
    evalList instrSem X ρ es = evalList instrSem X ρ' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.flatMap_cons, List.mem_append] at h
    have h1 : e.2.eval X ρ = e.2.eval X ρ' := eval_congr X e.2 fun x hx => h x (.inl hx)
    have h2 := evalList_congr (es := es) fun x hx => h x (.inr hx)
    simp only [evalList, instrSem, List.mapM_cons] at h2 ⊢
    rw [h1, h2]

theorem calleeVal_congr {f : Callee} (h : ∀ x ∈ calleeVars f, ρ x = ρ' x) :
    calleeVal instrSem X ρ f = calleeVal instrSem X ρ' f := by
  cases f with
  | direct _ => rfl
  | indirect p => exact eval_congr X p h

theorem evalDims_agree {dims : List (Expr .size)} (h : ∀ x ∈ dims.flatMap exprVars, ρ x = ρ' x) :
    evalDims (instrSem.eval X ρ) dims = evalDims (instrSem.eval X ρ') dims :=
  IR.evalDims_congr fun e he => eval_congr X e fun x hx => h x (List.mem_flatMap.mpr ⟨e, he, hx⟩)

end

theorem setAll_congr {P : ATemp → Prop} :
    ∀ {ρ ρ' : Temps} (ps : List (ATemp × C.Val)), (∀ y, P y → ρ y = ρ' y) → ∀ y, P y → ρ.setAll ps y = ρ'.setAll ps y
  | _, _, [], h => h
  | ρ, ρ', (x, v) :: ps, h => by
    simp only [Temps.setAll]
    refine setAll_congr ps fun y hy => ?_
    simp only [Temps.set]
    split
    · rfl
    · exact h y hy

/-! ## The relation -/

section
variable (En : Nat → Func → Bool)

/-- **An activation of the output**: the input's, its function rewritten,
with temporaries `ρ`. -/
def tAct (a : Act) (ρ : Temps) : Act := { a with fn := cbF (En a.unit a.fn) a.fn, temps := ρ }

/-- Temporaries `ρ` agree with activation `a`'s on every temporary the
output function reads. -/
def Agree (a : Act) (ρ : Temps) : Prop := ∀ y, Read (En a.unit a.fn) a.fn y → ρ y = a.temps y

/-- **The output runs the input's code rewritten**: `body'` and `term'`
are `body` and `term` rewritten for function `fn` of unit `u`, and each
is the rest of a block of its function. -/
structure CRel (u : Nat) (fn : Func) (body' : List Inst) (term' : Term) (body : List Inst) (term : Term) : Prop where
  code : (body', term') = cbC (En u fn) fn body term
  tgt : CodeIn (cbF (En u fn) fn) body' term'
  src : CodeIn fn body term

inductive FrRel : Frame → Frame → Prop
  | internal {dst body' term' a ρ body term} : Agree En a ρ → CRel En a.unit a.fn body' term' body term →
      FrRel (.internal dst body' term' (tAct En a ρ)) (.internal dst body term a)
  | pending {f args hist rt dst body' term' a ρ body term} : Agree En a ρ → CRel En a.unit a.fn body' term' body term →
      FrRel (.pending f args hist rt dst body' term' (tAct En a ρ)) (.pending f args hist rt dst body term a)

inductive StkRel : List Frame → List Frame → Prop
  | nil : StkRel [] []
  | cons {f' f s' s} : FrRel En f' f → StkRel s' s → StkRel (f' :: s') (f :: s)

/-- **Related states** (output, input). -/
inductive SR : State → State → Prop
  | run {body' term' a ρ stk' body term stk m} : Agree En a ρ → CRel En a.unit a.fn body' term' body term → StkRel En stk' stk →
      SR (.run body' term' (tAct En a ρ) stk' m) (.run body term a stk m)
  | wait {stk' stk m} : StkRel En stk' stk → SR (.wait stk' m) (.wait stk m)
  | wrong : SR .wrong .wrong
  | envWrong : SR .envWrong .envWrong
  | halted : SR .halted .halted
  | trapped : SR .trapped .trapped
  | refused : SR .refused .refused

/-- **What the semantics reads of the output units is the input's
rewritten**: the symbols, the declarations, and each function found by
symbol. -/
structure CbOk (gs gs' : List Cfg.Unit) : Prop where
  syms : Cfg.syms gs' = Cfg.syms gs
  decls : gs'.map (·.decls) = gs.map (·.decls)
  funcIn : ∀ u sym, Cfg.funcIn gs' u sym = (Cfg.funcIn gs u sym).map fun fn => cbF (En u fn) fn

end

@[simp] theorem tAct_unit (En : Nat → Func → Bool) (a : Act) (ρ : Temps) : (tAct En a ρ).unit = a.unit := rfl
@[simp] theorem tAct_fn (En : Nat → Func → Bool) (a : Act) (ρ : Temps) :
    (tAct En a ρ).fn = cbF (En a.unit a.fn) a.fn := rfl
@[simp] theorem tAct_temps (En : Nat → Func → Bool) (a : Act) (ρ : Temps) : (tAct En a ρ).temps = ρ := rfl

/-- `SR.run`, with the activations named. -/
theorem SR.run' {En : Nat → Func → Bool} (a : Act) (ρ : Temps) {a' : Act} {body' term' stk' body term stk m}
    (he : a' = tAct En a ρ) (hA : Agree En a ρ) (hC : CRel En a.unit a.fn body' term' body term)
    (hS : StkRel En stk' stk) : SR En (.run body' term' a' stk' m) (.run body term a stk m) := by
  subst he; exact .run hA hC hS

/-! ## Stacks -/

section
variable {En : Nat → Func → Bool}

theorem recordEv_rel {stk' stk : List Frame} (h : StkRel En stk' stk) (ev : C.Event) :
    StkRel En (recordEv stk' ev) (recordEv stk ev) := by
  induction h with
  | nil => exact .nil
  | cons hf hs ih =>
    cases hf with
    | internal h₁ h₂ => exact .cons (.internal h₁ h₂) ih
    | pending h₁ h₂ => exact .cons (.pending h₁ h₂) hs

theorem contractOK_rel {E : C.EnvSpec} {log : List C.Event} {V : C.Mem} {stk' stk : List Frame}
    (h : StkRel En stk' stk) (ev : C.Event) : ContractOK E log V stk' ev ↔ ContractOK E log V stk ev := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ => cases hf <;> exact Iff.rfl

theorem notInternal_rel {stk' stk : List Frame} (h : StkRel En stk' stk) :
    (∀ dst body term a stk'', stk' ≠ .internal dst body term a :: stk'') ↔
      (∀ dst body term a stk'', stk ≠ .internal dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ _ => exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
    | pending _ _ => simp

theorem notPending_rel {stk' stk : List Frame} (h : StkRel En stk' stk) :
    (∀ f args hist rt dst body term a stk'', stk' ≠ .pending f args hist rt dst body term a :: stk'') ↔
      (∀ f args hist rt dst body term a stk'', stk ≠ .pending f args hist rt dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ _ => simp
    | pending _ _ => exact ⟨fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim⟩

theorem pendingRt_rel {stk' stk : List Frame} (h : StkRel En stk' stk) (P : Option AbiTy → Prop) :
    (∃ f args hist rt dst body term a stk'', stk' = .pending f args hist rt dst body term a :: stk'' ∧ P rt) ↔
      (∃ f args hist rt dst body term a stk'', stk = .pending f args hist rt dst body term a :: stk'' ∧ P rt) := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ _ => simp
    | pending _ _ => simp

theorem retShape_rel {stk' stk : List Frame} (h : StkRel En stk' stk) (r : Option C.AbiVal) :
    RetShape stk' r ↔ RetShape stk r := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ =>
    cases hf <;> rcases r with _ | ((_ | _) | (_ | _) | _ | _) <;> simp [RetShape]

end

/-! ## The units -/

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')
include hK

theorem CbOk.ctx (a : Act) (ρ : Temps) : (tAct En a ρ).ctx gs' = a.ctx gs := by
  have : resolve gs' = resolve gs := by funext u r; simp only [resolve, hK.syms]
  simp only [Act.ctx, tAct, this]

theorem CbOk.callInTarget {m : C.Mem} {fa u : Nat} {fn' : Func} :
    CallInTarget gs' m fa u fn' ↔ ∃ fn, CallInTarget gs m fa u fn ∧ fn' = cbF (En u fn) fn := by
  simp only [CallInTarget, hK.funcIn]
  constructor
  · rintro ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨fn, hf, rfl⟩ := Option.map_eq_some_iff.mp h6
    exact ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, hf, h7⟩, rfl⟩
  · rintro ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    exact ⟨b, blk, f, h1, h2, h3, h4, h5, by rw [h6]; rfl, h7⟩

theorem CbOk.callInTarget_ex {m : C.Mem} {fa : Nat} :
    (∃ u fn, CallInTarget gs' m fa u fn) ↔ ∃ u fn, CallInTarget gs m fa u fn := by
  constructor
  · rintro ⟨u, fn', h⟩
    obtain ⟨fn, h, _⟩ := hK.callInTarget.mp h
    exact ⟨u, fn, h⟩
  · rintro ⟨u, fn, h⟩
    exact ⟨u, _, hK.callInTarget.mpr ⟨fn, h, rfl⟩⟩

theorem CbOk.callInShape {m : C.Mem} {fa : Nat} {args : List C.AbiVal} :
    CallInShape gs' m fa args ↔ CallInShape gs m fa args := by
  unfold CallInShape
  rw [hK.callInTarget_ex]
  constructor
  · rintro (h | ⟨u, fn', h1, h2⟩)
    · exact .inl h
    · obtain ⟨fn, h4, rfl⟩ := hK.callInTarget.mp h1
      exact .inr ⟨u, fn, h4, h2⟩
  · rintro (h | ⟨u, fn, h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨u, _, hK.callInTarget.mpr ⟨fn, h1, rfl⟩, h2⟩

theorem CbOk.envViolation {E : C.EnvSpec} {log : List C.Event} {stk' stk : List Frame} (h : StkRel En stk' stk)
    (m : C.Mem) (ev : C.Event) : EnvViolation gs' E log stk' m ev ↔ EnvViolation gs E log stk m ev := by
  cases ev with
  | extRet r ops =>
    simp only [EnvViolation]
    refine and_congr (retShape_rel h r) (or_congr Iff.rfl (exists_congr fun m₁ => and_congr Iff.rfl ?_))
    exact or_congr (notPending_rel h) (or_congr (not_congr (contractOK_rel h _)) (or_congr (pendingRt_rel h _) Iff.rfl))
  | callIn f args ops =>
    simp only [EnvViolation, hK.callInShape, contractOK_rel h, hK.callInTarget_ex]
    refine or_congr Iff.rfl (exists_congr fun m₁ => and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl
      (or_congr Iff.rfl (or_congr ?_ Iff.rfl)))))
    constructor
    · rintro ⟨u, fn', h2, h3⟩
      obtain ⟨fn, h4, rfl⟩ := hK.callInTarget.mp h2
      exact ⟨u, fn, h4, h3⟩
    · rintro ⟨u, fn, h2, h3⟩
      exact ⟨u, _, hK.callInTarget.mpr ⟨fn, h2, rfl⟩, h3⟩
  | exit s ops => simp only [EnvViolation]; rw [contractOK_rel h]
  | abort ops => simp only [EnvViolation]; rw [contractOK_rel h]
  | envStep ops =>
    simp only [EnvViolation]
    rw [notPending_rel h, contractOK_rel h]
  | _ => simp [EnvViolation]

end

/-! ## Functions and code -/

theorem allocSlots_cbF {en : Bool} {f : Func} {u σ m ss σ' m' bs} :
    AllocSlots (cbF en f) u σ m ss σ' m' bs ↔ AllocSlots f u σ m ss σ' m' bs := by
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ ih

theorem bindParams_cbF {en : Bool} {f : Func} {u σ m ps vs σ' m' bs} :
    BindParams (cbF en f) u σ m ps vs σ' m' bs ↔ BindParams f u σ m ps vs σ' m' bs := by
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons h₁ h₂ h₃ _ ih => exact .cons h₁ h₂ h₃ ih

section
variable {En : Nat → Func → Bool}

theorem CRel.read_inst {a : Act} {ρ : Temps} {i : Inst} {body' : List Inst} {term' : Term} {body : List Inst}
    {term : Term} (hA : Agree En a ρ) (hC : CRel En a.unit a.fn (i :: body') term' body term) :
    ∀ y ∈ i.uses, ρ y = a.temps y :=
  fun _ hy => hA _ (hC.tgt.read_inst hy)

theorem CRel.read_term {a : Act} {ρ : Temps} {body' : List Inst} {term' : Term} {body : List Inst}
    {term : Term} (hA : Agree En a ρ) (hC : CRel En a.unit a.fn body' term' body term) :
    ∀ y ∈ term'.uses, ρ y = a.temps y :=
  fun _ hy => hA _ (hC.tgt.read_term hy)

/-- The relation at the entry of a block. -/
theorem crel_block {a : Act} {l : Label} {blk : Block} (hb : a.fn.block l = some blk) :
    CRel En a.unit a.fn (cbB (En a.unit a.fn) a.fn blk).body (cbB (En a.unit a.fn) a.fn blk).term blk.body blk.term :=
  ⟨rfl, codeIn_block (by rw [block_cbF, hb]; rfl), codeIn_block hb⟩

theorem agree_enter {a : Act} {ρ : Temps} (hA : Agree En a ρ) (blk : Block) (vs : List C.Val) :
    Agree En (a.enter blk vs) (ρ.setAll (blk.params.zip vs)) :=
  setAll_congr _ hA

theorem agree_set {a : Act} {ρ : Temps} (hA : Agree En a ρ) (x : ATemp) (v : C.Val) :
    Agree En { a with temps := a.temps.set x v } (ρ.set x v) := by
  intro y hy
  simp only [Temps.set]
  split
  · rfl
  · exact hA y hy

theorem crel_setDst {a : Act} {body' : List Inst} {term' : Term} {body : List Inst} {term : Term}
    (h : CRel En a.unit a.fn body' term' body term) (dst : Option ATemp) (v : C.Val) :
    CRel En (a.setDst dst v).unit (a.setDst dst v).fn body' term' body term := by
  cases dst
  · exact h
  · exact ⟨h.code, h.tgt, h.src⟩

theorem agree_setDst {a : Act} {ρ : Temps} (hA : Agree En a ρ) (dst : Option ATemp) (v : C.Val) :
    (tAct En a ρ).setDst dst v = tAct En (a.setDst dst v) ((tAct En a ρ).setDst dst v).temps ∧
      Agree En (a.setDst dst v) ((tAct En a ρ).setDst dst v).temps := by
  cases dst with
  | none => exact ⟨rfl, hA⟩
  | some x => exact ⟨rfl, agree_set hA x v⟩

end

theorem edge_uses_branch {w : Bits} {s : Bool} {c : Expr (.int w s)} {tE fE : Edge} (b : Bool) :
    ∀ y ∈ (if b then tE else fE).uses, y ∈ (Term.branch c tE fE).uses := by
  intro y hy
  cases b <;> simp_all [Term.uses]

/-! ## Evaluation in agreeing temporaries -/

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')
include hK

theorem CbOk.evalE {a : Act} {ρ : Temps} {t : Sty} (e : Expr t) (h : ∀ y ∈ exprVars e, ρ y = a.temps y) :
    instrSem.eval ((tAct En a ρ).ctx gs') (tAct En a ρ).temps e = instrSem.eval (a.ctx gs) a.temps e := by
  rw [hK.ctx]; exact eval_congr _ e h

theorem CbOk.evalArgs {a : Act} {ρ : Temps} (args : List AExpr)
    (h : ∀ y ∈ args.flatMap (fun a => exprVars a.2), ρ y = a.temps y) :
    evalList instrSem ((tAct En a ρ).ctx gs') (tAct En a ρ).temps args = evalList instrSem (a.ctx gs) a.temps args := by
  rw [hK.ctx]; exact evalList_congr h

theorem CbOk.retVal {a : Act} {ρ : Temps} {r : Option AExpr} {first : List SlotId}
    (h : ∀ y ∈ (Term.ret r first).uses, ρ y = a.temps y) :
    Cfg.retVal instrSem gs' (tAct En a ρ) r = Cfg.retVal instrSem gs a r := by
  cases r with
  | none => rfl
  | some x => exact hK.evalE x.2 (by simpa [Term.uses] using h)

/-- Taking an edge of the output is taking it in the input. -/
theorem CbOk.take_back {a : Act} {ρ : Temps} (hA : Agree En a ρ) {e : Edge} (hu : ∀ y ∈ e.uses, ρ y = a.temps y)
    {blk' : Block} {a'' : Act} (h : Take instrSem gs' (tAct En a ρ) e blk' a'') :
    ∃ blk vs, Take instrSem gs a e blk (a.enter blk vs) ∧ blk' = cbB (En a.unit a.fn) a.fn blk ∧
      a'' = tAct En (a.enter blk vs) (ρ.setAll (blk.params.zip vs)) ∧
      Agree En (a.enter blk vs) (ρ.setAll (blk.params.zip vs)) ∧
      CRel En a.unit a.fn blk'.body blk'.term blk.body blk.term := by
  obtain ⟨hb, vs, hv, hl, rfl⟩ := h
  change (cbF _ a.fn).block e.target = _ at hb
  rw [block_cbF] at hb
  obtain ⟨blk, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [hK.evalArgs _ hu] at hv
  exact ⟨blk, vs, ⟨hb', vs, hv, hl, rfl⟩, rfl, rfl, agree_enter hA blk vs, crel_block hb'⟩

/-- Taking an edge of the input is taking it in the output. -/
theorem CbOk.take_fwd {a : Act} {ρ : Temps} {e : Edge} (hu : ∀ y ∈ e.uses, ρ y = a.temps y)
    {blk : Block} {a' : Act} (h : Take instrSem gs a e blk a') :
    ∃ a'', Take instrSem gs' (tAct En a ρ) e (cbB (En a.unit a.fn) a.fn blk) a'' := by
  obtain ⟨hb, vs, hv, hl, rfl⟩ := h
  refine ⟨_, ?_, vs, ?_, hl, rfl⟩
  · show (cbF _ a.fn).block e.target = _
    rw [block_cbF, hb]; rfl
  · rw [hK.evalArgs _ hu]; exact hv

/-- **A terminator's step of the output is the input's.** -/
theorem CbOk.term_back {E : C.EnvSpec} {log : List C.Event} {a : Act} {ρ : Temps} {term : Term}
    {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event} {t' : State}
    (hA : Agree En a ρ) (hC : CRel En a.unit a.fn [] term [] term) (hS : StkRel En stk' stk)
    (h : Step instrSem gs' E log (.run [] term (tAct En a ρ) stk' m) l t') :
    ∃ s', Step instrSem gs E log (.run [] term a stk m) l s' ∧ SR En t' s' := by
  have hu := hC.read_term hA
  cases term with
  | jump e =>
    cases h with
    | jump ht =>
      obtain ⟨blk, vs, ht', rfl, rfl, hA', hC'⟩ := hK.take_back hA hu ht
      exact ⟨_, .jump ht', .run hA' hC' hS⟩
    | edgeUB he =>
      rw [hK.evalArgs _ hu] at he
      exact ⟨_, .edgeUB he, .wrong⟩
  | branch c tE fE =>
    have hc : ∀ y ∈ exprVars c, ρ y = a.temps y := fun y hy => hu y (by simp [Term.uses, hy])
    cases h with
    | branch hv ht hT =>
      rw [hK.evalE c hc] at hv
      obtain ⟨blk, vs, ht', rfl, rfl, hA', hC'⟩ :=
        hK.take_back hA (fun y hy => hu y (edge_uses_branch (c := c) _ y hy)) hT
      exact ⟨_, .branch hv ht ht', .run hA' hC' hS⟩
    | branchUB hn => exact ⟨_, .branchUB fun v hv => hn v (by rw [hK.evalE c hc]; exact hv), .wrong⟩
    | branchEdgeUB hv ht he =>
      rw [hK.evalE c hc] at hv
      rw [hK.evalArgs _ (fun y hy => hu y (edge_uses_branch (c := c) _ y hy))] at he
      exact ⟨_, .branchEdgeUB hv ht he, .wrong⟩
  | ret r first =>
    have hr := hK.retVal hu
    cases h with
    | retInternal hv hi =>
      cases hS with
      | cons hf hS =>
        cases hf with
        | internal hA₀ hC₀ =>
          rw [hr] at hv
          obtain ⟨he, hA'⟩ := agree_setDst hA₀ _ _
          refine ⟨_, .retInternal hv hi, ?_⟩
          rw [he]
          exact .run hA' (crel_setDst hC₀ _ _) hS
    | retIndetUB hv hi =>
      cases hS with
      | cons hf hS =>
        cases hf with
        | internal hA₀ hC₀ =>
          rw [hr] at hv
          exact ⟨_, .retIndetUB hv hi, .wrong⟩
    | retOut hn hv ha hx hrs hsn =>
      rw [hr] at hv
      exact ⟨_, .retOut ((notInternal_rel hS).mp hn) hv ha hx hrs hsn, .wait (recordEv_rel hS _)⟩
    | retOutRefused hn hv ha hx hno =>
      rw [hr] at hv
      exact ⟨_, .retOutRefused ((notInternal_rel hS).mp hn) hv ha hx hno, .refused⟩
    | retOutUB hn hv ha =>
      rw [hr] at hv
      exact ⟨_, .retOutUB ((notInternal_rel hS).mp hn) hv ha, .wrong⟩
    | retUB hv =>
      rw [hr] at hv
      exact ⟨_, .retUB hv, .wrong⟩
  | trap =>
    cases h with
    | trap => exact ⟨_, .trap, .trapped⟩

end

/-! ## Calls -/

/-- A fresh activation of the output: the input's, its function rewritten. -/
theorem start_eq {En : Nat → Func → Bool} (u : Nat) (fn : Func) (σ : SlotId → Option C.BlockId) (bs : List C.BlockId) (vs : List C.Val)
    (va : Option C.VaFrame) :
    { Act.start u (cbF (En u fn) fn) σ bs vs with va } = tAct En { Act.start u fn σ bs vs with va } (Temps.start fn.resParam vs) :=
  rfl

theorem start_eq' {En : Nat → Func → Bool} (u : Nat) (fn : Func) (σ : SlotId → Option C.BlockId) (bs : List C.BlockId) (vs : List C.Val) :
    Act.start u (cbF (En u fn) fn) σ bs vs = tAct En (Act.start u fn σ bs vs) (Temps.start fn.resParam vs) :=
  rfl


section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')
include hK

theorem CbOk.callee {a : Act} {ρ : Temps} {f : Callee} (h : ∀ y ∈ calleeVars f, ρ y = a.temps y) :
    calleeVal instrSem ((tAct En a ρ).ctx gs') (tAct En a ρ).temps f = calleeVal instrSem (a.ctx gs) a.temps f := by
  rw [hK.ctx]; exact calleeVal_congr h

/-- **A call of the output is the input's.** -/
theorem CbOk.callStep_back {log : List C.Event} {a : Act} {ρ : Temps} (hA : Agree En a ρ)
    {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr} {body' : List Inst} {term' : Term}
    {body : List Inst} {term : Term} {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event} {t' : State}
    (hu : ∀ y ∈ instrUses (.call dst f sig args), ρ y = a.temps y)
    (hC : CRel En a.unit a.fn body' term' body term) (hS : StkRel En stk' stk)
    (h : CallStep instrSem gs' log (tAct En a ρ) dst f sig args body' term' stk' m l t') :
    ∃ s', CallStep instrSem gs log a dst f sig args body term stk m l s' ∧ SR En t' s' := by
  simp only [instrUses, List.mem_append] at hu
  have hf := hK.callee (fun y hy => hu y (.inl hy))
  have hv := hK.evalArgs args (fun y hy => hu y (.inr hy))
  cases h with
  | @internal p vs b blk u sym fn' σ m' bs eb' va bva m'' hp hvs hn hb ha hkd hfn hs hi hbp hva he =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hK.funcIn] at hfn
    obtain ⟨fn, hfn', rfl⟩ := Option.map_eq_some_iff.mp hfn
    rw [cbF_entry, block_cbF] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨_, .internal hp hvs hn hb ha hkd hfn' hs hi (bindParams_cbF.mp hbp) hva he', ?_⟩
    rw [start_eq]
    exact .run (fun _ _ => rfl) (crel_block (a := { Act.start u fn σ bva vs with va }) he')
      (.cons (.internal hA hC) hS)
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hK.decls] at hsig
    exact ⟨_, .external hp hvs hn hb ha hkd hsig habi hl hx hrs, .wait (.cons (.pending hA hC) hS)⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hK.decls] at hsig
    exact ⟨_, .placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno, .refused⟩

/-- **A call of the input is one of the output.** -/
theorem CbOk.callStep_fwd {log : List C.Event} {a : Act} {ρ : Temps}
    {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr} {body' : List Inst} {term' : Term}
    {body : List Inst} {term : Term} {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event} {s' : State}
    (hu : ∀ y ∈ instrUses (.call dst f sig args), ρ y = a.temps y)
    (h : CallStep instrSem gs log a dst f sig args body term stk m l s') :
    ∃ t', CallStep instrSem gs' log (tAct En a ρ) dst f sig args body' term' stk' m l t' := by
  simp only [instrUses, List.mem_append] at hu
  have hf := hK.callee (fun y hy => hu y (.inl hy))
  have hv := hK.evalArgs args (fun y hy => hu y (.inr hy))
  cases h with
  | @internal p vs b blk u sym fn σ m' bs eb va bva m'' hp hvs hn hb ha hkd hfn hs hi hbp hva he =>
    exact ⟨_, .internal (u := u) (fn := cbF (En u fn) fn) (eb := cbB (En u fn) fn eb) (by rw [hf]; exact hp)
      (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hK.funcIn, hfn]; rfl) hs hi (bindParams_cbF.mpr hbp) hva
      (by rw [cbF_entry, block_cbF, he]; rfl)⟩
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs =>
    exact ⟨_, .external (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hK.decls]; exact hsig)
      habi hl hx hrs⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    exact ⟨_, .placeRefused (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) hsa habi hl hx hno⟩

/-- **A call returning in memory of the output is the input's.** -/
theorem CbOk.callMemStep_back {log : List C.Event} {a : Act} {ρ : Temps} (hA : Agree En a ρ)
    {dst : Temp .ptr} {f : Callee} {sig : Sig} {n al : Nat} {args : List AExpr} {body' : List Inst} {term' : Term}
    {body : List Inst} {term : Term} {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event} {t' : State}
    (hu : ∀ y ∈ (Inst.callMem dst f sig n al args).uses, ρ y = a.temps y)
    (hC : CRel En a.unit a.fn body' term' body term) (hS : StkRel En stk' stk)
    (h : CallMemStep instrSem gs' log (tAct En a ρ) dst f sig n al args body' term' stk' m l t') :
    ∃ s', CallMemStep instrSem gs log a dst f sig n al args body term stk m l s' ∧ SR En t' s' := by
  simp only [Inst.uses, List.mem_append] at hu
  have hf := hK.callee (fun y hy => hu y (.inl hy))
  have hv := hK.evalArgs args (fun y hy => hu y (.inr hy))
  have hres : ∀ bt, FrRel En (.internal none body' term' ((tAct En a ρ).withRes dst bt))
      (.internal none body term (a.withRes dst bt)) := fun bt =>
    FrRel.internal (a := a.withRes dst bt) (agree_set hA _ _) hC
  cases h with
  | @internal p vs b blk u sym fn' m₀ bt σ m' bs eb' hp hvs hn hb ha hkd hfn hva hs hi hal hcons hbp he =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hK.funcIn] at hfn
    obtain ⟨fn, hfn', rfl⟩ := Option.map_eq_some_iff.mp hfn
    rw [cbF_entry, block_cbF] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨_, .internal hp hvs hn hb ha hkd hfn' hva hs hi hal hcons (bindParams_cbF.mp hbp) he', ?_⟩
    rw [start_eq']
    exact .run (fun _ _ => rfl) (crel_block (a := Act.start u fn σ bs _) he') (.cons (hres bt) hS)
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hK.decls] at hsig
    exact ⟨_, .external hp hvs hn hb ha hkd hsig habi hl hx hrs hal hrv hbt,
      .wait (.cons (FrRel.pending (a := a.withRes dst _) (agree_set hA _ _) hC) hS)⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hK.decls] at hsig
    exact ⟨_, .placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno, .refused⟩
  | placeMemRefused hp hvs hn hb ha hkd hsig habi hl hx hrs hal hno =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hK.decls] at hsig
    exact ⟨_, .placeMemRefused hp hvs hn hb ha hkd hsig habi hl hx hrs hal hno, .refused⟩

/-- **A call returning in memory of the input is one of the output.** -/
theorem CbOk.callMemStep_fwd {log : List C.Event} {a : Act} {ρ : Temps}
    {dst : Temp .ptr} {f : Callee} {sig : Sig} {n al : Nat} {args : List AExpr} {body' : List Inst} {term' : Term}
    {body : List Inst} {term : Term} {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event} {s' : State}
    (hu : ∀ y ∈ (Inst.callMem dst f sig n al args).uses, ρ y = a.temps y)
    (h : CallMemStep instrSem gs log a dst f sig n al args body term stk m l s') :
    ∃ t', CallMemStep instrSem gs' log (tAct En a ρ) dst f sig n al args body' term' stk' m l t' := by
  simp only [Inst.uses, List.mem_append] at hu
  have hf := hK.callee (fun y hy => hu y (.inl hy))
  have hv := hK.evalArgs args (fun y hy => hu y (.inr hy))
  cases h with
  | @internal p vs b blk u sym fn m₀ bt σ m' bs eb hp hvs hn hb ha hkd hfn hva hs hi hal hcons hbp he =>
    exact ⟨_, .internal (u := u) (fn := cbF (En u fn) fn) (eb := cbB (En u fn) fn eb) (by rw [hf]; exact hp)
      (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hK.funcIn, hfn]; rfl) hva hs hi hal hcons (bindParams_cbF.mpr hbp)
      (by rw [cbF_entry, block_cbF, he]; rfl)⟩
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    exact ⟨_, .external (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hK.decls]; exact hsig)
      habi hl hx hrs hal hrv hbt⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    exact ⟨_, .placeRefused (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) hsa habi hl hx hno⟩
  | placeMemRefused hp hvs hn hb ha hkd hsig habi hl hx hrs hal hno =>
    exact ⟨_, .placeMemRefused (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) habi hl hx hrs hal hno⟩

end

/-! ## Instructions -/

section
variable {En : Nat → Func → Bool}

theorem agree_wrel {a : Act} {ρ ρ' ρs' : Temps} {i : Instr} (hA : Agree En a ρ) (h : WRel idR i ρ ρ' a.temps ρs') :
    Agree En { a with temps := ρs' } ρ' := by
  unfold WRel at h
  split at h
  · obtain ⟨v, rfl, rfl⟩ := h
    exact agree_set hA _ v
  · obtain ⟨rfl, rfl⟩ := h
    exact hA

theorem uses_op {a : Act} {ρ : Temps} {i : Instr} (hu : ∀ y ∈ (Inst.op i).uses, ρ y = a.temps y) :
    ∀ x ∈ instrUses i, ρ (rmap idR x) = a.temps x := hu

end

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')
include hK

/-- **An instruction's step of the output is the input's.** -/
theorem CbOk.inst_back {E : C.EnvSpec} {log : List C.Event} {a : Act} {ρ : Temps} {i : Inst} {rest' : List Inst}
    {term' : Term} {rest : List Inst} {term : Term} {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event}
    {t' : State} (hA : Agree En a ρ) (hu : ∀ y ∈ i.uses, ρ y = a.temps y) (hC : CRel En a.unit a.fn rest' term' rest term)
    (hS : StkRel En stk' stk)
    (h : Step instrSem gs' E log (.run (i :: rest') term' (tAct En a ρ) stk' m) l t') :
    ∃ s', Step instrSem gs E log (.run (i :: rest) term a stk m) l s' ∧ SR En t' s' := by
  cases i with
  | op ins =>
    have hu' := uses_op hu
    cases h with
    | op hc hv he =>
      change InstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ at he
      rw [hK.ctx] at he
      obtain ⟨ρs', he', hw⟩ := step_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact he)
      exact ⟨_, .op hc hv he', SR.run' _ _ rfl (agree_wrel hA hw) hC hS⟩
    | opUB hc hv hn ha =>
      refine ⟨_, .opUB hc hv ?_ ?_, .wrong⟩
      · rintro ⟨ρs', m', he⟩
        obtain ⟨ρ', he', -⟩ := step_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' he
        rw [renI_idR] at he'
        exact hn ⟨ρ', m', by change InstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _; rw [hK.ctx]; exact he'⟩
      · rintro ⟨ev, ρs', m', he, hx⟩
        obtain ⟨ρ', hx', -⟩ := avstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
        rw [renI_idR] at hx'
        exact ha ⟨ev, ρ', m', he, by change AtomVolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _; rw [hK.ctx]; exact hx'⟩
    | vaArgPlacedUB hva hrm hn =>
      refine ⟨_, .vaArgPlacedUB hva hrm ?_, .wrong⟩
      rintro ⟨ρs', m', he⟩
      obtain ⟨ρ', he', -⟩ := step_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' he
      rw [renI_idR] at he'
      exact hn ⟨ρ', m', by change InstrStep ((tAct En a ρ).ctx gs') ρ ins _ _ _; rw [hK.ctx]; exact he'⟩
    | vol hv he hx =>
      change VolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _ at hx
      rw [hK.ctx] at hx
      obtain ⟨ρs', hx', hw⟩ := vstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
      exact ⟨_, .vol hv he hx', SR.run' _ _ rfl (agree_wrel hA hw) hC (recordEv_rel hS _)⟩
    | atomVol hv he hx =>
      change AtomVolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _ at hx
      rw [hK.ctx] at hx
      obtain ⟨ρs', hx', hw⟩ := avstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
      exact ⟨_, .atomVol hv he hx', SR.run' _ _ rfl (agree_wrel hA hw) hC (recordEv_rel hS _)⟩
    | volUB hv hn =>
      refine ⟨_, .volUB hv ?_, .wrong⟩
      rintro ⟨ev, ρs', m', he, hx⟩
      obtain ⟨ρ', hx', -⟩ := vstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
      rw [renI_idR] at hx'
      exact hn ⟨ev, ρ', m', he, by change VolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _; rw [hK.ctx]; exact hx'⟩
    | call hc =>
      obtain ⟨s', hs, hr⟩ := hK.callStep_back hA hu' hC hS hc
      exact ⟨_, .call hs, hr⟩
    | callUB hn =>
      refine ⟨_, .callUB ?_, .wrong⟩
      rintro ⟨l, s', hc⟩
      exact hn ⟨l, _, (hK.callStep_fwd (body' := rest') (term' := term') (stk' := stk') hu' hc).choose_spec⟩
  | alloc ss =>
    cases h with
    | alloc hA' => exact ⟨_, .alloc (allocSlots_cbF.mp hA'), SR.run' _ ρ rfl hA hC hS⟩
    | allocUB hs hn =>
      exact ⟨_, .allocUB hs fun ⟨σ, m', bs, hA'⟩ => hn ⟨σ, m', bs, allocSlots_cbF.mpr hA'⟩, .wrong⟩
  | free ss =>
    cases h with
    | free => exact ⟨_, .free, SR.run' _ ρ rfl hA hC hS⟩
  | dynAlloc s n dims =>
    have hn : ∀ y ∈ exprVars n, ρ y = a.temps y := fun y hy => hu y (by simp [Inst.uses, hy])
    have hd : ∀ y ∈ dims.flatMap exprVars, ρ y = a.temps y := fun y hy => hu y (by simp_all [Inst.uses])
    have hD : evalDims (instrSem.eval ((tAct En a ρ).ctx gs') (tAct En a ρ).temps) dims =
        evalDims (instrSem.eval (a.ctx gs) a.temps) dims := by
      rw [hK.ctx]; exact evalDims_agree hd
    cases h with
    | dynAlloc h1 h2 h3 h4 h5 =>
      rw [hK.evalE n hn] at h1; rw [hD] at h3
      exact ⟨_, .dynAlloc h1 h2 h3 h4 h5, SR.run' _ ρ rfl hA hC hS⟩
    | dynAllocUB h1 h2 =>
      rw [hK.evalE n hn, hD] at h2
      exact ⟨_, .dynAllocUB h1 h2, .wrong⟩
  | alloca x n =>
    have hn : ∀ y ∈ exprVars n, ρ y = a.temps y := hu
    cases h with
    | alloca h1 h2 =>
      rw [hK.evalE n hn] at h1
      exact ⟨_, .alloca h1 h2, SR.run' _ _ rfl (agree_set hA _ _) hC hS⟩
    | allocaUB h1 =>
      rw [hK.evalE n hn] at h1
      exact ⟨_, .allocaUB h1, .wrong⟩
  | callMem dst f sig n al args =>
    cases h with
    | callMem hc =>
      obtain ⟨s', hs, hr⟩ := hK.callMemStep_back hA hu hC hS hc
      exact ⟨_, .callMem hs, hr⟩
    | callMemUB hn =>
      refine ⟨_, .callMemUB ?_, .wrong⟩
      rintro ⟨l, s', hc⟩
      exact hn ⟨l, _, (hK.callMemStep_fwd (body' := rest') (term' := term') (stk' := stk') hu hc).choose_spec⟩
  | endFull =>
    cases h with
    | endFull => exact ⟨_, .endFull, SR.run' _ ρ rfl hA hC hS⟩

end

/-! ## The stutter: an assignment and its branch -/

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')

/-- The input's assignment of `x` keeps agreement when the output reads
`x` nowhere. -/
theorem agree_set_dead {a : Act} {ρ : Temps} (hA : Agree En a ρ) {x : ATemp} (hx : ¬ Read (En a.unit a.fn) a.fn x)
    (v : C.Val) : Agree En { a with temps := a.temps.set x v } ρ := by
  intro y hy
  simp only [Temps.set]
  split
  · next h => subst h; exact absurd hy hx
  · exact hA y hy

/-- At a rewritten block's end, the dropped assignment's temporary is read
nowhere in the output. -/
theorem CRel.dead {a : Act} {w : Bits} {s : Bool} {y : Temp .cint} {op : Cmp} {c₁ c₂ : Expr (.int w s)}
    {tE fE : Edge} {body' : List Inst} {term' : Term}
    (hC : CRel En a.unit a.fn body' term' [.op (.set y (.cmp op c₁ c₂))] (.branch (.temp y) tE fE))
    (hen : En a.unit a.fn = true) (hc : useCount a.fn ⟨.cint, y⟩ = 1) : ¬ Read (En a.unit a.fn) a.fn ⟨.cint, y⟩ := by
  obtain ⟨l, b, hb, ht, ⟨pre, hpre⟩⟩ := hC.src
  rw [hen]
  exact not_read hb hpre.symm ht.symm hc

theorem set_step_none {X : Ctx} {ρ : Temps} {m : C.Mem} {y : Temp .cint} {e : Expr .cint}
    (h : e.eval X ρ = none) : ¬ ∃ ρ' m', InstrStep X ρ (.set y e) m ρ' m' := by
  rintro ⟨ρ', m', he⟩
  cases he with
  | set he => rw [h] at he; cases he

include hK

/-- **The output's branch on a comparison is the input's assignment of
it, then its branch on the assignment's temporary.** -/
theorem CbOk.stutter_back {E : C.EnvSpec} {log : List C.Event} {a : Act} {ρ : Temps} {w : Bits} {s : Bool}
    {y : Temp .cint} {op : Cmp} {c₁ c₂ : Expr (.int w s)} {tE fE : Edge} {stk' stk : List Frame} {m : C.Mem}
    {l : Option C.Event} {t' : State} (hA : Agree En a ρ)
    (hC : CRel En a.unit a.fn [] (.branch (.cmp op c₁ c₂) tE fE) [.op (.set y (.cmp op c₁ c₂))] (.branch (.temp y) tE fE))
    (hen : En a.unit a.fn = true) (hc : useCount a.fn ⟨.cint, y⟩ = 1) (hS : StkRel En stk' stk)
    (h : Step instrSem gs' E log (.run [] (.branch (.cmp op c₁ c₂) tE fE) (tAct En a ρ) stk' m) l t') :
    ∃ s', SR En t' s' ∧ l = none ∧
      ((Step instrSem gs E log (.run [.op (.set y (.cmp op c₁ c₂))] (.branch (.temp y) tE fE) a stk m) none s') ∨
        ∃ s₁, Step instrSem gs E log (.run [.op (.set y (.cmp op c₁ c₂))] (.branch (.temp y) tE fE) a stk m) none s₁ ∧
          Step instrSem gs E log s₁ none s') := by
  have hu := hC.read_term hA
  have hcv : ∀ y' ∈ exprVars (Expr.cmp op c₁ c₂), ρ y' = a.temps y' := fun y' hy => hu y' (by simp_all [Term.uses])
  have hev := hK.evalE (Expr.cmp op c₁ c₂) hcv
  have hdead := hC.dead hen hc
  have hedge : ∀ b : Bool, ∀ y' ∈ (if b then tE else fE).uses, ρ y' = a.temps y' :=
    fun b y' hy => hu y' (edge_uses_branch (c := Expr.cmp op c₁ c₂) b y' hy)
  -- The input's assignment, when the comparison has a value.
  have hset : ∀ v, (Expr.cmp op c₁ c₂).eval (a.ctx gs) a.temps = some v →
      Step instrSem gs E log (.run [.op (.set y (.cmp op c₁ c₂))] (.branch (.temp y) tE fE) a stk m) none
        (.run [] (.branch (.temp y) tE fE) { a with temps := a.temps.set ⟨.cint, y⟩ v } stk m) :=
    fun v hv => .op rfl rfl (InstrStep.set hv)
  have hA₁ : ∀ v, Agree En { a with temps := a.temps.set ⟨.cint, y⟩ v } ρ := fun v => agree_set_dead hA hdead v
  have hedge₁ : ∀ v (b : Bool), ∀ y' ∈ (if b then tE else fE).uses,
      ρ y' = ({ a with temps := a.temps.set ⟨.cint, y⟩ v } : Act).temps y' := by
    intro v b y' hy
    have := hA₁ v y' (hC.tgt.read_term (edge_uses_branch (c := Expr.cmp op c₁ c₂) b y' hy))
    exact this
  cases h with
  | branch hv ht hT =>
    rename_i v bb blk a''
    change instrSem.eval _ _ _ = _ at hv
    rw [hev] at hv
    obtain ⟨blk₀, vs, hT', rfl, rfl, hA', hC'⟩ :=
      hK.take_back (a := { a with temps := a.temps.set ⟨.cint, y⟩ v }) (hA₁ v) (hedge₁ v bb) hT
    refine ⟨_, .run hA' hC' hS, rfl, .inr ⟨_, hset v hv, .branch (by simp [instrSem, Expr.eval, Temps.set]) ht hT'⟩⟩
  | branchUB hn =>
    cases he : (Expr.cmp op c₁ c₂).eval (a.ctx gs) a.temps with
    | none =>
      refine ⟨_, .wrong, rfl, .inl (.opUB rfl rfl (set_step_none he) (noAtomVol rfl))⟩
    | some v =>
      refine ⟨_, .wrong, rfl, .inr ⟨_, hset v he, .branchUB fun v' hv' => ?_⟩⟩
      simp only [instrSem, Expr.eval, Temps.set, ite_true, Option.some.injEq] at hv'
      subst hv'
      exact hn v (by change instrSem.eval _ _ _ = _; rw [hev]; exact he)
  | branchEdgeUB hv ht he =>
    rename_i v bb
    change instrSem.eval _ _ _ = _ at hv
    rw [hev] at hv
    have he' := (hK.evalArgs (a := { a with temps := a.temps.set ⟨.cint, y⟩ v }) _ (hedge₁ v bb)).symm.trans he
    exact ⟨_, .wrong, rfl, .inr ⟨_, hset v hv, .branchEdgeUB (by simp [instrSem, Expr.eval, Temps.set]) ht he'⟩⟩

end

/-! ## The steps -/

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')
include hK

/-- **A step of the environment in the output is one in the input.** -/
theorem CbOk.wait_back {E : C.EnvSpec} {log : List C.Event} {stk' stk : List Frame} {m : C.Mem}
    {l : Option C.Event} {t' : State} (hS : StkRel En stk' stk)
    (h : Step instrSem gs' E log (.wait stk' m) l t') :
    ∃ s', Step instrSem gs E log (.wait stk m) l s' ∧ SR En t' s' := by
  cases h with
  | extRet hops habi hbr =>
    cases hS with
    | cons hf hS =>
      cases hf with
      | pending hA₀ hC₀ =>
        obtain ⟨he, hA'⟩ := agree_setDst hA₀ _ _
        refine ⟨_, .extRet hops habi hbr, ?_⟩
        rw [he]
        exact .run hA' (crel_setDst hC₀ _ _) hS
  | @callIn _ _ f args ops lo w' u fn' m₁ m₂ vs σ m₃ bs eb' hc ht hops hof hbp he hmt =>
    obtain ⟨fn, ht', rfl⟩ := hK.callInTarget.mp ht
    rw [cbF_entry, block_cbF] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨_, .callIn ((contractOK_rel hS _).mp hc) ht' hops hof (bindParams_cbF.mp hbp) he' hmt, ?_⟩
    rw [start_eq']
    exact .run (fun _ _ => rfl) (crel_block (a := Act.start u fn σ bs vs) he') (recordEv_rel hS _)
  | callInUB hc ht hops hof hn hmt =>
    obtain ⟨fn, ht', rfl⟩ := hK.callInTarget.mp ht
    exact ⟨_, .callInUB ((contractOK_rel hS _).mp hc) ht' hops hof
      (fun ⟨σ, m₃, bs, hbp⟩ => hn ⟨σ, m₃, bs, bindParams_cbF.mpr hbp⟩) hmt, .wrong⟩
  | exit hc hops => exact ⟨_, .exit ((contractOK_rel hS _).mp hc) hops, .halted⟩
  | abort hc hops => exact ⟨_, .abort ((contractOK_rel hS _).mp hc) hops, .halted⟩
  | envIdle =>
    cases hS with
    | cons hf hS' =>
      cases hf with
      | pending hA₀ hC₀ => exact ⟨_, .envIdle, .wait (.cons (.pending hA₀ hC₀) hS')⟩
  | envStep hops =>
    cases hS with
    | cons hf hS' =>
      cases hf with
      | pending hA₀ hC₀ => exact ⟨_, .envStep hops, .wait (.cons (.pending hA₀ hC₀) hS')⟩
  | envBad hv =>
    exact ⟨_, .envBad ((hK.envViolation hS _ _).mp hv), .envWrong⟩

/-- **Every step of the output is one or two of the input**, between
related states: two at a rewritten block's end, both silent (the
assignment, then the branch). Where the comparison does not evaluate,
the output's `branchUB` is the input's one `opUB`, to `.wrong`. -/
theorem CbOk.step_back {E : C.EnvSpec} {log : List C.Event} {t s : State} {l : Option C.Event} {t' : State}
    (hr : SR En t s) (h : Step instrSem gs' E log t l t') :
    ∃ s', SR En t' s' ∧ (Step instrSem gs E log s l s' ∨
      (l = none ∧ ∃ s₁, Step instrSem gs E log s none s₁ ∧ Step instrSem gs E log s₁ none s')) := by
  cases hr with
  | @run body' term' a ρ stk' body term stk m hA hC hS =>
    cases body with
    | nil =>
      have hc := hC.code
      rw [cbC_nil, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨s', hs, hr'⟩ := hK.term_back hA hC hS h
      exact ⟨s', hr', .inl hs⟩
    | cons i rest =>
      rcases cbC_cons (En a.unit a.fn) a.fn i rest term with he |
          ⟨y, w, sg, op, c₁, c₂, tE, fE, hen, rfl, rfl, rfl, hc, he⟩
      · have hc := hC.code
        rw [he, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hC' : CRel En a.unit a.fn (cbC (En a.unit a.fn) a.fn rest term).1 (cbC (En a.unit a.fn) a.fn rest term).2
            rest term := ⟨rfl, hC.tgt.tail, hC.src.tail⟩
        obtain ⟨s', hs, hr'⟩ := hK.inst_back hA (hC.read_inst hA) hC' hS h
        exact ⟨s', hr', .inl hs⟩
      · have hcd := hC.code
        rw [he, Prod.mk.injEq] at hcd
        obtain ⟨rfl, rfl⟩ := hcd
        obtain ⟨s', hr', rfl, hs⟩ := hK.stutter_back hA hC hen hc hS h
        rcases hs with hs | hs
        · exact ⟨s', hr', .inl hs⟩
        · exact ⟨s', hr', .inr ⟨rfl, hs⟩⟩
  | wait hS =>
    obtain ⟨s', hs, hr'⟩ := hK.wait_back hS h
    exact ⟨s', hr', .inl hs⟩
  | wrong => cases h
  | envWrong => cases h
  | halted => cases h
  | trapped => cases h
  | refused => cases h

end

/-! ## The output steps wherever the input does, away from a rewritten block's end -/

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')
include hK

theorem CbOk.term_fwd {E : C.EnvSpec} {log : List C.Event} {a : Act} {ρ : Temps} {term : Term}
    {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event} {s' : State}
    (hA : Agree En a ρ) (hC : CRel En a.unit a.fn [] term [] term) (hS : StkRel En stk' stk)
    (h : Step instrSem gs E log (.run [] term a stk m) l s') :
    ∃ l' t', Step instrSem gs' E log (.run [] term (tAct En a ρ) stk' m) l' t' := by
  have hu := hC.read_term hA
  cases term with
  | jump e =>
    cases h with
    | jump ht =>
      obtain ⟨a'', ht'⟩ := hK.take_fwd hu ht
      exact ⟨_, _, .jump ht'⟩
    | edgeUB he => exact ⟨_, _, .edgeUB (by rw [hK.evalArgs _ hu]; exact he)⟩
  | branch c tE fE =>
    have hc : ∀ y ∈ exprVars c, ρ y = a.temps y := fun y hy => hu y (by simp [Term.uses, hy])
    cases h with
    | branch hv ht hT =>
      obtain ⟨a'', hT'⟩ := hK.take_fwd (fun y hy => hu y (edge_uses_branch (c := c) _ y hy)) hT
      exact ⟨_, _, .branch (by rw [hK.evalE c hc]; exact hv) ht hT'⟩
    | branchUB hn => exact ⟨_, _, .branchUB fun v hv => hn v (by rw [hK.evalE c hc] at hv; exact hv)⟩
    | branchEdgeUB hv ht he =>
      exact ⟨_, _, .branchEdgeUB (by rw [hK.evalE c hc]; exact hv) ht
        (by rw [hK.evalArgs _ (fun y hy => hu y (edge_uses_branch (c := c) _ y hy))]; exact he)⟩
  | ret r first =>
    have hr := hK.retVal hu
    cases h with
    | retInternal hv hi =>
      cases hS with
      | cons hf hS =>
        cases hf with
        | internal hA₀ hC₀ => exact ⟨_, _, .retInternal (by rw [hr]; exact hv) hi⟩
    | retIndetUB hv hi =>
      cases hS with
      | cons hf hS =>
        cases hf with
        | internal hA₀ hC₀ => exact ⟨_, _, .retIndetUB (by rw [hr]; exact hv) hi⟩
    | retOut hn hv ha hx hrs hsn =>
      exact ⟨_, _, .retOut ((notInternal_rel hS).mpr hn) (by rw [hr]; exact hv) ha hx hrs hsn⟩
    | retOutRefused hn hv ha hx hno =>
      exact ⟨_, _, .retOutRefused ((notInternal_rel hS).mpr hn) (by rw [hr]; exact hv) ha hx hno⟩
    | retOutUB hn hv ha => exact ⟨_, _, .retOutUB ((notInternal_rel hS).mpr hn) (by rw [hr]; exact hv) ha⟩
    | retUB hv => exact ⟨_, _, .retUB (by rw [hr]; exact hv)⟩
  | trap =>
    cases h with
    | trap => exact ⟨_, _, .trap⟩

theorem CbOk.inst_fwd {E : C.EnvSpec} {log : List C.Event} {a : Act} {ρ : Temps} {i : Inst} {rest' : List Inst}
    {term' : Term} {rest : List Inst} {term : Term} {stk' stk : List Frame} {m : C.Mem} {l : Option C.Event}
    {s' : State} (hA : Agree En a ρ) (hu : ∀ y ∈ i.uses, ρ y = a.temps y) (hC : CRel En a.unit a.fn rest' term' rest term)
    (hS : StkRel En stk' stk)
    (h : Step instrSem gs E log (.run (i :: rest) term a stk m) l s') :
    ∃ l' t', Step instrSem gs' E log (.run (i :: rest') term' (tAct En a ρ) stk' m) l' t' := by
  cases i with
  | op ins =>
    have hu' := uses_op hu
    cases h with
    | op hc hv he =>
      obtain ⟨ρ', he', -⟩ := step_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' he
      rw [renI_idR] at he'
      exact ⟨_, _, .op hc hv (by change InstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _; rw [hK.ctx]; exact he')⟩
    | opUB hc hv hn ha =>
      refine ⟨_, _, .opUB hc hv ?_ ?_⟩
      · rintro ⟨ρ', m', he⟩
        change InstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ at he
        rw [hK.ctx] at he
        obtain ⟨ρs', he', -⟩ := step_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact he)
        exact hn ⟨ρs', m', he'⟩
      · rintro ⟨ev, ρ', m', he, hx⟩
        change AtomVolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _ at hx
        rw [hK.ctx] at hx
        obtain ⟨ρs', hx', -⟩ := avstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
        exact ha ⟨ev, ρs', m', he, hx'⟩
    | vaArgPlacedUB hva hrm hn =>
      refine ⟨_, _, .vaArgPlacedUB hva hrm ?_⟩
      rintro ⟨ρ', m', he⟩
      change InstrStep ((tAct En a ρ).ctx gs') ρ ins _ _ _ at he
      rw [hK.ctx] at he
      obtain ⟨ρs', he', -⟩ := step_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact he)
      exact hn ⟨ρs', m', he'⟩
    | vol hv he hx =>
      obtain ⟨ρ', hx', -⟩ := vstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
      rw [renI_idR] at hx'
      exact ⟨_, _, .vol hv he (by change VolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _; rw [hK.ctx]; exact hx')⟩
    | atomVol hv he hx =>
      obtain ⟨ρ', hx', -⟩ := avstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
      rw [renI_idR] at hx'
      exact ⟨_, _, .atomVol hv he (by change AtomVolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _; rw [hK.ctx]; exact hx')⟩
    | volUB hv hn =>
      refine ⟨_, _, .volUB hv ?_⟩
      rintro ⟨ev, ρ', m', he, hx⟩
      change VolInstrStep ((tAct En a ρ).ctx gs') ρ ins m _ _ _ at hx
      rw [hK.ctx] at hx
      obtain ⟨ρs', hx', -⟩ := vstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
      exact hn ⟨ev, ρs', m', he, hx'⟩
    | call hc =>
      obtain ⟨t', ht⟩ := hK.callStep_fwd (body' := rest') (term' := term') (stk' := stk') (ρ := ρ) hu' hc
      exact ⟨_, _, .call ht⟩
    | callUB hn =>
      refine ⟨_, _, .callUB ?_⟩
      rintro ⟨l, t', hc⟩
      obtain ⟨s', hs, -⟩ := hK.callStep_back hA hu' hC hS hc
      exact hn ⟨l, s', hs⟩
  | alloc ss =>
    cases h with
    | alloc hA' => exact ⟨_, _, .alloc (allocSlots_cbF.mpr hA')⟩
    | allocUB hs hn => exact ⟨_, _, .allocUB hs fun ⟨σ, m', bs, hA'⟩ => hn ⟨σ, m', bs, allocSlots_cbF.mp hA'⟩⟩
  | free ss =>
    cases h with
    | free => exact ⟨_, _, .free⟩
  | dynAlloc s n dims =>
    have hn : ∀ y ∈ exprVars n, ρ y = a.temps y := fun y hy => hu y (by simp [Inst.uses, hy])
    have hd : ∀ y ∈ dims.flatMap exprVars, ρ y = a.temps y := fun y hy => hu y (by simp_all [Inst.uses])
    have hD : evalDims (instrSem.eval ((tAct En a ρ).ctx gs') (tAct En a ρ).temps) dims =
        evalDims (instrSem.eval (a.ctx gs) a.temps) dims := by
      rw [hK.ctx]; exact evalDims_agree hd
    cases h with
    | dynAlloc h1 h2 h3 h4 h5 =>
      exact ⟨_, _, .dynAlloc (by rw [hK.evalE n hn]; exact h1) h2 (by rw [hD]; exact h3) h4 h5⟩
    | dynAllocUB h1 h2 => exact ⟨_, _, .dynAllocUB h1 (by rw [hK.evalE n hn, hD]; exact h2)⟩
  | alloca x n =>
    have hn : ∀ y ∈ exprVars n, ρ y = a.temps y := hu
    cases h with
    | alloca h1 h2 => exact ⟨_, _, .alloca (by rw [hK.evalE n hn]; exact h1) h2⟩
    | allocaUB h1 => exact ⟨_, _, .allocaUB (by rw [hK.evalE n hn]; exact h1)⟩
  | callMem dst f sig n al args =>
    cases h with
    | callMem hc =>
      obtain ⟨t', ht⟩ := hK.callMemStep_fwd (body' := rest') (term' := term') (stk' := stk') (ρ := ρ) hu hc
      exact ⟨_, _, .callMem ht⟩
    | callMemUB hn =>
      refine ⟨_, _, .callMemUB ?_⟩
      rintro ⟨l, t', hc⟩
      obtain ⟨s', hs, -⟩ := hK.callMemStep_back hA hu hC hS hc
      exact hn ⟨l, s', hs⟩
  | endFull =>
    cases h with
    | endFull => exact ⟨_, _, .endFull⟩

theorem CbOk.wait_fwd {E : C.EnvSpec} {log : List C.Event} {stk' stk : List Frame} {m : C.Mem}
    {l : Option C.Event} {s' : State} (hS : StkRel En stk' stk)
    (h : Step instrSem gs E log (.wait stk m) l s') :
    ∃ l' t', Step instrSem gs' E log (.wait stk' m) l' t' := by
  cases h with
  | extRet hops habi hbr =>
    cases hS with
    | cons hf hS =>
      cases hf with
      | pending hA₀ hC₀ => exact ⟨_, _, .extRet hops habi hbr⟩
  | @callIn _ _ f args ops lo w' u fn m₁ m₂ vs σ m₃ bs eb hc ht hops hof hbp he hmt =>
    exact ⟨_, _, .callIn (fn := cbF (En u fn) fn) (eb := cbB (En u fn) fn eb) ((contractOK_rel hS _).mpr hc)
      (hK.callInTarget.mpr ⟨fn, ht, rfl⟩) hops hof (bindParams_cbF.mpr hbp) (by rw [cbF_entry, block_cbF, he]; rfl) hmt⟩
  | @callInUB _ _ f args ops lo w' u fn m₁ m₂ vs hc ht hops hof hn hmt =>
    exact ⟨_, _, .callInUB (fn := cbF (En u fn) fn) ((contractOK_rel hS _).mpr hc)
      (hK.callInTarget.mpr ⟨fn, ht, rfl⟩) hops hof (fun ⟨σ, m₃, bs, hbp⟩ => hn ⟨σ, m₃, bs, bindParams_cbF.mp hbp⟩) hmt⟩
  | exit hc hops => exact ⟨_, _, .exit ((contractOK_rel hS _).mpr hc) hops⟩
  | abort hc hops => exact ⟨_, _, .abort ((contractOK_rel hS _).mpr hc) hops⟩
  | envIdle =>
    cases hS with
    | cons hf _ =>
      cases hf with
      | pending _ _ => exact ⟨_, _, .envIdle⟩
  | envStep hops =>
    cases hS with
    | cons hf _ =>
      cases hf with
      | pending _ _ => exact ⟨_, _, .envStep hops⟩
  | envBad hv => exact ⟨_, _, .envBad ((hK.envViolation hS _ _).mpr hv)⟩

end

/-! ## The stutter's progress -/

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs')
include hK

/-- **At a rewritten block's end, the output steps wherever the input
does**: wherever its comparison does not evaluate, and wherever the
input's branch on the assigned temporary steps. -/
theorem CbOk.stutter_fwd {E : C.EnvSpec} {log : List C.Event} {a : Act} {ρ : Temps} {w : Bits} {s : Bool}
    {y : Temp .cint} {op : Cmp} {c₁ c₂ : Expr (.int w s)} {tE fE : Edge} {stk' stk : List Frame} {m : C.Mem}
    (hA : Agree En a ρ)
    (hC : CRel En a.unit a.fn [] (.branch (.cmp op c₁ c₂) tE fE) [.op (.set y (.cmp op c₁ c₂))] (.branch (.temp y) tE fE))
    (hen : En a.unit a.fn = true) (hc : useCount a.fn ⟨.cint, y⟩ = 1) :
    ((Expr.cmp op c₁ c₂).eval (a.ctx gs) a.temps = none →
        ∃ l t', Step instrSem gs' E log (.run [] (.branch (.cmp op c₁ c₂) tE fE) (tAct En a ρ) stk' m) l t') ∧
      ∀ v, (Expr.cmp op c₁ c₂).eval (a.ctx gs) a.temps = some v → ∀ l s',
        Step instrSem gs E log (.run [] (.branch (.temp y) tE fE) { a with temps := a.temps.set ⟨.cint, y⟩ v } stk m) l s' →
        ∃ l t', Step instrSem gs' E log (.run [] (.branch (.cmp op c₁ c₂) tE fE) (tAct En a ρ) stk' m) l t' := by
  have hu := hC.read_term hA
  have hcv : ∀ y' ∈ exprVars (Expr.cmp op c₁ c₂), ρ y' = a.temps y' := fun y' hy => hu y' (by simp_all [Term.uses])
  have hev := hK.evalE (Expr.cmp op c₁ c₂) hcv
  have hdead := hC.dead hen hc
  have hedge₁ : ∀ v (b : Bool), ∀ y' ∈ (if b then tE else fE).uses,
      ρ y' = ({ a with temps := a.temps.set ⟨.cint, y⟩ v } : Act).temps y' :=
    fun v b y' hy => agree_set_dead hA hdead v y' (hC.tgt.read_term (edge_uses_branch (c := Expr.cmp op c₁ c₂) b y' hy))
  refine ⟨fun he => ⟨_, _, .branchUB fun v hv => ?_⟩, fun v he l s' h => ?_⟩
  · change instrSem.eval _ _ _ = _ at hv
    rw [hev] at hv
    have := hv.symm.trans he
    cases this
  · have hv' : instrSem.eval ((tAct En a ρ).ctx gs') (tAct En a ρ).temps (Expr.cmp op c₁ c₂) = some v := by
      rw [hev]; exact he
    have hx : ∀ v', instrSem.eval (({ a with temps := a.temps.set ⟨.cint, y⟩ v } : Act).ctx gs)
        ({ a with temps := a.temps.set ⟨.cint, y⟩ v } : Act).temps (Expr.temp y) = some v' → v' = v := by
      intro v' h; simp only [instrSem, Expr.eval, Temps.set, ite_true, Option.some.injEq] at h; exact h.symm
    cases h with
    | branch hv ht hT =>
      rename_i v₀ bb blk a'
      obtain rfl := hx _ hv
      obtain ⟨a'', hT'⟩ := hK.take_fwd (a := { a with temps := a.temps.set ⟨.cint, y⟩ v₀ }) (ρ := ρ) (hedge₁ v₀ bb) hT
      exact ⟨_, _, .branch hv' ht hT'⟩
    | branchUB hn => exact ⟨_, _, .branchUB fun v₀ hv₀ => by
        rw [hv'] at hv₀; cases hv₀
        exact hn v (by simp [instrSem, Expr.eval, Temps.set])⟩
    | branchEdgeUB hv ht he' =>
      rename_i v₀ bb
      obtain rfl := hx _ hv
      have he'' := (hK.evalArgs (a := { a with temps := a.temps.set ⟨.cint, y⟩ v₀ }) _ (hedge₁ v₀ bb)).trans he'
      exact ⟨_, _, .branchEdgeUB hv' ht he''⟩

end

/-! ## The simulation -/

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (hK : CbOk En gs gs') (E : C.EnvSpec)
include hK

/-- **The simulation of the input units by the output ones**: no escape. -/
def CbOk.sim : MxBSim (Cfg.lts gs' E) (Cfg.lts gs E) where
  R _ t s := SR En t.1 s.1 ∧ t.2 = s.2
  final := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hf
    refine ⟨(s, sl), Star.refl _, ?_⟩
    cases hr with
    | wait hstk =>
      cases hstk with
      | nil => trivial
      | cons _ _ => exact hf.elim
    | halted => trivial
    | _ => exact hf.elim
  ub := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | wrong => exact ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  envBad := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | envWrong => exact ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  trap := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | trapped => exact ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  progress := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, rfl⟩ hnf hnu hne
    by_cases hT : ∃ l t₁, Step instrSem gs' E tl t l t₁
    · obtain ⟨l, t₁, ht⟩ := hT
      exact .inr (.inr (.inr ⟨l, (t₁, tl ++ l.toList), ht, rfl⟩))
    have stuck : ∀ {s₀ : State}, (∀ l s₁, Step instrSem gs E tl s₀ l s₁ → ∃ l t₁, Step instrSem gs' E tl t l t₁) →
        (match s₀ with | .run .. => True | .wait (_ :: _) _ => True | _ => False) →
        (Cfg.lts gs E).Stuck (s₀, tl) := by
      intro s₀ hf hs
      refine ⟨?_, ?_, ?_, ?_, ?_, fun l s' h => hT (hf l s'.1 h.1)⟩ <;>
        (rcases s₀ with _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> simp_all [Cfg.lts, ltsWith])
    cases hr with
    | @run body' term' a ρ stk' body term stk m hA hC hS =>
      cases body with
      | nil =>
        have hc := hC.code
        rw [cbC_nil, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact .inl ⟨_, Star.refl _, stuck (fun l s₁ h => hK.term_fwd hA hC hS h) trivial⟩
      | cons i rest =>
        rcases cbC_cons (En a.unit a.fn) a.fn i rest term with he |
            ⟨y, w, sg, op, c₁, c₂, tE, fE, hen, rfl, rfl, rfl, hc, he⟩
        · have hc := hC.code
          rw [he, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          have hC' : CRel En a.unit a.fn (cbC (En a.unit a.fn) a.fn rest term).1
              (cbC (En a.unit a.fn) a.fn rest term).2 rest term := ⟨rfl, hC.tgt.tail, hC.src.tail⟩
          exact .inl ⟨_, Star.refl _, stuck (fun l s₁ h => hK.inst_fwd hA (hC.read_inst hA) hC' hS h) trivial⟩
        · have hcd := hC.code
          rw [he, Prod.mk.injEq] at hcd
          obtain ⟨rfl, rfl⟩ := hcd
          obtain ⟨h₁, h₂⟩ := hK.stutter_fwd (E := E) (log := tl) (stk' := stk') (stk := stk) (m := m) hA hC hen hc
          cases hev : (Expr.cmp op c₁ c₂).eval (a.ctx gs) a.temps with
          | none => exact absurd (h₁ hev) hT
          | some v =>
            refine .inl ⟨_, Star.single (L := Cfg.lts gs E) (l := none)
              (b := (.run [] (.branch (.temp y) tE fE) { a with temps := a.temps.set ⟨.cint, y⟩ v } stk m, tl))
              ⟨.op rfl rfl (InstrStep.set hev), by simp⟩, ?_⟩
            simpa using stuck (s₀ := .run [] (.branch (.temp y) tE fE) { a with temps := a.temps.set ⟨.cint, y⟩ v } stk m)
              (fun l s₁ h => h₂ v hev l s₁ h) trivial
    | @wait stk' stk m hS =>
      cases hS with
      | nil => exact (hnf trivial).elim
      | cons hf hs' =>
        exact .inl ⟨_, Star.refl _, stuck (fun l s₁ h => hK.wait_fwd (.cons hf hs') h) trivial⟩
    | wrong => exact (hnu trivial).elim
    | envWrong => exact (hne trivial).elim
    | halted => exact (hnf trivial).elim
    | trapped => exact .inr (.inr (.inl trivial))
    | refused => exact .inr (.inl trivial)
  step := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ l ⟨t', tl'⟩ ⟨hr, rfl⟩ ⟨ht, ht2⟩
    obtain ⟨s', hr', hs | ⟨rfl, s₁, hs₁, hs₂⟩⟩ := hK.step_back hr ht
    · refine ⟨0, (s', tl ++ l.toList), ⟨hr', ht2⟩, .inl ?_⟩
      simpa using Plus.step (L := Cfg.lts gs E) (s' := (s', tl ++ l.toList)) ⟨hs, rfl⟩ (Star.refl _)
    · refine ⟨0, (s', tl), ⟨hr', by simpa using ht2⟩, .inl ?_⟩
      have h2 : Star (Cfg.lts gs E) (s₁, tl) [] (s', tl) := by
        simpa using Star.single (L := Cfg.lts gs E) (a := (s₁, tl)) (b := (s', tl)) (l := none) ⟨hs₂, by simp⟩
      simpa using Plus.step (L := Cfg.lts gs E) (l := none) (s' := (s₁, tl)) ⟨hs₁, by simp⟩ h2

/-- **Compare-and-branch refines its input**, from every start, with no
escape: `Opt.Refines MO` for every marking. -/
theorem CbOk.refines (MO : State × List C.Event → Prop) (m₀ : C.Mem) :
    Opt.Refines MO (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  (hK.sim E).refines_all (i := 0) ⟨.wait .nil, rfl⟩ MO

end

/-! ## The pass -/

theorem cmpbr_unit' (g : Cfg.Unit) (b : Bool) :
    (if b then cmpbr.unit g else g) = { g with funcs := g.funcs.map fun f => cbF (b && cbEn f) f } := by
  cases b
  · simp only [Bool.false_and, cbF_false, List.map_id']; rfl
  · simp only [ite_true, Bool.true_and, cmpbr_unit]

/-- **The units after compare-and-branch are their input, rewritten**:
each function of a unit the pass transformed by `cbF (cbEn f)`, of one
it left by the identity. -/
theorem cmpbr_cbOk {gs gs' : List Cfg.Unit} (h : cmpbr.Some gs gs') :
    ∃ En, CbOk En gs gs' := by
  obtain ⟨ap, hap⟩ := some_spec h
  have hap' : ∀ u, gs'[u]? = gs[u]?.map fun (g : Cfg.Unit) => { g with funcs := g.funcs.map fun f => cbF (ap u && cbEn f) f } := by
    intro u; rw [hap u]; congr 1; funext g; exact cmpbr_unit' g (ap u)
  have hhead : gs'.map unitHead = gs.map unitHead := by
    apply List.ext_getElem?
    intro u
    simp only [List.getElem?_map, hap' u, Option.map_map]
    cases gs[u]? with
    | none => rfl
    | some g =>
      simp only [Option.map_some, unitHead, List.map_map, Function.comp_def]
      rfl
  refine ⟨fun u f => ap u && cbEn f, ⟨?_, ?_, ?_⟩⟩
  · rw [← syms_heads gs', hhead, syms_heads]
  · apply List.ext_getElem?
    intro u
    simp only [List.getElem?_map, hap' u, Option.map_map]
    cases gs[u]? with
    | none => rfl
    | some g => rfl
  · intro u sym
    simp only [Cfg.funcIn, hap' u]
    cases gs[u]? with
    | none => rfl
    | some g =>
      simp only [Option.map_some, List.find?_map, Function.comp_def, cbF_name]

end CmpBr

open CmpBr

/-- **Compare-and-branch meets the pass contract.** -/
theorem cmpbr_correct : cmpbr.Correct where
  header g f := by rw [cmpbr_func]; rfl
  pre := cmpbr_pre
  refs g k := (cmpbr_refs g k).mp
  imports g k := (cmpbr_foreign g k).mpr
  keepsSsa g _ h := cmpbr_keepsSsa g h
  correct gs gs' E m₀ _ _ hs := by
    obtain ⟨En, hK⟩ := cmpbr_cbOk hs
    exact hK.refines E (ModelOnly gs) m₀

end VerifiedCC.Proof.Opt
