/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Fold
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Proof.Opt.BSim
import VerifiedCC.IR.Cfg.Lts

/-!
# Rewriting expressions in place: a lockstep simulation

docs/design/OPT.md, section 2.3. A pass that rewrites the expressions of
its units' code in place (`Compile.Opt.mapFunc`), keeping each one's
value in every context, refines its input with no escape at all
(`Opt.MxBSim`, so `Opt.Refines MO` for every marking `MO`). The
simulation relates each state of the input to that state with its code
rewritten (`rwState`: the code of its running activation and of each
suspended frame; a terminal state carries none), and the two take the
same steps, with the same events, into states related the same way
(`step_back`, `step_fwd`).

The rewriter is chosen per function (`Rw`: by the unit's index and the
input's function), so that the units a pass leaves alone (mixed levels)
and the functions it does not change are rewritten by the identity.
`RwOk K gs gs'` states what the semantics reads of the units: the
rewriter keeps every expression's value, the output has the input's
symbols and declarations, and each function found by symbol in a unit
(`funcIn`) is the input's found there, rewritten. A pass that rewrites
every function of the units it transforms (`fold_unit`) meets it.

The code a state carries is that of its running activation (the rest
of a block, and its function) and of each suspended frame; every step
reads expressions only through their values
(`Expr.eval`), instructions only through their steps (`InstrStep`, or
`VolInstrStep` for a volatile access, with its event; both evaluate
their operands: `exec_map`, `vexec_map`), and a function only through its header and
its blocks, so the rewritten code steps exactly as its input does.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt VerifiedCC.Sem

/-- A rewriter of the expressions of each function: by the index of its
unit and the input's function. -/
abbrev Rw := Nat → Func → (t : Sty) → Expr t → Expr t

/-! ## The states of the output -/

section
variable (K : Rw)

/-- An activation of the output: its function rewritten. -/
def rwAct (a : Act) : Act := { a with fn := mapFunc (K a.unit a.fn) a.fn }

/-- A suspended frame of the output: its code rewritten as its function's. -/
def rwFrame : Frame → Frame
  | .internal dst body term a =>
    .internal dst (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (rwAct K a)
  | .pending f args hist rt dst body term a =>
    .pending f args hist rt dst (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (rwAct K a)

/-- **A state of the output**: the input's, with its code rewritten. -/
def rwState : State → State
  | .run body term a stk m =>
    .run (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (rwAct K a) (stk.map (rwFrame K)) m
  | .wait stk m => .wait (stk.map (rwFrame K)) m
  | .wrong => .wrong
  | .envWrong => .envWrong
  | .halted => .halted
  | .trapped => .trapped
  | .refused => .refused

end

/-- **What the semantics reads of the output units is the input's
rewritten by `K`**, which keeps every expression's value: the symbols,
the declarations, and each function found by symbol. -/
structure RwOk (K : Rw) (gs gs' : List Cfg.Unit) : Prop where
  eval : ∀ u f (X : Cfg.Ctx) ρ t (e : Expr t), (K u f t e).eval X ρ = e.eval X ρ
  syms : Cfg.syms gs' = Cfg.syms gs
  decls : gs'.map (·.decls) = gs.map (·.decls)
  funcIn : ∀ u sym, Cfg.funcIn gs' u sym = (Cfg.funcIn gs u sym).map fun fn => mapFunc (K u fn) fn

/-! ## Expressions, instructions and functions -/

section
variable {k : (t : Sty) → Expr t → Expr t} (hk : ∀ (X : Cfg.Ctx) ρ t (e : Expr t), (k t e).eval X ρ = e.eval X ρ)
include hk

theorem evalList_map (X : Cfg.Ctx) (ρ : Temps) (args : List AExpr) :
    evalList instrSem X ρ (mapArgs k args) = evalList instrSem X ρ args := by
  unfold evalList mapArgs
  induction args with
  | nil => rfl
  | cons a args ih =>
    simp only [List.map_cons, List.mapM_cons, ih]
    simp only [instrSem, hk]

theorem calleeVal_map (X : Cfg.Ctx) (ρ : Temps) (f : Callee) :
    calleeVal instrSem X ρ (mapCallee k f) = calleeVal instrSem X ρ f := by
  cases f with
  | direct => rfl
  | indirect p => exact hk X ρ _ p

theorem exec_map (X : Cfg.Ctx) (ρ : Temps) (m : C.Mem) (i : Instr) (ρ' : Temps) (m' : C.Mem) :
    InstrStep X ρ (mapInstr k i) m ρ' m' ↔ InstrStep X ρ i m ρ' m' := by
  cases i <;> simp only [mapInstr] <;> constructor <;> intro h <;> cases h <;>
    first
      | (apply InstrStep.set <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.load <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.store <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.init <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrAdd <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrEq <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrRel <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrDiff <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrToInt <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.intToPtr <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrTruth <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.copy <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.copyZero <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.farith <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.fconv <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrAddDyn <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.ptrDiffDyn <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.aload <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.astore <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.armw <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | exact InstrStep.afence
      | (apply InstrStep.vaStart <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.vaEnd <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.vaCopy <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.vaArgReg <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.vaArgOvf <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.vaArgSse <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.vaArgSseOvf <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.bfload <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.bfstore <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply InstrStep.bfinit <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))

theorem vexec_map (X : Cfg.Ctx) (ρ : Temps) (m : C.Mem) (i : Instr) (ev : C.Event) (ρ' : Temps) (m' : C.Mem) :
    VolInstrStep X ρ (mapInstr k i) m ev ρ' m' ↔ VolInstrStep X ρ i m ev ρ' m' := by
  cases i <;> simp only [mapInstr] <;> constructor <;> intro h <;> cases h <;>
    first
      | (apply VolInstrStep.load <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply VolInstrStep.store <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))

theorem avexec_map (X : Cfg.Ctx) (ρ : Temps) (m : C.Mem) (i : Instr) (ev : C.Event) (ρ' : Temps) (m' : C.Mem) :
    AtomVolInstrStep X ρ (mapInstr k i) m ev ρ' m' ↔ AtomVolInstrStep X ρ i m ev ρ' m' := by
  cases i <;> simp only [mapInstr] <;> constructor <;> intro h <;> cases h <;>
    first
      | (apply AtomVolInstrStep.load <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply AtomVolInstrStep.store <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))
      | (apply AtomVolInstrStep.rmw <;> first | assumption | (rw [hk]; assumption) | (rw [← hk]; assumption))

end

theorem isCall_map (k : (t : Sty) → Expr t → Expr t) (i : Instr) : isCall (mapInstr k i) = isCall i := by
  cases i <;> rfl

theorem isVol_map (k : (t : Sty) → Expr t → Expr t) (i : Instr) : isVol (mapInstr k i) = isVol i := by
  cases i <;> rfl

theorem isAtomic_map (k : (t : Sty) → Expr t → Expr t) (i : Instr) : (mapInstr k i).isAtomic = i.isAtomic := by
  cases i <;> rfl

theorem atomVolEv_map (k : (t : Sty) → Expr t → Expr t) (i : Instr) (ev : C.Event) :
    AtomVolEv (mapInstr k i) ev ↔ AtomVolEv i ev := by
  cases i <;> simp only [mapInstr] <;> first | rfl | (cases ev <;> first | rfl | (rename_i b _ v; cases b <;> cases v <;> rfl) | (rename_i _ v w; cases v <;> cases w <;> rfl))

theorem isVaArg_map (k : (t : Sty) → Expr t → Expr t) (i : Instr) : (mapInstr k i).isVaArg = i.isVaArg := by
  cases i <;> rfl

theorem volEv_map (k : (t : Sty) → Expr t → Expr t) (i : Instr) (ev : C.Event) :
    VolEv (mapInstr k i) ev ↔ VolEv i ev := by
  cases i <;> simp only [mapInstr] <;> first | rfl |
    (cases ev <;> first | exact Iff.rfl | (rename_i d _ v; cases d <;> cases v <;> exact Iff.rfl))

theorem block_map (k : (t : Sty) → Expr t → Expr t) (f : Func) (l : Label) :
    (mapFunc k f).block l = (f.block l).map (mapBlock k) := by
  simp only [Func.block, mapFunc]
  induction f.blocks with
  | nil => rfl
  | cons lb bs ih =>
    obtain ⟨l', b⟩ := lb
    by_cases h : l = l'
    · subst h; simp [List.lookup]
    · have : (l == l') = false := beq_false_of_ne h
      simp [List.lookup, this, ih]

theorem mapArgs_fst (k : (t : Sty) → Expr t → Expr t) (args : List AExpr) :
    (mapArgs k args).map (·.1) = args.map (·.1) := by
  simp [mapArgs]

@[simp] theorem mapEdge_target (k : (t : Sty) → Expr t → Expr t) (e : Edge) : (mapEdge k e).target = e.target := rfl

theorem allocSlots_map (k : (t : Sty) → Expr t → Expr t) {f : Func} {u σ m ss σ' m' bs} :
    AllocSlots (mapFunc k f) u σ m ss σ' m' bs ↔ AllocSlots f u σ m ss σ' m' bs := by
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ ih

theorem bindParams_map (k : (t : Sty) → Expr t → Expr t) {f : Func} {u σ m ps vs σ' m' bs} :
    BindParams (mapFunc k f) u σ m ps vs σ' m' bs ↔ BindParams f u σ m ps vs σ' m' bs := by
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons h₁ h₂ h₃ _ ih => exact .cons h₁ h₂ h₃ ih

@[simp] theorem mapFunc_params (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).params = f.params := rfl
@[simp] theorem mapFunc_va (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).va = f.va := rfl
@[simp] theorem mapFunc_resParam (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).resParam = f.resParam := rfl
@[simp] theorem mapFunc_resBytes (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).resBytes = f.resBytes := rfl
@[simp] theorem mapFunc_sig (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).sig = f.sig := rfl
@[simp] theorem mapFunc_slots (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).slots = f.slots := rfl

@[simp] theorem mapFunc_tables (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).tables = f.tables := rfl
@[simp] theorem mapFunc_dyns (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).dyns = f.dyns := rfl
@[simp] theorem mapFunc_entry (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).entry = f.entry := rfl
@[simp] theorem mapFunc_name (k : (t : Sty) → Expr t → Expr t) (f : Func) : (mapFunc k f).name = f.name := rfl
@[simp] theorem mapFunc_abiParams (k : (t : Sty) → Expr t → Expr t) (f : Func) :
    (mapFunc k f).abiParams = f.abiParams := rfl
@[simp] theorem mapBlock_params (k : (t : Sty) → Expr t → Expr t) (b : Block) : (mapBlock k b).params = b.params := rfl

/-! ## The shape of the rewritten code

A rewrite keeps the type of each expression it rewrites, and every
instruction and terminator constructor (so `isCall` and every call's
signature and argument types), label, block parameter, edge target, slot
operand of `alloc` and `free`, and header, so it keeps `Cfg.Ok`, the
block parameters' distinctness, the typing of calls and returns, and the
slot discipline; and it keeps the references when the rewriter keeps
each expression's (`funcRefs_map`). -/

section
variable (k : (t : Sty) → Expr t → Expr t)

theorem mapFunc_blocks_fst (f : Func) : (mapFunc k f).blocks.map (·.1) = f.blocks.map (·.1) := by
  simp [mapFunc, List.map_map, Function.comp_def]

theorem mem_mapFunc_blocks {f : Func} {l : Label} {blk' : Block} :
    (l, blk') ∈ (mapFunc k f).blocks ↔ ∃ blk, (l, blk) ∈ f.blocks ∧ blk' = mapBlock k blk := by
  simp only [mapFunc, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨l', b⟩, h, rfl, rfl⟩; exact ⟨b, h, rfl⟩
  · rintro ⟨b, h, rfl⟩; exact ⟨(l, b), h, rfl, rfl⟩

theorem mapTerm_edges (t : Term) : (mapTerm k t).edges = t.edges.map (mapEdge k) := by
  cases t <;> rfl

theorem edgeOk_map {f : Func} {e : Edge} : EdgeOk (mapFunc k f) (mapEdge k e) ↔ EdgeOk f e := by
  unfold EdgeOk
  rw [show (mapEdge k e).target = e.target from rfl, block_map, show (mapEdge k e).args = mapArgs k e.args from rfl,
    mapArgs_fst]
  constructor
  · rintro ⟨blk', hb, hp⟩
    obtain ⟨blk, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨blk, hb', hp⟩
  · rintro ⟨blk, hb, hp⟩
    exact ⟨mapBlock k blk, by rw [hb]; rfl, hp⟩

theorem mapInst_slots (i : Inst) : (mapInst k i).slots = i.slots := by
  cases i <;> rfl

theorem mapInst_allocSlots (i : Inst) : (mapInst k i).allocSlots = i.allocSlots := by
  cases i <;> rfl

theorem mapInst_dynSlots (i : Inst) : (mapInst k i).dynSlots = i.dynSlots := by
  cases i <;> rfl

theorem mapTerm_first (t : Term) : (mapTerm k t).first = t.first := by
  cases t <;> rfl

theorem funcOk_map {f : Func} (h : FuncOk f) : FuncOk (mapFunc k f) where
  labels := by rw [mapFunc_blocks_fst]; exact h.labels
  entry := by
    obtain ⟨blk, hb, hp⟩ := h.entry
    exact ⟨mapBlock k blk, by rw [mapFunc_entry, block_map, hb]; rfl, hp⟩
  edges := by
    intro l blk' hm e he
    obtain ⟨blk, hm', rfl⟩ := (mem_mapFunc_blocks k).mp hm
    simp only [mapBlock, mapTerm_edges, List.mem_map] at he
    obtain ⟨e, he', rfl⟩ := he
    exact (edgeOk_map k).mpr (h.edges l blk hm' e he')
  slotIds := h.slotIds
  dynIds := h.dynIds
  disjoint := h.disjoint
  slots := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := (mem_mapFunc_blocks k).mp hm
    simp only [mapBlock, List.mem_map] at hi
    obtain ⟨i, hi', rfl⟩ := hi
    rw [mapInst_slots] at hs
    exact h.slots l blk hm' i hi' s hs
  allocs := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := (mem_mapFunc_blocks k).mp hm
    simp only [mapBlock, List.mem_map] at hi
    obtain ⟨i, hi', rfl⟩ := hi
    rw [mapInst_allocSlots] at hs
    exact h.allocs l blk hm' i hi' s hs
  dynAllocs := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := (mem_mapFunc_blocks k).mp hm
    simp only [mapBlock, List.mem_map] at hi
    obtain ⟨i, hi', rfl⟩ := hi
    rw [mapInst_dynSlots] at hs
    exact h.dynAllocs l blk hm' i hi' s hs
  firsts := by
    intro l blk' hm s hs
    obtain ⟨blk, hm', rfl⟩ := (mem_mapFunc_blocks k).mp hm
    simp only [mapBlock, mapTerm_first] at hs
    exact h.firsts l blk hm' s hs
  params := h.params
  paramsNodup := h.paramsNodup
  sig := h.sig
  resVa := h.resVa

theorem callTyped_map (i : Inst) : Bridge.CallTyped (mapInst k i) ↔ Bridge.CallTyped i := by
  cases i with
  | op i => cases i <;> simp [mapInst, mapInstr, Bridge.CallTyped, mapArgs_fst]
  | alloc | free | dynAlloc | alloca | callMem | endFull => exact Iff.rfl

theorem retTyped_map (f : Func) (t : Term) : Bridge.RetTyped (mapFunc k f) (mapTerm k t) ↔ Bridge.RetTyped f t := by
  rcases t with _ | _ | ⟨v, _⟩ | _
  · exact Iff.rfl
  · exact Iff.rfl
  · cases v <;> exact Iff.rfl
  · exact Iff.rfl

theorem tailOk_map (A : Label → List SlotId) (t : Term) :
    ∀ (D : List SlotId) (body : List Inst), tailOk A D (body.map (mapInst k)) (mapTerm k t) = tailOk A D body t
  | D, [] => by
    simp only [List.map_nil, tailOk, mapTerm_edges, List.all_map, Function.comp_def]
    rfl
  | D, .op _ :: body => by simp only [List.map_cons, mapInst, tailOk]; exact tailOk_map A t D body
  | D, .alloc _ :: body => by simp only [List.map_cons, mapInst, tailOk, tailOk_map A t _ body]
  | D, .free _ :: body => by simp only [List.map_cons, mapInst, tailOk]; exact tailOk_map A t _ body
  | D, .dynAlloc .. :: body | D, .alloca .. :: body => by
    simp only [List.map_cons, mapInst, tailOk]; exact tailOk_map A t D body
  | D, .callMem .. :: body | D, .endFull :: body => by
    simp only [List.map_cons, mapInst, tailOk]; exact tailOk_map A t D body

theorem slotFuncOk_map (f : Func) (A : Label → List SlotId) : Compile.Opt.funcOk (mapFunc k f) A = Compile.Opt.funcOk f A := by
  simp only [Compile.Opt.funcOk, mapFunc, List.all_map, Function.comp_def, mapBlock, tailOk_map]
  rfl

theorem funcDisc_map {f : Func} (h : FuncDisc f) : FuncDisc (mapFunc k f) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, by rw [slotFuncOk_map]; exact hA⟩

variable {k}

theorem instRefs_map (hk : ∀ fn t (e : Expr t), exprRefs fn (k t e) = exprRefs fn e) (fn : SymRef) (i : Inst) :
    instRefs fn (mapInst k i) = instRefs fn i := by
  cases i with
  | op i =>
    cases i with
    | call dst f sig args =>
      cases f <;> simp [mapInst, mapInstr, mapCallee, mapArgs, instRefs, instrRefs, hk, List.flatMap_map]
    | _ => simp [mapInst, mapInstr, instRefs, instrRefs, hk]
  | alloc => rfl
  | free => rfl
  | dynAlloc | alloca => simp [mapInst, instRefs, hk, List.flatMap_map]
  | callMem | endFull => rfl

theorem termRefs_map (hk : ∀ fn t (e : Expr t), exprRefs fn (k t e) = exprRefs fn e) (fn : SymRef) (t : Term) :
    termRefs fn (mapTerm k t) = termRefs fn t := by
  rcases t with _ | _ | v | _
  · simp [mapTerm, mapEdge, mapArgs, termRefs, edgeRefs, hk, List.flatMap_map]
  · simp [mapTerm, mapEdge, mapArgs, termRefs, edgeRefs, hk, List.flatMap_map]
  · cases v <;> simp [mapTerm, termRefs, hk]
  · rfl

/-- **A rewrite keeps a function's references** when it keeps each
expression's. -/
theorem funcRefs_map (hk : ∀ fn t (e : Expr t), exprRefs fn (k t e) = exprRefs fn e) (f : Func) :
    funcRefs (mapFunc k f) = funcRefs f := by
  simp only [funcRefs, mapFunc, List.flatMap_map, mapBlock, instRefs_map hk, termRefs_map hk]

end

/-! ## The units -/

section
variable {K : Rw} {gs gs' : List Cfg.Unit} (hK : RwOk K gs gs')
include hK

theorem RwOk.ctx (a : Act) : (rwAct K a).ctx gs' = a.ctx gs := by
  have : resolve gs' = resolve gs := by funext u r; simp only [resolve, hK.syms]
  simp only [Act.ctx, rwAct, this]

theorem RwOk.callInTarget {m : C.Mem} {fa u : Nat} {fn' : Func} :
    CallInTarget gs' m fa u fn' ↔ ∃ fn, CallInTarget gs m fa u fn ∧ fn' = mapFunc (K u fn) fn := by
  simp only [CallInTarget, hK.funcIn]
  constructor
  · rintro ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨fn, hf, rfl⟩ := Option.map_eq_some_iff.mp h6
    exact ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, hf, h7⟩, rfl⟩
  · rintro ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    exact ⟨b, blk, f, h1, h2, h3, h4, h5, by rw [h6]; rfl, h7⟩

theorem RwOk.callInShape {m : C.Mem} {fa : Nat} {args : List C.AbiVal} :
    CallInShape gs' m fa args ↔ CallInShape gs m fa args := by
  simp only [CallInShape, hK.callInTarget]
  constructor
  · rintro (h | ⟨u, _, ⟨fn, ht, rfl⟩, hs⟩)
    · exact .inl fun ⟨u, fn, ht⟩ => h ⟨u, _, fn, ht, rfl⟩
    · exact .inr ⟨u, fn, ht, hs⟩
  · rintro (h | ⟨u, fn, ht, hs⟩)
    · exact .inl fun ⟨u, _, fn, ht, _⟩ => h ⟨u, fn, ht⟩
    · exact .inr ⟨u, _, ⟨fn, ht, rfl⟩, hs⟩

end

/-! ## The stacks -/

section
variable (K : Rw)

theorem rwFrame_recordEv : ∀ (stk : List Frame) (ev : C.Event),
    Cfg.recordEv (stk.map (rwFrame K)) ev = (Cfg.recordEv stk ev).map (rwFrame K)
  | [], _ => rfl
  | .internal .. :: stk, ev => by simp only [List.map_cons, rwFrame, Cfg.recordEv, rwFrame_recordEv stk ev]
  | .pending .. :: stk, ev => rfl

theorem rw_contractOK {E : C.EnvSpec} {log : List C.Event} {V : C.Mem} (stk : List Frame) (ev : C.Event) :
    ContractOK E log V (stk.map (rwFrame K)) ev ↔ ContractOK E log V stk ev := by
  cases stk <;> exact Iff.rfl

theorem rw_retShape (stk : List Frame) (r : Option C.AbiVal) :
    RetShape (stk.map (rwFrame K)) r ↔ RetShape stk r := by
  rcases stk with _ | ⟨_ | _, _⟩ <;> rcases r with _ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ <;> exact Iff.rfl

theorem rw_notInternal (stk : List Frame) :
    (∀ dst body term a stk'', stk.map (rwFrame K) ≠ .internal dst body term a :: stk'') ↔
      (∀ dst body term a stk'', stk ≠ .internal dst body term a :: stk'') := by
  rcases stk with _ | ⟨_ | _, _⟩
  · simp
  · exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
  · simp [rwFrame]

theorem rw_notPending (stk : List Frame) :
    (∀ f args hist rt dst body term a stk'', stk.map (rwFrame K) ≠ .pending f args hist rt dst body term a :: stk'') ↔
      (∀ f args hist rt dst body term a stk'', stk ≠ .pending f args hist rt dst body term a :: stk'') := by
  rcases stk with _ | ⟨_ | _, _⟩
  · simp
  · simp [rwFrame]
  · exact ⟨fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim⟩

theorem rwFrame_eq_internal {fr : Frame} {dst body term a} (h : rwFrame K fr = .internal dst body term a) :
    ∃ body₀ term₀ a₀, fr = .internal dst body₀ term₀ a₀ ∧ body = body₀.map (mapInst (K a₀.unit a₀.fn)) ∧
      term = mapTerm (K a₀.unit a₀.fn) term₀ ∧ a = rwAct K a₀ := by
  cases fr with
  | internal dst' body' term' a' =>
    simp only [rwFrame, Frame.internal.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | pending => simp [rwFrame] at h

theorem rwFrame_eq_pending {fr : Frame} {f args hist rt dst body term a}
    (h : rwFrame K fr = .pending f args hist rt dst body term a) :
    ∃ body₀ term₀ a₀, fr = .pending f args hist rt dst body₀ term₀ a₀ ∧ body = body₀.map (mapInst (K a₀.unit a₀.fn)) ∧
      term = mapTerm (K a₀.unit a₀.fn) term₀ ∧ a = rwAct K a₀ := by
  cases fr with
  | pending f' args' hist' rt' dst' body' term' a' =>
    simp only [rwFrame, Frame.pending.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | internal => simp [rwFrame] at h

end


theorem rwAct_setDst (K : Rw) (a : Act) (dst : Option ATemp) (v : C.Val) :
    rwAct K (a.setDst dst v) = (rwAct K a).setDst dst v := by
  cases dst <;> rfl

@[simp] theorem setDst_unit (a : Act) (dst : Option ATemp) (v : C.Val) : (a.setDst dst v).unit = a.unit := by
  cases dst <;> rfl

@[simp] theorem setDst_fn (a : Act) (dst : Option ATemp) (v : C.Val) : (a.setDst dst v).fn = a.fn := by
  cases dst <;> rfl

theorem mapEdge_ite (k : (t : Sty) → Expr t → Expr t) (b : Bool) (t f : Edge) :
    (if b then mapEdge k t else mapEdge k f) = mapEdge k (if b then t else f) := by
  cases b <;> rfl

theorem rw_pendingRet (K : Rw) (stk : List Frame) (P : Option AbiTy → Prop) :
    (∃ f args hist rt dst body term a stk', stk.map (rwFrame K) = .pending f args hist rt dst body term a :: stk' ∧ P rt) ↔
      (∃ f args hist rt dst body term a stk', stk = .pending f args hist rt dst body term a :: stk' ∧ P rt) := by
  rcases stk with _ | ⟨_ | ⟨f, args, hist, rt, dst, body, term, a⟩, stk⟩
  · simp
  · simp [rwFrame]
  · constructor
    · rintro ⟨_, _, _, _, _, _, _, _, _, h, hp⟩
      simp only [List.map_cons, rwFrame, List.cons.injEq, Frame.pending.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, -⟩ := h
      exact ⟨_, _, _, _, _, _, _, _, _, rfl, hp⟩
    · rintro ⟨_, _, _, _, _, _, _, _, _, h, hp⟩
      simp only [List.cons.injEq, Frame.pending.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, -⟩ := h
      exact ⟨_, _, _, _, _, _, _, _, _, rfl, hp⟩

/-! ## The steps -/

section
variable {K : Rw} {gs gs' : List Cfg.Unit} (hK : RwOk K gs gs')
include hK

theorem RwOk.evalE (a : Act) {t : Sty} (e : Expr t) :
    instrSem.eval ((rwAct K a).ctx gs') (rwAct K a).temps (K a.unit a.fn t e) = instrSem.eval (a.ctx gs) a.temps e := by
  rw [hK.ctx]; exact hK.eval _ _ _ _ _ _

theorem RwOk.evalDims (a : Act) (dims : List (Expr .size)) :
    evalDims (instrSem.eval ((rwAct K a).ctx gs') (rwAct K a).temps) (dims.map (K a.unit a.fn _)) =
      evalDims (instrSem.eval (a.ctx gs) a.temps) dims :=
  evalDims_map fun e _ => hK.evalE a e

theorem RwOk.evalArgs (a : Act) (args : List AExpr) :
    evalList instrSem ((rwAct K a).ctx gs') (rwAct K a).temps (mapArgs (K a.unit a.fn) args) =
      evalList instrSem (a.ctx gs) a.temps args := by
  rw [hK.ctx]; exact evalList_map (hK.eval _ _) _ _ _

theorem RwOk.callee (a : Act) (f : Callee) :
    calleeVal instrSem ((rwAct K a).ctx gs') (rwAct K a).temps (mapCallee (K a.unit a.fn) f) =
      calleeVal instrSem (a.ctx gs) a.temps f := by
  rw [hK.ctx]; exact calleeVal_map (hK.eval _ _) _ _ _

theorem RwOk.exec (a : Act) (m : C.Mem) (i : Instr) (ρ' : Temps) (m' : C.Mem) :
    instrSem.exec ((rwAct K a).ctx gs') (rwAct K a).temps m (mapInstr (K a.unit a.fn) i) ρ' m' ↔
      instrSem.exec (a.ctx gs) a.temps m i ρ' m' := by
  rw [hK.ctx]; exact exec_map (hK.eval _ _) _ _ _ _ _ _

theorem RwOk.vexec (a : Act) (m : C.Mem) (i : Instr) (ev : C.Event) (ρ' : Temps) (m' : C.Mem) :
    instrSem.vexec ((rwAct K a).ctx gs') (rwAct K a).temps m (mapInstr (K a.unit a.fn) i) ev ρ' m' ↔
      instrSem.vexec (a.ctx gs) a.temps m i ev ρ' m' := by
  rw [hK.ctx]; exact vexec_map (hK.eval _ _) _ _ _ _ _ _ _

theorem RwOk.avexec (a : Act) (m : C.Mem) (i : Instr) (ev : C.Event) (ρ' : Temps) (m' : C.Mem) :
    instrSem.avexec ((rwAct K a).ctx gs') (rwAct K a).temps m (mapInstr (K a.unit a.fn) i) ev ρ' m' ↔
      instrSem.avexec (a.ctx gs) a.temps m i ev ρ' m' := by
  rw [hK.ctx]; exact avexec_map (hK.eval _ _) _ _ _ _ _ _ _

theorem RwOk.retVal (a : Act) (r : Option AExpr) :
    Cfg.retVal instrSem gs' (rwAct K a) (r.map fun x => ⟨x.1, K a.unit a.fn x.1 x.2⟩) = Cfg.retVal instrSem gs a r := by
  cases r with
  | none => rfl
  | some x => exact hK.evalE a x.2

theorem RwOk.take_fwd {a : Act} {e : Edge} {blk : Block} {a' : Act} (h : Take instrSem gs a e blk a') :
    Take instrSem gs' (rwAct K a) (mapEdge (K a.unit a.fn) e) (mapBlock (K a.unit a.fn) blk) (rwAct K a') := by
  obtain ⟨hb, vs, hv, hl, rfl⟩ := h
  refine ⟨?_, vs, ?_, hl, rfl⟩
  · show (mapFunc _ a.fn).block e.target = _
    rw [block_map, hb]; rfl
  · show evalList _ _ _ (mapArgs _ e.args) = _
    rw [hK.evalArgs]; exact hv

theorem RwOk.take_back {a : Act} {e : Edge} {blk' : Block} {a'' : Act}
    (h : Take instrSem gs' (rwAct K a) (mapEdge (K a.unit a.fn) e) blk' a'') :
    ∃ blk a', Take instrSem gs a e blk a' ∧ blk' = mapBlock (K a.unit a.fn) blk ∧ a'' = rwAct K a' := by
  obtain ⟨hb, vs, hv, hl, rfl⟩ := h
  change (mapFunc _ a.fn).block e.target = _ at hb
  rw [block_map] at hb
  obtain ⟨blk, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  change evalList _ _ _ (mapArgs _ e.args) = _ at hv
  rw [hK.evalArgs] at hv
  exact ⟨blk, a.enter blk vs, ⟨hb', vs, hv, hl, rfl⟩, rfl, rfl⟩

theorem RwOk.callStep_fwd {log : List C.Event} {a : Act} {dst f sig args body term stk m l s}
    (h : CallStep instrSem gs log a dst f sig args body term stk m l s) :
    CallStep instrSem gs' log (rwAct K a) dst (mapCallee (K a.unit a.fn) f) sig (mapArgs (K a.unit a.fn) args)
      (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (stk.map (rwFrame K)) m l (rwState K s) := by
  cases h with
  | @internal p vs b blk u sym fn σ m' bs eb va bva m'' hp hv hn hb ha hkd hf hs hi hbp hva he =>
    refine CallStep.internal (u := u) (fn := mapFunc (K u fn) fn) (eb := mapBlock (K u fn) eb)
      (by rw [hK.callee]; exact hp) (by rw [hK.evalArgs]; exact hv) hn hb ha hkd
      (by rw [hK.funcIn, hf]; rfl) hs hi ((bindParams_map _).mpr hbp) hva (by rw [mapFunc_entry, block_map, he]; rfl)
  | external hp hv hn hb ha hkd hsig habi hl hx hrs =>
    refine CallStep.external (by rw [hK.callee]; exact hp) (by rw [hK.evalArgs]; exact hv) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) (by rw [mapArgs_fst]; exact habi) hl hx hrs
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    exact CallStep.placeRefused (by rw [hK.callee]; exact hp) (by rw [hK.evalArgs]; exact hv) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) hsa (by rw [mapArgs_fst]; exact habi) hl hx (by rw [mapArgs_fst]; exact hno)

theorem RwOk.callStep_back {log : List C.Event} {a : Act} {dst f sig args body term stk m l s'}
    (h : CallStep instrSem gs' log (rwAct K a) dst (mapCallee (K a.unit a.fn) f) sig (mapArgs (K a.unit a.fn) args)
      (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (stk.map (rwFrame K)) m l s') :
    ∃ s, CallStep instrSem gs log a dst f sig args body term stk m l s ∧ s' = rwState K s := by
  cases h with
  | internal hp hv hn hb ha hkd hf hs hi hbp hva he =>
    rw [hK.callee] at hp; rw [hK.evalArgs] at hv
    rw [hK.funcIn] at hf
    obtain ⟨fn, hf', rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [mapFunc_entry, block_map] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨_, .internal hp hv hn hb ha hkd hf' hs hi ((bindParams_map _).mp hbp) hva he', rfl⟩
  | external hp hv hn hb ha hkd hsig habi hl hx hrs =>
    rw [hK.callee] at hp; rw [hK.evalArgs] at hv
    rw [hK.decls] at hsig; rw [mapArgs_fst] at habi
    exact ⟨_, .external hp hv hn hb ha hkd hsig habi hl hx hrs, rfl⟩
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [hK.callee] at hp; rw [hK.evalArgs] at hv
    rw [hK.decls] at hsig; rw [mapArgs_fst] at habi hno
    exact ⟨_, .placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno, rfl⟩

theorem RwOk.callStep_iff {log : List C.Event} {a : Act} {dst f sig args body term stk m} :
    (∃ l s', CallStep instrSem gs' log (rwAct K a) dst (mapCallee (K a.unit a.fn) f) sig (mapArgs (K a.unit a.fn) args)
      (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (stk.map (rwFrame K)) m l s') ↔
    ∃ l s, CallStep instrSem gs log a dst f sig args body term stk m l s := by
  constructor
  · rintro ⟨l, s', h⟩
    obtain ⟨s, h, -⟩ := hK.callStep_back h
    exact ⟨l, s, h⟩
  · rintro ⟨l, s, h⟩
    exact ⟨l, _, hK.callStep_fwd h⟩

/-- A call whose result is returned in memory: `mapInst` leaves it as it
is, and it reads the same callee and arguments in the output. -/
theorem RwOk.callMemStep_fwd {log : List C.Event} {a : Act} {dst f sig n al args body term stk m l s}
    (h : CallMemStep instrSem gs log a dst f sig n al args body term stk m l s) :
    CallMemStep instrSem gs' log (rwAct K a) dst f sig n al args
      (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (stk.map (rwFrame K)) m l (rwState K s) := by
  cases h with
  | @internal p vs b blk u sym fn m₀ bt σ m' bs eb hp hv hn hb ha hkd hf hva hs hi hal hc hbp he =>
    refine CallMemStep.internal (u := u) (fn := mapFunc (K u fn) fn) (eb := mapBlock (K u fn) eb)
      (by rw [hK.ctx]; exact hp) (by rw [hK.ctx]; exact hv) hn hb ha hkd
      (by rw [hK.funcIn, hf]; rfl) hva hs hi hal hc ((bindParams_map _).mpr hbp) (by rw [mapFunc_entry, block_map, he]; rfl)
  | external hp hv hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    exact CallMemStep.external (by rw [hK.ctx]; exact hp) (by rw [hK.ctx]; exact hv) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) habi hl hx hrs hal hrv hbt
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    exact CallMemStep.placeRefused (by rw [hK.ctx]; exact hp) (by rw [hK.ctx]; exact hv) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) hsa habi hl hx hno
  | placeMemRefused hp hv hn hb ha hkd hsig habi hl hx hrs hal hno =>
    exact CallMemStep.placeMemRefused (by rw [hK.ctx]; exact hp) (by rw [hK.ctx]; exact hv) hn hb ha hkd
      (by rw [hK.decls]; exact hsig) habi hl hx hrs hal hno

theorem RwOk.callMemStep_back {log : List C.Event} {a : Act} {dst f sig n al args body term stk m l s'}
    (h : CallMemStep instrSem gs' log (rwAct K a) dst f sig n al args
      (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (stk.map (rwFrame K)) m l s') :
    ∃ s, CallMemStep instrSem gs log a dst f sig n al args body term stk m l s ∧ s' = rwState K s := by
  cases h with
  | internal hp hv hn hb ha hkd hf hva hs hi hal hc hbp he =>
    rw [hK.ctx] at hp hv
    rw [hK.funcIn] at hf
    obtain ⟨fn, hf', rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [mapFunc_entry, block_map] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨_, .internal hp hv hn hb ha hkd hf' hva hs hi hal hc ((bindParams_map _).mp hbp) he', rfl⟩
  | external hp hv hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    rw [hK.ctx] at hp hv
    rw [hK.decls] at hsig
    exact ⟨_, .external hp hv hn hb ha hkd hsig habi hl hx hrs hal hrv hbt, rfl⟩
  | placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [hK.ctx] at hp hv
    rw [hK.decls] at hsig
    exact ⟨_, .placeRefused hp hv hn hb ha hkd hsig hsa habi hl hx hno, rfl⟩
  | placeMemRefused hp hv hn hb ha hkd hsig habi hl hx hrs hal hno =>
    rw [hK.ctx] at hp hv
    rw [hK.decls] at hsig
    exact ⟨_, .placeMemRefused hp hv hn hb ha hkd hsig habi hl hx hrs hal hno, rfl⟩

theorem RwOk.callMemStep_iff {log : List C.Event} {a : Act} {dst f sig n al args body term stk m} :
    (∃ l s', CallMemStep instrSem gs' log (rwAct K a) dst f sig n al args
      (body.map (mapInst (K a.unit a.fn))) (mapTerm (K a.unit a.fn) term) (stk.map (rwFrame K)) m l s') ↔
    ∃ l s, CallMemStep instrSem gs log a dst f sig n al args body term stk m l s := by
  constructor
  · rintro ⟨l, s', h⟩
    obtain ⟨s, h, -⟩ := hK.callMemStep_back h
    exact ⟨l, s, h⟩
  · rintro ⟨l, s, h⟩
    exact ⟨l, _, hK.callMemStep_fwd h⟩

theorem RwOk.envViolation {E : C.EnvSpec} {log : List C.Event} {stk : List Frame} {m : C.Mem} {ev : C.Event} :
    EnvViolation gs' E log (stk.map (rwFrame K)) m ev ↔ EnvViolation gs E log stk m ev := by
  cases ev with
  | extRet r ops => simp only [EnvViolation, rw_retShape, rw_notPending, rw_contractOK, rw_pendingRet]
  | callIn f args ops lo w =>
    have hA : ∀ m₁, (¬ ∃ u fn', CallInTarget gs' m₁ f u fn') ↔ ¬ ∃ u fn, CallInTarget gs m₁ f u fn := by
      intro m₁
      simp only [hK.callInTarget]
      exact ⟨fun h ⟨u, fn, ht⟩ => h ⟨u, _, fn, ht, rfl⟩, fun h ⟨u, _, fn, ht, _⟩ => h ⟨u, fn, ht⟩⟩
    have hB : ∀ m₁, (∃ u fn', CallInTarget gs' m₁ f u fn' ∧ ¬ ∃ m₂ vs, OfAbiList m₁ fn'.abiParams args m₂ vs) ↔
        ∃ u fn, CallInTarget gs m₁ f u fn ∧ ¬ ∃ m₂ vs, OfAbiList m₁ fn.abiParams args m₂ vs := by
      intro m₁
      simp only [hK.callInTarget]
      constructor
      · rintro ⟨u, _, ⟨fn, ht, rfl⟩, hn⟩
        exact ⟨u, fn, ht, hn⟩
      · rintro ⟨u, fn, ht, hn⟩
        exact ⟨u, _, ⟨fn, ht, rfl⟩, hn⟩
    simp only [EnvViolation, hK.callInShape, rw_contractOK, hA, hB]
  | exit s ops => simp only [EnvViolation, rw_contractOK]
  | abort ops => simp only [EnvViolation, rw_contractOK]
  | envStep ops => simp only [EnvViolation, rw_notPending, rw_contractOK]
  | _ => exact Iff.rfl

/-- **Every step of the input is a step of the output**, between the
rewritten states. -/
theorem RwOk.step_fwd {E : C.EnvSpec} {log : List C.Event} {s : State} {l : Option C.Event} {s' : State}
    (h : Step instrSem gs E log s l s') : Step instrSem gs' E log (rwState K s) l (rwState K s') := by
  cases h with
  | op hc hv he =>
    exact .op (by rwa [isCall_map]) (by rwa [isVol_map]) ((hK.exec _ _ _ _ _).mpr he)
  | opUB hc hv hn ha =>
    exact .opUB (by rwa [isCall_map]) (by rwa [isVol_map]) (fun ⟨ρ', m', he⟩ => hn ⟨ρ', m', (hK.exec _ _ _ _ _).mp he⟩)
      (fun ⟨ev, ρ', m', he, hx⟩ => ha ⟨ev, ρ', m', (atomVolEv_map _ _ _).mp he, (hK.avexec _ _ _ _ _ _).mp hx⟩)
  | vaArgPlacedUB hva hrm hn =>
    exact .vaArgPlacedUB (by rwa [isVaArg_map]) hrm fun ⟨ρ', m', he⟩ => hn ⟨ρ', m', (hK.exec _ _ _ _ _).mp he⟩
  | vol hv he hx =>
    show Step _ _ _ _ _ _ (.run _ _ _ (List.map _ _) _)
    rw [← rwFrame_recordEv]
    exact .vol (by rwa [isVol_map]) ((volEv_map _ _ _).mpr he) ((hK.vexec _ _ _ _ _ _).mpr hx)
  | atomVol hv he hx =>
    show Step _ _ _ _ _ _ (.run _ _ _ (List.map _ _) _)
    rw [← rwFrame_recordEv]
    exact .atomVol (by rwa [isAtomic_map]) ((atomVolEv_map _ _ _).mpr he) ((hK.avexec _ _ _ _ _ _).mpr hx)
  | volUB hv hn =>
    exact .volUB (by rwa [isVol_map]) fun ⟨ev, ρ', m', he, hx⟩ =>
      hn ⟨ev, ρ', m', (volEv_map _ _ _).mp he, (hK.vexec _ _ _ _ _ _).mp hx⟩
  | call hc => exact .call (hK.callStep_fwd hc)
  | callUB hn => exact .callUB fun ⟨l, s, hc⟩ => hn ((hK.callStep_iff).mp ⟨l, s, hc⟩)
  | callMem hc => exact .callMem (hK.callMemStep_fwd hc)
  | callMemUB hn => exact .callMemUB fun ⟨l, s, hc⟩ => hn ((hK.callMemStep_iff).mp ⟨l, s, hc⟩)
  | endFull => exact .endFull
  | alloc hA => exact .alloc ((allocSlots_map _).mpr hA)
  | allocUB hs hn => exact .allocUB hs fun ⟨σ, m', bs, hA⟩ => hn ⟨σ, m', bs, (allocSlots_map _).mp hA⟩
  | free => exact .free
  | dynAlloc h1 h2 h3 h4 h5 => exact .dynAlloc (by rw [hK.evalE]; exact h1) h2 (by rw [hK.evalDims]; exact h3) h4 h5
  | dynAllocUB h1 h2 => exact .dynAllocUB h1 (by rw [hK.evalE, hK.evalDims]; exact h2)
  | alloca h1 h2 => exact .alloca (by rw [hK.evalE]; exact h1) h2
  | allocaUB h1 => exact .allocaUB (by rw [hK.evalE]; exact h1)
  | jump ht =>
    obtain ⟨hb, vs, hv, hl, rfl⟩ := ht
    exact .jump (hK.take_fwd ⟨hb, vs, hv, hl, rfl⟩)
  | @branch w s c t f a stk m v b blk a' hv ht hT =>
    obtain ⟨hb, vs, hvs, hl, rfl⟩ := hT
    have hT' := hK.take_fwd (a := a) (e := if b then t else f) ⟨hb, vs, hvs, hl, rfl⟩
    rw [← mapEdge_ite] at hT'
    exact .branch (c := K a.unit a.fn _ c) (by rw [hK.evalE]; exact hv) ht hT'
  | branchUB hn => exact .branchUB fun v hv => hn v (by rw [hK.evalE] at hv; exact hv)
  | edgeUB he => exact .edgeUB (by show evalList _ _ _ (mapArgs _ _) = _; rw [hK.evalArgs]; exact he)
  | branchEdgeUB hv ht he =>
    refine .branchEdgeUB (by rw [hK.evalE]; exact hv) ht ?_
    rw [mapEdge_ite]; show evalList _ _ _ (mapArgs _ _) = _; rw [hK.evalArgs]; exact he
  | @retInternal r first a dst body term a' stk m v hv hi =>
    cases dst <;> exact .retInternal (by rw [hK.retVal]; exact hv) hi
  | retIndetUB hv hi => exact .retIndetUB (by rw [hK.retVal]; exact hv) hi
  | retOut hn hv ha hx hrs hs =>
    show Step _ _ _ _ _ _ (.wait (List.map _ _) _)
    rw [← rwFrame_recordEv]
    exact .retOut ((rw_notInternal K _).mpr hn) (by rw [hK.retVal]; exact hv) ha hx hrs hs
  | retOutRefused hn hv ha hx hno =>
    exact .retOutRefused ((rw_notInternal K _).mpr hn) (by rw [hK.retVal]; exact hv) ha hx hno
  | retOutUB hn hv ha => exact .retOutUB ((rw_notInternal K _).mpr hn) (by rw [hK.retVal]; exact hv) ha
  | retUB hv => exact .retUB (by rw [hK.retVal]; exact hv)
  | trap => exact .trap
  | @extRet f args hist rt dst body term a stk m r ops m₁ m₂ v hops habi hbr =>
    cases dst <;> exact .extRet hops habi hbr
  | @callIn stk m f args ops lo w u fn m₁ m₂ vs σ m₃ bs eb hc ht hops hof hbp he hmt =>
    show Step _ _ _ _ _ _ (.run _ _ _ (List.map _ _) _)
    rw [← rwFrame_recordEv]
    exact .callIn (u := u) (fn := mapFunc (K u fn) fn) (eb := mapBlock (K u fn) eb) ((rw_contractOK K _ _).mpr hc)
      (hK.callInTarget.mpr ⟨fn, ht, rfl⟩) hops hof ((bindParams_map _).mpr hbp) (by rw [mapFunc_entry, block_map, he]; rfl) hmt
  | @callInUB stk m f args ops lo w u fn m₁ m₂ vs hc ht hops hof hn hmt =>
    exact .callInUB (u := u) (fn := mapFunc (K u fn) fn) ((rw_contractOK K _ _).mpr hc)
      (hK.callInTarget.mpr ⟨fn, ht, rfl⟩) hops hof (fun ⟨σ, m₃, bs, hbp⟩ => hn ⟨σ, m₃, bs, (bindParams_map _).mp hbp⟩) hmt
  | exit hc hops => exact .exit ((rw_contractOK K _ _).mpr hc) hops
  | abort hc hops => exact .abort ((rw_contractOK K _ _).mpr hc) hops
  | envIdle => exact .envIdle
  | envStep hops => exact .envStep hops
  | envBad hv => exact .envBad (hK.envViolation.mpr hv)

/-- **Every step of the output is a step of the input**, between the
rewritten states. -/
theorem RwOk.step_back {E : C.EnvSpec} {log : List C.Event} {s : State} {l : Option C.Event} {t : State}
    (h : Step instrSem gs' E log (rwState K s) l t) : ∃ s', Step instrSem gs E log s l s' ∧ t = rwState K s' := by
  cases s with
  | run body term a stk m =>
    cases body with
    | nil =>
      cases term with
      | jump e =>
        simp only [rwState, List.map_nil, mapTerm] at h
        cases h with
        | jump ht =>
          obtain ⟨blk, a', ht', rfl, rfl⟩ := hK.take_back ht
          obtain ⟨hb, vs, hv, hl, rfl⟩ := ht'
          exact ⟨_, .jump ⟨hb, vs, hv, hl, rfl⟩, rfl⟩
        | edgeUB he =>
          change evalList _ _ _ (mapArgs _ _) = _ at he
          rw [hK.evalArgs] at he
          exact ⟨_, .edgeUB he, rfl⟩
      | branch c tE fE =>
        simp only [rwState, List.map_nil, mapTerm] at h
        cases h with
        | branch hv ht hT =>
          rw [hK.evalE] at hv
          rw [mapEdge_ite] at hT
          obtain ⟨blk, a', hT', rfl, rfl⟩ := hK.take_back hT
          obtain ⟨hb, vs, hvs, hl, rfl⟩ := hT'
          exact ⟨_, .branch hv ht ⟨hb, vs, hvs, hl, rfl⟩, rfl⟩
        | branchUB hn => exact ⟨_, .branchUB fun v hv => hn v (by rw [hK.evalE]; exact hv), rfl⟩
        | branchEdgeUB hv ht he =>
          rw [hK.evalE] at hv
          rw [mapEdge_ite] at he
          change evalList _ _ _ (mapArgs _ _) = _ at he
          rw [hK.evalArgs] at he
          exact ⟨_, .branchEdgeUB hv ht he, rfl⟩
      | ret r first =>
        simp only [rwState, List.map_nil, mapTerm] at h
        generalize hS : List.map (rwFrame K) stk = S at h
        cases h with
        | @retInternal _ _ _ dst body term a' stk' _ v hv hi =>
          obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
          obtain ⟨body₀, term₀, a₀, rfl, rfl, rfl, rfl⟩ := rwFrame_eq_internal K hfr
          rw [hK.retVal] at hv
          refine ⟨_, .retInternal hv hi, ?_⟩
          cases dst <;> rfl
        | retIndetUB hv hi =>
          obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
          obtain ⟨body₀, term₀, a₀, rfl, rfl, rfl, rfl⟩ := rwFrame_eq_internal K hfr
          rw [hK.retVal] at hv
          exact ⟨_, .retIndetUB hv hi, rfl⟩
        | retOut hn hv ha hx hrs hs =>
          subst hS
          rw [hK.retVal] at hv
          refine ⟨_, .retOut ((rw_notInternal K _).mp hn) hv ha hx hrs hs, ?_⟩
          simp only [rwState, rwFrame_recordEv]
        | retOutRefused hn hv ha hx hno =>
          subst hS
          rw [hK.retVal] at hv
          exact ⟨_, .retOutRefused ((rw_notInternal K _).mp hn) hv ha hx hno, rfl⟩
        | retOutUB hn hv ha =>
          subst hS
          rw [hK.retVal] at hv
          exact ⟨_, .retOutUB ((rw_notInternal K _).mp hn) hv ha, rfl⟩
        | retUB hv =>
          rw [hK.retVal] at hv
          exact ⟨_, .retUB hv, rfl⟩
      | trap =>
        simp only [rwState, List.map_nil, mapTerm] at h
        cases h with
        | trap => exact ⟨_, .trap, rfl⟩
    | cons inst body =>
      cases inst with
      | op i =>
        simp only [rwState, List.map_cons, mapInst] at h
        generalize hi : mapInstr (K a.unit a.fn) i = i' at h
        cases h with
        | op hc hv he =>
          subst hi
          rw [isVol_map] at hv
          rw [isCall_map] at hc
          exact ⟨_, .op hc hv ((hK.exec _ _ _ _ _).mp he), rfl⟩
        | opUB hc hv hn ha =>
          subst hi
          rw [isCall_map] at hc
          rw [isVol_map] at hv
          exact ⟨_, .opUB hc hv (fun ⟨ρ', m', he⟩ => hn ⟨ρ', m', (hK.exec _ _ _ _ _).mpr he⟩)
            (fun ⟨ev, ρ', m', he, hx⟩ => ha ⟨ev, ρ', m', (atomVolEv_map _ _ _).mpr he, (hK.avexec _ _ _ _ _ _).mpr hx⟩), rfl⟩
        | vaArgPlacedUB hva hrm hn =>
          subst hi
          rw [isVaArg_map] at hva
          exact ⟨_, .vaArgPlacedUB hva hrm fun ⟨ρ', m', he⟩ => hn ⟨ρ', m', (hK.exec _ _ _ _ _).mpr he⟩, rfl⟩
        | vol hv he hx =>
          subst hi
          rw [isVol_map] at hv
          refine ⟨_, .vol hv ((volEv_map _ _ _).mp he) ((hK.vexec _ _ _ _ _ _).mp hx), ?_⟩
          simp only [rwState, rwFrame_recordEv]; rfl
        | atomVol hv he hx =>
          subst hi
          rw [isAtomic_map] at hv
          refine ⟨_, .atomVol hv ((atomVolEv_map _ _ _).mp he) ((hK.avexec _ _ _ _ _ _).mp hx), ?_⟩
          simp only [rwState, rwFrame_recordEv]; rfl
        | volUB hv hn =>
          subst hi
          rw [isVol_map] at hv
          exact ⟨_, .volUB hv fun ⟨ev, ρ', m', he, hx⟩ =>
            hn ⟨ev, ρ', m', (volEv_map _ _ _).mpr he, (hK.vexec _ _ _ _ _ _).mpr hx⟩, rfl⟩
        | call hc =>
          cases i <;> simp only [mapInstr, Instr.call.injEq, reduceCtorEq] at hi
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
          obtain ⟨s, hs, rfl⟩ := hK.callStep_back hc
          exact ⟨_, .call hs, rfl⟩
        | callUB hn =>
          cases i <;> simp only [mapInstr, Instr.call.injEq, reduceCtorEq] at hi
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
          exact ⟨_, .callUB fun hc => hn (hK.callStep_iff.mpr hc), rfl⟩
      | alloc ss =>
        simp only [rwState, List.map_cons, mapInst] at h
        cases h with
        | alloc hA => exact ⟨_, .alloc ((allocSlots_map _).mp hA), rfl⟩
        | allocUB hs hn => exact ⟨_, .allocUB hs fun ⟨σ, m', bs, hA⟩ => hn ⟨σ, m', bs, (allocSlots_map _).mpr hA⟩, rfl⟩
      | free ss =>
        simp only [rwState, List.map_cons, mapInst] at h
        cases h with
        | free => exact ⟨_, .free, rfl⟩
      | dynAlloc s n dims =>
        simp only [rwState, List.map_cons, mapInst] at h
        cases h with
        | dynAlloc h1 h2 h3 h4 h5 =>
          rw [hK.evalE] at h1; rw [hK.evalDims] at h3; exact ⟨_, .dynAlloc h1 h2 h3 h4 h5, rfl⟩
        | dynAllocUB h1 h2 => rw [hK.evalE, hK.evalDims] at h2; exact ⟨_, .dynAllocUB h1 h2, rfl⟩
      | alloca x n =>
        simp only [rwState, List.map_cons, mapInst] at h
        cases h with
        | alloca h1 h2 => rw [hK.evalE] at h1; exact ⟨_, .alloca h1 h2, rfl⟩
        | allocaUB h1 => rw [hK.evalE] at h1; exact ⟨_, .allocaUB h1, rfl⟩
      | callMem dst f sig n al args =>
        simp only [rwState, List.map_cons, mapInst] at h
        cases h with
        | callMem hc =>
          obtain ⟨s, hs, rfl⟩ := hK.callMemStep_back hc
          exact ⟨_, .callMem hs, rfl⟩
        | callMemUB hn => exact ⟨_, .callMemUB fun hc => hn (hK.callMemStep_iff.mpr hc), rfl⟩
      | endFull =>
        simp only [rwState, List.map_cons, mapInst] at h
        cases h with
        | endFull => exact ⟨_, .endFull, rfl⟩
  | wait stk m =>
    simp only [rwState] at h
    generalize hS : List.map (rwFrame K) stk = S at h
    cases h with
    | @extRet f args hist rt dst body term a stk' _ r ops m₁ m₂ v hops habi hbr =>
      obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
      obtain ⟨body₀, term₀, a₀, rfl, rfl, rfl, rfl⟩ := rwFrame_eq_pending K hfr
      refine ⟨_, .extRet hops habi hbr, ?_⟩
      cases dst <;> rfl
    | @callIn _ _ f args ops lo w u fn' m₁ m₂ vs σ m₃ bs eb' hc ht hops hof hbp he hmt =>
      subst hS
      obtain ⟨fn, ht', rfl⟩ := hK.callInTarget.mp ht
      rw [mapFunc_entry, block_map] at he
      obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
      refine ⟨_, .callIn ((rw_contractOK K _ _).mp hc) ht' hops hof ((bindParams_map _).mp hbp) he' hmt, ?_⟩
      simp only [rwState, rwFrame_recordEv]
      rfl
    | callInUB hc ht hops hof hn hmt =>
      subst hS
      obtain ⟨fn, ht', rfl⟩ := hK.callInTarget.mp ht
      exact ⟨_, .callInUB ((rw_contractOK K _ _).mp hc) ht' hops hof
        (fun ⟨σ, m₃, bs, hbp⟩ => hn ⟨σ, m₃, bs, (bindParams_map _).mpr hbp⟩) hmt, rfl⟩
    | exit hc hops => subst hS; exact ⟨_, .exit ((rw_contractOK K _ _).mp hc) hops, rfl⟩
    | abort hc hops => subst hS; exact ⟨_, .abort ((rw_contractOK K _ _).mp hc) hops, rfl⟩
    | envIdle =>
      obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
      obtain ⟨body₀, term₀, a₀, rfl, rfl, rfl, rfl⟩ := rwFrame_eq_pending K hfr
      exact ⟨_, .envIdle, rfl⟩
    | envStep hops =>
      obtain ⟨fr, stk₀, rfl, hfr, rfl⟩ := List.map_eq_cons_iff.mp hS
      obtain ⟨body₀, term₀, a₀, rfl, rfl, rfl, rfl⟩ := rwFrame_eq_pending K hfr
      exact ⟨_, .envStep hops, rfl⟩
    | envBad hv =>
      subst hS
      exact ⟨_, .envBad (hK.envViolation.mp hv), rfl⟩
  | wrong => cases h
  | envWrong => cases h
  | halted => cases h
  | trapped => cases h
  | refused => cases h

end

/-! ## The simulation -/

section
variable (K : Rw) {gs gs' : List Cfg.Unit} {E : C.EnvSpec}

theorem rw_final (c : State × List C.Event) :
    (Cfg.lts gs' E).final (rwState K c.1, c.2) ↔ (Cfg.lts gs E).final c := by
  obtain ⟨s, l⟩ := c
  cases s with
  | wait stk m => cases stk <;> simp [Cfg.lts, ltsWith, rwState]
  | _ => simp [Cfg.lts, ltsWith, rwState]

theorem rw_ub (c : State × List C.Event) :
    (Cfg.lts gs' E).ub (rwState K c.1, c.2) ↔ (Cfg.lts gs E).ub c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, rwState]

theorem rw_envBad (c : State × List C.Event) :
    (Cfg.lts gs' E).envBad (rwState K c.1, c.2) ↔ (Cfg.lts gs E).envBad c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, rwState]

theorem rw_fault (c : State × List C.Event) :
    (Cfg.lts gs' E).fault (rwState K c.1, c.2) ↔ (Cfg.lts gs E).fault c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, rwState]

theorem rw_trap (c : State × List C.Event) :
    (Cfg.lts gs' E).trap (rwState K c.1, c.2) ↔ (Cfg.lts gs E).trap c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp [Cfg.lts, ltsWith, rwState]

end

section
variable {K : Rw} {gs gs' : List Cfg.Unit} (hK : RwOk K gs gs') (E : C.EnvSpec)
include hK

/-- **The lockstep simulation of the rewritten units against their
input**: no escape. -/
def RwOk.sim : MxBSim (Cfg.lts gs' E) (Cfg.lts gs E) where
  R _ t s := t = (rwState K s.1, s.2)
  final h hf := by subst h; exact ⟨_, .refl _, (rw_final K _).mp hf⟩
  ub h hu := by subst h; exact ⟨_, .refl _, (rw_ub K _).mp hu⟩
  envBad h he := by subst h; exact ⟨_, .refl _, (rw_envBad K _).mp he⟩
  trap h ht := by subst h; exact ⟨_, .refl _, (rw_trap K _).mp ht⟩
  progress := by
    intro _ t s h hf hu he
    subst h
    by_cases hs : ∃ l t', (Cfg.lts gs' E).step (rwState K s.1, s.2) l t'
    · exact .inr (.inr (.inr hs))
    by_cases htr : (Cfg.lts gs' E).trap (rwState K s.1, s.2)
    · exact .inr (.inr (.inl htr))
    by_cases hfa : (Cfg.lts gs' E).fault (rwState K s.1, s.2)
    · exact .inr (.inl hfa)
    refine .inl ⟨s, .refl _, (fun h => hf ((rw_final K _).mpr h)), (fun h => hu ((rw_ub K _).mpr h)),
      (fun h => hfa ((rw_fault K _).mpr h)), (fun h => he ((rw_envBad K _).mpr h)),
      (fun h => htr ((rw_trap K _).mpr h)), ?_⟩
    rintro l s' ⟨hst, hl⟩
    exact hs ⟨l, (rwState K s'.1, s'.2), hK.step_fwd hst, hl⟩
  step := by
    intro _ t s l t' h hst
    subst h
    obtain ⟨hst, hl⟩ := hst
    obtain ⟨s'', hs, he⟩ := hK.step_back hst
    refine ⟨0, (s'', s.2 ++ l.toList), ?_, .inl ?_⟩
    · obtain ⟨t₁, t₂⟩ := t'
      simp only at he hl
      rw [he, hl]
    · have := Plus.step (L := Cfg.lts gs E) (s := s) (s' := (s'', s.2 ++ l.toList)) ⟨hs, rfl⟩ (.refl _)
      simpa using this

/-- **Rewriting in place refines the input**, from every start, with no
escape: `Opt.Refines MO` for every marking. -/
theorem RwOk.refines (MO : State × List C.Event → Prop) (c : State × List C.Event) :
    Opt.Refines MO (Cfg.lts gs' E) (rwState K c.1, c.2) (Cfg.lts gs E) c :=
  (hK.sim E).refines_all (i := 0) rfl MO

end

end VerifiedCC.Proof.Opt
