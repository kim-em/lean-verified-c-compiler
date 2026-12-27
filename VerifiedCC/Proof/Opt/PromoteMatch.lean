/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteFlowStep
import VerifiedCC.Proof.Opt.PromoteRw

/-!
# Slot promotion's simulation: the raw execution's records (M3-c-2b-ii)

docs/design/OPT.md, section 3.3 (M3). Slot promotion's output is the raw
rewrite (`rwFunc`) of the functions the pass chose, put back in SSA form
(`Ssa.func`). The simulation goes through the intermediate program
(`RawRel`: the same linked symbols and declaration lists, and every
function lookup giving the source function's raw rewrite where the
pass chose it), related to the final output by SSA construction
(`Opt.correct_sel`). This file relates the raw program's states to the
input's (`Match`) and proves that a source step and its raw steps from
matched states whose records are flow-sound (`FlowSound`, which
`Promote.Inv` gives), to states of the same shape, move the raw activations'
actual temporaries as a tracking does (`trk_target`), so `inv_step`
carries the invariant along them (`inv_target`). That these raw steps
exist along the whole execution is the simulation's:

* `Match`: the same shape and memory, each raw activation the source
  one with its function rewritten where the pass chose it (`rawFn`), its
  temporaries equal off the candidates' (`pT`) when it runs the rewrite
  and equal everywhere otherwise, its code the rewrite of
  the source's code from the point's analysis state (`rawBody`); the
  records are the source's points and flags with the RAW activations'
  temporaries (`recsOf`);
* `RawSteps`: the raw steps that a source step corresponds to, one for
  every instruction of the source instruction's rewrite (`rawN`: two
  for a certified write and its added `set`, one otherwise), except
  that a write that fails ends the execution at its first raw step;
* `trk_target` (realisability): a source step and its raw steps, to a
  raw state of the same shape as the source's (`ShapeM`), move the
  records as `TrkStep` says. The case analysis is over both steps; a
  raw step of another shape is excluded by `ShapeM`, and the
  candidates' temporaries are computed from the raw instructions alone
  (`raw_cert`).

The simulation itself (that matched raw steps exist, and that a raw
step determines the source step) is M3-c-2b-ii-2's.
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection Sel Cand candTab stepC claimed promT detE Claims rwBodyP rwInstP rwWrite
  rwFunc roundExpr replaceable St)
open VerifiedCC.Proof.Opt (proj SState Determ)
open VerifiedCC.Proof.Opt.Priv (selection_cands SymBelow)

/-! ### The raw program -/

/-- The raw program's function for an activation running the rewrite
(`rw`) or not. -/
def rawFn (rw : Bool) (f : Func) : Func := if rw then rwFunc f else f

/-- **The raw program**: the same linked symbols (`syms`) and
declaration lists, and every function lookup in unit `u` giving the raw
rewrite of the source's `f` where the pass chose it (`En u f`), `f`
itself elsewhere; a lookup that misses in the source misses in the raw
program. It constrains nothing else (units' globals, for instance). The
intermediate program, the input with the chosen functions replaced by
their raw rewrites, meets it; the pass's output (after SSA
construction) is related to that program by `ssaSel`, not by this. -/
structure RawRel (En : Nat → Func → Bool) (gs gsR : List Cfg.Unit) : Prop where
  syms : syms gsR = syms gs
  decls : gsR.map (·.decls) = gs.map (·.decls)
  funcIn : ∀ u sym, funcIn gsR u sym = (funcIn gs u sym).map fun f => rawFn (En u f) f

theorem RawRel.resolve {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (h : RawRel En gs gsR) :
    Cfg.resolve gsR = Cfg.resolve gs := by
  funext u r; simp only [Cfg.resolve, h.syms]

/-- The analysis's state at position `k` of block `blk`, labelled `l`, of
`f` (the selection's block state folded over the first `k`
instructions). -/
def stAt (f : Func) (l : IR.Label) (blk : Cfg.Block) (k : Nat) : St :=
  (blk.body.take k).foldl (stepC (candTab (selection f).cands) (selection f).claims) ((selection f).st l)

/-- The instructions the raw program has for instruction `ins` at
position `k` of block `l` of `f`: its rewrite (`rwInstP`) when the
activation runs the rewrite, `ins` itself otherwise. -/
def rawIns (rw : Bool) (f : Func) (l : IR.Label) (k : Nat) (ins : Inst) : List Inst :=
  match rw, f.block l with
  | true, some blk => rwInstP (candTab (selection f).cands) (selection f).claims (Compile.Ssa.modulus f) (stAt f l blk k) ins
  | _, _ => [ins]

/-- The raw code for the source code `body` from position `k` of block
`l` of `f`. -/
def rawBody (rw : Bool) (f : Func) (l : IR.Label) (k : Nat) (body : List Inst) : List Inst :=
  match rw, f.block l with
  | true, some blk => rwBodyP (candTab (selection f).cands) (selection f).claims (Compile.Ssa.modulus f) (stAt f l blk k) body
  | _, _ => body

theorem stAt_succ {f : Func} {l : IR.Label} {blk : Cfg.Block} {k : Nat} {ins : Inst} (hi : blk.body[k]? = some ins) :
    stAt f l blk (k + 1) = stepC (candTab (selection f).cands) (selection f).claims (stAt f l blk k) ins := by
  simp only [stAt]; exact take_succ_fold hi _

/-- The raw code of an instruction and the rest of its block. -/
theorem rawBody_cons {rw : Bool} {f : Func} {l : IR.Label} {blk : Cfg.Block} (hb : f.block l = some blk) {k : Nat}
    {ins : Inst} {body : List Inst} (hd : blk.body.drop k = ins :: body) :
    rawBody rw f l k (ins :: body) = rawIns rw f l k ins ++ rawBody rw f l (k + 1) body := by
  obtain ⟨hi, -⟩ := Proof.Ssa.drop_eq_cons hd
  cases rw <;> simp only [rawBody, rawIns, hb, rwBodyP, stAt_succ hi] <;> rfl

/-! ### Transitional (M3-d-2a): no parameter candidate in the raw execution's matching

The simulation below still assumes that the pass's selection makes no
parameter candidate (`parPm` false), so that the prologue is empty and
a callee's raw temporaries need no prologue facts at its entry. M3-d-2b
removes this section: the raw steps of a call then include the callee's
prologue. -/

/-- TRANSITIONAL (M3-d-2a, removed by M3-d-2b): the pass's flag. -/
theorem parPm_eq : Compile.Opt.parPm = false := by unfold Compile.Opt.parPm; rfl

/-- TRANSITIONAL (M3-d-2a): no candidate of the pass's selection is a
parameter's. -/
theorem sel_par_false {f : Func} {c : Cand} (hc : c ∈ (selection f).cands) : c.par = false :=
  Proof.Opt.cand_par_false (Eq.mp (congrArg (fun p => Compile.Opt.selOk f (selection f) p = true) parPm_eq)
    (selection_cands hc)) hc

/-- TRANSITIONAL (M3-d-2a): the prologue of the pass's selection is
empty. -/
theorem prologueAt_nil (f : Func) (l : IR.Label) : Compile.Opt.prologueAt f (selection f).cands l = [] := by
  unfold Compile.Opt.prologueAt Compile.Opt.prologue
  split
  · refine List.filterMap_eq_nil_iff.mpr fun c hc => ?_
    simp [sel_par_false hc]
  · rfl

/-- TRANSITIONAL (M3-d-2a): every record meets `EntryP`. -/
theorem entryP_any (m : Mem) (a : Cfg.Act) (t : Trk) : EntryP m a t := fun _ c hc hp => by
  rw [sel_par_false hc] at hp; cases hp

/-- The raw code at the start of a block is the raw program's block. -/
theorem rawBody_zero {f : Func} {l : IR.Label} {blk : Cfg.Block} (hb : f.block l = some blk) :
    rawBody true f l 0 blk.body = ((rwFunc f).block l).map (·.body) := by
  simp [rawBody, hb, rwFunc, Proof.Opt.block_rwFuncWith, Proof.Opt.rwBlk, stAt, prologueAt_nil]

/-! ### The match -/

/-- **A raw activation matches a source one**: the same unit, slots, live
list, variadic frame and result objects; the raw program's function; the temporaries
equal off the candidates' (`pT`), all of them for an activation not
running the rewrite. -/
structure ActM (rw : Bool) (a aR : Cfg.Act) : Prop where
  unit : aR.unit = a.unit
  fn : aR.fn = rawFn rw a.fn
  slots : aR.slots = a.slots
  live : aR.live = a.live
  va : aR.va = a.va
  temps : ∀ x, (rw = true → ∀ c ∈ (selection a.fn).cands, x ≠ pT a.fn c) → aR.temps x = a.temps x
  tmps : aR.tmps = a.tmps

/-- The raw context is the source's. -/
theorem ActM.ctx {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR) {rw : Bool}
    {a aR : Cfg.Act} (h : ActM rw a aR) : aR.ctx gsR = a.ctx gs := by
  simp only [Act.ctx, hG.resolve, h.unit, h.slots, h.va]

/-- **A raw activation with its code matches a source one at point
`p`**: the activations match, the same terminator and call destination,
and the raw code the rewrite of the source's from the point's state
(after the call for a suspended caller, `Code.flowPos`). -/
structure CodeM (rw : Bool) (x xR : Code) (p : Ssa.Pt) : Prop where
  act : ActM rw x.act xR.act
  term : xR.term = x.term
  dst : xR.dst = x.dst
  body : xR.body = rawBody rw x.act.fn p.1 (x.flowPos p) x.body

/-- The activations with their code match, record by record. -/
def CodesM : List Code → List Trk → List Code → Prop
  | x :: xs, t :: ts, xR :: xsR => CodeM t.rw x xR t.pt ∧ CodesM xs ts xsR
  | [], [], [] => True
  | _, _, _ => False

/-- A raw frame of the same kind: an external call's with the same
callee, arguments, history and result type. -/
def FrameK : Cfg.Frame → Cfg.Frame → Prop
  | .internal .., .internal .. => True
  | .pending f args hist rt .., .pending f' args' hist' rt' .. => f' = f ∧ args' = args ∧ hist' = hist ∧ rt' = rt
  | _, _ => False

/-- **The same shape**: both running or both waiting, in either case
with the same memory and frame lists of the same kinds pairwise
(`FrameK`: a pending frame's callee, arguments, history and result
type equal), or the same terminal state. -/
def ShapeM : Cfg.State → Cfg.State → Prop
  | .run _ _ _ stk m, .run _ _ _ stkR mR => mR = m ∧ F2 FrameK stk stkR
  | .wait stk m, .wait stkR mR => mR = m ∧ F2 FrameK stk stkR
  | .wrong, .wrong | .envWrong, .envWrong | .halted, .halted | .trapped, .trapped | .refused, .refused => True
  | _, _ => False

/-- Regression: pending frames of the same shape agree on the callee,
arguments, history and result type. -/
theorem shapeM_pending {f f' : String} {args args' : List AbiVal} {h h' : List Event} {rt rt' : Option AbiTy}
    {d d' : Option ATemp} {b b' : List Inst} {tm tm' : Term} {a a' : Cfg.Act} {m m' : Mem}
    (hS : ShapeM (.wait [.pending f args h rt d b tm a] m) (.wait [.pending f' args' h' rt' d' b' tm' a'] m')) :
    f' = f ∧ args' = args ∧ h' = h ∧ rt' = rt ∧ m' = m := by
  obtain ⟨hm, hF⟩ := hS
  cases hF with
  | cons hk _ => exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hm⟩

/-- The records read off the activations, one for each of the points
`pts`: the source activation's flag (`En` of its unit and function) and
the raw activation's temporaries, defaulting to `false` and
`Temps.init` where the lists run out (in a `Match`, `codes` gives an
activation of each for every record). -/
def recsL (En : Nat → Func → Bool) : List Ssa.Pt → List Code → List Code → List Trk
  | p :: ps, xs, xsR =>
    ⟨p, (xs.head?.map fun x => En x.act.unit x.act.fn).getD false, (xsR.head?.map (·.act.temps)).getD Temps.init⟩ ::
      recsL En ps xs.tail xsR.tail
  | [], _, _ => []

/-- **The records of the raw execution**, at the points `pts`. -/
def recsOf (En : Nat → Func → Bool) (pts : List Ssa.Pt) (s sR : Cfg.State) : List Trk :=
  recsL En pts (codesOf s) (codesOf sR)

@[simp] theorem recsL_cons (En : Nat → Func → Bool) (p : Ssa.Pt) (ps : List Ssa.Pt) (x : Code) (xs : List Code)
    (xR : Code) (xsR : List Code) :
    recsL En (p :: ps) (x :: xs) (xR :: xsR) = ⟨p, En x.act.unit x.act.fn, xR.act.temps⟩ :: recsL En ps xs xsR := rfl

@[simp] theorem recsL_pt (En : Nat → Func → Bool) : ∀ (pts : List Ssa.Pt) (xs xsR : List Code),
    (recsL En pts xs xsR).map (·.pt) = pts
  | [], _, _ => rfl
  | _ :: ps, _, _ => by simp [recsL, recsL_pt En ps]

/-- **A source state with its records matches a raw state.** -/
structure Match (En : Nat → Func → Bool) (s : Cfg.State) (ts : List Trk) (sR : Cfg.State) : Prop where
  shape : ShapeM s sR
  recs : ts = recsOf En (ts.map (·.pt)) s sR
  codes : CodesM (codesOf s) ts (codesOf sR)

/-! ### The raw steps of a source step -/

/-- A terminal state (`.wrong`, `.envWrong`, `.halted`, `.trapped`,
`.refused`): no step leaves it. Not `Cfg.lts.final`, which also holds
of `.wait [] m`. -/
def Fin : Cfg.State → Prop
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | _ => False

/-- How many raw instructions a source step from `s` with records `ts`
emits: those of the running instruction's raw code (one, or two for a
certified write and its added `set`), one for every other step. A
failing write takes only the first (`RawSteps`). -/
def rawN : Cfg.State → List Trk → Nat
  | .run (ins :: _) _ a _ _, t :: _ => (rawIns t.rw a.fn t.pt.1 t.pt.2 ins).length
  | _, _ => 1

/-- The raw steps from `sR` to `sR'` of a source step with `n` raw
instructions, the first step with label `l`. For `n = 1`, one step. For
`n = 2` (a certified write and its added `set`), a first step and then
either a silent second one, or the first step's terminal state itself (a
write that fails, such as one whose operand is undefined, ends the
execution before the added `set`). No other count arises (`rawN` is 1
or 2), and none is accepted. -/
def RawSteps (gsR : List Cfg.Unit) (E : EnvSpec) (log : List Event) : Nat → Cfg.State → Option Event → Cfg.State → Prop
  | 1, sR, l, sR' => Cfg.Step instrSem gsR E log sR l sR'
  | 2, sR, l, sR' => ∃ sM, Cfg.Step instrSem gsR E log sR l sM ∧
      (Cfg.Step instrSem gsR E (log ++ l.toList) sM none sR' ∨ (Fin sM ∧ sR' = sM))
  | _, _, _, _ => False

/-- Regression: a write that fails at its first raw step has its raw
steps, to the terminal state of that step. -/
theorem rawSteps_two_fin {gsR : List Cfg.Unit} {E : EnvSpec} {log : List Event} {sR sM : Cfg.State}
    {l : Option Event} (h : Cfg.Step instrSem gsR E log sR l sM) (hF : Fin sM) : RawSteps gsR E log 2 sR l sM :=
  ⟨sM, h, .inr ⟨hF, rfl⟩⟩

/-- Regression: no count but 1 and 2 has raw steps. -/
theorem rawSteps_other {gsR : List Cfg.Unit} {E : EnvSpec} {log : List Event} {n : Nat} {sR sR' : Cfg.State}
    {l : Option Event} (h1 : n ≠ 1) (h2 : n ≠ 2) : ¬ RawSteps gsR E log n sR l sR' := by
  match n, h1, h2 with
  | 0, _, _ => exact id
  | n + 3, _, _ => exact id

/-! ### Steps within a block -/

@[simp] theorem codesOf_run (body : List Inst) (term : Term) (a : Cfg.Act) (stk : List Cfg.Frame) (m : Mem) :
    codesOf (.run body term a stk m) = ⟨a, body, term, none⟩ :: stk.map codesOf.frameCode := rfl

@[simp] theorem codesOf_wait (stk : List Cfg.Frame) (m : Mem) :
    codesOf (.wait stk m) = stk.map codesOf.frameCode := rfl

theorem Fin.noStep {R : InstrSem} {gs : List Cfg.Unit} {E : EnvSpec} {log : List Event} {s s' : Cfg.State}
    {l : Option Event} (h : Fin s) : ¬ Cfg.Step R gs E log s l s' := by
  intro hs; cases hs <;> simp [Fin] at h

theorem Fin.codes {s : Cfg.State} (h : Fin s) : codesOf s = [] := by
  cases s <;> simp_all [Fin, codesOf]

/-- **A step of an instruction other than a call or a `callMem`** stays in its block,
changing no temporary but the instruction's destination and, for a
`set`, giving it the expression's value (slots, liveness and memory may
change, as at an `alloc`); or it ends the execution. -/
theorem step_noCall {gs : List Cfg.Unit} {E : EnvSpec} {log : List Event} {j : Inst} {b : List Inst} {tm : Term}
    {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {l : Option Event} {s' : Cfg.State}
    (hj : ∀ dst f sig args, j ≠ .op (.call dst f sig args)) (hjm : ∀ x f sig n al args, j ≠ .callMem x f sig n al args)
    (h : Cfg.Step instrSem gs E log (.run (j :: b) tm a stk m) l s') :
    (∃ a' stk' m', s' = .run b tm a' stk' m' ∧ a'.unit = a.unit ∧ a'.fn = a.fn ∧
      (∀ y, y ∉ j.defs → a'.temps y = a.temps y) ∧ stk'.map codesOf.frameCode = stk.map codesOf.frameCode ∧
      (∀ (ty : Sty) (x : Temp ty) (e : Expr ty), j = .op (.set x e) → e.eval (a.ctx gs) a.temps = some (a'.temps ⟨ty, x⟩)) ∧
      ∀ o, j = .op o → a'.slots = a.slots ∧ a'.va = a.va) ∨
    Fin s' := by
  cases h with
  | op _ _ hx =>
    exact .inl ⟨_, _, _, rfl, rfl, rfl, Proof.Ssa.instrStep_frame hx, rfl, Proof.Ssa.instrStep_set hx,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | vol hv _ hx =>
    exact .inl ⟨_, _, _, rfl, rfl, rfl, Proof.Ssa.volInstrStep_frame hx, frameCode_recordEv _ _,
      fun ty x e he => absurd he (Proof.Ssa.vol_not_set hv ty x e), fun _ _ => ⟨rfl, rfl⟩⟩
  | atomVol hv _ hx =>
    exact .inl ⟨_, _, _, rfl, rfl, rfl, Proof.Ssa.atomVolInstrStep_frame hx, frameCode_recordEv _ _,
      (fun ty x e he => by cases he; cases hv), fun _ _ => ⟨rfl, rfl⟩⟩
  | call => exact absurd rfl (hj _ _ _ _)
  | callMem => exact absurd rfl (hjm _ _ _ _ _ _)
  | endFull => exact .inl ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl, rfl, (fun _ _ _ he => by cases he),
      fun _ he => by cases he⟩
  | alloc => exact .inl ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl, rfl, (fun _ _ _ he => by cases he),
      fun _ he => by cases he⟩
  | free => exact .inl ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl, rfl, (fun _ _ _ he => by cases he),
      fun _ he => by cases he⟩
  | dynAlloc => exact .inl ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl, rfl, (fun _ _ _ he => by cases he),
      fun _ he => by cases he⟩
  | alloca =>
    refine .inl ⟨_, _, _, rfl, rfl, rfl, fun y hy => ?_, rfl, (fun _ _ _ he => by cases he), fun _ he => by cases he⟩
    simp only [Inst.defs, List.mem_singleton] at hy
    simp [Temps.set, hy]
  | _ => exact .inr trivial

/-! ### The raw instructions' temporaries -/

/-- What a step of instruction `j` does to the temporaries: only its
destination changes, and a `set`'s receives its expression's value. -/
def IStep (X : Cfg.Ctx) (j : Inst) (ρ ρ' : Cfg.Temps) : Prop :=
  (∀ y, y ∉ j.defs → ρ' y = ρ y) ∧
    ∀ (ty : Sty) (x : Temp ty) (e : Expr ty), j = .op (.set x e) → e.eval X ρ = some (ρ' ⟨ty, x⟩)

/-- Steps of the instructions `js` in turn, on the temporaries. -/
def IRun (X : Cfg.Ctx) : List Inst → Cfg.Temps → Cfg.Temps → Prop
  | [], ρ, ρ' => ρ' = ρ
  | j :: js, ρ, ρ' => ∃ ρ₁, IStep X j ρ ρ₁ ∧ IRun X js ρ₁ ρ'

/-- A temporary an instruction of `f` reads or writes is one of `f`'s. -/
theorem mem_vars {f : Func} {l : IR.Label} {blk : Cfg.Block} (hb : f.block l = some blk) {ins : Inst}
    (hi : ins ∈ blk.body) {y : ATemp} (hy : y ∈ ins.uses ∨ y ∈ ins.defs) : y ∈ f.vars := by
  simp only [Func.vars, Block.vars, List.mem_flatMap, List.mem_append]
  exact ⟨(l, blk), Func.block_mem hb, .inl (.inr ⟨ins, hi, by simpa using hy⟩)⟩

/-- **The instructions an instruction becomes**: itself, a replaced
load's `set` of its destination from the candidate's temporary, or a
certified write followed by its added `set`. -/
theorem rwInstP_cases (C : Std.HashMap SlotId Cand) (D : Claims) (N : Nat) (st : St) (ins : Inst) :
    rwInstP C D N st ins = [ins] ∨
    (∃ (ty : Sty) (x : Temp ty) (p : Expr .ptr) (al : Nat) (k : LoadKind) (c : Cand), ins = .op (.load x p al k) ∧
      rwInstP C D N st ins = [.op (.set x (.temp (promT N c ty)))]) ∨
    (∃ (ty : Sty) (s : SlotId) (e : Expr ty) (al : Nat) (c : Cand),
      (ins = .op (.store (.slot s) e al) ∨ ins = .op (.init (.slot s) e al)) ∧ C[s]? = some c ∧ c.ty = ty ∧
      detE D e = true ∧ rwInstP C D N st ins = [ins, .op (.set (promT N c ty) (roundExpr ty e))]) := by
  unfold rwInstP
  split
  · split
    · split
      · exact .inr (.inl ⟨_, _, _, _, _, _, rfl, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · unfold rwWrite
    split
    · rename_i c hc
      split
      · rename_i h
        exact .inr (.inr ⟨_, _, _, _, c, .inl rfl, hc, h.1, h.2, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · unfold rwWrite
    split
    · rename_i c hc
      split
      · rename_i h
        exact .inr (.inr ⟨_, _, _, _, c, .inr rfl, hc, h.1, h.2, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- A value `certV` certifies comes from a certified write of the
candidate's slot. -/
theorem certV_some {D : Claims} {c : Cand} {X : Cfg.Ctx} {ρ : Cfg.Temps} {ins : Inst} {v : Val}
    (h : certV D c X ρ ins = some v) :
    ∃ (ty : Sty) (e : Expr ty) (al : Nat), (ins = .op (.store (.slot c.slot) e al) ∨ ins = .op (.init (.slot c.slot) e al)) ∧
      c.ty = ty ∧ detE D e = true ∧ e.eval X ρ = some v := by
  unfold certV at h
  split at h
  · split at h
    · rename_i hc; obtain ⟨rfl, h1, h2⟩ := hc; exact ⟨_, _, _, .inl rfl, h1, h2, h⟩
    · cases h
  · split at h
    · rename_i hc; obtain ⟨rfl, h1, h2⟩ := hc; exact ⟨_, _, _, .inr rfl, h1, h2, h⟩
    · cases h
  · cases h

/-- The added `set`'s value is the written value rounded. -/
theorem round_set {ty : Sty} {e : Expr ty} {X : Cfg.Ctx} {ρ₁ ρ : Cfg.Temps} {v w : Val}
    (heval : e.eval X ρ₁ = e.eval X ρ) (hv : e.eval X ρ = some v) (hw : (roundExpr ty e).eval X ρ₁ = some w) :
    w = Proof.Opt.roundVal ty v := by
  cases ty with
  | int w sg =>
    simp only [roundExpr, Expr.eval, heval, hv] at hw
    cases v <;> simp [asInt] at hw
    rw [← hw]; rfl
  | _ => simp only [roundExpr, heval, hv, Option.some.injEq] at hw; rw [← hw]; rfl

/-- **The raw instructions set the candidates' temporaries as `certT`
says**, in an activation of a selected function whose raw temporaries
agree with the source's on the function's own. -/
theorem raw_cert {f : Func} {l : IR.Label} {blk : Cfg.Block} (hb : f.block l = some blk) {k : Nat} {ins : Inst}
    (hi : blk.body[k]? = some ins) {X : Cfg.Ctx} {ρ ρR ρR' : Cfg.Temps} (hag : ∀ y ∈ f.vars, ρR y = ρ y)
    (hr : IRun X (rawIns true f l k ins) ρR ρR') :
    ∀ c ∈ (selection f).cands, ρR' (pT f c) = certT f (selection f).claims c X ρ ρR ins := by
  intro c hc
  have hmem : ins ∈ blk.body := List.mem_of_getElem? hi
  have hsel := selection_cands hc
  have hvar : ∀ y, y ∈ ins.uses ∨ y ∈ ins.defs → y ≠ pT f c := fun y hy =>
    Proof.Opt.promT_ne (.inl (mem_vars hb hmem hy)) c c.ty
  simp only [rawIns, hb] at hr
  rcases rwInstP_cases (candTab (selection f).cands) (selection f).claims (Compile.Ssa.modulus f)
    (stAt f l blk k) ins with h | ⟨ty, x, p, al, ld, c₀, rfl, h⟩ | ⟨ty, s, e, al, c₀, hw, hc₀, hty, hd, h⟩
  · rw [h] at hr
    obtain ⟨ρ₁, ⟨hfr, -⟩, rfl⟩ := hr
    have hnone : certV (selection f).claims c X ρ ins = none := by
      cases hv : certV (selection f).claims c X ρ ins with
      | none => rfl
      | some v =>
        exfalso
        obtain ⟨ty, e, al, hw, hty, hd, -⟩ := certV_some hv
        have hcm := Proof.Opt.cand_mem hsel hc
        rcases hw with rfl | rfl <;>
          simp [rwInstP, rwWrite, hcm, hty, hd] at h
    rw [certT_none hnone]
    exact hfr _ fun hd => hvar _ (.inr hd) rfl
  · rw [h] at hr
    obtain ⟨ρ₁, ⟨hfr, -⟩, rfl⟩ := hr
    rw [certT_none (by simp [certV])]
    refine hfr _ fun hd => ?_
    simp only [Inst.defs, instrDef, Option.toList, List.mem_singleton] at hd
    exact hvar _ (.inr (by simp [Inst.defs, instrDef, hd])) rfl
  · rw [h] at hr
    obtain ⟨ρ₁, ⟨hfr₁, -⟩, ρ₂, ⟨hfr₂, hset⟩, rfl⟩ := hr
    have hρ₁ : ρ₁ = ρR := funext fun y => hfr₁ y (by rcases hw with rfl | rfl <;> simp [Inst.defs, instrDef])
    subst hρ₁
    obtain ⟨hc₀m, rfl⟩ := Proof.Opt.candTab_get hc₀
    have heval : e.eval X ρ₁ = e.eval X ρ := Proof.Ssa.eval_congr X e fun y hy =>
      hag y (mem_vars hb hmem (.inl (by rcases hw with rfl | rfl <;> simp [Inst.uses, instrUses, hy])))
    by_cases hcc : c = c₀
    · subst hcc
      have hw' := hset ty _ _ rfl
      have hcert : ∀ v, e.eval X ρ = some v → certV (selection f).claims c X ρ ins = some v := fun v hv => by
        rcases hw with rfl | rfl <;> simp [certV, hty, hd, hv]
      cases hv : e.eval X ρ with
      | none =>
        exfalso
        cases ty <;> simp [roundExpr, Expr.eval, asInt, heval, hv] at hw'
      | some v =>
        simp only [certT, hcert v hv]
        have hr := round_set heval hv hw'
        subst hty
        exact hr
    · have hnone : certV (selection f).claims c X ρ ins = none := by
        cases hv : certV (selection f).claims c X ρ ins with
        | none => rfl
        | some v =>
          exfalso
          obtain ⟨ty', e', al', hw', -, -, -⟩ := certV_some hv
          have hsl : c.slot = c₀.slot := by
            rcases hw with rfl | rfl <;> rcases hw' with h' | h' <;> simp_all
          have := Proof.Opt.cand_mem hsel hc
          rw [hsl, hc₀] at this
          exact hcc (Option.some.inj this).symm
      rw [certT_none hnone]
      refine hfr₂ _ fun hd' => ?_
      simp only [Inst.defs, instrDef, Option.toList, List.mem_singleton] at hd'
      subst hty
      exact hcc (pT_inj hc hc₀m hd')

/-! ### The records through a step -/

variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit}

theorem shapeM_run {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {sR : Cfg.State}
    (h : ShapeM (.run body term a stk m) sR) :
    ∃ bodyR termR aR stkR, sR = .run bodyR termR aR stkR m ∧ F2 FrameK stk stkR := by
  cases sR <;> simp only [ShapeM] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨_, _, _, _, rfl, h⟩

theorem shapeM_wait {stk : List Cfg.Frame} {m : Mem} {sR : Cfg.State} (h : ShapeM (.wait stk m) sR) :
    ∃ stkR, sR = .wait stkR m ∧ F2 FrameK stk stkR := by
  cases sR <;> simp only [ShapeM] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨_, rfl, h⟩

theorem shapeM_fin {s sR : Cfg.State} (h : ShapeM s sR) (hs : Fin s) : Fin sR := by
  cases s <;> cases sR <;> simp_all [ShapeM, Fin]

theorem shapeM_not_fin {s sR : Cfg.State} (h : ShapeM s sR) (hR : Fin sR) : Fin s := by
  cases s <;> cases sR <;> simp_all [ShapeM, Fin]

/-- Records into a terminal state: none. -/
theorem trkTemps_fin {s s' : Cfg.State} {ts : List Trk} (h : Fin s') {sR' : Cfg.State} {pts : List Ssa.Pt} :
    TrkTemps En gs s ts s' (recsOf En (Ssa.adv gs s pts s') s' sR') := by
  cases s' <;> simp only [Fin] at h <;> (cases s <;> cases ts <;> simp [Ssa.adv, recsOf, recsL, TrkTemps])

/-- **The raw steps of a block's instructions**: one or two that are
not calls, the first an `op` when there are two, from a running state
to a running one, change the temporaries as `IRun` says and keep the
frames' activations and code (a volatile access may record an event in
a pending frame). -/
theorem raw_steps {gsR : List Cfg.Unit} {E : EnvSpec} {log : List Event} {js rest : List Inst} {tm : Term}
    {aR : Cfg.Act} {stkR : List Cfg.Frame} {mR : Mem} {l : Option Event} {sR' : Cfg.State}
    (hjs : (∃ j, js = [j]) ∨ ∃ o j, js = [.op o, j]) (hnc : ∀ j ∈ js, ∀ dst f sig args, j ≠ .op (.call dst f sig args))
    (hnm : ∀ j ∈ js, ∀ x f sig n al args, j ≠ .callMem x f sig n al args)
    (h : RawSteps gsR E log js.length (.run (js ++ rest) tm aR stkR mR) l sR') (hf : ¬ Fin sR') :
    ∃ aR' stkR' mR', sR' = .run rest tm aR' stkR' mR' ∧ aR'.unit = aR.unit ∧ aR'.fn = aR.fn ∧
      stkR'.map codesOf.frameCode = stkR.map codesOf.frameCode ∧ IRun (aR.ctx gsR) js aR.temps aR'.temps := by
  rcases hjs with ⟨j, rfl⟩ | ⟨o, j, rfl⟩
  · simp only [RawSteps, List.length_singleton, List.singleton_append] at h
    rcases step_noCall (hnc j (by simp)) (hnm j (by simp)) h with ⟨aR', stkR', mR', rfl, hu, hfn, hfr, hstk, hset, -⟩ | hF
    · exact ⟨aR', stkR', mR', rfl, hu, hfn, hstk, aR'.temps, ⟨hfr, hset⟩, rfl⟩
    · exact absurd hF hf
  · obtain ⟨sM, h₁, h₂ | ⟨hFM, rfl⟩⟩ := h
    rotate_left
    · exact absurd hFM hf
    rcases step_noCall (hnc _ (by simp)) (hnm _ (by simp)) h₁ with ⟨aM, stkM, mM, rfl, huM, hfM, hfrM, hstkM, hsetM, hsv⟩ | hF
    · rcases step_noCall (hnc j (by simp)) (hnm j (by simp)) h₂ with ⟨aR', stkR', mR', rfl, hu, hfn, hfr, hstk, hset, -⟩ | hF
      · obtain ⟨hsl, hva⟩ := hsv o rfl
        have hX : aM.ctx gsR = aR.ctx gsR := by simp only [Act.ctx, huM, hsl, hva]
        refine ⟨aR', stkR', mR', rfl, hu.trans huM, hfn.trans hfM, hstk.trans hstkM, aM.temps, ⟨hfrM, hsetM⟩,
          aR'.temps, ⟨hfr, ?_⟩, rfl⟩
        rw [← hX]; exact hset
      · exact absurd hF hf
    · exact absurd hF (Fin.noStep (R := instrSem) · h₂ |>.elim)

/-- The raw instructions of an instruction that is not a call: one or
two, none a call, the first an `op` when there are two. -/
theorem rawIns_shape {rw : Bool} {f : Func} {l : IR.Label} {k : Nat} {ins : Inst}
    (hnc : ∀ dst g sig args, ins ≠ .op (.call dst g sig args))
    (hnm : ∀ x g sig n al args, ins ≠ .callMem x g sig n al args) :
    ((∃ j, rawIns rw f l k ins = [j]) ∨ ∃ o j, rawIns rw f l k ins = [.op o, j]) ∧
      (∀ j ∈ rawIns rw f l k ins, ∀ dst g sig args, j ≠ .op (.call dst g sig args)) ∧
      ∀ j ∈ rawIns rw f l k ins, ∀ x g sig n al args, j ≠ .callMem x g sig n al args := by
  unfold rawIns
  split
  · rcases rwInstP_cases (candTab (selection f).cands) (selection f).claims (Compile.Ssa.modulus f) _ ins with
      h | ⟨_, _, _, _, _, _, -, h⟩ | ⟨_, _, _, _, _, hw, -, -, -, h⟩ <;> rw [h]
    · exact ⟨.inl ⟨_, rfl⟩, by simpa using hnc, by simpa using hnm⟩
    · exact ⟨.inl ⟨_, rfl⟩, by simp, by simp⟩
    · rcases hw with rfl | rfl
      · exact ⟨.inr ⟨_, _, rfl⟩, by simp, by simp⟩
      · exact ⟨.inr ⟨_, _, rfl⟩, by simp, by simp⟩
  · exact ⟨.inl ⟨_, rfl⟩, by simpa using hnc, by simpa using hnm⟩

/-- **An instruction other than a call or a `callMem` moves the records as `TrkTemps`
says.** -/
theorem trk_instr (hG : RawRel En gs gsR) {E : EnvSpec} {log logR : List Event} {ins : Inst} {body : List Inst}
    {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {t : Trk} {tr : List Trk}
    {l lR : Option Event} {sR s' sR' : Cfg.State}
    (hnc : ∀ dst g sig args, ins ≠ .op (.call dst g sig args))
    (hnm : ∀ x g sig n al args, ins ≠ .callMem x g sig n al args)
    (hF : FlowSound En (.run (ins :: body) term a stk m) (t :: tr))
    (hM : Match En (.run (ins :: body) term a stk m) (t :: tr) sR)
    (hs : Cfg.Step instrSem gs E log (.run (ins :: body) term a stk m) l s')
    (hR : RawSteps gsR E logR (rawIns t.rw a.fn t.pt.1 t.pt.2 ins).length sR lR sR') (hS' : ShapeM s' sR') :
    TrkTemps En gs (.run (ins :: body) term a stk m) (t :: tr) s'
      (recsOf En (Ssa.adv gs (.run (ins :: body) term a stk m) (t.pt :: tr.map (·.pt)) s') s' sR') := by
  rcases step_noCall hnc hnm hs with ⟨a', stk', m', rfl, hu, hf, -, hstk, -, -⟩ | hfin
  · obtain ⟨bodyR, termR, aR, stkR, rfl, -⟩ := shapeM_run hM.shape
    obtain ⟨⟨l₀, k⟩, rw, ρt⟩ := t
    have hrec := hM.recs
    simp only [recsOf, codesOf_run, List.map_cons, recsL_cons, List.cons.injEq, Trk.mk.injEq] at hrec
    obtain ⟨⟨-, hrw, rfl⟩, htr⟩ := hrec
    obtain ⟨⟨hA, hterm, -, hbody⟩, -⟩ := hM.codes
    have hF' := flowSound_iff.mp hF
    simp only [codesOf_run] at hF'
    cases hF' with
    | cons hAF _ =>
      obtain ⟨⟨-, blk, hb, -, -, hd⟩, -, hss⟩ := hAF
      dsimp only at hd hbody hterm hss hrw hb hA hR
      rw [flowPos_none _ rfl] at hbody
      simp only at hbody
      rw [rawBody_cons hb hd.symm] at hbody
      subst hbody hterm
      obtain ⟨hjs, hnc', hnm'⟩ := rawIns_shape (rw := rw) (f := a.fn) (l := l₀) (k := k) hnc hnm
      obtain ⟨bR', tR', aR₁, stkR₁, rfl, -⟩ := shapeM_run hS'
      obtain ⟨aR'', stkR'', mR'', he, huR, hfR, hstkR, hrun⟩ :=
        raw_steps hjs hnc' hnm' hR (fun h => by simp [Fin] at h)
      cases he
      have hlen : stk'.length = stk.length := by
        simpa using congrArg List.length hstk
      simp only [Ssa.adv, hlen, ite_true, recsOf, codesOf_run, hstk, hstkR, recsL_cons, TrkTemps]
      refine ⟨htr.symm, by rw [hu, hf]; exact hrw.symm, fun hr => ?_⟩
      subst hr
      have hX : aR.ctx gsR = a.ctx gs := hA.ctx hG
      rw [hX] at hrun
      exact raw_cert hb (Proof.Ssa.drop_eq_cons hd.symm).1
        (fun y hy => hA.temps y fun _ c _ => Proof.Opt.promT_ne (.inl hy) c c.ty) hrun
  · exact trkTemps_fin hfin

/-- A call's raw code is itself. -/
theorem rawIns_call {rw : Bool} {f : Func} {l : IR.Label} {k : Nat} {dst : Option ATemp} {g : Callee} {sig : Sig}
    {args : List AExpr} : rawIns rw f l k (.op (.call dst g sig args)) = [.op (.call dst g sig args)] := by
  unfold rawIns; split
  · simp [rwInstP]
  · rfl

/-- **A call moves the records as `TrkTemps` says**: a call into the
units pushes the callee's, an external call keeps them. -/
theorem trk_call {E : EnvSpec} {log logR : List Event} {dst : Option ATemp} {g : Callee} {sig : Sig}
    {args : List AExpr} {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {t : Trk}
    {tr : List Trk} {l lR : Option Event} {sR s' sR' : Cfg.State}
    (hF : FlowSound En (.run (.op (.call dst g sig args) :: body) term a stk m) (t :: tr))
    (hM : Match En (.run (.op (.call dst g sig args) :: body) term a stk m) (t :: tr) sR)
    (hs : Cfg.Step instrSem gs E log (.run (.op (.call dst g sig args) :: body) term a stk m) l s')
    (hR : Cfg.Step instrSem gsR E logR sR lR sR') (hS' : ShapeM s' sR') :
    TrkTemps En gs (.run (.op (.call dst g sig args) :: body) term a stk m) (t :: tr) s'
      (recsOf En (Ssa.adv gs (.run (.op (.call dst g sig args) :: body) term a stk m) (t.pt :: tr.map (·.pt)) s')
        s' sR') := by
  obtain ⟨bodyR, termR, aR, stkR, rfl, -⟩ := shapeM_run hM.shape
  obtain ⟨⟨l₀, k⟩, rw, ρt⟩ := t
  have hrec := hM.recs
  simp only [recsOf, codesOf_run, List.map_cons, recsL_cons, List.cons.injEq, Trk.mk.injEq] at hrec
  obtain ⟨⟨-, hrw, rfl⟩, htr⟩ := hrec
  obtain ⟨⟨hA, hterm, -, hbody⟩, -⟩ := hM.codes
  have hF' := flowSound_iff.mp hF
  simp only [codesOf_run] at hF'
  cases hF' with
  | cons hAF _ =>
    obtain ⟨⟨-, blk, hb, -, -, hd⟩, -, -⟩ := hAF
    dsimp only at hd hbody hterm hrw hb
    rw [flowPos_none _ rfl] at hbody
    dsimp only at hbody
    rw [rawBody_cons hb hd.symm, rawIns_call] at hbody
    subst hbody hterm
    cases hs with
    | call hc =>
      cases hc with
      | internal =>
        cases hR with
        | call hcR =>
          cases hcR with
          | internal =>
            simp only [Ssa.adv, List.length_cons, Nat.succ_ne_self, ite_false, recsOf, codesOf_run, List.map_cons,
              recsL_cons, TrkTemps, codesOf.frameCode]
            subst hrw
            rw [← htr]
            simp [entryP_any, PromAgree]
          | _ => simp [ShapeM] at hS'
        | op hc => simp [Cfg.isCall] at hc
        | opUB hc => simp [Cfg.isCall] at hc
        | vaArgPlacedUB hv => simp [Instr.isVaArg] at hv
        | vol hv => simp [Cfg.isVol] at hv
        | atomVol hv => simp [Instr.isAtomic] at hv
        | volUB hv => simp [Cfg.isVol] at hv
        | callUB => simp [ShapeM] at hS'
      | external =>
        cases hR with
        | call hcR =>
          cases hcR with
          | external =>
            simp only [Ssa.adv, recsOf, codesOf_wait, List.map_cons, codesOf.frameCode, recsL_cons, TrkTemps]
            subst hrw
            rw [← htr]
            simp [PromAgree]
          | _ => simp [ShapeM] at hS'
        | op hc => simp [Cfg.isCall] at hc
        | opUB hc => simp [Cfg.isCall] at hc
        | vaArgPlacedUB hv => simp [Instr.isVaArg] at hv
        | vol hv => simp [Cfg.isVol] at hv
        | atomVol hv => simp [Instr.isAtomic] at hv
        | volUB hv => simp [Cfg.isVol] at hv
        | callUB => simp [ShapeM] at hS'
      | placeRefused => exact trkTemps_fin (by trivial)
    | op hc => simp [Cfg.isCall] at hc
    | vol hv => simp [Cfg.isVol] at hv
    | atomVol hv => simp [Instr.isAtomic] at hv
    | _ => exact trkTemps_fin (by trivial)

/-- A `callMem`'s raw code is itself. -/
theorem rawIns_callMem {rw : Bool} {f : Func} {l : IR.Label} {k : Nat} {x : Temp .ptr} {g : Callee} {sig : Sig}
    {n al : Nat} {args : List AExpr} :
    rawIns rw f l k (.callMem x g sig n al args) = [.callMem x g sig n al args] := by
  unfold rawIns; split
  · simp [rwInstP]
  · rfl

/-- **A `callMem` moves the records as `TrkTemps` says**, as a call: the
caller's destination is no candidate's temporary. -/
theorem trk_callMem {E : EnvSpec} {log logR : List Event} {x : Temp .ptr} {g : Callee} {sig : Sig} {n al : Nat}
    {args : List AExpr} {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {t : Trk}
    {tr : List Trk} {l lR : Option Event} {sR s' sR' : Cfg.State}
    (hF : FlowSound En (.run (.callMem x g sig n al args :: body) term a stk m) (t :: tr))
    (hM : Match En (.run (.callMem x g sig n al args :: body) term a stk m) (t :: tr) sR)
    (hs : Cfg.Step instrSem gs E log (.run (.callMem x g sig n al args :: body) term a stk m) l s')
    (hR : Cfg.Step instrSem gsR E logR sR lR sR') (hS' : ShapeM s' sR') :
    TrkTemps En gs (.run (.callMem x g sig n al args :: body) term a stk m) (t :: tr) s'
      (recsOf En (Ssa.adv gs (.run (.callMem x g sig n al args :: body) term a stk m) (t.pt :: tr.map (·.pt)) s')
        s' sR') := by
  obtain ⟨bodyR, termR, aR, stkR, rfl, -⟩ := shapeM_run hM.shape
  obtain ⟨⟨l₀, k⟩, rw, ρt⟩ := t
  have hrec := hM.recs
  simp only [recsOf, codesOf_run, List.map_cons, recsL_cons, List.cons.injEq, Trk.mk.injEq] at hrec
  obtain ⟨⟨-, hrw, rfl⟩, htr⟩ := hrec
  obtain ⟨⟨hA, hterm, -, hbody⟩, -⟩ := hM.codes
  have hF' := flowSound_iff.mp hF
  simp only [codesOf_run] at hF'
  cases hF' with
  | cons hAF _ =>
    obtain ⟨⟨-, blk, hb, -, -, hd⟩, -, -⟩ := hAF
    dsimp only at hd hbody hterm hrw hb
    have hx : (⟨.ptr, x⟩ : ATemp) ∈ a.fn.vars :=
      mem_vars hb (List.mem_of_getElem? (Proof.Ssa.drop_eq_cons hd.symm).1) (.inr (by simp [Inst.defs]))
    have hag : ∀ v, ∀ c ∈ (selection a.fn).cands, (aR.temps.set ⟨.ptr, x⟩ v) (pT a.fn c) = aR.temps (pT a.fn c) :=
      fun v c _ => Proof.Ssa.set_ne (Proof.Opt.promT_ne (.inl hx) c c.ty).symm
    rw [flowPos_none _ rfl] at hbody
    dsimp only at hbody
    rw [rawBody_cons hb hd.symm, rawIns_callMem] at hbody
    subst hbody hterm
    cases hs with
    | callMem hc =>
      cases hc with
      | internal =>
        cases hR with
        | callMem hcR =>
          cases hcR with
          | internal =>
            simp only [Ssa.adv, List.length_cons, Nat.succ_ne_self, ite_false, recsOf, codesOf_run, List.map_cons,
              recsL_cons, TrkTemps, codesOf.frameCode]
            subst hrw
            rw [← htr]
            exact ⟨⟨_, rfl, rfl, hag _⟩, trivial, entryP_any _ _ _⟩
          | _ => simp [ShapeM] at hS'
        | callMemUB => simp [ShapeM] at hS'
      | external =>
        cases hR with
        | callMem hcR =>
          cases hcR with
          | external =>
            simp only [Ssa.adv, recsOf, codesOf_wait, List.map_cons, codesOf.frameCode, recsL_cons, TrkTemps]
            subst hrw
            rw [← htr]
            exact ⟨rfl, rfl, hag _⟩
          | _ => simp [ShapeM] at hS'
        | callMemUB => simp [ShapeM] at hS'
      | placeRefused => exact trkTemps_fin (by trivial)
      | placeMemRefused => exact trkTemps_fin (by trivial)
    | _ => exact trkTemps_fin (by trivial)

theorem rawBody_nil (rw : Bool) (f : Func) (l : IR.Label) (k : Nat) : rawBody rw f l k [] = [] := by
  unfold rawBody; split <;> rfl

/-- A raw block's parameters are the source's, temporaries of `f`. -/
theorem rawFn_params {rw : Bool} {f : Func} {l : IR.Label} {blk : Cfg.Block} (h : (rawFn rw f).block l = some blk)
    {y : ATemp} (hy : y ∈ blk.params) : y ∈ f.vars := by
  have : ∃ b, f.block l = some b ∧ b.params = blk.params := by
    cases rw
    · exact ⟨blk, h, rfl⟩
    · simp only [rawFn, ite_true, rwFunc, Proof.Opt.block_rwFuncWith, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact ⟨b, hb, rfl⟩
  obtain ⟨b, hb, hp⟩ := this
  simp only [Func.vars, Block.vars, List.mem_flatMap, List.mem_append]
  exact ⟨(l, b), Func.block_mem hb, .inl (.inl (hp ▸ hy))⟩

/-- Entering a raw block keeps the candidates' temporaries. -/
theorem enter_pT {rw : Bool} {f : Func} {aR : Cfg.Act} (hf : aR.fn = rawFn rw f) {l : IR.Label} {blk : Cfg.Block}
    (hb : aR.fn.block l = some blk) (vs : List Val) (c : Cand) :
    (aR.enter blk vs).temps (pT f c) = aR.temps (pT f c) := by
  refine Proof.Ssa.setAll_not_mem fun hm => ?_
  obtain ⟨⟨y, v⟩, hm', rfl⟩ := List.mem_map.mp hm
  exact Proof.Opt.promT_ne (.inl (rawFn_params (hf ▸ hb) (List.of_mem_zip hm').1)) c c.ty rfl

/-- A caller's destination is one of its function's temporaries. -/
theorem dst_vars {x : Code} {p : Ssa.Pt} (h : CodeAt x p) {d : ATemp} (hd : x.dst = some (some d)) :
    d ∈ x.act.fn.vars := by
  obtain ⟨-, blk, hb, -, hc⟩ := h
  rw [hd] at hc
  obtain ⟨⟨g, sig, args, hi⟩ | ⟨h, -⟩, -⟩ := hc
  · exact mem_vars hb (List.mem_of_getElem? hi) (.inr (by simp [Inst.defs, instrDef]))
  · cases h

theorem dst_vars' {x : Code} {p : Ssa.Pt} (h : CodeAt x p) {dst : Option ATemp} (hd : x.dst = some dst) :
    ∀ d, dst = some d → d ∈ x.act.fn.vars := fun d e => dst_vars h (by rw [hd, e])

/-- Setting a caller's destination keeps the candidates' temporaries. -/
theorem setDst_pT {f : Func} {aR : Cfg.Act} {dst : Option ATemp} (hd : ∀ d, dst = some d → d ∈ f.vars) (v : Val)
    (c : Cand) : (aR.setDst dst v).temps (pT f c) = aR.temps (pT f c) := by
  cases dst with
  | none => rfl
  | some d =>
    simp only [Act.setDst, Temps.set]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (fun h => Proof.Opt.promT_ne (.inl (hd d rfl)) c c.ty h.symm))]


/-- **A terminator moves the records as `TrkTemps` says**: an edge keeps
the candidates' temporaries, a return into a caller of the units keeps
the caller's, a return out drops the returning activation's record. -/
theorem trk_term {E : EnvSpec} {log logR : List Event} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem}
    {t : Trk} {tr : List Trk} {l lR : Option Event} {sR s' sR' : Cfg.State}
    (hF : FlowSound En (.run [] term a stk m) (t :: tr)) (hM : Match En (.run [] term a stk m) (t :: tr) sR)
    (hs : Cfg.Step instrSem gs E log (.run [] term a stk m) l s')
    (hR : Cfg.Step instrSem gsR E logR sR lR sR') (hS' : ShapeM s' sR') :
    TrkTemps En gs (.run [] term a stk m) (t :: tr) s'
      (recsOf En (Ssa.adv gs (.run [] term a stk m) (t.pt :: tr.map (·.pt)) s') s' sR') := by
  obtain ⟨bodyR, termR, aR, stkR, rfl, hK⟩ := shapeM_run hM.shape
  obtain ⟨⟨l₀, k⟩, rw, ρt⟩ := t
  have hrec := hM.recs
  simp only [recsOf, codesOf_run, List.map_cons, recsL_cons, List.cons.injEq, Trk.mk.injEq] at hrec
  obtain ⟨⟨-, hrw, rfl⟩, htr⟩ := hrec
  obtain ⟨⟨hA, hterm, -, hbody⟩, hcs⟩ := hM.codes
  dsimp only at hbody hterm
  rw [rawBody_nil] at hbody
  subst hbody hterm
  have hF' := flowSound_iff.mp hF
  simp only [codesOf_run] at hF'
  cases hs with
  | jump hTs =>
    cases hR with
    | jump hT =>
      obtain ⟨-, vs', -, -, ha'⟩ := hTs
      obtain ⟨hb, vs, -, -, rfl⟩ := hT
      simp only [Ssa.adv, recsOf, codesOf_run, recsL_cons, TrkTemps, PromAgree]
      refine ⟨htr.symm, by simp [ha', hrw, Act.enter], fun c _ => enter_pT hA.fn hb _ c⟩
    | _ => exact absurd hS' (by simp [ShapeM])
  | branch hv htr' hTs =>
    cases hR with
    | branch _ _ hT =>
      obtain ⟨-, vs', -, -, ha'⟩ := hTs
      obtain ⟨hb, vs, -, -, rfl⟩ := hT
      simp only [Ssa.adv, recsOf, codesOf_run, hv, htr', Option.bind_some, recsL_cons, TrkTemps, PromAgree]
      refine ⟨htr.symm, by simp [ha', hrw, Act.enter], fun c _ => enter_pT hA.fn hb _ c⟩
    | _ => exact absurd hS' (by simp [ShapeM])
  | retInternal =>
    cases tr with
    | nil => cases hF' with | cons _ h => cases h
    | cons t₁ tr₁ =>
    cases hF' with
    | cons _ hR' =>
      cases hR' with
      | cons hAF₁ _ =>
        cases stkR with
        | nil => cases hK
        | cons fR stkR' =>
          cases hK with
          | cons hk _ =>
            cases fR with
            | pending => simp [FrameK] at hk
            | internal dR bR tR aR₁ =>
              obtain ⟨⟨l₁, k₁⟩, rw₁, ρ₁⟩ := t₁
              simp only [List.map_cons, recsL_cons, codesOf.frameCode, List.cons.injEq, Trk.mk.injEq] at htr
              obtain ⟨⟨-, hrw₁, rfl⟩, htr₁⟩ := htr
              obtain ⟨⟨hA₁, -, hd₁, -⟩, -⟩ := hcs
              have hdv := dst_vars' hAF₁.1 rfl
              cases hR with
              | retInternal =>
                simp only [codesOf.frameCode, Option.some.injEq] at hd₁
                subst hd₁
                simp only [Ssa.adv, recsOf, codesOf_run, TrkTemps, PromAgree]
                refine ⟨htr₁.symm, ?_, fun c _ => ?_⟩
                · simp [hrw₁]
                · simp only [List.head?_cons, Option.map_some, Option.getD_some, setDst_fn]
                  exact setDst_pT (fun d hd => hdv d hd) _ c
              | retOut hne => exact absurd rfl (hne _ _ _ _ _)
              | retOutRefused hne => exact absurd rfl (hne _ _ _ _ _)
              | retOutUB hne => exact absurd rfl (hne _ _ _ _ _)
              | _ => exact absurd hS' (by simp [ShapeM])
  | retOut hne =>
    cases hR with
    | retOut =>
      simp only [Ssa.adv, recsOf, codesOf_wait, frameCode_recordEv, TrkTemps, List.tail_cons]
      exact htr.symm
    | retInternal =>
      cases stk with
      | nil => cases hK
      | cons fS stk₀ =>
        cases fS with
        | internal => exact absurd rfl (hne _ _ _ _ _)
        | pending => cases hK with | cons hk _ => simp [FrameK] at hk
    | _ => exact absurd hS' (by simp [ShapeM])
  | _ => exact trkTemps_fin (by trivial)

/-- An environment step keeps the raw frames' code. -/
theorem env_codes {E : EnvSpec} {log : List Event} {stkR stkR' : List Cfg.Frame} {mR mR' : Mem} {l : Option Event}
    (h : Cfg.Step instrSem gsR E log (.wait stkR mR) l (.wait stkR' mR')) :
    stkR'.map codesOf.frameCode = stkR.map codesOf.frameCode := by
  cases h <;> rfl

/-- **The environment moves the records as `TrkTemps` says**: an
external call's return keeps its caller's candidate temporaries, a
callback pushes the callee's record, the environment's steps that stay
waiting keep them, and a step to a terminal state (`exit`, `abort`,
undefined behaviour of a callback, or the environment breaking its
contract) leaves none. -/
theorem trk_wait {E : EnvSpec} {log logR : List Event} {stk : List Cfg.Frame} {m : Mem} {ts : List Trk}
    {l lR : Option Event} {sR s' sR' : Cfg.State}
    (hF : FlowSound En (.wait stk m) ts) (hM : Match En (.wait stk m) ts sR)
    (hs : Cfg.Step instrSem gs E log (.wait stk m) l s')
    (hR : Cfg.Step instrSem gsR E logR sR lR sR') (hS' : ShapeM s' sR') :
    TrkTemps En gs (.wait stk m) ts s' (recsOf En (Ssa.adv gs (.wait stk m) (ts.map (·.pt)) s') s' sR') := by
  obtain ⟨stkR, rfl, hK⟩ := shapeM_wait hM.shape
  have hrec := hM.recs
  simp only [recsOf, codesOf_wait] at hrec
  have hF' := flowSound_iff.mp hF
  simp only [codesOf_wait] at hF'
  cases hs with
  | extRet =>
    cases ts with
    | nil => cases hF'
    | cons t tr =>
      cases stkR with
      | nil => cases hK
      | cons fR stkR₀ =>
        cases hK with
        | cons hk hK₀ =>
          cases fR with
          | internal => simp [FrameK] at hk
          | pending fR' argsR histR rtR dR bR tR aR =>
            obtain ⟨⟨l₀, k⟩, rw, ρt⟩ := t
            simp only [List.map_cons, codesOf.frameCode, recsL_cons, List.cons.injEq, Trk.mk.injEq] at hrec
            obtain ⟨⟨-, hrw, rfl⟩, htr⟩ := hrec
            obtain ⟨⟨hA, -, hd, -⟩, -⟩ := hM.codes
            cases hF' with
            | cons hAF _ =>
              have hdv := dst_vars' hAF.1 rfl
              cases hR with
              | extRet =>
                simp only [codesOf.frameCode, Option.some.injEq] at hd
                subst hd
                simp only [Ssa.adv, List.length_cons, ite_false, recsOf, codesOf_run,
                  List.map_cons, recsL_cons, TrkTemps, PromAgree, Nat.ne_of_lt (Nat.lt_succ_self _)]
                rw [← htr]
                refine ⟨_, _, _, rfl, rfl, ?_, fun c _ => ?_⟩
                · simp [hrw]
                · simp only [setDst_fn]
                  exact setDst_pT (fun d hd => hdv d hd) _ c
              | callIn =>
                exfalso
                simp only [ShapeM] at hS'
                have h1 := hS'.2.length
                have h2 := hK₀.length
                simp [Proof.Ssa.length_recordEv] at h1
                omega
              | _ => exact absurd hS' (by simp [ShapeM])
  | callIn =>
    cases hR with
    | callIn =>
      simp only [Ssa.adv, Proof.Ssa.length_recordEv, ite_true, recsOf, codesOf_run, frameCode_recordEv, recsL_cons,
        TrkTemps]
      exact ⟨_, by rw [← hrec], rfl, entryP_any _ _ _⟩
    | extRet =>
      exfalso
      simp only [ShapeM] at hS'
      have h1 := hS'.2.length
      have h2 := hK.length
      simp [Proof.Ssa.length_recordEv] at h1 h2
      omega
    | _ => exact absurd hS' (by simp [ShapeM])
  | envIdle =>
    cases hR with
    | envIdle =>
      simp only [Ssa.adv, recsOf, codesOf_wait, TrkTemps]
      exact hrec.symm
    | envStep =>
      simp only [Ssa.adv, recsOf, codesOf_wait, TrkTemps, codesOf.frameCode, List.map_cons]
      exact hrec.symm
    | _ => exact absurd hS' (by simp [ShapeM])
  | envStep =>
    cases hR with
    | envIdle =>
      simp only [Ssa.adv, recsOf, codesOf_wait, TrkTemps, codesOf.frameCode, List.map_cons]
      exact hrec.symm
    | envStep =>
      simp only [Ssa.adv, recsOf, codesOf_wait, TrkTemps, codesOf.frameCode, List.map_cons]
      exact hrec.symm
    | _ => exact absurd hS' (by simp [ShapeM])
  | _ => exact trkTemps_fin (by trivial)

/-! ### Realisability -/

/-- **The raw execution's records are a tracking** (`Promote.trk_target`,
M3-c-2b-ii's first obligation): from a source state with its records
matching a raw state (`Match`) and flow-sound (`FlowSound`), a step of
the source and the raw steps
of its rewrite (`RawSteps`, `rawN`) to a state of the same shape
(`ShapeM`) move the records as `TrkStep` says, the new records being
read off the raw state (`recsOf`: the source's points by `Ssa.adv` and
flags, the raw activations' actual temporaries). So `inv_step` carries
`Promote.Inv` along the raw execution's own temporaries. -/
theorem trk_target (hG : RawRel En gs gsR) {E : EnvSpec} {log logR : List Event} {s sR s' sR' : Cfg.State}
    {ts : List Trk} {l lR : Option Event} (hF : FlowSound En s ts) (hM : Match En s ts sR)
    (hs : Cfg.Step instrSem gs E log s l s') (hR : RawSteps gsR E logR (rawN s ts) sR lR sR')
    (hS' : ShapeM s' sR') :
    TrkStep En gs s ts s' (recsOf En (Ssa.adv gs s (ts.map (·.pt)) s') s' sR') := by
  refine ⟨recsL_pt _ _ _ _, ?_⟩
  cases s with
  | run body term a stk m =>
    cases ts with
    | nil => have := hF.1; simp [codesOf] at this
    | cons t tr =>
      cases body with
      | nil => exact trk_term hF hM hs hR hS'
      | cons ins body =>
        by_cases hc : ∃ dst g sig args, ins = .op (.call dst g sig args)
        · obtain ⟨dst, g, sig, args, rfl⟩ := hc
          simp only [rawN, rawIns_call, List.length_singleton] at hR
          exact trk_call hF hM hs hR hS'
        · by_cases hcm : ∃ x g sig n al args, ins = .callMem x g sig n al args
          · obtain ⟨x, g, sig, n, al, args, rfl⟩ := hcm
            simp only [rawN, rawIns_callMem, List.length_singleton] at hR
            exact trk_callMem hF hM hs hR hS'
          · exact trk_instr hG (fun dst g sig args h => hc ⟨dst, g, sig, args, h⟩)
              (fun x g sig n al args h => hcm ⟨x, g, sig, n, al, args, h⟩) hF hM hs hR hS'
  | wait stk m => exact trk_wait hF hM hs hR hS'
  | _ => exact absurd hs (Fin.noStep trivial)

/-- **The invariant of the raw execution's own temporaries**: with
`trk_target`, `inv_step` carries `Promote.Inv` from the records of a
matched state to those read off the raw state after the step's raw
steps, under `inv_step`'s source premises (`SymBelow`, `hEn`,
`Prune.Inv` before the step and `LO` after it). `FlowSound` comes from
`Promote.Inv`. -/
theorem inv_target {n₀ : Nat} (hS : SymBelow gs n₀)
    (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) (hG : RawRel En gs gsR)
    {E : EnvSpec} {log logR : List Event} {s sR s' sR' : Cfg.State} {ts : List Trk} {l lR : Option Event}
    (hc : Prune.Inv s) (hL : Bridge.LiveOwner.LO s') (hI : Inv En n₀ s ts) (hM : Match En s ts sR)
    (hs : Cfg.Step instrSem gs E log s l s') (hR : RawSteps gsR E logR (rawN s ts) sR lR sR')
    (hS' : ShapeM s' sR') :
    Inv En n₀ s' (recsOf En (Ssa.adv gs s (ts.map (·.pt)) s') s' sR') :=
  inv_step hS hEn hs hc hL hI (trk_target hG hI.flow_sound hM hs hR hS')

end VerifiedCC.Proof.Opt.Promote
