/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.PromoteSel
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Compile.Ssa

/-!
# Slot promotion's rewrite (M3-c-2)

docs/design/OPT.md, section 3.3 (M3). The selection
(`Compile/Opt/PromoteSel.lean`, `selection`) chooses the promoted slots
(the candidates), the replaceable loads and the claims; this module
rewrites a function with it, keeping every store, initialisation,
`alloc` and `free` (ruling R1a):

* each store or initialisation `*s := v` of candidate `c`'s slot whose
  value the claims certify determinate (`detE`) is followed by
  `T_c := round(v)`, where `T_c` is the candidate's temporary
  (`promT`) and `round` is a conversion to the candidate's integer
  access type `c.ty` (the IR type of its accesses, not the slot's
  declared C type)
  (`roundExpr`: the value a load of the bytes reads back,
  `Proof/Opt/PromoteRound.lean`'s `roundVal`), or `v` itself at the
  pointer type;
* a plain or character load of `s` at the candidate's type that the
  state before it makes replaceable (`replaceable`: the slot's `set`
  and `det` bits) becomes `x := T_c`;
* every other instruction is kept;
* the entry block's body starts with the prologue (M3-d, `prologue`): a
  plain load of each parameter candidate's slot into its temporary.

A write whose value fails `detE` sets no temporary and clears the
slot's `det` bit (`St.write`), and an `alloc` or `free` of the slot
clears it too, so within a block no later load reads `T_c` before
another write passing `detE` (`Proof/Opt/PromoteRw.lean`,
`det_stepC_of_testBit`). Across edges this rests on the checked
selection's block states (`selection`'s `selOk`); with an unchecked
choice the rewrite may replace a load no certified write reaches.

**Fresh temporaries.** `T_c` has index `N + c.idx` at the candidate's
type, `N` being `Ssa.modulus f`: one more than the largest index of a
temporary of `f` (at least 1), so above every index of its blocks' and
its temp entry parameter's temporaries
(`Proof/Opt/PromoteRw.lean`, `promT_fresh`). The candidates' indices
are distinct (`idxOk`), so the temporaries are distinct from each
other and from every temporary of `f`.

**SSA.** The rewritten function defines each `T_c` once per certified
write, so it can break SSA form of its non-floating temporaries
(`Cfg.SsaIntF`; a candidate written more than once); the pass rebuilds
it for every function it reports changed (`Ssa.func`, M3-a's
construction, called directly; docs/design/SSA.md, section 3.6).
Floating temporaries are left as they are, so the result need not pass
the full `Ssa.check`.

**Positions.** The rewrite keeps the position table in step
(`rwPosWith`; `IR/Pos.lean`'s rule for passes): an added `set` takes
its write's position, a replaced load keeps its own.

**The pass** (`promote`): a function is changed when the rewrite, in
SSA form, has fewer ordinary loads (`Instr.load`; `loadCount`) than the
input, which it has
exactly when a load was replaced (construction keeps the instructions'
kinds); SSA construction runs only when the rewrite itself has fewer.
The schedule runs it first, at every level but `-O0` (`Compile/Opt/Schedule.lean`, M3-c-3b).
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- Candidate `c`'s temporary at type `t` (the candidate's own type
`c.ty` wherever the rewrite uses it), of index `N + c.idx`. -/
def promT (N : Nat) (c : Cand) (t : Sty) : Temp t := ⟨N + c.idx⟩

/-- The value a load at type `t` reads back of a store of `e`'s value,
when that value is determinate and its encoding succeeds (as the
rewrite uses it, after `detE`): converted to the integer type
(`convTo`, `Proof/Opt/PromoteRound.lean`, `roundVal`), and the value
itself at the other types. -/
def roundExpr : (t : Sty) → Expr t → Expr t
  | .int _ _, e => .conv e
  | _, e => e

/-- The instructions a write `i` (`*s := v`) becomes: `i` followed by
`T_c := roundExpr t v` when `s` is candidate `c`'s slot, `c`'s type is
`t` and the claims certify `v` determinate (`detE`); `i` alone
otherwise. -/
def rwWrite (C : Std.HashMap SlotId Cand) (D : Claims) (N : Nat) (i : Inst) (t : Sty) (s : SlotId)
    (v : Expr t) : List Inst :=
  match C[s]? with
  | some c => if c.ty = t ∧ detE D v = true then [i, .op (.set (promT N c t) (roundExpr t v))] else [i]
  | none => [i]

/-- The instructions an instruction becomes, in the state `st` before
it. -/
def rwInstP (C : Std.HashMap SlotId Cand) (D : Claims) (N : Nat) (st : St) (i : Inst) : List Inst :=
  match i with
  | .op (.load (t := t) x (.slot s) _ k) =>
    match C[s]? with
    | some c =>
      if c.ty = t ∧ (k = .plain ∨ k = .char) ∧ replaceable C st s = true then
        [.op (.set x (.temp (promT N c t)))]
      else [i]
    | none => [i]
  | .op (.store (t := t) (.slot s) v _) => rwWrite C D N i t s v
  | .op (.init (t := t) (.slot s) v _) => rwWrite C D N i t s v
  | _ => [i]

/-- **The prologue** (M3-d): for each parameter candidate (`Cand.par`),
in order, a plain load of its slot at its type, at the slot's declared
alignment, into its temporary. The rewrite puts it first in the entry
block's body (`rwFuncWith`); the selection makes a parameter candidate
only when no edge targets the entry block (`parOk`, `entryFree`), so it
runs once, at the activation's start. Empty with no parameter
candidate. -/
def prologue (N : Nat) (cs : List Cand) : List Inst :=
  cs.filterMap fun c =>
    if c.par then some (.op (.load (promT N c c.ty) (.slot c.slot) c.decl.align .plain)) else none

/-- The prologue of block `l` of `f`: `prologue` at the entry, nothing
elsewhere. -/
def prologueAt (f : Func) (cs : List Cand) (l : Label) : List Inst :=
  if l = f.entry then prologue (Ssa.modulus f) cs else []

/-- A block's body rewritten, from the state at its start. -/
def rwBodyP (C : Std.HashMap SlotId Cand) (D : Claims) (N : Nat) : St → List Inst → List Inst
  | _, [] => []
  | st, i :: is => rwInstP C D N st i ++ rwBodyP C D N (stepC C D st i) is

/-- The number of instructions each instruction of a block's body
becomes (`rwInstP`), from the state at its start. -/
def rwCounts (C : Std.HashMap SlotId Cand) (D : Claims) (N : Nat) : St → List Inst → List Nat
  | _, [] => []
  | st, i :: is => (rwInstP C D N st i).length :: rwCounts C D N (stepC C D st i) is

/-- A block's body positions, each repeated as many times as its
instruction's rewrite has instructions (`rwCounts`): a replaced load
keeps its position, and a write's added `set` takes the write's.
Positions past the counts (a table too long for its block) are kept. -/
def rwExpand : List (Option LinePos) → List Nat → List (Option LinePos)
  | p :: ps, n :: ns => List.replicate n p ++ rwExpand ps ns
  | ps, [] => ps
  | [], _ :: _ => []

/-- **The rewrite's positions** (the rule for passes, `IR/Pos.lean`):
the entry of a label whose first block the rewrite
changes has its body positions expanded (`rwExpand`), after no position
for each instruction of the prologue (`prologueAt`: code no source
construct gives); terminators, every other entry and the table's order
are kept. An aligned table stays aligned. -/
def rwPosWith (f : Func) (σ : Sel) : PosTable :=
  let C := candTab σ.cands
  let N := Ssa.modulus f
  let cnts : Std.HashMap Label (List Nat) :=
    f.blocks.foldl (fun m lb => if m.contains lb.1 then m else
      m.insert lb.1 (rwCounts C σ.claims N (σ.st lb.1) lb.2.body)) {}
  f.pos.map fun lp => match cnts.get? lp.1 with
    | some ns =>
      let pro := List.replicate (prologueAt f σ.cands lp.1).length none
      (lp.1, { lp.2 with body := pro ++ rwExpand lp.2.body ns })
    | none => lp

/-- **The rewrite** of `f` with the choice `σ`: every block's body, from
its start state, the entry block's after the prologue (`prologueAt`),
and the positions in step (`rwPosWith`); the header, labels, parameters
and terminators kept. -/
def rwFuncWith (f : Func) (σ : Sel) : Func :=
  let C := candTab σ.cands
  let N := Ssa.modulus f
  let bs := f.blocks.map fun lb =>
    (lb.1, { lb.2 with body := prologueAt f σ.cands lb.1 ++ rwBodyP C σ.claims N (σ.st lb.1) lb.2.body })
  { f with blocks := bs, pos := rwPosWith f σ }

/-- The rewrite with the checked selection (`selection`). -/
def rwFunc (f : Func) : Func := rwFuncWith f (selection f)

/-- Whether an instruction is an ordinary memory load (`Instr.load`; not a
volatile or atomic one). -/
def Inst.isLoad : Inst → Bool
  | .op (.load ..) => true
  | _ => false

/-- The number of ordinary memory loads of a function (`Inst.isLoad`). -/
def loadCount (f : Func) : Nat := (f.blocks.map fun lb => lb.2.body.countP Inst.isLoad).sum

/-- The unconditional SSA construction (of the non-floating temporaries)
of the raw rewrite: the body the pass reports when it reports a change
(`promote`). Of a function the pass keeps it may differ from the input
by more than renaming (a certified write's added `set`, with no load
replaced). -/
def promoteBody (f : Func) : Func := Ssa.func (rwFunc f)

/-- **Slot promotion (M3-c)**: each function rewritten with its
selection and put back in SSA form of its non-floating temporaries
(`Cfg.SsaIntF`), counted as changed when that removed an ordinary load
(`loadCount`; SSA construction runs only when the rewrite removed one).
It needs that SSA form of its input (the claims'
definitions dominate their reads). The schedule runs it first. -/
def promote : Pass where
  name := "promote"
  prep g := { unit := g }
  run _ f :=
    let r := rwFunc f
    if loadCount r < loadCount f then
      let f' := Ssa.func r
      if h : loadCount f' < loadCount f then
        .changed f' fun e => by rw [e] at h; exact Nat.lt_irrefl _ h
      else .noChange
    else .noChange
  needsSsa := true
  levels := [.O1, .O2, .O3, .Os, .Og]

end VerifiedCC.Compile.Opt
