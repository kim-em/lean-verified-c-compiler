/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Cfg.Ssa
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of SSA construction (`Compile/Ssa.lean`) and its checker (`IR/Cfg/Ssa.lean`)

Independent of the proofs (`Proof/Ssa`). Direct `Cfg` tests
(docs/design/SSA.md, sections 2, 3.1 and 6.1):

* `loop`: a loop-carried temporary gets a parameter at the loop's head,
  the back edge passes its updated version, and the output passes
  `Ssa.check` (the input, which assigns it twice, does not);
* `diamond`: a join whose edges pass one version gets a parameter that
  is trivial and removed;
* `selfLoop`: in an unreachable self-loop containing `x := x + 1`, the
  head's parameter for `x` has only the assignment's result as incoming
  value, so it is removed as trivial and the assignment becomes
  `x₁ := x₁ + 1`: a destination that is its own operand (SSA.md 6.1);
* `noPred`, `deadCycle`: a predecessor-free block that uses `x`, and a
  two-block unreachable cycle passing `x` round it, keep their
  parameters (no incoming value to replace them with);
* `undefRet`: a first block returning an otherwise undefined temporary
  reads version 0, the temporary itself;
* `entryLoop`: an entry with a predecessor gets a fresh, parameterless
  entry block jumping to it with version 0, and the back edge passes
  the updated version;
* `deadPred`: `entry → live` and an unreachable `dead → live`; a
  definition in `entry` used in `live` passes the check (the greatest
  dominator solution, over the reachable predecessors);
* `domLoop`: `entry → a → b` with a self-loop at `b`: the dominators of
  `b` include `entry` and `a` (the greatest solution);
* the checker refuses a use not dominated by its definition (in a
  return, `notDominated`, and in a branch's edge argument,
  `edgeNotDominated`) and a
  temporary defined twice; `dupParam`: a block listing a parameter twice
  is refused by the checker and returned unchanged by construction;
* `loopDiamond`: a loop whose body is a diamond, both joins receiving
  `x` unchanged; the two removals chain, and the return reads the entry's
  definition;
* `bothParams`: a join with an original parameter and an added one; each
  incoming edge passes its renamed original argument first and its own
  version of the added one after it;
* `sameTarget`: a branch whose two edges target one block keeps each
  edge's own argument for the original parameter; `branchDef`: a branch
  edge straight to a join passes the branch block's definition to the
  join's new parameter;
* `mixed`: at a join where an integer and a floating temporary are
  both live, only the integer gets a parameter; the floating one keeps
  its identity, and `ShapeExtra` still holds;
* `floatTwice`: a floating temporary defined twice stays so, and the
  output fails the checker (the premise `FloatSsa` of
  `Proof.Ssa.construct_ssa`); `intTwice`, the same with an integer,
  passes it after construction; `floatArm`, a floating temporary
  defined once in one arm and used after the join, keeps its one
  definition and fails the checker on dominance;
* `twoLoops`: construction of selected functions (`Compile.ssaSel`)
  constructs `f` and leaves `g`, a copy not in SSA form, as it was
  (compared by their printed forms and SSA verdicts); selecting none or
  every function gives the unit's functions or `ssa`'s;
* C programs: `?:` gets a parameter for its result (`cond`), and so does
  the counter of the loop that zeroes `int a[100] = {1};` (`agg`); a
  pointer-valued `?:`, one arm a null pointer constant or not, gets a
  pointer-typed parameter (`condPtr`), and `d ? -1 : 4294967299UL` an
  `unsigned long` one (`condConv`); every
  program of `RegallocTests.checkCorpus` passes `Ssa.checkUnit` after the
  middle end (run by tests/regalloc-corpus.sh, on the driver's
  preprocessed inputs).

`tests/regalloc-corpus.sh` runs `tests/regalloc/cond-div.c` (only the
selected arm of a conditional is evaluated, C17 6.5.15p4) and
`tests/regalloc/zero-agg.c` (the zeroing loop) and
`tests/regalloc/cond-ptr.c` (the pointer-valued conditionals, both
outcomes) and `tests/regalloc/cond-conv.c` (the converted conditional,
both outcomes) through lean-cc.
-/

namespace VerifiedCC.Compile.SsaTests

open VerifiedCC.IR VerifiedCC.IR.Cfg

def x : Temp .cint := ⟨0⟩
def y : Temp .cint := ⟨1⟩
def ax : ATemp := ⟨.cint, x⟩
def c (n : Nat) : Expr .cint := .const (s := true) (w := .b32) (BitVec.ofNat 32 n)
def tx : Expr .cint := .temp x

def blk (params : List ATemp) (body : List Inst) (term : Term) : Block := { params, body, term }
def go (l : IR.Label) : Term := .jump ⟨l, []⟩

def fn (entry : IR.Label) (blocks : List (IR.Label × Block)) : Func :=
  { name := ⟨"f", false⟩, sig := { params := [], ret := some .cint }, slots := [], params := [], entry, blocks }

def ssaOf (f : Func) : Func := Compile.Ssa.func f

def paramsOf (f : Func) (l : IR.Label) : List ATemp := ((f.block l).map (·.params)).getD []

/-- The index of every temporary a version list names. -/
def idxs (xs : List ATemp) : List Nat := xs.map (·.2.idx)

/-! ### Loop-carried temporaries -/

/-- `x := 0; while (x < 10) x := x + 1; return x`. -/
def loop : Func := fn 0
  [(0, blk [] [.op (.set x (c 0))] (go 1)),
   (1, blk [] [] (.branch (.cmp .lt tx (c 10)) ⟨2, []⟩ ⟨3, []⟩)),
   (2, blk [] [.op (.set x (.bin .add tx (c 1)))] (go 1)),
   (3, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard (paramsOf (ssaOf loop) 1).length == 1
#guard (paramsOf (ssaOf loop) 0).isEmpty && (paramsOf (ssaOf loop) 2).isEmpty && (paramsOf (ssaOf loop) 3).isEmpty
#guard Ssa.check (ssaOf loop)
#guard !Ssa.check loop

/-- The back edge passes the version the body defines, the entry edge the
one the entry defines, and the two differ. -/
def edgeArgIdx (f : Func) (l : IR.Label) : List Nat :=
  match f.block l with
  | some { term := .jump e, .. } => e.args.filterMap fun a => match a with
    | ⟨_, .temp t⟩ => some t.idx
    | _ => none
  | _ => []

#guard (edgeArgIdx (ssaOf loop) 0).length == 1 && (edgeArgIdx (ssaOf loop) 2).length == 1 &&
  edgeArgIdx (ssaOf loop) 0 != edgeArgIdx (ssaOf loop) 2

/-! ### Trivial parameters -/

/-- `x := 1; if (y) {} else {}; return x`: the join's parameter for `x`
receives one version on both edges, and is removed. -/
def diamond : Func := fn 0
  [(0, blk [] [.op (.set x (c 1))] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
   (1, blk [] [] (go 3)),
   (2, blk [] [] (go 3)),
   (3, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard (paramsOf (ssaOf diamond) 3).isEmpty
#guard Ssa.check (ssaOf diamond)

/-- `x := 1`, then a loop whose body is a diamond, both joins receiving
`x` unchanged; `x` is returned after the loop. The inner join's parameter
is removed first (its arms pass the head's version), then the head's (its
incoming versions are the entry's and, now, its own): the return must
read the entry's definition. -/
def loopDiamond : Func := fn 0
  [(0, blk [] [.op (.set x (c 1))] (go 1)),
   (1, blk [] [] (.branch (.temp y) ⟨2, []⟩ ⟨3, []⟩)),
   (2, blk [] [] (go 4)),
   (3, blk [] [] (go 4)),
   (4, blk [] [] (.branch (.temp y) ⟨1, []⟩ ⟨5, []⟩)),
   (5, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard (paramsOf (ssaOf loopDiamond) 1).isEmpty && (paramsOf (ssaOf loopDiamond) 4).isEmpty
#guard match (ssaOf loopDiamond).block 5, (ssaOf loopDiamond).block 0 with
  | some { term := .ret (some ⟨_, .temp t⟩), .. }, some { body := [.op (.set d _)], .. } => t.idx == d.idx
  | _, _ => false
#guard Ssa.check (ssaOf loopDiamond)

/-! ### Original and added parameters -/

def pt : Temp .cint := ⟨2⟩
def ap : ATemp := ⟨.cint, pt⟩

/-- A join `3` with an original parameter `p`, receiving `y` from each
arm, and `x` defined differently in each arm and live at the join: the
join gets a parameter for `x` after `p`. -/
def bothParams : Func := fn 0
  [(0, blk [] [] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
   (1, blk [] [.op (.set y (c 5)), .op (.set x (c 10))] (.jump ⟨3, [⟨.cint, .temp y⟩]⟩)),
   (2, blk [] [.op (.set y (c 6)), .op (.set x (c 20))] (.jump ⟨3, [⟨.cint, .temp y⟩]⟩)),
   (3, blk [ap] [] (.ret (some ⟨.cint, .bin .add tx (.temp pt)⟩)))]

/-- The destinations of block `l`'s assignments, in order. -/
def dests (f : Func) (l : IR.Label) : List Nat :=
  match f.block l with
  | some b => b.body.filterMap fun | .op (.set d _) => some d.idx | _ => none
  | none => []

#guard (paramsOf (ssaOf bothParams) 3).length == 2
/- Each arm's edge passes its own `y` (the original argument, renamed)
first, then its own `x` (the added one): the versions its body defines,
in that order. -/
#guard edgeArgIdx (ssaOf bothParams) 1 == dests (ssaOf bothParams) 1 &&
  edgeArgIdx (ssaOf bothParams) 2 == dests (ssaOf bothParams) 2 &&
  (dests (ssaOf bothParams) 1).length == 2 && dests (ssaOf bothParams) 1 != dests (ssaOf bothParams) 2
/- The join's first parameter is a version of `p`, its second a version
of `x` (version `k` of `y` has index `y.idx + N * k`), both new. -/
def modOf (f : Func) : Nat := Compile.Ssa.modulus (Compile.Ssa.pre f)
#guard match paramsOf (ssaOf bothParams) 3 with
  | [p, q] => p.2.idx % modOf bothParams == pt.idx && q.2.idx % modOf bothParams == x.idx &&
      p.2.idx != pt.idx && q.2.idx != x.idx
  | _ => false
#guard Ssa.check (ssaOf bothParams)

/-- A branch whose two edges target one block with different arguments
for its original parameter `p`: `y` on one, `x` on the other. -/
def sameTarget : Func := fn 0
  [(0, blk [] [.op (.set y (c 5)), .op (.set x (c 6))] (.branch (.temp y) ⟨1, [⟨.cint, .temp y⟩]⟩ ⟨1, [⟨.cint, tx⟩]⟩)),
   (1, blk [ap] [] (.ret (some ⟨.cint, .temp pt⟩)))]

/-- The temporaries each edge of a branch passes. -/
def branchArgIdx (f : Func) (l : IR.Label) : List Nat × List Nat :=
  let idx := fun (e : Edge) => e.args.filterMap fun a => match a with
    | ⟨_, .temp t⟩ => some t.idx
    | _ => none
  match f.block l with
  | some { term := .branch _ t e, .. } => (idx t, idx e)
  | _ => ([], [])

/- Each edge keeps its own argument, renamed: the true edge the version of
`y` the body defines, the false edge that of `x`; the join gets no new
parameter. -/
#guard match dests (ssaOf sameTarget) 0 with
  | [dy, dx] => branchArgIdx (ssaOf sameTarget) 0 == ([dy], [dx]) && dy != dx
  | _ => false
#guard (paramsOf (ssaOf sameTarget) 1).length == 1
#guard Ssa.check (ssaOf sameTarget)

/-! ### Unreachable code -/

/-- `return 0`, and an unreachable self-loop `1: x := x + 1; goto 1`
reading `x` live round it. -/
def selfLoop : Func := fn 0
  [(0, blk [] [] (.ret (some ⟨.cint, c 0⟩))),
   (1, blk [] [.op (.set x (.bin .add tx (c 1)))] (go 1))]

/-- The self-loop's head has no parameter left, and its assignment reads
and writes one temporary. -/
def aliased (f : Func) : Bool :=
  match f.block 1 with
  | some { params := [], body := [.op (.set d (.bin .add (.temp s) _))], .. } => d.idx == s.idx && d.idx != x.idx
  | _ => false

#guard aliased (ssaOf selfLoop)
#guard Ssa.check (ssaOf selfLoop)

/-- An unreachable, predecessor-free block that returns `x`. -/
def noPred : Func := fn 0
  [(0, blk [] [] (.ret (some ⟨.cint, c 0⟩))),
   (1, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard (paramsOf (ssaOf noPred) 1).length == 1

/-- An unreachable two-block cycle passing `x` and `y` round it, then
returning `x`: the head keeps a parameter for each (their only incoming
versions are the parameters themselves, which removal leaves). -/
def deadCycle : Func := fn 0
  [(0, blk [] [] (.ret (some ⟨.cint, c 0⟩))),
   (1, blk [] [] (.branch (.temp y) ⟨2, []⟩ ⟨3, []⟩)),
   (2, blk [] [] (go 1)),
   (3, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard (paramsOf (ssaOf deadCycle) 1).length == 2
#guard Ssa.check (ssaOf deadCycle)

/-! ### The entry -/

/-- `return x`, `x` never assigned: version 0, the temporary itself. -/
def undefRet : Func := fn 0 [(0, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard match (ssaOf undefRet).block 0 with
  | some { term := .ret (some ⟨_, .temp t⟩), .. } => t.idx == x.idx
  | _ => false

/-- `0: if (x < 10) { x := x + 1; goto 0 } return x`: the entry is the
loop's head. -/
def entryLoop : Func := fn 0
  [(0, blk [] [] (.branch (.cmp .lt tx (c 10)) ⟨1, []⟩ ⟨2, []⟩)),
   (1, blk [] [.op (.set x (.bin .add tx (c 1)))] (go 0)),
   (2, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard (ssaOf entryLoop).entry == 3
#guard (paramsOf (ssaOf entryLoop) 3).isEmpty && (paramsOf (ssaOf entryLoop) 0).length == 1
#guard edgeArgIdx (ssaOf entryLoop) 3 == [x.idx]
#guard (edgeArgIdx (ssaOf entryLoop) 1).length == 1 && edgeArgIdx (ssaOf entryLoop) 1 != [x.idx]
#guard Ssa.check (ssaOf entryLoop)

/-! ### Dominators -/

/-- `0: x := 1; goto 1`, `1: return x`, and an unreachable `2: goto 1`. -/
def deadPred : Func := fn 0
  [(0, blk [] [.op (.set x (c 1))] (go 1)),
   (1, blk [] [] (.ret (some ⟨.cint, tx⟩))),
   (2, blk [] [] (go 1))]

#guard Ssa.check deadPred
#guard Ssa.reach deadPred == [0, 1]
#guard ((Ssa.doms deadPred (Ssa.reach deadPred)).getD 1 []).toArray.qsort (· < ·) == #[0, 1]

/-- `0 → 1 → 2`, a self-loop at `2`. -/
def domLoop : Func := fn 0
  [(0, blk [] [] (go 1)),
   (1, blk [] [] (go 2)),
   (2, blk [] [] (.branch (.temp y) ⟨2, []⟩ ⟨3, []⟩)),
   (3, blk [] [] (.ret none))]

#guard ((Ssa.doms domLoop (Ssa.reach domLoop)).getD 2 []).toArray.qsort (· < ·) == #[0, 1, 2]
#guard ((Ssa.doms domLoop (Ssa.reach domLoop)).getD 3 []).toArray.qsort (· < ·) == #[0, 1, 2, 3]

/-- A use in `2` of a definition in `1`, which `0 → 2` bypasses. -/
def notDominated : Func := fn 0
  [(0, blk [] [] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
   (1, blk [] [.op (.set x (c 1))] (go 2)),
   (2, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard !Ssa.check notDominated
#guard Ssa.check (ssaOf notDominated)

/-- `x` defined in the branch block, redefined on one arm, and returned
at the join: the join's new parameter receives, on the direct edge, the
branch block's definition of `x`, and on the other the arm's. -/
def branchDef : Func := fn 0
  [(0, blk [] [.op (.set x (c 1))] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
   (1, blk [] [.op (.set x (c 2))] (go 2)),
   (2, blk [] [] (.ret (some ⟨.cint, tx⟩)))]

#guard match dests (ssaOf branchDef) 0, dests (ssaOf branchDef) 1 with
  | [d0], [d1] => branchArgIdx (ssaOf branchDef) 0 == ([], [d0]) && edgeArgIdx (ssaOf branchDef) 1 == [d1] &&
      d0 != d1 && d0 != x.idx
  | _, _ => false
#guard (paramsOf (ssaOf branchDef) 2).length == 1
#guard Ssa.check (ssaOf branchDef)

/-- An edge argument not dominated by its definition: `3` branches to
`4` passing `x`, which only the path through `1` defines. -/
def edgeNotDominated : Func := fn 0
  [(0, blk [] [] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
   (1, blk [] [.op (.set x (c 1))] (go 3)),
   (2, blk [] [] (go 3)),
   (3, blk [] [] (.branch (.temp y) ⟨4, [⟨.cint, tx⟩]⟩ ⟨4, [⟨.cint, c 0⟩]⟩)),
   (4, blk [ap] [] (.ret (some ⟨.cint, .temp pt⟩)))]

#guard Cfg.checkFunc edgeNotDominated && !Ssa.check edgeNotDominated

/-- A use before its definition in the same block. -/
def useBefore : Func := fn 0
  [(0, blk [] [.op (.set y tx), .op (.set x (c 1))] (.ret (some ⟨.cint, tx⟩)))]

#guard !Ssa.check useBefore

/-- A block listing `x` twice as a parameter, its incoming edge passing
two different values: two definitions at one site. The checker refuses
it, and SSA construction returns it unchanged (`Ssa.ok`, distinct block
parameters). -/
def dupParam : Func := fn 0
  [(0, blk [] [] (.jump ⟨1, [⟨.cint, c 1⟩, ⟨.cint, c 2⟩]⟩)),
   (1, blk [ax, ax] [] (.ret (some ⟨.cint, tx⟩)))]

#guard Cfg.checkFunc dupParam
#guard !Ssa.check dupParam
#guard reprStr (ssaOf dupParam) == reprStr dupParam

/-! ### Floating temporaries -/

/-- A floating temporary, loaded from slot 0 before a diamond and stored
after it, live at the join with `x`, which one arm assigns. -/
def fx : Temp (.flt .f64) := ⟨2⟩

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

def mixed : Func :=
  { fn 0
      [(0, blk [] [.op (.load fx (.slot 0) 8 .plain), .op (.set x (c 1))] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
       (1, blk [] [.op (.set x (c 2))] (go 3)),
       (2, blk [] [] (go 3)),
       (3, blk [] [.op (.store (.slot 0) (.temp fx) 8)] (.ret (some ⟨.cint, tx⟩)))]
    with slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 }] }

def unitOf (f : Func) : Cfg.Unit := { target := "x86_64", globals := [], decls := [], funcs := [f] }

/- The pipeline's check after the middle end is the back end's premise
(`Backend.ready`), with no x86-64 check of its own: `edgeNotDominated`'s
unit fails x86-64's (`ShapeExtra`), and passes with a back end whose
premise accepts every unit. -/
#guard !(Compile.checkLinearised Backend.x64 (unitOf edgeNotDominated)).toBool &&
  (Compile.checkLinearised { Backend.x64 with ready := fun _ => true } (unitOf edgeNotDominated)).toBool

/-- The join gets one parameter, for `x`, an integer; the load still
defines and the store still reads `fx` itself (not renamed); selection's
premise holds. -/
def storedIdx (f : Func) (l : IR.Label) : List Nat :=
  match f.block l with
  | some b => b.body.filterMap fun
    | .op (.store _ (.temp t) _) => some t.idx
    | _ => none
  | none => []

#guard Cfg.checkFunc mixed && Backend.X64.Select.ShapeExtra.check (unitOf mixed)
#guard (paramsOf (ssaOf mixed) 3).map (·.1) == [.cint]
#guard storedIdx (ssaOf mixed) 3 == [fx.idx]
/-- The destinations of block `l`'s loads. -/
def loadIdx (f : Func) (l : IR.Label) : List Nat :=
  match f.block l with
  | some b => b.body.filterMap fun
    | .op (.load d _ _ _) => some d.idx
    | _ => none
  | none => []

/- The load still defines `fx` itself, the temporary the store reads. -/
#guard loadIdx (ssaOf mixed) 0 == [fx.idx]
#guard Backend.X64.Select.ShapeExtra.check (unitOf (ssaOf mixed))

/-- `fx` loaded in both blocks of a chain: a floating temporary with two
definitions. Construction keeps both (floats are not renamed), so the
output is not in SSA form; `Proof.Ssa.construct_ssa` excludes this input
by its premise `FloatSsa`, and the integer version of the same chain is
in SSA form after construction. -/
def floatTwice : Func :=
  { fn 0
      [(0, blk [] [.op (.load fx (.slot 0) 8 .plain)] (go 1)),
       (1, blk [] [.op (.load fx (.slot 0) 8 .plain), .op (.store (.slot 0) (.temp fx) 8)] (.ret (some ⟨.cint, c 0⟩)))]
    with slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 }] }

def intTwice : Func :=
  { fn 0
      [(0, blk [] [.op (.load x (.slot 0) 4 .plain)] (go 1)),
       (1, blk [] [.op (.load x (.slot 0) 4 .plain), .op (.store (.slot 0) (.temp x) 4)] (.ret (some ⟨.cint, tx⟩)))]
    with slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 }] }

#guard Cfg.checkFunc floatTwice && !Ssa.check (ssaOf floatTwice)

/-- The instructions of `u` that define register `r`. -/
def mxDefs (u : Backend.X64.Mx.Unit) (r : Backend.X64.Mx.VReg) : Nat :=
  (u.funcs.flatMap fun f => f.blocks.flatMap (·.2.body)).countP (·.defs.contains r)

/- Past selection too (SSA.md S3): the constructed `floatTwice` is well formed
(`Cfg.checkFunc`) and passes the pipeline's checks after construction (`checkLinearised`), and selection
gives `fx`'s one virtual register two definitions, so the allocator sees
it outside machine SSA. -/
#guard Cfg.checkFunc (ssaOf floatTwice) && (Compile.checkLinearised Backend.x64 (unitOf (ssaOf floatTwice))).toBool
#guard mxDefs (Backend.X64.select (unitOf (ssaOf floatTwice))) (Backend.X64.Select.tempReg fx) == 2

/-- `fx` loaded in one arm of a diamond and stored after the join: one
definition, not dominating the use. Construction gives the join no
parameter for it, so the output keeps the one definition and still fails
`Ssa.check`, on dominance (`mixed`, whose load precedes the diamond,
passes it). -/
def floatArm : Func :=
  { fn 0
      [(0, blk [] [] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
       (1, blk [] [.op (.load fx (.slot 0) 8 .plain)] (go 3)),
       (2, blk [] [] (go 3)),
       (3, blk [] [.op (.store (.slot 0) (.temp fx) 8)] (.ret (some ⟨.cint, c 0⟩)))]
    with slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 }] }

/-- The definition sites of `t` in `f`. -/
def siteCount (f : Func) (t : ATemp) : Nat := ((Ssa.defSites f).filter (·.1 == t)).length

#guard Cfg.checkFunc floatArm && Cfg.checkFunc (ssaOf floatArm)
#guard siteCount (ssaOf floatArm) ⟨.flt .f64, fx⟩ == 1 && !Ssa.check (ssaOf floatArm)
#guard Ssa.check (ssaOf mixed)
#guard Cfg.checkFunc intTwice && !Ssa.check intTwice && Ssa.check (ssaOf intTwice)

/-! ### C programs -/

def middleOf (src : String) : Except String Cfg.Unit := do
  let p ← Lc.LowerTests.parse src
  match lower p with
  | .ok lc => pure (middle lc)
  | .error e => throw s!"not lowered: {reprStr e}"

/-- The number of block parameters of the unit's functions. -/
def paramCount (g : Cfg.Unit) : Nat := (g.funcs.map fun f => (f.blocks.map (·.2.params.length)).sum).sum

def cond : String := "int pick(int d) { return d ? 100 / d : 210 / (5 - d); }"
def agg : String := "int agg(int k) { int a[100] = {1}; a[k] = 5; return a[0] + a[99]; }"

#guard match middleOf cond with
  | .ok g => Ssa.checkUnit g && paramCount g == 1
  | .error _ => false

#guard match middleOf agg with
  | .ok g => Ssa.checkUnit g && paramCount g ≥ 1
  | .error _ => false

/-- The number of pointer-typed block parameters of the unit's functions. -/
def ptrParamCount (g : Cfg.Unit) : Nat :=
  (g.funcs.map fun f => (f.blocks.map fun lb => (lb.2.params.filter (·.1 == .ptr)).length).sum).sum

/-- tests/regalloc/cond-ptr.c: each conditional's result is a pointer,
in `nul` with a null pointer constant arm. -/
def condPtr : String :=
  "int sel(int d) { int a = 1, b = 2; int *p = d ? &a : &b; *p = 40; return a + b; }
   int nul(int d) { int a = 7; int *p = d ? &a : 0; return p ? *p : -1; }"

/-- tests/regalloc/cond-conv.c: `d ? -1 : 4294967299UL` has type `unsigned long`
(C17 6.5.15p5, the usual arithmetic conversions), and so has the join's
parameter. -/
def condConv : String := "unsigned long conv(int d) { return d ? -1 : 4294967299UL; }"

def paramTys (g : Cfg.Unit) : List Sty :=
  g.funcs.flatMap fun f => f.blocks.flatMap fun lb => lb.2.params.map (·.1)

#guard match middleOf condConv with
  | .ok g => Ssa.checkUnit g && paramTys g == [.int .b64 false]
  | .error _ => false

#guard match middleOf condPtr with
  | .ok g => Ssa.checkUnit g && ptrParamCount g == 2
  | .error _ => false


/-! ### The temp entry parameter (`Func.resParam`)

The temp entry parameter is defined at the entry, before every
instruction: the modulus reserves its index even when the body never
mentions it, so no renamed definition lands on it; and `Ssa.check`
counts its binding as a definition site, so a body that assigns it again
fails, for a floating temporary (which construction does not rename)
too; and an entry that is a loop's head passes the entry binding,
version 0, from the added entry into the join, while a floating one
never assigned keeps its one definition site, moved to the added entry
(`resLoopF`). -/

/-- A function whose temp entry parameter is `r`, at the start of its
ABI parameter list. -/
def resFn (r : ATemp) (ret : Sty) (blocks : List (IR.Label × Block)) : Func :=
  { fn 0 blocks with resParam := some r, sig := { params := [r.1], ret := some ret } }

def p0 : Temp .ptr := ⟨0⟩

/-- `resParam := ptr#2`; `ptr#0 := null; return ptr#0`. -/
def resUnused : Func :=
  resFn ⟨.ptr, ⟨2⟩⟩ .ptr [(0, blk [] [.op (.set p0 .null)] (.ret (some ⟨.ptr, .temp p0⟩)))]

#guard Cfg.checkFunc resUnused && Ssa.check resUnused
#guard modOf resUnused == 3
#guard Ssa.check (ssaOf resUnused)
#guard match (ssaOf resUnused).block 0 with
  | some { body := [.op (.set d .null)], term := .ret (some ⟨_, .temp t⟩), .. } => d.idx == t.idx && d.idx != 2
  | _ => false

def rf : Temp (.flt .f64) := ⟨0⟩

/-- `resParam := f64#0`; `f64#0 := 0.0; return f64#0`. -/
def resOverF : Func :=
  resFn ⟨.flt .f64, rf⟩ (.flt .f64) [(0, blk [] [.op (.set rf (.fconst 0))] (.ret (some ⟨.flt .f64, .temp rf⟩)))]

#guard Cfg.checkFunc resOverF
#guard siteCount resOverF ⟨.flt .f64, rf⟩ == 2 && !Ssa.check resOverF
#guard !Ssa.check (ssaOf resOverF)
-- Without the entry binding, the same body is in SSA form.
#guard Ssa.check { resOverF with resParam := none, sig := { params := [], ret := some (.flt .f64) } }

/-- `resParam := int#0`; `x := 1; return x`: construction renames the
assignment, away from the entry binding. -/
def resOverI : Func :=
  resFn ax .cint [(0, blk [] [.op (.set x (c 1))] (.ret (some ⟨.cint, tx⟩)))]

#guard Cfg.checkFunc resOverI && !Ssa.check resOverI && Ssa.check (ssaOf resOverI)
-- The return reads the renamed assignment's destination, not the entry binding.
#guard match (ssaOf resOverI).block 0 with
  | some { body := [.op (.set d _)], term := .ret (some ⟨_, .temp t⟩), .. } => d.idx == t.idx && d.idx != x.idx
  | _ => false

/-- `resParam := ptr#0`; `0: if (y) { ptr#0 := null; goto 0 } return
ptr#0`: the entry is the loop's head, so construction adds an entry
that passes version 0, the entry binding, to the join's parameter. -/
def resLoop : Func :=
  resFn ⟨.ptr, p0⟩ .ptr
    [(0, blk [] [] (.branch (.temp y) ⟨1, []⟩ ⟨2, []⟩)),
     (1, blk [] [.op (.set p0 .null)] (go 0)),
     (2, blk [] [] (.ret (some ⟨.ptr, .temp p0⟩)))]

#guard Cfg.checkFunc resLoop && !Ssa.check resLoop
#guard (ssaOf resLoop).entry == 3 && (ssaOf resLoop).resParam == some ⟨.ptr, p0⟩
#guard edgeArgIdx (ssaOf resLoop) 3 == [p0.idx] && idxs (paramsOf (ssaOf resLoop) 0) != [p0.idx]
#guard (paramsOf (ssaOf resLoop) 0).length == 1 && (edgeArgIdx (ssaOf resLoop) 1).length == 1 &&
  edgeArgIdx (ssaOf resLoop) 1 != [p0.idx]
#guard Ssa.check (ssaOf resLoop)
-- The join's parameter is what the return reads, and the back edge passes
-- the overwrite's destination.
#guard match paramsOf (ssaOf resLoop) 0, (ssaOf resLoop).block 2 with
  | [q], some { term := .ret (some ⟨_, .temp t⟩), .. } => q.2.idx == t.idx && q.2.idx != p0.idx
  | _, _ => false
#guard match (ssaOf resLoop).block 1 with
  | some { body := [.op (.set d .null)], .. } => edgeArgIdx (ssaOf resLoop) 1 == [d.idx] && d.idx != p0.idx
  | _ => false

/-- `resParam := f64#0`; `0: if (y) goto 0; return f64#0`: a floating
temp entry parameter, never assigned, live round the entry's back edge.
Construction adds an entry (2), and the temporary's one definition site
moves there; the old entry still reads it, unrenamed. -/
def resLoopF : Func :=
  resFn ⟨.flt .f64, rf⟩ (.flt .f64)
    [(0, blk [] [] (.branch (.temp y) ⟨0, []⟩ ⟨1, []⟩)),
     (1, blk [] [] (.ret (some ⟨.flt .f64, .temp rf⟩)))]

#guard Cfg.checkFunc resLoopF && Ssa.check resLoopF
#guard (ssaOf resLoopF).entry == 2 && Ssa.check (ssaOf resLoopF)
#guard ((Ssa.defSites (ssaOf resLoopF)).filter (·.1 == ⟨.flt .f64, rf⟩)).map (·.2) == [(2, none)]
#guard (paramsOf (ssaOf resLoopF) 0).isEmpty
#guard match (ssaOf resLoopF).block 1 with
  | some { term := .ret (some ⟨_, .temp t⟩), .. } => t.idx == rf.idx
  | _ => false

/-! ### `Term.ret`'s `first` (milestone 9, PR 1a)

The passes that rebuild a return keep its `first` list exactly, in
order: constant folding (`Opt.mapTerm`, here with an expression that
folds) and SSA renaming (`Ssa.rwTerm`, with a renamed operand). The
x86-64 shape check (`ShapeExtra.check`, run by `checkLinearised`)
refuses a one-block unit whose return has a nonempty `first`, and takes
the same unit with `first = []`. -/

def firstOf : Term → List SlotId
  | .ret _ first => first
  | _ => []

#guard firstOf (Opt.mapTerm Opt.foldE (.ret (some ⟨.cint, .bin .add (c 1) (c 2)⟩) [0, 1])) == [0, 1]
#guard match Opt.mapTerm Opt.foldE (.ret (some ⟨.cint, .bin .add (c 1) (c 2)⟩) [0, 1]) with
  | .ret (some ⟨_, .const _⟩) _ => true
  | _ => false
#guard firstOf (Ssa.rwTerm 1 (fun _ => []) ((∅ : Ssa.Env).insert ax 5) (.ret (some ⟨.cint, tx⟩) [0, 1])) == [0, 1]
#guard match Ssa.rwTerm 1 (fun _ => []) ((∅ : Ssa.Env).insert ax 5) (.ret (some ⟨.cint, tx⟩) [0, 1]) with
  | .ret (some ⟨_, .temp t⟩) _ => t.idx != x.idx
  | _ => false

def retFirst (first : List SlotId) : Func :=
  fn 0 [(0, blk [] [] (.ret (some ⟨.cint, c 7⟩) first))]

#guard Backend.X64.Select.ShapeExtra.check (unitOf (retFirst []))
#guard !Backend.X64.Select.ShapeExtra.check (unitOf (retFirst [0]))

/-! ### Construction of selected functions (`Compile.ssaSel`) -/

/-- Two copies of `loop`, which assigns `x` twice (not in SSA form),
named `f` and `g`. -/
def twoLoops : Cfg.Unit := { unitOf loop with funcs := [loop, { loop with name := ⟨"g", false⟩ }] }

def isF (f : Func) : Bool := f.name.name == "f"

def same (f f' : Func) : Bool := toString (repr f) == toString (repr f')

/- Selecting `f`: `f` is constructed (in SSA form, printed as `ssaOf
loop`), `g` is left as it was (printed the same, still not in SSA
form). -/
#guard (ssaSel isF twoLoops).funcs.map Ssa.check == [true, false]
#guard match (ssaSel isF twoLoops).funcs with
  | [f, g] => same f (ssaOf loop) && same g { loop with name := ⟨"g", false⟩ }
  | _ => false
/- Selecting none leaves the unit's functions as they are; selecting
every one is `ssa` (compared printed, with the lengths); the unit's other
fields are kept. -/
def sameList (fs fs' : List Func) : Bool := fs.length == fs'.length && (fs.zip fs').all fun p => same p.1 p.2

/-- The unit's other fields, printed. -/
def rest (g : Cfg.Unit) : String := toString (repr { g with funcs := [] })

#guard sameList (ssaSel (fun _ => false) twoLoops).funcs twoLoops.funcs
#guard sameList (ssaSel (fun _ => true) twoLoops).funcs (ssa twoLoops).funcs
#guard [isF, fun _ => false, fun _ => true].all fun q => rest (ssaSel q twoLoops) == rest twoLoops
#guard Ssa.checkUnit (ssaSel (fun _ => true) twoLoops) && !Ssa.checkUnit (ssaSel isF twoLoops)

end VerifiedCC.Compile.SsaTests
