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
  `b` include `entry` and `a` (the iteration starts from every label);
* the checker refuses a use not dominated by its definition and a
  temporary defined twice;
* C programs (`checkC`): each accepted program of `tests/intake/accept`
  constructs to a unit that passes `Ssa.checkUnit`; `?:` gets a
  parameter for its result (`cond`), and so does the counter of the loop
  that zeroes `int a[100] = {1};` (`agg`).

`tests/regalloc-corpus.sh` runs `tests/regalloc/cond-div.c` (only the
selected arm of a conditional is evaluated, C17 6.5.15p4) and
`tests/regalloc/zero-agg.c` (the zeroing loop) through lean-cc.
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
  { name := ⟨"f", false⟩, sig := ⟨[], some .cint⟩, slots := [], params := [], entry, blocks }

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

/-- A use before its definition in the same block. -/
def useBefore : Func := fn 0
  [(0, blk [] [.op (.set y tx), .op (.set x (c 1))] (.ret (some ⟨.cint, tx⟩)))]

#guard !Ssa.check useBefore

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

/-- Every accepted program without `#include` constructs to SSA form. -/
def checkC : IO PUnit := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs := (← dir.readDir).filter (·.path.extension == some "c")
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut n := 0
  for f in cs do
    let src ← IO.FS.readFile f.path
    if (src.splitOn "#include").length > 1 then continue
    match middleOf src with
    | .error e => throw (IO.userError s!"{f.path}: {e}")
    | .ok g =>
      unless Ssa.checkUnit g do throw (IO.userError s!"{f.path}: the constructed unit fails Ssa.check")
      n := n + 1
  if n == 0 then throw (IO.userError "no program checked")

#eval checkC

end VerifiedCC.Compile.SsaTests
