/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.CmpBranch
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of compare-and-branch (B3)

docs/design/OPT.md, section 3.3, *B3*.

* On functions built by hand: a block ending `x := cmp op a b` and a
  branch on `x`, with `x` read nowhere else, becomes a branch on the
  comparison, and the function is reported changed, one expression node
  smaller; the instructions before the assignment are kept. Each negative
  fixture is left exactly as it is and reported unchanged: `x` read again
  (by another block, or by an edge argument of the branch), the
  assignment not last, the branch on another temporary (or on a
  temporary of the same index and another type), `x` read by its own
  comparison, and a floating comparison.
* An undefined comparison: one whose operands are indeterminate does not
  evaluate (`Expr.eval` is `none`: it is undefined, not an indeterminate
  value), so the input's assignment of it has no instruction step and
  is undefined (`Cfg.Step.opUB`, its only step), and so is the output's
  branch on it (`Cfg.Step.branchUB`, its only step): both go to
  `.wrong`, silently (`src_undef`, `tgt_undef`). The assignment never
  stores an indeterminate value for the input's branch to read.
* On lowered C: `if (a < b)`, a loop's condition and the first
  comparison of an `&&` (the second's value is passed to a join block)
  become branches on comparisons; a comparison stored in a variable (a
  slot) is not a candidate. The pass runs at every level but
  `O0`, after slot promotion and constant folding.
-/

namespace VerifiedCC.Proof.Opt.CmpBranchTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt VerifiedCC.Sem

/-! ## Functions built by hand -/

/-- The `int` temporary `n`. -/
def tmp (n : Nat) : Expr .cint := .temp ⟨n⟩

/-- An `int` constant. -/
def ci (n : Int) : Expr .cint := .const (BitVec.ofInt 32 n)

def eT : Cfg.Edge := { target := 1, args := [] }
def eF : Cfg.Edge := { target := 2, args := [] }

/-- The comparison `t2 < t3`. -/
def cmp23 : Expr .cint := .cmp .lt (tmp 2) (tmp 3)

/-- The unit of `int f(void) { return 0; }` with its function's blocks
replaced by `bs` and its positions by `pos`. -/
def withBlocks (bs : List (IR.Label × Cfg.Block)) (pos : PosTable := []) : Cfg.Unit :=
  let base := match VerifiedCC.IR.Lc.LowerTests.lowerSrc "int f(void) { return 0; }" with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  { base with funcs := base.funcs.map fun f => { f with blocks := bs, pos } }

/-- Two returning blocks, the branch's targets; the first returns `r`. -/
def rets (r : Expr .cint := ci 1) : List (IR.Label × Cfg.Block) :=
  [(1, { params := [], body := [], term := .ret (some ⟨.cint, r⟩) }),
   (2, { params := [], body := [], term := .ret (some ⟨.cint, ci 2⟩) })]

/-- The pass leaves unit `g` exactly as it is, and reports it unchanged. -/
def keeps (g : Cfg.Unit) : Bool :=
  (cmpbr.apply g).2 == ("cmpbr", 0, 1, 0) && reprStr (cmpbr.unit g).funcs == reprStr g.funcs

/-- The pass rewrites unit `g` to `want`, reports it changed, and its one
function is one expression node smaller per rewritten block (`n`). -/
def rewrites (g want : Cfg.Unit) (n : Nat := 1) : Bool :=
  (cmpbr.apply g).2 == ("cmpbr", 1, 0, 0) && reprStr (cmpbr.unit g).funcs == reprStr want.funcs &&
    (g.funcs.map funcSize).map (· - n) == (cmpbr.unit g).funcs.map funcSize

/-- A block with no parameters. -/
def blk (body : List Cfg.Inst) (term : Cfg.Term) : Cfg.Block := { params := [], body, term }

/-- `x := c`, for the `int` temporary `x`. -/
def setI (x : Nat) (c : Expr .cint) : Cfg.Inst := .op (.set (⟨x⟩ : Temp .cint) c)

-- The candidate: the assignment dropped, the branch on the comparison.
#guard rewrites
  (withBlocks ((0, blk [setI 1 cmp23] (.branch (tmp 1) eT eF)) :: rets))
  (withBlocks ((0, blk [] (.branch cmp23 eT eF)) :: rets))

-- The instructions before it are kept, in order; an unsigned 64-bit
-- comparison too.
#guard
  let c : Expr .cint := .cmp .ge (.temp ⟨2⟩ : Expr (.int .b64 false)) (.const 7#64)
  let pre : List Cfg.Inst := [setI 5 (ci 3), .op (.set (⟨2⟩ : Temp (.int .b64 false)) (.const 9#64))]
  rewrites
    (withBlocks ((0, blk (pre ++ [setI 1 c]) (.branch (tmp 1) eT eF)) :: rets))
    (withBlocks ((0, blk pre (.branch c eT eF)) :: rets))

-- Two candidates in one function, each rewritten.
#guard
  let e3 : Cfg.Edge := { target := 3, args := [] }
  let c2 : Expr .cint := .cmp .eq (tmp 2) (ci 0)
  rewrites
    (withBlocks ([(0, blk [setI 1 cmp23] (.branch (tmp 1) eT e3)), (3, blk [setI 4 c2] (.branch (tmp 4) eT eF))] ++ rets))
    (withBlocks ([(0, blk [] (.branch cmp23 eT e3)), (3, blk [] (.branch c2 eT eF))] ++ rets)) 2

-- Positions (`IR/Pos.lean`'s rule for passes): the dropped assignment's
-- goes with it, the branch keeps its own, other entries are kept, and the
-- table stays aligned.
#guard
  let p (n : Nat) : Option LinePos := some { file := "a.c", line := n }
  let g := withBlocks ((0, blk [setI 5 (ci 3), setI 1 cmp23] (.branch (tmp 1) eT eF)) :: rets)
    [(0, { body := [p 1, p 2], term := p 3 }), (1, { term := p 4 })]
  rewrites g (withBlocks ((0, blk [setI 5 (ci 3)] (.branch cmp23 eT eF)) :: rets)
      [(0, { body := [p 1], term := p 3 }), (1, { term := p 4 })]) &&
    (cmpbr.unit g).funcs.all (·.posAligned)

/-- A position on line `n`. -/
def pl (n : Nat) : Option LinePos := some { file := "a.c", line := n }

/-- The pass's output positions on unit `g`'s one function, and its
first misaligned label. -/
def posOut (g : Cfg.Unit) : List (PosTable × Option IR.Label) :=
  (cmpbr.unit g).funcs.map fun f => (f.pos, f.posMisaligned)

/-- `[keep, x := t2 < t3]` and a branch on `x`, as block 0. -/
def keepCand : IR.Label × Cfg.Block := (0, blk [setI 5 (ci 3), setI 1 cmp23] (.branch (tmp 1) eT eF))

-- A table too short for the rewritten block: the kept instruction keeps
-- its position (the assignment's index has none), and the entry is then
-- aligned.
#guard reprStr (posOut (withBlocks (keepCand :: rets) [(0, { body := [pl 7], term := pl 9 })])) ==
  reprStr [([(0, ({ body := [pl 7], term := pl 9 } : BlockPos))], (none : Option IR.Label))]
-- Too long: the position at the assignment's index goes, the others stay.
#guard reprStr (posOut (withBlocks (keepCand :: rets) [(0, { body := [pl 7, pl 8, pl 99], term := pl 9 })])) ==
  reprStr [([(0, ({ body := [pl 7, pl 99], term := pl 9 } : BlockPos))], some (0 : IR.Label))]
-- An entry for a label with no block, and no entry for the rewritten
-- block: both kept as they are.
#guard reprStr (posOut (withBlocks (keepCand :: rets) [(7, { body := [pl 1, pl 2] })])) ==
  reprStr [([(7, ({ body := [pl 1, pl 2] } : BlockPos))], some (7 : IR.Label))]
-- A repeated entry: each entry with the label describes the first block,
-- so each loses the assignment's index; the repeat is still misaligned.
#guard reprStr (posOut (withBlocks (keepCand :: rets)
    [(0, { body := [pl 1, pl 2] }), (0, { body := [pl 5, pl 6] })])) ==
  reprStr [([(0, ({ body := [pl 1] } : BlockPos)), (0, ({ body := [pl 5] } : BlockPos))], some (0 : IR.Label))]
-- Two blocks with one label: the entry follows the first. The first
-- rewritten (the later one not a candidate): the entry loses its
-- position; only the later one rewritten: the entry is kept.
#guard reprStr (posOut (withBlocks ([keepCand, (0, blk [setI 6 (ci 0)] (.jump eT))] ++ rets)
    [(0, { body := [pl 1, pl 2] })])) ==
  reprStr [([(0, ({ body := [pl 1] } : BlockPos))], (none : Option IR.Label))]
#guard reprStr (posOut (withBlocks ([(0, blk [setI 6 (ci 0), setI 7 (ci 1)] (.jump eT)), keepCand] ++ rets)
    [(0, { body := [pl 1, pl 2] })])) ==
  reprStr [([(0, ({ body := [pl 1, pl 2] } : BlockPos))], (none : Option IR.Label))]

-- `x` read again, by another block: left.
#guard keeps (withBlocks ((0, blk [setI 1 cmp23] (.branch (tmp 1) eT eF)) :: rets (tmp 1)))

-- `x` read again, by an edge argument of the branch itself: left.
#guard keeps
  (withBlocks ([(0, blk [setI 1 cmp23] (.branch (tmp 1) { target := 3, args := [⟨.cint, tmp 1⟩] } eF)),
    (3, { params := [⟨.cint, ⟨6⟩⟩], body := [], term := .ret (some ⟨.cint, tmp 6⟩) })] ++ rets))

-- `x` read again, by an edge argument of the false edge: left.
#guard keeps
  (withBlocks ([(0, blk [setI 1 cmp23] (.branch (tmp 1) eT { target := 3, args := [⟨.cint, tmp 1⟩] })),
    (3, { params := [⟨.cint, ⟨6⟩⟩], body := [], term := .ret (some ⟨.cint, tmp 6⟩) })] ++ rets))

-- A temporary of the same index and another type read elsewhere: not
-- `x`, so the block is rewritten.
#guard
  let y : Expr (.int .b64 true) := .temp ⟨1⟩
  let r : List (IR.Label × Cfg.Block) :=
    [(1, { params := [], body := [], term := .ret (some ⟨.cint, (.conv y : Expr .cint)⟩) }),
     (2, { params := [], body := [], term := .ret (some ⟨.cint, ci 2⟩) })]
  rewrites (withBlocks ((0, blk [setI 1 cmp23] (.branch (tmp 1) eT eF)) :: r))
    (withBlocks ((0, blk [] (.branch cmp23 eT eF)) :: r))

-- The assignment not last: left.
#guard keeps (withBlocks ((0, blk [setI 1 cmp23, setI 5 (ci 0)] (.branch (tmp 1) eT eF)) :: rets))

-- The branch on another temporary: left.
#guard keeps (withBlocks ((0, blk [setI 1 cmp23] (.branch (tmp 5) eT eF)) :: rets))

-- The branch on a temporary of the same index and another type: left.
#guard keeps (withBlocks ((0, blk [setI 1 cmp23] (.branch (.temp ⟨1⟩ : Expr (.int .b64 true)) eT eF)) :: rets))

-- `x` read by its own comparison: left.
#guard keeps (withBlocks ((0, blk [setI 1 (.cmp .lt (tmp 1) (tmp 3))] (.branch (tmp 1) eT eF)) :: rets))

-- A floating comparison: left.
#guard keeps
  (withBlocks ((0, blk [setI 1 (.fcmp .lt (.temp ⟨2⟩ : Expr (.flt .f64)) (.fconst 0x3FF0000000000000#64))]
    (.branch (tmp 1) eT eF)) :: rets))

/-! ## An undefined comparison -/

/-- A context with no symbol or slot. -/
def X0 : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

-- Indeterminate operands: the comparison does not evaluate; determinate
-- ones: it is 0 or 1.
#guard cmp23.eval X0 Temps.init == none
#guard cmp23.eval X0 ((Temps.init.set ⟨.cint, ⟨2⟩⟩ (.int 1)).set ⟨.cint, ⟨3⟩⟩ (.int 4)) == some (.int 1)

/-- **The input's assignment of an undefined comparison is undefined**:
its only step goes to `.wrong`, silently. -/
theorem src_undef (gs : List Cfg.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Act) (stk : List Frame) (m : C.Mem)
    (h : a.temps = Temps.init) (l : Option C.Event) (s' : State) :
    Step instrSem gs E log (.run [.op (.set (⟨1⟩ : Temp .cint) cmp23)] (.branch (tmp 1) eT eF) a stk m) l s' ↔
      l = none ∧ s' = .wrong := by
  have he : cmp23.eval (a.ctx gs) a.temps = none := by rw [h]; rfl
  constructor
  · intro hs
    cases hs with
    | op _ _ hx => cases hx with | set hv => rw [he] at hv; cases hv
    | opUB => exact ⟨rfl, rfl⟩
    | vaArgPlacedUB hva => cases hva
    | vol hv => cases hv
    | atomVol hv => cases hv
    | volUB hv => cases hv
  · rintro ⟨rfl, rfl⟩
    exact .opUB rfl rfl (CmpBr.set_step_none he) (noAtomVol rfl)

/-- **The output's branch on an undefined comparison is undefined**: its
only step goes to `.wrong`, silently. The code is the pass's own output
for the input of `src_undef` (the first fixture above, `rewrites`). -/
theorem tgt_undef (gs : List Cfg.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Act) (stk : List Frame) (m : C.Mem)
    (h : a.temps = Temps.init) (l : Option C.Event) (s' : State) :
    Step instrSem gs E log (.run [] (.branch cmp23 eT eF) a stk m) l s' ↔ l = none ∧ s' = .wrong := by
  have he : instrSem.eval (a.ctx gs) a.temps cmp23 = none := by rw [h]; rfl
  constructor
  · intro hs
    cases hs with
    | branch hv => rw [he] at hv; cases hv
    | branchUB => exact ⟨rfl, rfl⟩
    | branchEdgeUB hv => rw [he] at hv; cases hv
  · rintro ⟨rfl, rfl⟩
    exact .branchUB fun v hv => by rw [he] at hv; cases hv

/-! ## Lowered C -/

/-- A C source through the lowering and `middle`. -/
def mid (src : String) : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.lowerSrc src with
  | .ok lc => middle lc
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

/-- The blocks of a unit that branch on a comparison. -/
def cmpBranches (g : Cfg.Unit) : Nat :=
  (g.funcs.flatMap (·.blocks)).countP fun lb => match lb.2.term with
    | .branch (.cmp ..) .. => true
    | _ => false

/-- The pass on a lowered source: its counts, and the number of branches
on a comparison before and after. -/
def onC (src : String) : (String × Nat × Nat × Nat) × Nat × Nat :=
  let g := mid src
  ((cmpbr.apply g).2, cmpBranches g, cmpBranches (cmpbr.unit g))

/-- The pass's output on a lowered source keeps every position table
aligned; the source lowers to some function, the input has positions to
keep, and the pass changes something. -/
def alignedC (src : String) : Bool :=
  let g := mid src
  !g.funcs.isEmpty && g.funcs.all (!·.pos.isEmpty) && (cmpbr.apply g).2.2.1 > 0 &&
    (cmpbr.unit g).funcs.all (·.posAligned)

#guard ["int f(int a, int b) { if (a < b) return 1; return 2; }",
  "int f(int a, int b) { while (a < b) a++; return a; }",
  "int f(int a, int b) { if (a < b && b < 3) return 1; return 2; }"].all alignedC

#guard onC "int f(int a, int b) { if (a < b) return 1; return 2; }" == (("cmpbr", 1, 0, 0), 0, 1)
#guard onC "unsigned f(unsigned a, unsigned b) { if (a >= b) return 1; return 2; }" == (("cmpbr", 1, 0, 0), 0, 1)
#guard onC "int f(int a, int b) { while (a < b) a++; return a; }" == (("cmpbr", 1, 0, 0), 0, 1)
-- `&&` is lowered as a value: its first comparison is branched on, its
-- second's value (normalised by `!= 0`) is passed to a join block, which
-- branches on its parameter, so only the first is a candidate.
#guard onC "int f(int a, int b) { if (a < b && b < 3) return 1; return 2; }" == (("cmpbr", 1, 0, 0), 0, 1)
-- A comparison stored in a variable is in a slot: not a candidate.
#guard onC "int f(int a, int b) { int c = a < b; if (c) return c; return 2; }" == (("cmpbr", 0, 1, 0), 0, 0)
-- A branch on a variable: nothing to do.
#guard onC "int f(int y) { if (y) return 2; return 3; }" == (("cmpbr", 0, 1, 0), 0, 0)

-- The pass runs at every level but `O0`, after slot promotion and
-- constant folding.

#guard
  let g := mid "int f(int a, int b) { if (a < b) return 1; return 2; }"
  let o (l : OptLevel) : Opts :=
    { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := l }
  (Opt.run (o .O0) g).2.isEmpty && cmpBranches (Opt.run (o .O0) g).1 == 0 &&
    [OptLevel.O1, .O2, .O3, .Os, .Og].all fun l =>
      (Opt.run (o l) g).2 == [("promote", 0, 1, 0), ("fold", 0, 1, 0), ("cmpbr", 1, 0, 0)] && cmpBranches (Opt.run (o l) g).1 == 1

end VerifiedCC.Proof.Opt.CmpBranchTests
