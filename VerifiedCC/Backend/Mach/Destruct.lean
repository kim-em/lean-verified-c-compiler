/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Mach.Live

/-!
# SSA destruction over a machine language

docs/design/SSA.md, section 4, over any machine language `L`
(docs/design/AARCH64.md, R5-ii). After allocation, on colours,
`Destruct.func` removes the block parameters of a function:

1. **An edge of a terminator other than a jump leaves it when its
   copies are not all coalesced.** Such an edge, edge `j` of block `l`,
   gets a new block (label `splitLabel w base l j = base + w * l + j`,
   above every label of the function), with no parameters, the edge's
   moves as its body and a jump to the edge's target. Block `l` reserves
   the range of labels from `base + w * l`, of width `w`, the number of
   edges of the function's widest terminator (at least two), one per
   edge index, so the ranges of different blocks do not meet; only the
   edges that need moves use theirs, so the labels made can have
   gaps. The terminator's edge list is
   replaced in place (`Lang.setEdges`): an edge that needs moves goes to
   its block, and one whose copies are all coalesced keeps its target;
   neither passes arguments.
2. **Each edge's parallel copy is sequentialised** (`seq`, the standard
   algorithm of Rastello and Bouchez Tichadou, *Standard construction
   and destruction algorithms*): the copy `pᵢ := aᵢ` of the target's
   parameters, without the pairs the colouring coalesced (`pᵢ = aᵢ`),
   becomes moves (`Lang.mv`). While some pending copy's destination is
   no pending copy's source, it is emitted; when only cycles remain, the
   first pending copy `a ← b` is emitted as `t ← a; a ← b`, and the
   pending copies that read `a` read `t` instead. `t` is the function's
   scratch colour (`scratch`), one above every register the function
   names. A jump's moves end its block's body.
3. **Block parameters are removed**, every edge passes nothing, and the
   self-copies the coalescing left in the bodies (`Lang.copy` with equal
   sides) are dropped (`dropSelf`).

The pass assumes a well-formed input, as the proofs will (x86-64's
`Mx.Ok`): distinct block labels, distinct parameters in each block,
every edge to an existing block, with as many arguments as that block
has parameters. (An edge to a missing label could otherwise reach a
split block given that label.) With a
repeated parameter, for instance, the copies `p := q, p := p` keep only
`p := q`, where an edge transfer that assigns in order ends with `p`'s
own value.

The block lookups and the scratch colour are computed once per function
(`func`, over `Mach.index`); `funcAt` is the same pass over any lookup,
which the proofs use with `Lang.block` (`func_eq`). Its caller supplies
the lookup (the function's blocks), the scratch register (above every
register), the width (at least every terminator's edge count) and the
base (above every label). x86-64's destruction
(`Backend/X64/Destruct.lean`) is this one at `Mx.lang`
(`Destruct.func_lang`).
-/

namespace VerifiedCC.Backend.Mach.Destruct

open VerifiedCC.IR VerifiedCC.Backend.Mach

variable {L : Lang}

/-- A self-copy, which writes its register with its own value. -/
def isSelf (i : L.Instr) : Bool :=
  match L.copy i with
  | some (d, s) => d == s
  | none => false

/-- A body without its self-copies. -/
def dropSelf (is : List L.Instr) : List L.Instr := is.filter fun i => !isSelf i

/-- The positions `ps` of the body `is`, without those of its
self-copies: the positions of `dropSelf is` (`dropSelfPos_length`). A
position missing from `ps` is none. -/
def dropSelfPos : List L.Instr → List (Option LinePos) → List (Option LinePos)
  | [], _ => []
  | i :: is, ps => if isSelf i then dropSelfPos is ps.tail else ps.head?.join :: dropSelfPos is ps.tail

/-- `dropSelfPos` with an accumulator, so a long body does not grow the
native stack. -/
def dropSelfPosTR : List L.Instr → List (Option LinePos) → Array (Option LinePos) → List (Option LinePos)
  | [], _, acc => acc.toList
  | i :: is, ps, acc => dropSelfPosTR is ps.tail (if isSelf i then acc else acc.push ps.head?.join)

theorem dropSelfPosTR_eq : ∀ (is : List L.Instr) (ps : List (Option LinePos)) (acc : Array (Option LinePos)),
    dropSelfPosTR is ps acc = acc.toList ++ dropSelfPos is ps
  | [], _, _ => by simp [dropSelfPosTR, dropSelfPos]
  | i :: is, ps, acc => by
    by_cases h : isSelf i <;> simp [dropSelfPosTR, dropSelfPos, h, dropSelfPosTR_eq is ps.tail]

def dropSelfPosImpl (is : List L.Instr) (ps : List (Option LinePos)) : List (Option LinePos) :=
  dropSelfPosTR is ps #[]

/-- The compiled code runs `dropSelfPosTR`. -/
@[csimp] theorem dropSelfPos_eq_dropSelfPosImpl : @dropSelfPos = @dropSelfPosImpl := by
  funext L is ps
  simp [dropSelfPosImpl, dropSelfPosTR_eq]

theorem dropSelfPos_length : ∀ (is : List L.Instr) (ps : List (Option LinePos)),
    (dropSelfPos is ps).length = (dropSelf is).length
  | [], _ => rfl
  | i :: is, ps => by
    unfold dropSelfPos dropSelf
    by_cases h : isSelf i <;> simp [h, dropSelfPos_length is ps.tail, dropSelf]

/-- The scratch colour of `f`: above every register `f` names. -/
def scratch (f : L.Func) : L.Reg := L.ofId (((L.funcVregs f).map L.regId).foldr max 0 + 1)

/-- One above the greatest label of `f` (1 for no blocks): above every
label of `f`. -/
def splitBase (f : L.Func) : Nat := ((L.blocks f).map (·.1)).foldr max 0 + 1

/-- The number of edges of `f`'s widest terminator, at least two: the
width of each block's range of split labels, so the ranges of blocks
`l` and `l + 1` start `w` apart. -/
def splitWidth (f : L.Func) : Nat := ((L.blocks f).map fun lb => (L.edges (L.term lb.2)).length).foldr max 2

/-- The label of the block on edge `j` (below `w`) of block `l`'s
terminator: consecutive edges of a block get consecutive labels. -/
def splitLabel (w base l j : Nat) : Nat := base + w * l + j

/-- The copies an edge into a block with parameters `ps` performs, without
those the colouring coalesced. -/
def copies (ps : List L.Reg) (e : L.Edge) : List (L.Reg × L.Reg) :=
  (ps.zip (L.args e)).filter fun p => p.1 != p.2

/-- The registers the pending copies `ps` read, as a set of ids. -/
def srcs (ps : List (L.Reg × L.Reg)) : Std.HashSet Nat := Std.HashSet.ofList (ps.map fun p => L.regId p.2)

/-- Whether copy `p` is free: no pending copy reads its destination, given
the set `s` of the registers they read (`srcs`). -/
def free (s : Std.HashSet Nat) (p : L.Reg × L.Reg) : Bool := !s.contains (L.regId p.1)

/-- **Sequentialisation of a parallel copy** (pairs `(destination,
source)`, the destinations distinct), with the scratch register `t`,
which must be no destination (`VerifiedCC.Proof.Mach.seq_spec`; `Destruct.func`
takes `scratch f`, above every register of `f`; with `a` as scratch, the
swap `a ← b, b ← a` would leave `b`'s old value in both):
a copy whose destination no pending copy reads is emitted; when there is
none, the first pending copy `a ← b` is emitted after `t ← a`, and the
pending copies that read `a` read `t`. Each step lowers the number of
pending copies by one and is linear in it, so an edge of `n` copies
takes expected time quadratic in `n`, when the instance's register
operations (`Lang.regId`, equality) take constant time, as hash-set
operations do in expectation. -/
def seq (t : L.Reg) (ps : List (L.Reg × L.Reg)) : List (L.Reg × L.Reg) :=
  -- The sources are collected once per step, before the search.
  let s := srcs ps
  match _h : ps.find? (free s) with
  | some p => p :: seq t (ps.erase p)
  | none =>
    match ps with
    | [] => []
    | (a, b) :: rest => (t, a) :: (a, b) :: seq t (rest.map fun q => if q.2 == a then (q.1, t) else q)
termination_by ps.length
decreasing_by
  · have hm := List.mem_of_find?_eq_some _h
    have := List.length_erase_of_mem hm
    have := List.length_pos_of_mem hm
    omega
  · simp

theorem seq_some {t : L.Reg} {ps : List (L.Reg × L.Reg)} {p : L.Reg × L.Reg}
    (h : ps.find? (free (srcs ps)) = some p) : seq t ps = p :: seq t (ps.erase p) := by
  rw [seq]
  dsimp only
  split
  · rename_i p' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem seq_nil (t : L.Reg) : seq t ([] : List (L.Reg × L.Reg)) = [] := by
  rw [seq]
  rfl

theorem seq_none {t a b : L.Reg} {rest : List (L.Reg × L.Reg)}
    (h : ((a, b) :: rest).find? (free (srcs ((a, b) :: rest))) = none) :
    seq t ((a, b) :: rest) = (t, a) :: (a, b) :: seq t (rest.map fun q => if q.2 == a then (q.1, t) else q) := by
  rw [seq]
  dsimp only
  split
  · rename_i p' h'
    rw [h] at h'
    cases h'
  · rfl

/-- The moves of an edge into a block with parameters `ps`. -/
def moves (t : L.Reg) (ps : List L.Reg) (e : L.Edge) : List L.Instr :=
  (seq t (copies ps e)).map fun p => L.mv p.1 p.2

section
variable (blk : Label → Option L.Block) (t : L.Reg) (w base : Nat)

/-- The parameters of block `l`. -/
def paramsAt (l : Label) : List L.Reg := ((blk l).map L.bParams).getD []

/-- The moves of edge `e`. -/
def edgeMoves (e : L.Edge) : List L.Instr := moves t (paramsAt blk (L.target e)) e

/-- Whether edge `e` has no moves: all its copies were coalesced. -/
def noMoves (e : L.Edge) : Bool := (copies (paramsAt blk (L.target e)) e).isEmpty

/-- Edge `j` of block `l`'s terminator, not a jump: to its own block
when it has moves. -/
def dEdge (l j : Nat) (e : L.Edge) : L.Edge :=
  if noMoves blk e then L.mkEdge (L.target e) [] else L.mkEdge (splitLabel w base l j) []

/-- The terminator of block `l`, without edge arguments. -/
def dTerm (l : Label) (tm : L.Term) : L.Term :=
  match L.jmpOf tm with
  | some e => L.jmp (L.mkEdge (L.target e) [])
  | none => L.setEdges tm ((L.edges tm).mapIdx fun j e => dEdge blk w base l j e)

/-- The moves at the end of a block: its jump's. -/
def tailMoves (tm : L.Term) : List L.Instr :=
  match L.jmpOf tm with
  | some e => edgeMoves blk t e
  | none => []

/-- A block without parameters, self-copies and edge arguments. -/
def dBlock (l : Label) (b : L.Block) : L.Block :=
  L.mkBlock [] (dropSelf (L.body b) ++ tailMoves blk t (L.term b)) (dTerm blk w base l (L.term b))

/-- The block on edge `j` of block `l`'s terminator, if that edge has
moves. -/
def splitOf (l j : Nat) (e : L.Edge) : List (Label × L.Block) :=
  if noMoves blk e then []
  else [(splitLabel w base l j, L.mkBlock [] (edgeMoves blk t e) (L.jmp (L.mkEdge (L.target e) [])))]

/-- The blocks on the edges of block `lb`'s terminator, unless it is a jump. -/
def splits (lb : Label × L.Block) : List (Label × L.Block) :=
  match L.jmpOf (L.term lb.2) with
  | some _ => []
  | none => ((L.edges (L.term lb.2)).mapIdx fun j e => splitOf blk t w base lb.1 j e).flatten

/-! ### Positions

A kept instruction keeps its position (`dropSelfPos`, in step with
`dropSelf`); the moves of an edge, which no source construct gives, and
the blocks on the edges have none (`IR/Pos.lean`). -/

/-- The positions of `dBlock l b`, from the table `pt`. -/
def dBlockPos (pt : PosIndex) (l : Label) (b : L.Block) : BlockPos :=
  { body := dropSelfPos (L.body b) (pt.bodyOf l (L.body b).length) ++
      List.replicate (tailMoves blk t (L.term b)).length none,
    term := pt.termOf l }

/-- The positions of the blocks on the edges of block `lb`'s terminator. -/
def splitsPos (lb : Label × L.Block) : PosTable :=
  (splits blk t w base lb).map fun lb' => (lb'.1, { body := List.replicate (L.body lb'.2).length none })

/-- Destruction of `f`, over the block lookup `blk`. -/
def funcAt (f : L.Func) : L.Func :=
  L.withCode f
    ((L.blocks f).map (fun lb => (lb.1, dBlock blk t w base lb.1 lb.2)) ++ (L.blocks f).flatMap (splits blk t w base))
    (let pt := (L.pos f).index
     (L.blocks f).map (fun lb => (lb.1, dBlockPos blk t pt lb.1 lb.2)) ++ (L.blocks f).flatMap (splitsPos blk t w base))

/-- **The table has the blocks' shape**: one entry per block, in order,
with as many body positions as the block has instructions. -/
theorem funcAt_posShape (f : L.Func) :
    (L.pos (funcAt blk t w base f)).map (fun lb => (lb.1, lb.2.body.length)) =
      (L.blocks (funcAt blk t w base f)).map (fun lb => (lb.1, (L.body lb.2).length)) := by
  simp [funcAt, L.blocks_withCode, L.pos_withCode, dBlockPos, dBlock, splitsPos, L.body_mk,
    dropSelfPos_length, List.map_flatMap, Function.comp_def]

end

/-- **SSA destruction of a function.** -/
def func (f : L.Func) : L.Func :=
  let ix := index L f
  funcAt (fun l => ix[l]?) (scratch f) (splitWidth f) (splitBase f) f

theorem func_eq (f : L.Func) : func f = funcAt (L.block f) (scratch f) (splitWidth f) (splitBase f) f := by
  simp only [func, index_get]

end VerifiedCC.Backend.Mach.Destruct
