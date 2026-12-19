/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Alloc
import VerifiedCC.Backend.X64.Mx.Live

/-!
# SSA destruction on `Mx`

docs/design/SSA.md, section 4. After allocation (S4), on colours,
`Destruct.func` removes the block parameters of a function:

1. **A conditional edge whose copies are not all coalesced leaves the
   branch.** A `br` edge that needs a move gets a new block on that edge
   (label `splitLabel base l j` for edge `j` of block `l`, above every
   label of the function), with no parameters, the edge's moves as its
   body and a `jmp` to the edge's target.
2. **Each edge's parallel copy is sequentialised** (`seq`, the standard
   algorithm of Rastello and Bouchez Tichadou, *Standard construction
   and destruction algorithms*): the copy `pᵢ := aᵢ` of the target's
   parameters, without the pairs the colouring coalesced (`pᵢ = aᵢ`),
   becomes 64-bit `mov`s. While some pending copy's destination is no
   pending copy's source, it is emitted; when only cycles remain, the
   first pending copy `a ← b` is emitted as `t ← a; a ← b`, and the
   pending copies that read `a` read `t` instead. `t` is the function's
   scratch colour (`scratch`), one above every register the function
   names. A `jmp` edge's moves end its block's body.
3. **Block parameters are removed**, every edge passes nothing, and the
   64-bit self-moves `mov .b64 d (.reg d)` the coalescing left in the
   bodies are dropped (`dropSelf`).

The block lookups and the scratch colour are computed once per function
(`func`, over `Func.index`); `funcAt` is the same pass over any lookup,
which the proofs use with `Func.block` (`func_eq`).

`Destruct.correct` (`Proof/Destruct/Correct.lean`) proves that the output
refines the input for every `Mx.Ok` input.
-/

namespace VerifiedCC.Backend.X64.Destruct

open VerifiedCC.Backend.X64.Mx
open VerifiedCC.IR (Bits)

/-- A 64-bit register move. -/
def mv (d s : VReg) : Mx.Instr := .mov .b64 d (.reg s)

/-- A 64-bit self-move, which writes its register with its own value. -/
def isSelf : Mx.Instr → Bool
  | .mov .b64 d (.reg s) => d == s
  | _ => false

/-- A body without its 64-bit self-moves. -/
def dropSelf (is : List Mx.Instr) : List Mx.Instr := is.filter fun i => !isSelf i

/-- The positions `ps` of the body `is`, without those of its 64-bit
self-moves: the positions of `dropSelf is` (`dropSelfPos_length`). A
position missing from `ps` is none. -/
def dropSelfPos : List Mx.Instr → List (Option IR.LinePos) → List (Option IR.LinePos)
  | [], _ => []
  | i :: is, ps => if isSelf i then dropSelfPos is ps.tail else ps.head?.join :: dropSelfPos is ps.tail

/-- `dropSelfPos` with an accumulator, so a long body does not grow the
native stack. -/
def dropSelfPosTR : List Mx.Instr → List (Option IR.LinePos) → Array (Option IR.LinePos) → List (Option IR.LinePos)
  | [], _, acc => acc.toList
  | i :: is, ps, acc => dropSelfPosTR is ps.tail (if isSelf i then acc else acc.push ps.head?.join)

theorem dropSelfPosTR_eq : ∀ (is : List Mx.Instr) (ps : List (Option IR.LinePos)) (acc : Array (Option IR.LinePos)),
    dropSelfPosTR is ps acc = acc.toList ++ dropSelfPos is ps
  | [], _, _ => by simp [dropSelfPosTR, dropSelfPos]
  | i :: is, ps, acc => by
    by_cases h : isSelf i <;> simp [dropSelfPosTR, dropSelfPos, h, dropSelfPosTR_eq is ps.tail]

def dropSelfPosImpl (is : List Mx.Instr) (ps : List (Option IR.LinePos)) : List (Option IR.LinePos) :=
  dropSelfPosTR is ps #[]

/-- The compiled code runs `dropSelfPosTR`. -/
@[csimp] theorem dropSelfPos_eq_dropSelfPosImpl : @dropSelfPos = @dropSelfPosImpl := by
  funext is ps
  simp [dropSelfPosImpl, dropSelfPosTR_eq]

theorem dropSelfPos_length : ∀ (is : List Mx.Instr) (ps : List (Option IR.LinePos)),
    (dropSelfPos is ps).length = (dropSelf is).length
  | [], _ => rfl
  | i :: is, ps => by
    unfold dropSelfPos dropSelf
    by_cases h : isSelf i <;> simp [h, dropSelfPos_length is ps.tail, dropSelf]

/-- The scratch colour of `f`: above every register `f` names. -/
def scratch (f : Func) : VReg := ⟨(f.vregs.map (·.id)).foldr max 0 + 1⟩

/-- The first label above every label of `f`. -/
def splitBase (f : Func) : Nat := (f.blocks.map (·.1)).foldr max 0 + 1

/-- The label of the block on edge `j` (0 or 1) of the branch ending block `l`. -/
def splitLabel (base l j : Nat) : Nat := base + 2 * l + j

/-- The copies an edge into a block with parameters `ps` performs, without
those the colouring coalesced. -/
def copies (ps : List VReg) (e : Edge) : List (VReg × VReg) :=
  (ps.zip e.args).filter fun p => p.1 != p.2

/-- The registers the pending copies `ps` read, as a set of ids. -/
def srcs (ps : List (VReg × VReg)) : Std.HashSet Nat := Std.HashSet.ofList (ps.map (·.2.id))

/-- Whether copy `p` is free: no pending copy reads its destination, given
the set `s` of the registers they read (`srcs`). -/
def free (s : Std.HashSet Nat) (p : VReg × VReg) : Bool := !s.contains p.1.id

/-- **Sequentialisation of a parallel copy** (pairs `(destination,
source)`, the destinations distinct), with the scratch register `t`,
which must be no destination (`Proof.Destruct.seq_spec`; `Destruct.func`
takes `scratch f`, above every register of `f`; with `a` as scratch, the
swap `a ← b, b ← a` would leave `b`'s old value in both):
a copy whose destination no pending copy reads is emitted; when there is
none, the first pending copy `a ← b` is emitted after `t ← a`, and the
pending copies that read `a` read `t`. Each step lowers the number of
pending copies by one and is linear in it, so an edge of `n` copies
takes time quadratic in `n`. -/
def seq (t : VReg) (ps : List (VReg × VReg)) : List (VReg × VReg) :=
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

/-- The moves of an edge into a block with parameters `ps`. -/
def moves (t : VReg) (ps : List VReg) (e : Edge) : List Mx.Instr :=
  (seq t (copies ps e)).map fun p => mv p.1 p.2

section
variable (blk : IR.Label → Option Block) (t : VReg) (base : Nat)

/-- The parameters of block `l`. -/
def paramsAt (l : IR.Label) : List VReg := ((blk l).map (·.params)).getD []

/-- The moves of edge `e`. -/
def edgeMoves (e : Edge) : List Mx.Instr := moves t (paramsAt blk e.target) e

/-- Whether edge `e` has no moves: all its copies were coalesced (which
does not need the copies sequentialised, `Proof.Destruct.edgeMoves_isEmpty`). -/
def noMoves (e : Edge) : Bool := (copies (paramsAt blk e.target) e).isEmpty

/-- Edge `j` of the branch ending block `l`: to its own block when it has
moves. -/
def dEdge (l j : Nat) (e : Edge) : Edge :=
  if noMoves blk e then ⟨e.target, []⟩ else ⟨splitLabel base l j, []⟩

/-- The terminator of block `l`, without edge arguments. -/
def dTerm (l : IR.Label) : Term → Term
  | .jmp e => .jmp ⟨e.target, []⟩
  | .br w c x y e₁ e₂ => .br w c x y (dEdge blk base l 0 e₁) (dEdge blk base l 1 e₂)
  | .ret v => .ret v
  | .trap => .trap

/-- The moves at the end of a block: its `jmp` edge's. -/
def tailMoves : Term → List Mx.Instr
  | .jmp e => edgeMoves blk t e
  | _ => []

/-- A block without parameters, self-moves and edge arguments. -/
def dBlock (l : IR.Label) (b : Block) : Block :=
  { params := [], body := dropSelf b.body ++ tailMoves blk t b.term, term := dTerm blk base l b.term }

/-- The block on edge `j` of the branch ending block `l`, if that edge
has moves. -/
def splitOf (l j : Nat) (e : Edge) : List (IR.Label × Block) :=
  if noMoves blk e then []
  else [(splitLabel base l j, { params := [], body := edgeMoves blk t e, term := .jmp ⟨e.target, []⟩ })]

/-- The blocks on the edges of block `lb`'s branch. -/
def splits (lb : IR.Label × Block) : List (IR.Label × Block) :=
  match lb.2.term with
  | .br _ _ _ _ e₁ e₂ => splitOf blk t base lb.1 0 e₁ ++ splitOf blk t base lb.1 1 e₂
  | _ => []

/-! ### Positions (M11 D1b1)

A kept instruction keeps its position (`dropSelfPos`, in step with
`dropSelf`); the moves of an edge, which no source construct gives, and
the blocks on the edges have none (`IR/Pos.lean`). -/

/-- The positions of `dBlock l b`, from the table `pt`. -/
def dBlockPos (pt : IR.PosIndex) (l : IR.Label) (b : Block) : IR.BlockPos :=
  { body := dropSelfPos b.body (pt.bodyOf l b.body.length) ++ List.replicate (tailMoves blk t b.term).length none,
    term := pt.termOf l }

/-- The positions of the blocks on the edges of block `lb`'s branch. -/
def splitsPos (lb : IR.Label × Block) : IR.PosTable :=
  (splits blk t base lb).map fun lb' => (lb'.1, { body := List.replicate lb'.2.body.length none })

/-- Destruction of `f`, over the block lookup `blk`. -/
def funcAt (f : Func) : Func :=
  { f with blocks := f.blocks.map (fun lb => (lb.1, dBlock blk t base lb.1 lb.2)) ++ f.blocks.flatMap (splits blk t base),
           pos := let pt := f.pos.index
             f.blocks.map (fun lb => (lb.1, dBlockPos blk t pt lb.1 lb.2)) ++ f.blocks.flatMap (splitsPos blk t base) }

/-- **The table has the blocks' shape**: one entry per block, in order,
with as many body positions as the block has instructions. -/
theorem funcAt_posShape (f : Func) :
    (funcAt blk t base f).pos.map (fun lb => (lb.1, lb.2.body.length)) =
      (funcAt blk t base f).blocks.map (fun lb => (lb.1, lb.2.body.length)) := by
  simp [funcAt, dBlockPos, dBlock, splitsPos, dropSelfPos_length, List.map_flatMap, Function.comp_def]

end

/-- **SSA destruction of a function.** -/
def func (f : Func) : Func :=
  let ix := f.index
  funcAt (fun l => ix[l]?) (scratch f) (splitBase f) f

/-- **SSA destruction of a unit.** -/
def unit (m : Mx.Unit) : Mx.Unit := { m with funcs := m.funcs.map func }

theorem func_eq (f : Func) : func f = funcAt f.block (scratch f) (splitBase f) f := by
  simp only [func, Func.index_lookup]

end VerifiedCC.Backend.X64.Destruct
