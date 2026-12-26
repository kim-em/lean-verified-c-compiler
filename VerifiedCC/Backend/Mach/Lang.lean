/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Pos

/-!
# A machine language, as the machine-level passes read it

docs/design/AARCH64.md, R5 (Kim's answer Q2a: liveness, the allocator,
destruction and their proofs are written once, over a machine language
given by a structure). `Lang` is the syntax those passes read:

* virtual registers, which a colour can be made from (`ofId`);
* edges, with a target and the arguments the target's parameters
  receive;
* instructions, with the registers each reads (`uses`), writes (`defs`)
  and names (`vregs`), a register copy the allocator may coalesce
  (`copy`, which recognises exactly destruction's move `mv`), renaming,
  and that move;
* terminators, with their operands' registers (`tUses`, `tVregs`), the
  same with the edges' arguments (`termUses`, `termVregs`), their
  edges, which destruction replaces (`setEdges`), renaming, and the
  unconditional jump (`jmp`, recognised by `jmpOf`), which destruction
  ends a block on a split edge with and after whose block's body it
  places an edge's moves;
* blocks (parameters, body, terminator) and functions (labelled blocks,
  parameters, entry, the code's source positions), with renaming and
  the replacement of the code (`withCode`).

The laws are the syntactic facts the passes rely on: renaming maps
every register list by the renaming, keeps edge targets and the
functions' entries and positions, and renaming an instruction or a
terminator by `id` gives it back (for functions only the projections
above are fixed); a move reads its source and writes its destination,
and is the only copy; a terminator's registers are its operands' and
its edges' arguments, and `setEdges` keeps its operands' register lists
and, given as many edges as the terminator has, installs exactly those.
They do not say that renaming keeps an instruction's operation or a
branch's comparison, or that `setEdges` keeps a terminator's other
operands or which edge it takes: those are facts about the semantics,
which R5-iii's rename lemmas and its edge-replacement law state. Nor do they say what
renaming and `withCode` keep of a function's other parts (its
signature, its slots): the instance's own lemmas do, for its own
well-formedness. x86-64's `Mx` is the first instance
(`Backend/X64/Mx/Lang.lean`).
-/

namespace VerifiedCC.Backend.Mach

open VerifiedCC.IR

/-- **A machine language** (see the module docstring). -/
structure Lang where
  /-- Virtual registers. -/
  Reg : Type
  [decReg : DecidableEq Reg]
  [hashReg : Hashable Reg]
  /-- A register's number, and the register with a number. -/
  regId : Reg → Nat
  ofId : Nat → Reg
  ofId_regId : ∀ v, ofId (regId v) = v
  regId_ofId : ∀ n, regId (ofId n) = n
  /-- Edges: a target label and the arguments of its parameters. -/
  Edge : Type
  target : Edge → Label
  args : Edge → List Reg
  mkEdge : Label → List Reg → Edge
  target_mkEdge : ∀ l as, target (mkEdge l as) = l
  args_mkEdge : ∀ l as, args (mkEdge l as) = as
  /-- Instructions. -/
  Instr : Type
  uses : Instr → List Reg
  defs : Instr → List Reg
  vregs : Instr → List Reg
  copy : Instr → Option (Reg × Reg)
  rename : (Reg → Reg) → Instr → Instr
  mv : Reg → Reg → Instr
  uses_sub : ∀ i, ∀ v ∈ uses i, v ∈ vregs i
  defs_sub : ∀ i, ∀ v ∈ defs i, v ∈ vregs i
  uses_rename : ∀ σ i, uses (rename σ i) = (uses i).map σ
  defs_rename : ∀ σ i, defs (rename σ i) = (defs i).map σ
  vregs_rename : ∀ σ i, vregs (rename σ i) = (vregs i).map σ
  copy_rename : ∀ σ i, copy (rename σ i) = (copy i).map fun p => (σ p.1, σ p.2)
  rename_id : ∀ i, rename id i = i
  mv_uses : ∀ d s, uses (mv d s) = [s]
  mv_defs : ∀ d s, defs (mv d s) = [d]
  mv_vregs : ∀ d s, vregs (mv d s) = [d, s]
  mv_copy : ∀ d s, copy (mv d s) = some (d, s)
  /-- A copy is the move: the coalescing hint is a full-width copy. -/
  copy_mv : ∀ i d s, copy i = some (d, s) → i = mv d s
  /-- Terminators. -/
  Term : Type
  tUses : Term → List Reg
  tVregs : Term → List Reg
  termUses : Term → List Reg
  termVregs : Term → List Reg
  edges : Term → List Edge
  setEdges : Term → List Edge → Term
  tRename : (Reg → Reg) → Term → Term
  jmp : Edge → Term
  /-- The edge of an unconditional jump, and `none` for any other terminator. -/
  jmpOf : Term → Option Edge
  tUses_sub : ∀ t, ∀ v ∈ tUses t, v ∈ tVregs t
  termUses_eq : ∀ t, termUses t = tUses t ++ (edges t).flatMap args
  termVregs_eq : ∀ t, termVregs t = tVregs t ++ (edges t).flatMap args
  tUses_rename : ∀ σ t, tUses (tRename σ t) = (tUses t).map σ
  tVregs_rename : ∀ σ t, tVregs (tRename σ t) = (tVregs t).map σ
  edges_rename : ∀ σ t, edges (tRename σ t) = (edges t).map fun e => mkEdge (target e) ((args e).map σ)
  tRename_id : ∀ t, tRename id t = t
  edges_setEdges : ∀ t es, es.length = (edges t).length → edges (setEdges t es) = es
  tUses_setEdges : ∀ t es, tUses (setEdges t es) = tUses t
  tVregs_setEdges : ∀ t es, tVregs (setEdges t es) = tVregs t
  edges_jmp : ∀ e, edges (jmp e) = [e]
  tUses_jmp : ∀ e, tUses (jmp e) = []
  tVregs_jmp : ∀ e, tVregs (jmp e) = []
  jmpOf_jmp : ∀ e, jmpOf (jmp e) = some e
  jmp_of : ∀ t e, jmpOf t = some e → t = jmp e
  /-- Blocks. -/
  Block : Type
  bParams : Block → List Reg
  body : Block → List Instr
  term : Block → Term
  mkBlock : List Reg → List Instr → Term → Block
  bParams_mk : ∀ ps is t, bParams (mkBlock ps is t) = ps
  body_mk : ∀ ps is t, body (mkBlock ps is t) = is
  term_mk : ∀ ps is t, term (mkBlock ps is t) = t
  mk_eta : ∀ b, mkBlock (bParams b) (body b) (term b) = b
  /-- Functions. -/
  Func : Type
  blocks : Func → List (Label × Block)
  fParams : Func → List Reg
  entry : Func → Label
  pos : Func → PosTable
  fRename : (Reg → Reg) → Func → Func
  withCode : Func → List (Label × Block) → PosTable → Func
  blocks_fRename : ∀ σ f, blocks (fRename σ f) = (blocks f).map fun lb =>
    (lb.1, mkBlock ((bParams lb.2).map σ) ((body lb.2).map (rename σ)) (tRename σ (term lb.2)))
  fParams_fRename : ∀ σ f, fParams (fRename σ f) = (fParams f).map σ
  entry_fRename : ∀ σ f, entry (fRename σ f) = entry f
  pos_fRename : ∀ σ f, pos (fRename σ f) = pos f
  blocks_withCode : ∀ f bs ps, blocks (withCode f bs ps) = bs
  pos_withCode : ∀ f bs ps, pos (withCode f bs ps) = ps
  fParams_withCode : ∀ f bs ps, fParams (withCode f bs ps) = fParams f
  entry_withCode : ∀ f bs ps, entry (withCode f bs ps) = entry f

attribute [instance] Lang.decReg Lang.hashReg

variable (L : Lang)

/-- The registers a block names. -/
def Lang.blockVregs (b : L.Block) : List L.Reg :=
  L.bParams b ++ (L.body b).flatMap L.vregs ++ L.termVregs (L.term b)

/-- Every register a function names. -/
def Lang.funcVregs (f : L.Func) : List L.Reg :=
  L.fParams f ++ (L.blocks f).flatMap fun lb => L.blockVregs lb.2

/-- The block labelled `l`: the first one. -/
def Lang.block (f : L.Func) (l : Label) : Option L.Block :=
  ((L.blocks f).find? (·.1 == l)).map (·.2)

theorem Lang.block_mem {f : L.Func} {l : Label} {b : L.Block} (h : L.block f l = some b) :
    (l, b) ∈ L.blocks f := by
  unfold Lang.block at h
  cases hf : (L.blocks f).find? (·.1 == l) with
  | none => rw [hf] at h; cases h
  | some lb =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hl := List.find?_some hf
    simp only [beq_iff_eq] at hl
    subst h; subst hl
    exact hm

theorem Lang.blockVregs_sub {f : L.Func} {l : Label} {b : L.Block} (h : L.block f l = some b) :
    ∀ v ∈ L.blockVregs b, v ∈ L.funcVregs f := fun v hv => by
  unfold Lang.funcVregs
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(l, b), L.block_mem h, hv⟩)

theorem Lang.termUses_sub (t : L.Term) : ∀ v ∈ L.termUses t, v ∈ L.termVregs t := by
  intro v hv
  rw [L.termUses_eq] at hv; rw [L.termVregs_eq]
  rcases List.mem_append.mp hv with h | h
  · exact List.mem_append_left _ (L.tUses_sub t v h)
  · exact List.mem_append_right _ h

end VerifiedCC.Backend.Mach
