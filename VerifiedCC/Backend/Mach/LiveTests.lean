/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Mach.Live

/-!
# Liveness over a second machine language

docs/design/AARCH64.md, R5-i: the machine-level liveness
(`Backend/Mach/Live.lean`) runs over any `Mach.Lang`, not only `Mx`.
`Toy` is a test-only language, unlike `Mx` in every type: an
instruction defines one register from a list of sources (`op`) or reads
registers and defines none (`st`); a terminator jumps (`goto`), branches
on a register to one of two edges (`cond`) or to one of any number
(`sw`), or returns an optional register (`ret`). The `#guard`s check its live-in sets on a loop, an
register needed by a loop body only through its back edge, edge
arguments and parameters, a store's sources, a branch's condition, the
order of a terminator's live set, a third successor, a dead definition,
and a block no edge reaches.
-/

namespace VerifiedCC.Backend.Mach.LiveTests

open VerifiedCC.IR

structure R where
  id : Nat
  deriving DecidableEq, Repr, Hashable

structure E where
  target : Label
  args : List R
  deriving DecidableEq, Repr

inductive I where
  /-- `d := op(s)`. -/
  | op (d : R) (s : List R)
  /-- An effect reading `s`, defining nothing. -/
  | st (s : List R)
  deriving DecidableEq, Repr

inductive T where
  | goto (e : E)
  | cond (c : R) (t f : E)
  /-- A multiway branch on `c`, to any number of edges. -/
  | sw (c : R) (es : List E)
  | ret (r : Option R)
  deriving DecidableEq, Repr

structure B where
  params : List R
  body : List I
  term : T

structure F where
  blocks : List (Label × B)
  params : List R
  entry : Label
  pos : PosTable := []

def I.uses : I → List R
  | .op _ s | .st s => s

def I.defs : I → List R
  | .op d _ => [d]
  | .st _ => []

def I.vregs : I → List R
  | .op d s => d :: s
  | .st s => s

def I.copy : I → Option (R × R)
  | .op d [s] => some (d, s)
  | _ => none

def I.rename (σ : R → R) : I → I
  | .op d s => .op (σ d) (s.map σ)
  | .st s => .st (s.map σ)

def T.opUses : T → List R
  | .cond c _ _ | .sw c _ => [c]
  | .ret r => r.toList
  | .goto _ => []

def T.edges : T → List E
  | .goto e => [e]
  | .cond _ t f => [t, f]
  | .sw _ es => es
  | .ret _ => []

def T.allUses (t : T) : List R := t.opUses ++ t.edges.flatMap (·.args)

def T.setEdges : T → List E → T
  | .goto _, [e] => .goto e
  | .cond c _ _, [t, f] => .cond c t f
  | .sw c es, es' => if es'.length = es.length then .sw c es' else .sw c es
  | t, _ => t

def T.jmpOf : T → Option E
  | .goto e => some e
  | _ => none

def E.rename (σ : R → R) (e : E) : E := ⟨e.target, e.args.map σ⟩

def T.rename (σ : R → R) : T → T
  | .goto e => .goto (e.rename σ)
  | .cond c t f => .cond (σ c) (t.rename σ) (f.rename σ)
  | .sw c es => .sw (σ c) (es.map (E.rename σ))
  | .ret r => .ret (r.map σ)

theorem E.map_rename_id (es : List E) : es.map (E.rename id) = es := by
  induction es <;> simp_all [E.rename]

theorem T.opUses_setEdges (t : T) (es : List E) : (t.setEdges es).opUses = t.opUses := by
  cases t with
  | sw c es₀ => simp only [T.setEdges]; split <;> rfl
  | goto e => rcases es with _ | ⟨_, _ | _⟩ <;> rfl
  | cond c a b => rcases es with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | ret v => rfl

/-- **The test-only language.** -/
def Toy : Lang where
  Reg := R
  regId := R.id
  ofId := R.mk
  ofId_regId _ := rfl
  regId_ofId _ := rfl
  Edge := E
  target := E.target
  args := E.args
  mkEdge := E.mk
  target_mkEdge _ _ := rfl
  args_mkEdge _ _ := rfl
  Instr := I
  uses := I.uses
  defs := I.defs
  vregs := I.vregs
  copy := I.copy
  rename := I.rename
  mv d s := .op d [s]
  uses_sub i v h := by cases i <;> simp_all [I.uses, I.vregs]
  defs_sub i v h := by cases i <;> simp_all [I.defs, I.vregs]
  uses_rename σ i := by cases i <;> rfl
  defs_rename σ i := by cases i <;> rfl
  vregs_rename σ i := by cases i <;> rfl
  copy_rename σ i := by
    cases i with
    | op d s => rcases s with _ | ⟨x, _ | _⟩ <;> rfl
    | st s => rfl
  rename_id i := by cases i <;> simp [I.rename]
  mv_uses _ _ := rfl
  mv_defs _ _ := rfl
  mv_vregs _ _ := rfl
  mv_copy _ _ := rfl
  copy_mv i d s h := by
    cases i with
    | op d' s' => rcases s' with _ | ⟨x, _ | _⟩ <;> simp [I.copy] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | st _ => simp [I.copy] at h
  Term := T
  tUses := T.opUses
  tVregs := T.opUses
  termUses := T.allUses
  termVregs := T.allUses
  edges := T.edges
  setEdges := T.setEdges
  tRename := T.rename
  jmp := T.goto
  jmpOf := T.jmpOf
  tUses_sub _ _ h := h
  termUses_eq _ := rfl
  termVregs_eq _ := rfl
  tUses_rename σ t := by cases t <;> try rfl
                         rename_i r; cases r <;> rfl
  tVregs_rename σ t := by cases t <;> try rfl
                          rename_i r; cases r <;> rfl
  edges_rename σ t := by cases t <;> simp [T.rename, T.edges, E.rename]
  tRename_id t := by cases t <;> simp [T.rename, E.rename, E.map_rename_id]
  edges_setEdges t es h := by
    cases t <;> simp [T.edges] at h
    · rcases es with _ | ⟨e, _ | _⟩ <;> simp at h; rfl
    · rcases es with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩ <;> simp at h; rfl
    · simp [T.setEdges, T.edges, h]
    · subst h; rfl
  tUses_setEdges := T.opUses_setEdges
  tVregs_setEdges := T.opUses_setEdges
  edges_jmp _ := rfl
  tUses_jmp _ := rfl
  tVregs_jmp _ := rfl
  jmpOf_jmp _ := rfl
  jmp_of t e h := by cases t <;> simp [T.jmpOf] at h; rw [h]
  Block := B
  bParams := B.params
  body := B.body
  term := B.term
  mkBlock := B.mk
  bParams_mk _ _ _ := rfl
  body_mk _ _ _ := rfl
  term_mk _ _ _ := rfl
  mk_eta _ := rfl
  Func := F
  blocks := F.blocks
  fParams := F.params
  entry := F.entry
  pos := F.pos
  fRename σ f := { f with blocks := f.blocks.map fun lb => (lb.1, ⟨lb.2.params.map σ, lb.2.body.map (I.rename σ), lb.2.term.rename σ⟩),
                          params := f.params.map σ }
  withCode f bs ps := { f with blocks := bs, pos := ps }
  blocks_fRename _ _ := rfl
  fParams_fRename _ _ := rfl
  entry_fRename _ _ := rfl
  pos_fRename _ _ := rfl
  blocks_withCode _ _ _ := rfl
  pos_withCode _ _ _ := rfl
  fParams_withCode _ _ _ := rfl
  entry_withCode _ _ _ := rfl

def r (n : Nat) : R := ⟨n⟩

/-- A set of registers, as their sorted numbers. -/
def ids (s : List R) : List Nat := (s.map R.id).mergeSort

/-- A loop whose body needs a register only through its back edge:
`b0: r1 := ; goto b1`, `b1: r2 := op(r1); cond r2 → b2 | b3`,
`b2: ret r2`, `b3: r5 := ; goto b1` (`r5` dead). The walk from the
entry leaves `b3` before `b1`, so `r1` reaches `b3`'s live-in set only
when `b1`'s set revisits its predecessor. Block 4, which no edge
reaches, reads `r9`. -/
def loop : F where
  blocks := [
    (0, ⟨[], [.op (r 1) []], .goto ⟨1, []⟩⟩),
    (1, ⟨[], [.op (r 2) [r 1]], .cond (r 2) ⟨2, []⟩ ⟨3, []⟩⟩),
    (2, ⟨[], [], .ret (some (r 2))⟩),
    (3, ⟨[], [.op (r 5) []], .goto ⟨1, []⟩⟩),
    (4, ⟨[], [], .ret (some (r 9))⟩)]
  params := []
  entry := 0

#guard ids (liveIn Toy loop 3) == [1]
#guard ids (liveIn Toy loop 1) == [1]
#guard ids (liveIn Toy loop 2) == [2]
#guard ids (liveIn Toy loop 0) == []
-- An instruction that reads and defines a register needs it before.
#guard ids (liveBefore Toy loop (liveIn Toy loop) [.op (r 1) [r 1]] (.ret none)) == [1]
-- A block no edge reaches has its own live-in set.
#guard ids (liveIn Toy loop 4) == [9]

/-- Edges with arguments and parameters: `b0: r7 := ; st r6; goto b1(r7)`,
`b1(r8): st r8; cond r10 → b2 | b1(r3)`, with `r3` read only by the loop edge,
`r10` only by the branch, and `b2: ret r2`; and a multiway branch
`b5: sw r11 → b2 | b2 | b6`, with `b6: ret r12`. -/
def edgy : F where
  blocks := [
    (0, ⟨[], [.op (r 7) [], .st [r 6]], .goto ⟨1, [r 7]⟩⟩),
    (1, ⟨[r 8], [.st [r 8]], .cond (r 10) ⟨2, []⟩ ⟨1, [r 3]⟩⟩),
    (2, ⟨[], [], .ret (some (r 2))⟩),
    (5, ⟨[], [], .sw (r 11) [⟨2, []⟩, ⟨2, []⟩, ⟨6, []⟩]⟩),
    (6, ⟨[], [], .ret (some (r 12))⟩)]
  params := []
  entry := 0

-- An edge's argument is live at its terminator, and not in the target's
-- live-in set; the target's parameter, which the edge supplies, is live
-- at the start of its body (block 1 reads `r8`), and not at the edge:
-- at block 0's jump, `r7` and what block 1 needs besides `r8` (`r2`,
-- `r3`, `r10`).
#guard ids (liveBefore Toy edgy (liveIn Toy edgy) [] (.goto ⟨1, [r 7]⟩)) == [2, 3, 7, 10]
#guard !(liveIn Toy edgy 1).contains (r 7)
#guard (liveIn Toy edgy 1).contains (r 8)
-- A store reads its sources: `r6` is live before it, and so into block 0.
#guard ids (liveBefore Toy edgy (liveIn Toy edgy) [.st [r 6]] (.goto ⟨1, [r 7]⟩)) == [2, 3, 6, 7, 10]
#guard ids (liveIn Toy edgy 0) == [2, 3, 6, 10]
-- At the branch, in order: its condition, the loop edge's argument, then
-- what the successors need (`r2`, and `r10` and `r3` again through the
-- loop, merged once).
#guard (liveOut Toy edgy (liveIn Toy edgy) (.cond (r 10) ⟨2, []⟩ ⟨1, [r 3]⟩)).map R.id == [10, 3, 2]
-- A register needed only by a third successor is live at the branch.
#guard ids (liveIn Toy edgy 5) == [2, 11, 12]
-- In order: the condition, then each successor's contribution in edge order.
#guard (liveIn Toy edgy 5).map R.id == [11, 2, 12]

end VerifiedCC.Backend.Mach.LiveTests
