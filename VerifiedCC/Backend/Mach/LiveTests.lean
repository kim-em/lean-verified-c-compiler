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
on a register to one of two edges (`cond`), or returns an optional
register (`ret`). The `#guard`s check its live-in sets on a loop, an
edge's parameter assignment, a register live through a branch, a dead
definition, and a block no edge reaches.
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
  | .cond c _ _ => [c]
  | .ret r => r.toList
  | .goto _ => []

def T.edges : T → List E
  | .goto e => [e]
  | .cond _ t f => [t, f]
  | .ret _ => []

def T.allUses (t : T) : List R := t.opUses ++ t.edges.flatMap (·.args)

def T.setEdges : T → List E → T
  | .goto _, [e] => .goto e
  | .cond c _ _, [t, f] => .cond c t f
  | t, _ => t

def E.rename (σ : R → R) (e : E) : E := ⟨e.target, e.args.map σ⟩

def T.rename (σ : R → R) : T → T
  | .goto e => .goto (e.rename σ)
  | .cond c t f => .cond (σ c) (t.rename σ) (f.rename σ)
  | .ret r => .ret (r.map σ)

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
  Term := T
  tUses := T.opUses
  tVregs := T.opUses
  termUses := T.allUses
  termVregs := T.allUses
  edges := T.edges
  setEdges := T.setEdges
  tRename := T.rename
  jmp := T.goto
  tUses_sub _ _ h := h
  termUses_eq _ := rfl
  termVregs_eq _ := rfl
  tUses_rename σ t := by cases t <;> try rfl
                         rename_i r; cases r <;> rfl
  tVregs_rename σ t := by cases t <;> try rfl
                          rename_i r; cases r <;> rfl
  edges_rename σ t := by cases t <;> rfl
  tRename_id t := by cases t <;> simp [T.rename, E.rename]
  edges_setEdges t es h := by
    cases t <;> simp [T.edges] at h
    · rcases es with _ | ⟨e, _ | _⟩ <;> simp at h; rfl
    · rcases es with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩ <;> simp at h; rfl
    · subst h; rfl
  tUses_setEdges t es := by cases t <;> rcases es with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  tVregs_setEdges t es := by cases t <;> rcases es with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  edges_jmp _ := rfl
  tUses_jmp _ := rfl
  tVregs_jmp _ := rfl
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

/-- A loop: block 0 defines `r1` and `r2` and jumps to block 1 with `r1`
for its parameter `r0`; block 1 defines `r3` from `r0` and `r2` and
branches on it to block 2 or back to itself with `r3`; block 2 returns
`r2`. Block 3, which no edge reaches, reads `r9`. A store in block 0
reads `r1` after its definition, and `r4` is defined and never read. -/
def loop : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 2) [], .st [r 1], .op (r 4) [r 2]], .goto ⟨1, [r 1]⟩⟩),
    (1, ⟨[r 0], [.op (r 3) [r 0, r 2]], .cond (r 3) ⟨2, []⟩ ⟨1, [r 3]⟩⟩),
    (2, ⟨[], [], .ret (some (r 2))⟩),
    (3, ⟨[], [], .ret (some (r 9))⟩)]
  params := []
  entry := 0

-- Block 1 needs its parameter and `r2`, which its loop edge carries
-- through (the edge's argument `r3` is assigned to `r0`, not live-in).
#guard ids (liveIn Toy loop 1) == [0, 2]
-- Block 2 needs `r2`; block 0 needs nothing: every register it reads it
-- defines first.
#guard ids (liveIn Toy loop 2) == [2]
#guard ids (liveIn Toy loop 0) == []
-- A block no edge reaches has its own live-in set.
#guard ids (liveIn Toy loop 3) == [9]
-- Live before block 0's store: `r1` (read by the store and the edge) and
-- `r2` (read by `r4`'s definition and live into block 1), not the dead `r4`.
#guard ids (liveBefore Toy loop (liveIn Toy loop) [.st [r 1], .op (r 4) [r 2]] (.goto ⟨1, [r 1]⟩)) == [1, 2]
-- At the branch: the condition and the loop edge's argument, and `r2`.
#guard ids (liveOut Toy loop (liveIn Toy loop) (.cond (r 3) ⟨2, []⟩ ⟨1, [r 3]⟩)) == [2, 3]

end VerifiedCC.Backend.Mach.LiveTests
