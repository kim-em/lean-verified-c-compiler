/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Uses
import VerifiedCC.Backend.X64.Mx.Rename
import VerifiedCC.Backend.Mach.Lang

/-!
# `Mx` as a machine language

docs/design/AARCH64.md, R5: x86-64's `Mx` is the first instance of the
machine language the machine-level passes are written over
(`Mach.Lang`). Its registers, edges, instructions, terminators, blocks
and functions are `Mx`'s; what an instruction reads and writes is
`Mx/Uses.lean`'s, its renaming `Mx/Rename.lean`'s. A terminator's
operands are a branch's compared register and operand, and a return's
register (`Term.opUses`); its edges are `Term.edges`, which `setEdges`
replaces in place (a `jmp`'s one, a `br`'s two). Destruction's move is
the 64-bit register copy `mov .b64 d (.reg s)` (`mv`), the one `copy`
recognises; a terminator is a jump exactly when it is a `jmp`
(`Term.jmpOf`).
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR

/-- The registers a terminator's operands read: the edges' arguments
excluded. -/
def Term.opUses : Term → List VReg
  | .br _ _ a b _ _ => a :: b.vregs
  | .ret v => (v.map (·.2)).toList
  | .jmp _ | .trap => []

/-- The terminator with its edges replaced, in order: a `jmp`'s one, a
`br`'s two; unchanged for a list of any other length, and for a return
or a trap. -/
def Term.setEdges : Term → List Edge → Term
  | .jmp _, [e] => .jmp e
  | .br w c a b _ _, [e₁, e₂] => .br w c a b e₁ e₂
  | t, _ => t

/-- The 64-bit register copy `d := s`. -/
def mvReg (d s : VReg) : Instr := .mov .b64 d (.reg s)

/-- The edge of a `jmp`. -/
def Term.jmpOf : Term → Option Edge
  | .jmp e => some e
  | _ => none

theorem Instr.copy_mv (i : Instr) (d s : VReg) (h : i.copy = some (d, s)) : i = mvReg d s := by
  cases i <;> simp [Instr.copy] at h
  rename_i w d' s'
  cases w <;> rcases s' with r | v | a <;> simp [Instr.copy] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

theorem Term.jmp_of (t : Term) (e : Edge) (h : t.jmpOf = some e) : t = .jmp e := by
  cases t <;> simp [Term.jmpOf] at h
  rw [h]

theorem Opnd.vregs_rename (σ : VReg → VReg) (o : Opnd) : (o.rename σ).vregs = o.vregs.map σ := by
  rcases o with r | v | ⟨b, i, d⟩
  · rfl
  · rfl
  · cases b <;> cases i <;> rfl

theorem Addr.vregs_rename (σ : VReg → VReg) (a : Addr) : (a.rename σ).vregs = a.vregs.map σ := by
  rcases a with ⟨b, i, d⟩; cases b <;> cases i <;> rfl

theorem Instr.uses_rename' (σ : VReg → VReg) (i : Instr) : (i.rename σ).uses = i.uses.map σ := by
  cases i <;> simp [Instr.rename, Instr.uses, Opnd.vregs_rename, Addr.vregs_rename, Arg.rename, List.map_map,
    Function.comp_def]

theorem Instr.defs_rename' (σ : VReg → VReg) (i : Instr) : (i.rename σ).defs = i.defs.map σ := by
  cases i <;> simp [Instr.rename, Instr.defs] <;>
    first
    | (rename_i q r _ _; cases q <;> cases r <;> rfl)
    | (rename_i ret; rcases ret with _ | ⟨_, _, _ | _⟩ <;> rfl)

theorem Instr.vregs_rename' (σ : VReg → VReg) (i : Instr) : (i.rename σ).vregs = i.vregs.map σ := by
  cases i <;> simp [Instr.rename, Instr.vregs, Opnd.vregs_rename, Addr.vregs_rename, Arg.rename, List.map_map,
    Function.comp_def] <;>
    first
    | (rename_i q r _ _; cases q <;> cases r <;> rfl)
    | (rename_i ret; rcases ret with _ | ⟨_, _, _ | _⟩ <;> rfl)

theorem Instr.copy_rename' (σ : VReg → VReg) (i : Instr) :
    (i.rename σ).copy = i.copy.map fun p => (σ p.1, σ p.2) := by
  cases i <;> try rfl
  rename_i w d s
  cases w <;> rcases s with r | v | a <;> rfl

theorem Addr.rename_id (a : Addr) : a.rename id = a := by
  rcases a with ⟨b, i, d⟩; cases b <;> cases i <;> rfl

theorem Opnd.rename_id (o : Opnd) : o.rename id = o := by
  cases o <;> simp [Opnd.rename, Addr.rename_id]

theorem Arg.map_rename_id (args : List Arg) : args.map (Arg.rename id) = args := by
  induction args <;> simp_all [Arg.rename]

theorem Instr.rename_id' (i : Instr) : i.rename id = i := by
  cases i <;> simp [Instr.rename, Opnd.rename_id, Addr.rename_id, Arg.map_rename_id] <;>
    first
    | (rename_i ret; rcases ret with _ | ⟨_, _, _ | _⟩ <;> rfl)
    | skip

theorem Term.rename_id' (t : Term) : t.rename id = t := by
  cases t <;> simp [Term.rename, Edge.rename, Opnd.rename_id]

theorem Term.uses_eq' (t : Term) : t.uses = t.opUses ++ t.edges.flatMap (·.args) := by
  cases t <;> simp [Term.uses, Term.opUses, Term.edges]

theorem Term.vregs_eq' (t : Term) : t.vregs = t.opUses ++ t.edges.flatMap (·.args) := by
  cases t <;> simp [Term.vregs, Term.opUses, Term.edges, Edge.vregs]

/-- **`Mx` as a machine language** (see the module docstring). -/
abbrev lang : Mach.Lang where
  Reg := VReg
  regId := VReg.id
  ofId := VReg.mk
  ofId_regId _ := rfl
  regId_ofId _ := rfl
  Edge := Edge
  target := Edge.target
  args := Edge.args
  mkEdge := Edge.mk
  target_mkEdge _ _ := rfl
  args_mkEdge _ _ := rfl
  Instr := Instr
  uses := Instr.uses
  defs := Instr.defs
  vregs := Instr.vregs
  copy := Instr.copy
  rename := Instr.rename
  mv := mvReg
  uses_sub i v h := by
    cases i <;> simp_all [Instr.uses, Instr.vregs]
    rcases h with h | h <;> simp [h]
  defs_sub i v h := by
    cases i <;> simp_all [Instr.defs, Instr.vregs]
    all_goals (rcases h with h | h <;> simp [h])
  uses_rename := Instr.uses_rename'
  defs_rename := Instr.defs_rename'
  vregs_rename := Instr.vregs_rename'
  copy_rename := Instr.copy_rename'
  rename_id := Instr.rename_id'
  mv_uses _ _ := rfl
  mv_defs _ _ := rfl
  mv_vregs _ _ := rfl
  mv_copy _ _ := rfl
  copy_mv := Instr.copy_mv
  Term := Term
  tUses := Term.opUses
  tVregs := Term.opUses
  termUses := Term.uses
  termVregs := Term.vregs
  edges := Term.edges
  setEdges := Term.setEdges
  tRename := Term.rename
  jmp := Term.jmp
  jmpOf := Term.jmpOf
  tUses_sub _ _ h := h
  termUses_eq := Term.uses_eq'
  termVregs_eq := Term.vregs_eq'
  tUses_rename σ t := by cases t <;> simp [Term.rename, Term.opUses, Opnd.vregs_rename] <;> rename_i v <;> cases v <;> rfl
  tVregs_rename σ t := by cases t <;> simp [Term.rename, Term.opUses, Opnd.vregs_rename] <;> rename_i v <;> cases v <;> rfl
  edges_rename σ t := by cases t <;> rfl
  tRename_id := Term.rename_id'
  edges_setEdges t es h := by
    cases t <;> simp [Term.edges] at h
    · rcases es with _ | ⟨e, _ | _⟩ <;> simp at h; rfl
    · rcases es with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩ <;> simp at h; rfl
    · subst h; rfl
    · subst h; rfl
  tUses_setEdges t es := by
    cases t <;> rcases es with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  tVregs_setEdges t es := by
    cases t <;> rcases es with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  edges_jmp _ := rfl
  tUses_jmp _ := rfl
  tVregs_jmp _ := rfl
  jmpOf_jmp _ := rfl
  jmp_of := Term.jmp_of
  Block := Block
  bParams := Block.params
  body := Block.body
  term := Block.term
  mkBlock := Block.mk
  bParams_mk _ _ _ := rfl
  body_mk _ _ _ := rfl
  term_mk _ _ _ := rfl
  mk_eta _ := rfl
  Func := Func
  blocks := Func.blocks
  fParams f := f.params.map (·.2)
  entry := Func.entry
  pos := Func.pos
  fRename := fun σ f => f.rename σ
  withCode f bs ps := { f with blocks := bs, pos := ps }
  blocks_fRename _ _ := rfl
  fParams_fRename σ f := by simp [Func.rename, Function.comp_def]
  entry_fRename _ _ := rfl
  pos_fRename _ _ := rfl
  blocks_withCode _ _ _ := rfl
  pos_withCode _ _ _ := rfl
  fParams_withCode _ _ _ := rfl
  entry_withCode _ _ _ := rfl

end VerifiedCC.Backend.X64.Mx
