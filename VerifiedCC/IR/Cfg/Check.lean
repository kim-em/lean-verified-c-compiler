/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Sem

/-!
# Well-formed `Cfg` programs, and a checker

The invariants of `Cfg` that are not structural (docs/design/
COMPILER-ARCH.md, *Intermediate languages*): `Cfg.Ok`, decided by
`Cfg.check`, which is proved to decide it (`check_iff`). Milestone 7 adds
`Cfg.Ssa` on top.

A function is well formed (`FuncOk`) if
* its block labels are distinct;
* its entry block exists and has no parameters;
* every edge goes to a block of the function, with as many arguments as
  the block has parameters, of the parameters' types;
* its slot declarations have distinct identifiers, and every slot that
  an `alloc`, a `free` or a parameter names is declared;
* its parameter slots are distinct, and their types are the signature's
  parameter types.

The linearisation of every `Lc` unit is well formed under a condition on
its scopes (`Linearise.ok`, `Proof/Linearise/Ok.lean`).

Owner: lane B.
-/

namespace VerifiedCC.IR.Cfg

/-- The edges a terminator may take. -/
def Term.edges : Term → List Edge
  | .jump e => [e]
  | .branch _ t f => [t, f]
  | .ret _ | .trap => []

/-- The slots an instruction allocates or frees. -/
def Inst.slots : Inst → List SlotId
  | .op _ => []
  | .alloc ss => ss
  | .free ss => ss

/-- The declared slot identifiers. -/
def Func.slotIds (f : Func) : List SlotId := f.slots.map (·.id)

/-- Edge `e` goes to a block of `f` whose parameters its arguments
match, in number and type. -/
def EdgeOk (f : Func) (e : Edge) : Prop :=
  ∃ blk, f.block e.target = some blk ∧ blk.params.map (·.1) = e.args.map (·.1)

structure FuncOk (f : Func) : Prop where
  labels : (f.blocks.map (·.1)).Nodup
  entry : ∃ blk, f.block f.entry = some blk ∧ blk.params = []
  edges : ∀ l blk, (l, blk) ∈ f.blocks → ∀ e ∈ blk.term.edges, EdgeOk f e
  slotIds : f.slotIds.Nodup
  slots : ∀ l blk, (l, blk) ∈ f.blocks → ∀ i ∈ blk.body, ∀ s ∈ i.slots, s ∈ f.slotIds
  params : ∀ p ∈ f.params, p.1 ∈ f.slotIds
  paramsNodup : (f.params.map (·.1)).Nodup
  sig : f.params.map (·.2) = f.sig.params

/-- A well-formed unit: every function is. -/
def Ok (u : Unit) : Prop := ∀ f ∈ u.funcs, FuncOk f

/-! ### The checker -/

def edgeOk (f : Func) (e : Edge) : Bool :=
  match f.block e.target with
  | some blk => decide (blk.params.map (·.1) = e.args.map (·.1))
  | none => false

def entryOk (f : Func) : Bool :=
  match f.block f.entry with
  | some blk => blk.params.isEmpty
  | none => false

def checkFunc (f : Func) : Bool :=
  decide (f.blocks.map (·.1)).Nodup && entryOk f &&
  f.blocks.all (fun lb => lb.2.term.edges.all (edgeOk f)) &&
  decide f.slotIds.Nodup &&
  f.blocks.all (fun lb => lb.2.body.all fun i => i.slots.all fun s => decide (s ∈ f.slotIds)) &&
  f.params.all (fun p => decide (p.1 ∈ f.slotIds)) &&
  decide (f.params.map (·.1)).Nodup && decide (f.params.map (·.2) = f.sig.params)

/-- The checker: a debugging aid in the pipeline (linearisation's output
is well formed by `Linearise.ok`). -/
def check (u : Unit) : Bool := u.funcs.all checkFunc

theorem edgeOk_iff (f : Func) (e : Edge) : edgeOk f e = true ↔ EdgeOk f e := by
  unfold edgeOk EdgeOk
  cases h : f.block e.target with
  | none => simp
  | some blk => simp

theorem entryOk_iff (f : Func) : entryOk f = true ↔ ∃ blk, f.block f.entry = some blk ∧ blk.params = [] := by
  unfold entryOk
  cases h : f.block f.entry with
  | none => simp
  | some blk => simp [List.isEmpty_iff]

theorem checkFunc_iff (f : Func) : checkFunc f = true ↔ FuncOk f := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, entryOk_iff, edgeOk_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, fun l blk hm e he => h3 (l, blk) hm e he, h4,
      fun l blk hm i hi s hs => h5 (l, blk) hm i hi s hs, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, fun lb hm e he => h3 lb.1 lb.2 hm e he⟩, h4⟩,
      fun lb hm i hi s hs => h5 lb.1 lb.2 hm i hi s hs⟩, h6⟩, h7⟩, h8⟩

/-- `check` decides `Ok`. -/
theorem check_iff (u : Unit) : check u = true ↔ Ok u := by
  simp only [check, List.all_eq_true, checkFunc_iff, Ok]

/-- Soundness of the checker. -/
theorem check_sound {u : Unit} (h : check u = true) : Ok u := (check_iff u).1 h

end VerifiedCC.IR.Cfg
