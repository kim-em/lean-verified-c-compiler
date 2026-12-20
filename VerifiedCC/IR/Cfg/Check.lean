/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Sem
import Std.Data.HashMap
import Std.Data.HashSet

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
  | .ret _ _ | .trap => []

/-- The slot operands of `alloc` and `free` (whichever slots they name:
`free` also ends dynamic instances, so `.free [3]` lists 3 though 3 be
dynamic); a dynamic allocation's slot (`dynAlloc`) is not listed, nor
does `alloca` name one. Today's checker validates this list against the
static declarations (`Func.slotIds`), so a `free` of a dynamic slot
fails it until milestone 9's PR 1c adds the declaration facts of
`Func.dyns`. -/
def Inst.slots : Inst → List SlotId
  | .op _ | .dynAlloc .. | .alloca .. => []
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

/-- The blocks of `f` indexed by label; the first block with a label
wins, as in `Func.block`. -/
def Func.index (f : Func) : Std.HashMap Label Block :=
  f.blocks.foldr (fun lb m => m.insert lb.1 lb.2) {}

theorem lookup_foldr (bs : List (Label × Block)) (l : Label) :
    (bs.foldr (fun lb m => m.insert lb.1 lb.2) ({} : Std.HashMap Label Block))[l]? = bs.lookup l := by
  induction bs with
  | nil => simp
  | cons lb bs ih =>
    obtain ⟨l', b'⟩ := lb
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, ih]
    by_cases h : l' = l
    · subst h; simp [List.lookup]
    · have : (l' == l) = false := by simpa using h
      have h' : (l == l') = false := by simpa using Ne.symm h
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.lookup, h']

theorem Func.index_get (f : Func) (l : Label) : f.index[l]? = f.block l := lookup_foldr _ _

theorem Func.index_lookup (f : Func) : (fun l => f.index[l]?) = f.block := funext f.index_get

/-- `xs` has no repetitions and no element of `seen`, by one pass with a
hash set. -/
def nodupB {α : Type} [BEq α] [Hashable α] : Std.HashSet α → List α → Bool
  | _, [] => true
  | seen, x :: xs => !seen.contains x && nodupB (seen.insert x) xs

theorem nodupB_iff {α : Type} [BEq α] [LawfulBEq α] [Hashable α] : ∀ (seen : Std.HashSet α) (xs : List α),
    nodupB seen xs = true ↔ xs.Nodup ∧ ∀ x ∈ xs, seen.contains x = false
  | _, [] => by simp [nodupB]
  | seen, x :: xs => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', nodupB_iff (seen.insert x) xs,
      Std.HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun hx => (h3 x hx).1 rfl, h2⟩, h1, fun y hy => (h3 y hy).2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h2, fun y hy => ⟨fun e => h1 (e ▸ hy), h4 y hy⟩⟩

theorem nodupB_nil {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] (xs : List α) :
    nodupB {} xs = decide xs.Nodup := by
  have := nodupB_iff {} xs
  simp only [Std.HashSet.contains_empty, implies_true, and_true] at this
  by_cases h : xs.Nodup
  · simp [this.2 h, h]
  · cases e : nodupB {} xs
    · simp [h]
    · exact absurd (this.1 e) h

def edgeOk (f : Func) (e : Edge) : Bool :=
  match f.block e.target with
  | some blk => decide (blk.params.map (·.1) = e.args.map (·.1))
  | none => false

def entryOk (f : Func) : Bool :=
  match f.block f.entry with
  | some blk => blk.params.isEmpty
  | none => false

/-- `edgeOk` through an index of the blocks. -/
def edgeOkIn (ix : Std.HashMap Label Block) (e : Edge) : Bool :=
  match ix[e.target]? with
  | some blk => decide (blk.params.map (·.1) = e.args.map (·.1))
  | none => false

theorem edgeOkIn_index (f : Func) (e : Edge) : edgeOkIn f.index e = edgeOk f e := by
  simp only [edgeOkIn, edgeOk, Func.index_get]

/-- The function checker. Labels and slots are tested for repetition and
membership with hash sets, and edges' targets are looked up in an index,
so that a large function is checked in linear time. -/
def checkFunc (f : Func) : Bool :=
  let ix := f.index
  let slots : Std.HashSet SlotId := .ofList f.slotIds
  nodupB {} (f.blocks.map (·.1)) && entryOk f &&
  f.blocks.all (fun lb => lb.2.term.edges.all (edgeOkIn ix)) &&
  nodupB {} f.slotIds &&
  f.blocks.all (fun lb => lb.2.body.all fun i => i.slots.all fun s => slots.contains s) &&
  f.params.all (fun p => slots.contains p.1) &&
  nodupB {} (f.params.map (·.1)) && decide (f.params.map (·.2) = f.sig.params)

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
  simp only [checkFunc, nodupB_nil, edgeOkIn_index, Std.HashSet.contains_ofList, List.elem_iff,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, entryOk_iff, edgeOk_iff]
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
