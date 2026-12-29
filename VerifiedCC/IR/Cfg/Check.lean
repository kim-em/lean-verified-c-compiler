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
* its slot declarations, static (`slots`) and dynamic (`dyns`), have
  distinct identifiers, together; every slot that an `alloc`, a `free`
  or a parameter names is declared, an `alloc`'s and a parameter's
  statically, a `free`'s statically or dynamically (milestone 9: `free`
  ends dynamic instances too); every `dynAlloc` and every slot of a
  return's `first` names a dynamic slot (docs/design/VLA.md section 4.3);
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
does `alloca` name one. `FuncOk.slots` asks each of them to be declared,
statically or dynamically (`Func.slotIds`, `Func.dynIds`), and
`FuncOk.allocs` an `alloc`'s to be static. -/
def Inst.slots : Inst → List SlotId
  | .op _ | .dynAlloc .. | .alloca .. | .callMem .. | .endFull => []
  | .alloc ss => ss
  | .free ss => ss

/-- The slots an `alloc` allocates (none for the other instructions). -/
def Inst.allocSlots : Inst → List SlotId
  | .alloc ss => ss
  | _ => []

/-- The dynamic slot a `dynAlloc` allocates (none for the other
instructions). -/
def Inst.dynSlots : Inst → List SlotId
  | .dynAlloc s _ _ => [s]
  | _ => []

/-- The declared slot identifiers. -/
def Func.slotIds (f : Func) : List SlotId := f.slots.map (·.id)

/-- The declared dynamic slot identifiers (milestone 9). -/
def Func.dynIds (f : Func) : List SlotId := f.dyns.map (·.id)

/-- The slots a terminator's return frees first (`Term.ret`'s `first`;
none for the other terminators). -/
@[simp] def Term.first : Term → List SlotId
  | .ret _ first => first
  | _ => []

/-- Edge `e` goes to a block of `f` whose parameters its arguments
match, in number and type. -/
def EdgeOk (f : Func) (e : Edge) : Prop :=
  ∃ blk, f.block e.target = some blk ∧ blk.params.map (·.1) = e.args.map (·.1)

structure FuncOk (f : Func) : Prop where
  labels : (f.blocks.map (·.1)).Nodup
  entry : ∃ blk, f.block f.entry = some blk ∧ blk.params = []
  edges : ∀ l blk, (l, blk) ∈ f.blocks → ∀ e ∈ blk.term.edges, EdgeOk f e
  slotIds : f.slotIds.Nodup
  /-- The dynamic slots' identifiers are distinct, and none is a static
  slot's. -/
  dynIds : f.dynIds.Nodup
  disjoint : ∀ s ∈ f.dynIds, s ∉ f.slotIds
  /-- Every slot an `alloc` or a `free` names is declared. -/
  slots : ∀ l blk, (l, blk) ∈ f.blocks → ∀ i ∈ blk.body, ∀ s ∈ i.slots, s ∈ f.slotIds ∨ s ∈ f.dynIds
  /-- No `alloc` names a dynamic slot (`Lc.Ok` checks that no `scope`
  does). -/
  allocs : ∀ l blk, (l, blk) ∈ f.blocks → ∀ i ∈ blk.body, ∀ s ∈ i.allocSlots, s ∉ f.dynIds
  /-- Every `dynAlloc` names a dynamic slot. -/
  dynAllocs : ∀ l blk, (l, blk) ∈ f.blocks → ∀ i ∈ blk.body, ∀ s ∈ i.dynSlots, s ∈ f.dynIds
  /-- Every slot of a return's `first` is a dynamic slot. -/
  firsts : ∀ l blk, (l, blk) ∈ f.blocks → ∀ s ∈ blk.term.first, s ∈ f.dynIds
  params : ∀ p ∈ f.params, p.1 ∈ f.slotIds
  paramsNodup : (f.params.map (·.1)).Nodup
  sig : f.paramTys = f.sig.params
  /-- A variadic function has no temp entry parameter (`Func.resParam`, as
  `Lc.Func.check`). -/
  resVa : f.resParam = none ∨ f.va = none

/-- A well-formed unit: every function is. -/
def Ok (u : Unit) : Prop := ∀ f ∈ u.funcs, FuncOk f

/-- An `alloc`'s slots are static ones. -/
theorem FuncOk.alloc_static {f : Func} (hf : FuncOk f) {l : Label} {blk : Block} (hb : (l, blk) ∈ f.blocks)
    {ss : List SlotId} (hi : .alloc ss ∈ blk.body) {s : SlotId} (hs : s ∈ ss) : s ∈ f.slotIds :=
  (hf.slots l blk hb _ hi s hs).resolve_right (hf.allocs l blk hb _ hi s hs)

/-- In a function with no dynamic slots, every slot an `alloc` or a `free`
names is a static one. -/
theorem FuncOk.slots_static {f : Func} (hf : FuncOk f) (hd : f.dyns = []) {l : Label} {blk : Block}
    (hb : (l, blk) ∈ f.blocks) {i : Inst} (hi : i ∈ blk.body) {s : SlotId} (hs : s ∈ i.slots) : s ∈ f.slotIds :=
  (hf.slots l blk hb i hi s hs).resolve_right (by simp [Func.dynIds, hd])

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

/-- An instruction's declaration facts, with the static and dynamic slot
identifiers as sets: `alloc`'s slots are static, `free`'s declared,
`dynAlloc`'s dynamic. -/
def instDeclOk (slots dyns : Std.HashSet SlotId) : Inst → Bool
  | .alloc ss => ss.all fun s => slots.contains s && !dyns.contains s
  | .free ss => ss.all fun s => slots.contains s || dyns.contains s
  | .dynAlloc s _ _ => dyns.contains s
  | .op _ | .alloca .. | .callMem .. | .endFull => true

/-- The function checker. Labels and slots are tested for repetition and
membership with hash sets, and edges' targets are looked up in an index,
so that a large function is checked in linear time. -/
def checkFunc (f : Func) : Bool :=
  let ix := f.index
  let slots : Std.HashSet SlotId := .ofList f.slotIds
  let dyns : Std.HashSet SlotId := .ofList f.dynIds
  nodupB {} (f.blocks.map (·.1)) && entryOk f &&
  f.blocks.all (fun lb => lb.2.term.edges.all (edgeOkIn ix)) &&
  nodupB {} f.slotIds && nodupB {} f.dynIds && f.dynIds.all (fun s => !slots.contains s) &&
  f.blocks.all (fun lb => lb.2.body.all (instDeclOk slots dyns) && lb.2.term.first.all dyns.contains) &&
  f.params.all (fun p => slots.contains p.1) &&
  nodupB {} (f.params.map (·.1)) && decide (f.paramTys = f.sig.params) && (f.resParam.isNone || f.va.isNone)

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

theorem instDeclOk_iff (f : Func) (i : Inst) :
    instDeclOk (.ofList f.slotIds) (.ofList f.dynIds) i = true ↔
      (∀ s ∈ i.slots, s ∈ f.slotIds ∨ s ∈ f.dynIds) ∧ (∀ s ∈ i.allocSlots, s ∉ f.dynIds) ∧
        ∀ s ∈ i.dynSlots, s ∈ f.dynIds := by
  cases i with
  | op _ => simp [instDeclOk, Inst.slots, Inst.allocSlots, Inst.dynSlots]
  | alloca => simp [instDeclOk, Inst.slots, Inst.allocSlots, Inst.dynSlots]
  | callMem => simp [instDeclOk, Inst.slots, Inst.allocSlots, Inst.dynSlots]
  | endFull => simp [instDeclOk, Inst.slots, Inst.allocSlots, Inst.dynSlots]
  | dynAlloc s n dims => simp [instDeclOk, Inst.slots, Inst.allocSlots, Inst.dynSlots, Std.HashSet.contains_ofList]
  | alloc ss =>
    simp only [instDeclOk, Inst.slots, Inst.allocSlots, Inst.dynSlots, List.all_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_false_iff_not,
      decide_eq_true_eq, List.not_mem_nil, false_implies, implies_true, and_true]
    constructor
    · intro h; exact ⟨fun s hs => .inl (h s hs).1, fun s hs => (h s hs).2⟩
    · intro h s hs
      exact ⟨(h.1 s hs).resolve_right (h.2 s hs), h.2 s hs⟩
  | free ss =>
    simp [instDeclOk, Inst.slots, Inst.allocSlots, Inst.dynSlots, Std.HashSet.contains_ofList]

theorem checkFunc_iff (f : Func) : checkFunc f = true ↔ FuncOk f := by
  simp only [checkFunc, nodupB_nil, edgeOkIn_index, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    entryOk_iff, edgeOk_iff, instDeclOk_iff, Bool.not_eq_true', Std.HashSet.contains_ofList,
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h4a⟩, h4b⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨h1, h2, fun l blk hm e he => h3 (l, blk) hm e he, h4, h4a, h4b,
      fun l blk hm i hi s hs => ((h5 (l, blk) hm).1 i hi).1 s hs,
      fun l blk hm i hi s hs => ((h5 (l, blk) hm).1 i hi).2.1 s hs,
      fun l blk hm i hi s hs => ((h5 (l, blk) hm).1 i hi).2.2 s hs,
      fun l blk hm s hs => (h5 (l, blk) hm).2 s hs, h6, h7, h8, by
        rcases h9 with h9 | h9
        · exact .inl (Option.isNone_iff_eq_none.mp h9)
        · exact .inr (Option.isNone_iff_eq_none.mp h9)⟩
  · rintro ⟨h1, h2, h3, h4, h4a, h4b, h5, h5a, h5d, h5f, h6, h7, h8, h9⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, fun lb hm e he => h3 lb.1 lb.2 hm e he⟩, h4⟩, h4a⟩, h4b⟩,
      fun lb hm => ⟨fun i hi => ⟨fun s hs => h5 lb.1 lb.2 hm i hi s hs,
        fun s hs => h5a lb.1 lb.2 hm i hi s hs, fun s hs => h5d lb.1 lb.2 hm i hi s hs⟩,
        fun s hs => h5f lb.1 lb.2 hm s hs⟩⟩, h6⟩, h7⟩, h8⟩, ?_⟩
    rcases h9 with h9 | h9
    · exact .inl (Option.isNone_iff_eq_none.mpr h9)
    · exact .inr (Option.isNone_iff_eq_none.mpr h9)

/-- `check` decides `Ok`. -/
theorem check_iff (u : Unit) : check u = true ↔ Ok u := by
  simp only [check, List.all_eq_true, checkFunc_iff, Ok]

/-- Soundness of the checker. -/
theorem check_sound {u : Unit} (h : check u = true) : Ok u := (check_iff u).1 h

end VerifiedCC.IR.Cfg
