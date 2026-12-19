/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Cfg.Sem

/-!
# The slot discipline

docs/design/OPT.md, section 2.2. A **slot discipline** for a function
annotates each label with a set of slot identifiers (`A l`, a list read
as a set; nothing requires them to be declared slots of the function.
`Cfg.Ok` checks that the parameter slots and the operands of `alloc` and
`free` are declared; a slot an expression names (`Expr.slot`) is checked
by neither, and for x86-64 by `ShapeExtra`'s slot references,
`ShapeExtra.slotRefs`). It is checked to be:

* **seeded by the parameters**: the entry's set includes every
  parameter slot, which `BindParams` makes live before the first block
  runs;
* **consistent on every edge**: the set at the end of a block, after its
  `alloc`s and `free`s, is included in the set of each of its
  successors (`tailOk`'s last case), unreachable predecessors included;
* **respected by `alloc`**: `alloc ss` names `ss` without duplicates, none
  of them in the set at that point. `alloc ss` adds `ss` to the set and
  `free ss` removes them.

The checked annotation over-approximates the slots whose current
binding is live (in the activation's live list) at each point, in every
execution (`Proof/Opt/Slots.lean`, `freshAllocs_of_slotDisc`), so an
`alloc` never finds the current binding of one of its slots live: `Bridge.FreshAllocs'`, proved from the units alone, with no
reference to a source program.

`FuncDisc f` is the existence of such an annotation, and
`SlotDisc g` holds when every function of `g` has one.
`SlotDisc.check g` validates the annotation `infer` computes (a
propagation from the entry, then from each block left unannotated, each
label taking the first set that reaches it) with `funcOk`, and a
successful check implies `SlotDisc g` (`SlotDisc.check_sound`). It does
not decide `SlotDisc`: a label first reached with a smaller set than a
later predecessor brings has no valid inferred set, though a larger one
may be a discipline. The inference is not proved complete. The check
returns a Boolean and nothing in the framework calls it: a pass that
uses it to establish `Pre.slots` of its candidate must itself return
`fallback` when it fails (docs/design/OPT.md, F6), and that its
candidates pass is observed, not proved.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-! ## The check of an annotation -/

/-- The set after instruction `i`, from `D`. -/
def slotsAfter (D : List SlotId) : Inst → List SlotId
  | .op _ => D
  | .alloc ss => ss ++ D
  | .free ss => D.filter (· ∉ ss)

/-- The set after the instructions `is`, from `D`. -/
def bodyAfter (D : List SlotId) (is : List Inst) : List SlotId := is.foldl slotsAfter D

/-- The rest of a block, instructions `is` then the terminator `t`, from
the set `D`, respects the annotation `A`: each `alloc ss` names distinct
slots outside the set, and the set at the end is included in each
successor's. -/
def tailOk (A : Label → List SlotId) : List SlotId → List Inst → Term → Bool
  | D, [], t => t.edges.all fun e => D.all (· ∈ A e.target)
  | D, .op _ :: is, t => tailOk A D is t
  | D, .alloc ss :: is, t => decide ss.Nodup && ss.all (· ∉ D) && tailOk A (ss ++ D) is t
  | D, .free ss :: is, t => tailOk A (D.filter (· ∉ ss)) is t

/-- **`A` is a slot discipline of `f`**: the entry's set has every
parameter slot, and every block respects `A` from its own label's set. -/
def funcOk (f : Func) (A : Label → List SlotId) : Bool :=
  f.params.all (fun p => p.1 ∈ A f.entry) && f.blocks.all fun lb => tailOk A (A lb.1) lb.2.body lb.2.term

/-- **A function has a slot discipline.** -/
def FuncDisc (f : Func) : Prop := ∃ A, funcOk f A = true

/-- **Every function of the unit has a slot discipline** (OPT.md 2.2). -/
def SlotDisc (g : Cfg.Unit) : Prop := ∀ f ∈ g.funcs, FuncDisc f

/-- `tailOk` reads the annotation only at the terminator's targets. -/
theorem tailOk_congr {A A' : Label → List SlotId} {t : Term} (h : ∀ e ∈ t.edges, A e.target = A' e.target) :
    ∀ (D : List SlotId) (is : List Inst), tailOk A D is t = tailOk A' D is t
  | D, [] => by
    simp only [tailOk]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact ⟨fun H e he => h e he ▸ H e he, fun H e he => (h e he).symm ▸ H e he⟩
  | D, .op _ :: is => by simp only [tailOk, tailOk_congr h D is]
  | D, .alloc ss :: is => by simp only [tailOk, tailOk_congr h _ is]
  | D, .free ss :: is => by simp only [tailOk, tailOk_congr h _ is]

/-- `tailOk` is antitone in the set: from a smaller set, an `alloc` has
fewer slots to avoid and every set after it is smaller. -/
theorem tailOk_anti {A : Label → List SlotId} {t : Term} :
    ∀ {D D' : List SlotId} (is : List Inst), tailOk A D is t = true → (∀ x ∈ D', x ∈ D) → tailOk A D' is t = true
  | D, D', [], h, hs => by
    simp only [tailOk, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact fun e he x hx => h e he x (hs x hx)
  | D, D', .op _ :: is, h, hs => by simp only [tailOk] at h ⊢; exact tailOk_anti is h hs
  | D, D', .alloc ss :: is, h, hs => by
    simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
    refine ⟨⟨h.1.1, fun x hx hx' => h.1.2 x hx (hs x hx')⟩, tailOk_anti is h.2 fun x hx => ?_⟩
    simp only [List.mem_append] at hx ⊢
    exact hx.imp id (hs x)
  | D, D', .free ss :: is, h, hs => by
    simp only [tailOk] at h ⊢
    exact tailOk_anti is h fun x hx => by
      simp only [List.mem_filter] at hx ⊢; exact ⟨hs x hx.1, hx.2⟩

/-! ## Inference -/

/-- An annotation from a list of labelled sets (the first entry of a
label; the empty set for a label with none). -/
def annOf (ann : List (Label × List SlotId)) (l : Label) : List SlotId := (ann.lookup l).getD []

theorem length_filter_le_of {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, q x = true → p x = true) → (xs.filter q).length ≤ (xs.filter p).length
  | [], _ => by simp
  | x :: xs, h => by
    have ih := length_filter_le_of xs fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hx := h x (List.mem_cons_self ..)
    rw [List.filter_cons, List.filter_cons]
    cases hq : q x <;> cases hp : p x <;> simp_all <;> omega

theorem length_filter_lt {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, q x = true → p x = true) → ∀ y ∈ xs, p y = true → q y = false →
      (xs.filter q).length < (xs.filter p).length
  | [], _, _, h, _, _ => by cases h
  | x :: xs, hpq, y, hy, hp, hq => by
    have hle := length_filter_le_of xs fun w hw => hpq w (List.mem_cons_of_mem _ hw)
    have hx := hpq x (List.mem_cons_self ..)
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · simp [hp, hq]; omega
    · have := length_filter_lt xs (fun w hw => hpq w (List.mem_cons_of_mem _ hw)) y hy hp hq
      cases hq' : q x <;> cases hp' : p x <;> simp_all <;> omega

/-- The blocks of `f` by label, built once per function (the first block
of a label, as `Func.block`). -/
def blockMap (f : Func) : Std.HashMap Label Block := f.blocks.foldr (fun lb m => m.insert lb.1 lb.2) {}

/-- Annotating a label of the block map leaves fewer of its labels
unannotated. -/
theorem unannotated_lt {bm : Std.HashMap Label Block} {ann : Std.HashMap Label (List SlotId)} {l : Label}
    {D : List SlotId} {blk : Block} (hn : ¬ ann.contains l = true) (hb : bm[l]? = some blk) :
    (bm.keys.filter fun x => !(ann.insert l D).contains x).length < (bm.keys.filter fun x => !ann.contains x).length := by
  apply length_filter_lt _ _ l (Std.HashMap.mem_keys.2 (Std.HashMap.mem_iff_isSome_getElem?.2 (by rw [hb]; rfl)))
  · simpa using hn
  · simp [Std.HashMap.contains_insert]
  · intro x _ hx
    simp only [Std.HashMap.contains_insert, Bool.not_or, Bool.and_eq_true] at hx
    exact hx.2

/-- Propagate sets along the edges from the worklist `ws` (labels with
the set reaching them): an unannotated label of the block map `bm`
takes the set it is first reached with, and passes on its block's set at
the end. Each label is annotated once, so the work is linear in the
function's blocks and edges (up to the set operations). It terminates by
the pair of the number of unannotated labels and the worklist's length
(no fuel). -/
def inferFrom (bm : Std.HashMap Label Block) (ann : Std.HashMap Label (List SlotId)) :
    List (Label × List SlotId) → Std.HashMap Label (List SlotId)
  | [] => ann
  | (l, D) :: ws =>
    if h : ann.contains l = true then inferFrom bm ann ws
    else
      match hb : bm[l]? with
      | some blk =>
        have := unannotated_lt (D := D) h hb
        let D' := bodyAfter D blk.body
        inferFrom bm (ann.insert l D) (blk.term.edges.map (fun e => (e.target, D')) ++ ws)
      | none => inferFrom bm ann ws
termination_by ws => ((bm.keys.filter fun x => !ann.contains x).length, ws.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ ‹_›
    | (apply Prod.Lex.right; simp)

/-- The labels some edge of `f` reaches. -/
def targets (f : Func) : Std.HashSet Label :=
  f.blocks.foldl (fun s lb => lb.2.term.edges.foldl (fun s e => s.insert e.target) s) {}

/-- **The inferred annotation**, as a map: propagated from the entry,
seeded with the parameter slots; then from each block no edge reaches,
seeded with the empty set, so that a set reaching a block from such an
unreachable predecessor is found before the block is seeded itself; then
from every block still unannotated, in the order of the block list,
seeded with the empty set. -/
def inferAnn (f : Func) : Std.HashMap Label (List SlotId) :=
  let bm := blockMap f
  let ts := targets f
  (f.blocks.filter (fun lb => !ts.contains lb.1) ++ f.blocks).foldl
    (fun ann lb => inferFrom bm ann [(lb.1, [])])
    (inferFrom bm {} [(f.entry, f.params.map (·.1))])

/-- The inferred annotation (the empty set for a label with none), as a
specification: `SlotDisc.check` binds the map itself, so as to build it
once per function. -/
def infer (f : Func) : Label → List SlotId := fun l => (inferAnn f).getD l []

/-- **The checker**: every function of `g` respects its inferred
annotation. -/
def SlotDisc.check (g : Cfg.Unit) : Bool :=
  g.funcs.all fun f =>
    -- The map is built once per function, before the lookup function
    -- `funcOk` calls for each block captures it (not `f`).
    let ann := inferAnn f
    funcOk f fun l => ann.getD l []

theorem SlotDisc.check_sound {g : Cfg.Unit} (h : SlotDisc.check g = true) : SlotDisc g := by
  intro f hf
  exact ⟨infer f, List.all_eq_true.1 h f hf⟩

end VerifiedCC.Compile.Opt
