/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Cfg.Sem

/-!
# The slot discipline

docs/design/OPT.md, section 2.2. A **slot discipline** for a function
annotates each label with a set of its slots (`A l`, a list read as a
set). It is checked to be:

* **seeded by the parameters**: the entry's set includes every
  parameter slot, which `BindParams` makes live before the first block
  runs;
* **consistent on every edge**: the set at the end of a block, after its
  `alloc`s and `free`s, is included in the set of each of its
  successors (`tailOk`'s last case), unreachable predecessors included;
* **respected by `alloc`**: `alloc ss` names `ss` without duplicates, none
  of them in the set at that point. `alloc ss` adds `ss` to the set and
  `free ss` removes them.

The checked annotation over-approximates the slots with a live instance
at each point, in every execution (`Proof/Opt/Slots.lean`,
`freshAllocs_of_slotDisc`), so an `alloc` never finds one of its slots
live: `Bridge.FreshAllocs'`, proved from the units alone, with no
reference to a source program.

`FuncDisc f` is the existence of such an annotation, and
`SlotDisc g` holds when every function of `g` has one.
`SlotDisc.check g` validates the annotation `infer` computes (a
propagation from the entry, then from each block left unannotated, each
label taking the first set that reaches it) with `funcOk`, and a
successful check implies `SlotDisc g` (`SlotDisc.check_sound`). It does
not decide `SlotDisc`: a label first reached with a smaller set than a
later predecessor brings has no valid inferred set, though a larger one
may be a discipline. The inference is not proved complete: a unit it
fails on is one whose candidate a pass refuses (docs/design/OPT.md, F6),
and that is observed, not proved.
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

/-- The labels of `f` not yet annotated by `ann`. -/
def unannotated (f : Func) (ann : List (Label × List SlotId)) : List Label :=
  (f.blocks.map (·.1)).filter fun x => (ann.lookup x).isNone

theorem mem_of_lookup {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β},
    xs.lookup l = some b → l ∈ xs.map (·.1)
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: xs, l, b, h => by
    by_cases hk : l = k
    · subst hk; simp
    · have : (l == k) = false := by simpa using hk
      simp only [List.lookup, this] at h
      simp [mem_of_lookup h]

theorem lookup_isSome_of_block {f : Func} {l : Label} {blk : Block} (h : f.block l = some blk) :
    l ∈ f.blocks.map (·.1) := mem_of_lookup h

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

theorem unannotated_lt {f : Func} {ann : List (Label × List SlotId)} {l : Label} {D : List SlotId}
    (hn : (ann.lookup l).isNone = true) (hl : l ∈ f.blocks.map (·.1)) :
    (unannotated f ((l, D) :: ann)).length < (unannotated f ann).length := by
  unfold unannotated
  apply length_filter_lt _ _ l hl hn
  · simp [List.lookup]
  · intro x _ hx
    by_cases h : x = l
    · subst h; simp [List.lookup] at hx
    · have : (x == l) = false := by simpa using h
      simpa [List.lookup, this] using hx

/-- Propagate sets along the edges from the worklist `ws` (labels with
the set reaching them): an unannotated label takes the set it is first
reached with, and passes on its block's set at the end. It terminates
by the pair of the number of unannotated labels and the worklist's
length (no fuel). -/
def inferFrom (f : Func) (ann : List (Label × List SlotId)) : List (Label × List SlotId) → List (Label × List SlotId)
  | [] => ann
  | (l, D) :: ws =>
    if h : (ann.lookup l).isNone = true then
      match hb : f.block l with
      | some blk =>
        have := unannotated_lt (D := D) h (lookup_isSome_of_block hb)
        inferFrom f ((l, D) :: ann) (blk.term.edges.map (fun e => (e.target, bodyAfter D blk.body)) ++ ws)
      | none => inferFrom f ann ws
    else inferFrom f ann ws
termination_by ws => ((unannotated f ann).length, ws.length)

/-- Some block of `f` has an edge to `l`. -/
def isTarget (f : Func) (l : Label) : Bool := f.blocks.any fun lb => lb.2.term.edges.any (·.target == l)

/-- **The inferred annotation**: propagated from the entry, seeded with
the parameter slots, then from each block still unannotated, seeded
with the empty set: first the blocks no edge reaches, so that a set
reaching a block from an unreachable predecessor is found before the
block is seeded itself, then the rest (blocks on unreachable cycles). -/
def infer (f : Func) : Label → List SlotId :=
  annOf <| (f.blocks.filter (fun lb => !isTarget f lb.1) ++ f.blocks).foldl
    (fun ann lb => inferFrom f ann [(lb.1, [])])
    (inferFrom f [] [(f.entry, f.params.map (·.1))])

/-- **The checker**: every function of `g` respects its inferred
annotation. -/
def SlotDisc.check (g : Cfg.Unit) : Bool := g.funcs.all fun f => funcOk f (infer f)

theorem SlotDisc.check_sound {g : Cfg.Unit} (h : SlotDisc.check g = true) : SlotDisc g := by
  intro f hf
  exact ⟨infer f, List.all_eq_true.1 h f hf⟩

end VerifiedCC.Compile.Opt
