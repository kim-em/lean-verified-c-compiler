/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Ssa
import VerifiedCC.Compile.Opt.Refs
import VerifiedCC.Compile.Opt.Slots

/-!
# `Cfg.DynOk`: the dynamic slots' discipline, and a proved checker

Milestone 9, docs/design/VLA.md section 4.3. `Cfg.DynOk f` holds of
every function with no dynamic form (no `DynDecl`, `dynAlloc` or
`Inst.alloca`: `Func.hasDyn`), by definition. For a function with one, it
asks the following. The site count (`OneSite`) is over every block of
the function, reachable or not, so a second `dynAlloc s` in an
unreachable block breaks it; the stack rules (`DynOkWith`: the stacks,
uses while live, `alloca` alone) are over the reachable blocks only. It
does not ask that every block be reachable, which is the checker's
premise instead (`AllReach` in `check_iff`), established by `Cfg.prune`
(`Compile/Prune.lean`):

* **one site** (`OneSite`): each slot of `dyns` has exactly one
  `dynAlloc` in the function;
* **a stack per point** (`DynOkWith`): there is a map `σ` from each
  reachable block to a list of dynamic slots, its *dynamic stack* at
  entry (top first), with the entry block's `[]`, such that along the
  block's instructions (`DynOk.instStep`) `dynAlloc s` pushes `s`, not
  already on it; a `free ss` naming dynamic slots pops exactly them,
  whose list (its dynamic entries, in their order) is the top segment of
  the stack in its order from the top (the order matters: `Mem.freeAll`
  stamps each death, so `[outer, inner]` is not `[inner, outer]`); a
  `Term.ret`'s `first` is a top segment in the same sense; and each
  edge's target has the source's stack at the edge (`DynOk.termOk`);
* **uses while live**: every `Expr.slot s` of a dynamic slot occurs where
  `s` is on the stack, checked against the stack before the
  instruction's own change (a `dynAlloc s n`'s size `n` against the stack
  without `s`, a terminator's operands and edges against the stack at
  the terminator). The size of `dynAlloc s n` cannot name `s` directly:
  an `Expr .size` names no slot (`slotsOf_exprRefs_int`), so a size
  computed from the slot's own address goes through an ordinary
  instruction (`ptrToInt`, a load) that uses `Expr.slot s`, which this
  rule rejects when that instruction runs while `s` is not live. The
  rule is about the direct use only: an integer saved from the address
  while `s` was live (C17 6.3.2.3p6) is an ordinary value, and a loop
  that converts the live slot's address, frees the slot and carries the
  integer into the next trip's size is accepted (6.2.4p2 makes only
  the pointer value indeterminate at the lifetime's end);
* **`alloca` alone**: an `Inst.alloca` occurs only where the stack is
  empty (V1's refusal, seen in the IR).

**The checker** (`DynOk.check`) accepts a function with no dynamic form
without more (the prunes skip static functions, which can keep
unreachable blocks); for a dynamic one it checks the sites with a count
per slot, then runs a worklist from the entry block (`DynOk.explore`)
that records each block's stack when first reached, and then checks
every block against the recorded stacks, which compares them at every
other edge into a block (joins and back edges). The worklist terminates
on the number of blocks not yet recorded and its own length (no fuel).

`DynOk.check_iff` decides `DynOk` for a function with `Cfg.FuncOk f`
and `AllReach f` whenever `f.hasDyn` holds (`Cfg.prune` is one way to
establish `AllReach`, `Proof.Prune.pruneFunc_allReach`; a hand-built
function can have it already). `FuncOk` is a premise of completeness: a
dynamic function whose entry `dynAlloc 1; jump 5` targets a label with
no block satisfies `DynOk` (the stack map gives the missing label `[1]`)
but is rejected, the checker reading a label it never recorded as `[]`
(`DynOkTests.dangling_dynOk`). Outside the premises the checker's
acceptance is still sound (`check_sound`), and it rejects every dynamic
function with an unreached block (`check_unreached`). `checkUnit_iff`
lifts the decision to a unit with `Cfg.Ok`.
-/

namespace VerifiedCC.IR.Cfg

open VerifiedCC.Proof.Opt (RefKey exprRefs instrRefs instRefs edgeRefs)

/-- **The function has a dynamic form** (milestone 9): a dynamic slot
(`DynDecl`), or a dynamic allocation (`dynAlloc`, `alloca`). -/
def Func.hasDyn (f : Func) : Bool :=
  !f.dyns.isEmpty || f.blocks.any fun lb => lb.2.body.any Inst.isDyn

/-- Every block of `f` is reachable from the entry. -/
def AllReach (f : Func) : Prop := ∀ l b, (l, b) ∈ f.blocks → Reachable f l

/-- The slot a reference names. -/
def slotOfRef : RefKey → Option SlotId
  | .slot _ s => some s
  | _ => none

/-- The slots references name. -/
def slotsOf (ks : List RefKey) : List SlotId := ks.filterMap slotOfRef

theorem slotsOf_append (a b : List RefKey) : slotsOf (a ++ b) = slotsOf a ++ slotsOf b := by
  simp [slotsOf]

/-- **An integer expression names no slot**: `Expr.slot` is a pointer,
and no integer operation takes a pointer operand. So the size of a
`dynAlloc s n` cannot name `s` itself. -/
theorem slotsOf_exprRefs_int (fn : SymRef) : ∀ {t : Sty} (e : Expr t), t ≠ .ptr → slotsOf (exprRefs fn e) = []
  | _, .temp _, _ | _, .const _, _ | _, .null, _ | _, .fconst _, _ | _, .sym _, _ => by simp [exprRefs, slotsOf, slotOfRef]
  | _, .slot _, h => (h rfl).elim
  | _, .bin _ a b, _ => by
    rw [exprRefs, slotsOf_append, slotsOf_exprRefs_int fn a (by simp), slotsOf_exprRefs_int fn b (by simp)]; rfl
  | _, .shift _ a n, _ => by
    rw [exprRefs, slotsOf_append, slotsOf_exprRefs_int fn a (by simp), slotsOf_exprRefs_int fn n (by simp)]; rfl
  | _, .un _ a, _ => by rw [exprRefs, slotsOf_exprRefs_int fn a (by simp)]
  | _, .cmp _ a b, _ => by
    rw [exprRefs, slotsOf_append, slotsOf_exprRefs_int fn a (by simp), slotsOf_exprRefs_int fn b (by simp)]; rfl
  | _, .lnot a, _ => by rw [exprRefs, slotsOf_exprRefs_int fn a (by simp)]
  | _, .conv a, _ => by rw [exprRefs, slotsOf_exprRefs_int fn a (by simp)]
  | _, .fneg a, _ => by rw [exprRefs, slotsOf_exprRefs_int fn a (by simp)]
  | _, .fcmp _ a b, _ => by
    rw [exprRefs, slotsOf_append, slotsOf_exprRefs_int fn a (by simp), slotsOf_exprRefs_int fn b (by simp)]; rfl
  | _, .ftruth a, _ => by rw [exprRefs, slotsOf_exprRefs_int fn a (by simp)]
  | _, .itof a, _ => by rw [exprRefs, slotsOf_exprRefs_int fn a (by simp)]
  | _, .ftoi a, _ => by rw [exprRefs, slotsOf_exprRefs_int fn a (by simp)]

/-- `s` is a dynamic slot of `f`. -/
def Func.isDynSlot (f : Func) (s : SlotId) : Bool := f.dynIds.contains s

/-- The dynamic slots the `dynAlloc`s of `f` allocate, one per site. -/
def Func.dynSites (f : Func) : List SlotId := f.blocks.flatMap fun lb => lb.2.body.flatMap Inst.dynSlots

/-- **One site**: each dynamic slot has exactly one `dynAlloc`, counted
over every block of the function, reachable or not (`Func.dynSites`). -/
def OneSite (f : Func) : Prop := ∀ s ∈ f.dynIds, f.dynSites.count s = 1

namespace DynOk

section
variable (isD : SlotId → Bool) (fn : SymRef)

/-- Every dynamic slot of `us` is on the stack `S`. -/
def usesOk (S us : List SlotId) : Bool := us.all fun s => !isD s || S.contains s

/-- The slots an instruction's operands name: an ordinary instruction's,
a `dynAlloc`'s size's and dimensions', an `alloca`'s size's; the operands of `alloc` and
`free` are not uses. -/
def instUses : Inst → List SlotId
  | .op i => slotsOf (instrRefs fn i)
  | .dynAlloc _ n dims => slotsOf (exprRefs fn n ++ dims.flatMap (exprRefs fn))
  | .alloca _ n => slotsOf (exprRefs fn n)
  | .callMem dst f sig n al args => slotsOf (instRefs fn (.callMem dst f sig n al args))
  | .alloc _ | .free _ | .endFull => []

/-- The slots a terminator's operands and edges' arguments name (a
return's `first` is not a use). -/
def termUses : Term → List SlotId
  | .jump e => slotsOf (edgeRefs fn e)
  | .branch c t f => slotsOf (exprRefs fn c ++ edgeRefs fn t ++ edgeRefs fn f)
  | .ret (some v) _ => slotsOf (exprRefs fn v.2)
  | .ret none _ | .trap => []

/-- **The stack after an instruction**, from `S` (none: a violation):
its uses on `S`; then `dynAlloc s` pushes `s`, not already on it; a
`free` pops its dynamic slots, which are the top segment of `S` in its
order; an `alloca` needs the empty stack. -/
def instStep (S : List SlotId) (i : Inst) : Option (List SlotId) :=
  if usesOk isD S (instUses fn i) then
    match i with
    | .op _ | .alloc _ | .callMem .. | .endFull => some S
    | .free ss =>
      let ds := ss.filter isD
      if ds.isPrefixOf S then some (S.drop ds.length) else none
    | .dynAlloc s _ _ => if S.contains s then none else some (s :: S)
    | .alloca .. => if S.isEmpty then some S else none
  else none

/-- The stack after a body's instructions, from `S`. -/
def bodyStep : List SlotId → List Inst → Option (List SlotId)
  | S, [] => some S
  | S, i :: is => (instStep isD fn S i).bind fun S' => bodyStep S' is

/-- **A terminator at the stack `S`**, with the blocks' stacks `σ`: its
uses on `S`, each edge's target at `S`, and a return's `first` a top
segment of `S`. -/
def termOk (σ : Label → List SlotId) (S : List SlotId) (t : Term) : Bool :=
  usesOk isD S (termUses fn t) && t.edges.all (fun e => σ e.target == S) && t.first.isPrefixOf S

/-- **A block entered at the stack `S`**, with the blocks' stacks `σ`. -/
def blockOk (σ : Label → List SlotId) (S : List SlotId) (b : Block) : Bool :=
  match bodyStep isD fn S b.body with
  | some S' => termOk isD fn σ S' b.term
  | none => false

end

end DynOk

/-- **A stack per point** (`σ`): the entry's stack is empty, and every
reachable block is well formed from its stack. -/
structure DynOkWith (f : Func) (σ : Label → List SlotId) : Prop where
  entry : σ f.entry = []
  blocks : ∀ l b, f.block l = some b → Reachable f l → DynOk.blockOk f.isDynSlot f.name σ (σ l) b = true

/-- **`Cfg.DynOk`** (docs/design/VLA.md section 4.3): a function with no
dynamic form, or one with one site per dynamic slot and a stack per
point. -/
def DynOk (f : Func) : Prop := f.hasDyn = false ∨ (OneSite f ∧ ∃ σ, DynOkWith f σ)

/-- Every function of the unit is `DynOk`. -/
def Unit.DynOk (g : Unit) : Prop := ∀ f ∈ g.funcs, Cfg.DynOk f

namespace DynOk

/-! ### The checker -/

/-- **The worklist**: from the labels with the stack they are reached
with (`ws`), each label of the block map `bm` not yet recorded in `ann`
records the stack it is first reached with, and passes on its body's
stack along its edges (none if its body is refused: the final check then
rejects it). Each label is recorded once; it terminates by the pair of
the number of unrecorded labels and the worklist's length. -/
def explore (isD : SlotId → Bool) (fn : SymRef) (bm : Std.HashMap Label Block) (ann : Std.HashMap Label (List SlotId)) :
    List (Label × List SlotId) → Std.HashMap Label (List SlotId)
  | [] => ann
  | (l, S) :: ws =>
    if h : ann.contains l = true then explore isD fn bm ann ws
    else
      match hb : bm[l]? with
      | some blk =>
        have := Compile.Opt.unannotated_lt (D := S) h hb
        match bodyStep isD fn S blk.body with
        | some S' => explore isD fn bm (ann.insert l S) (blk.term.edges.map (fun e => (e.target, S')) ++ ws)
        | none => explore isD fn bm (ann.insert l S) ws
      | none => explore isD fn bm ann ws
termination_by ws => ((bm.keys.filter fun x => !ann.contains x).length, ws.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ ‹_›
    | (apply Prod.Lex.right; simp)


section
variable {isD : SlotId → Bool} {fn : SymRef} {bm : Std.HashMap Label Block} {ann : Std.HashMap Label (List SlotId)}
  {l : Label} {S : List SlotId} {ws : List (Label × List SlotId)}

theorem explore_nil : explore isD fn bm ann [] = ann := by rw [explore]

theorem explore_seen (h : ann.contains l = true) : explore isD fn bm ann ((l, S) :: ws) = explore isD fn bm ann ws := by
  rw [explore, dite_eq_left_of_eq_true (eq_true h)]

theorem explore_some {blk : Block} {S' : List SlotId} (h : ¬ ann.contains l = true) (hb : bm[l]? = some blk)
    (hS : bodyStep isD fn S blk.body = some S') :
    explore isD fn bm ann ((l, S) :: ws) =
      explore isD fn bm (ann.insert l S) (blk.term.edges.map (fun e => (e.target, S')) ++ ws) := by
  rw [explore, dite_eq_right_of_eq_false (eq_false h)]; split
  · rename_i blk' hb'; rw [hb] at hb'; cases hb'; simp only [hS]
  · rename_i hb'; rw [hb] at hb'; cases hb'

theorem explore_stuck {blk : Block} (h : ¬ ann.contains l = true) (hb : bm[l]? = some blk)
    (hS : bodyStep isD fn S blk.body = none) :
    explore isD fn bm ann ((l, S) :: ws) = explore isD fn bm (ann.insert l S) ws := by
  rw [explore, dite_eq_right_of_eq_false (eq_false h)]; split
  · rename_i blk' hb'; rw [hb] at hb'; cases hb'; simp only [hS]
  · rename_i hb'; rw [hb] at hb'; cases hb'

theorem explore_none (h : ¬ ann.contains l = true) (hb : bm[l]? = none) :
    explore isD fn bm ann ((l, S) :: ws) = explore isD fn bm ann ws := by
  rw [explore, dite_eq_right_of_eq_false (eq_false h)]; split
  · rename_i blk' hb'; rw [hb] at hb'; cases hb'
  · rfl

end

/-- The number of `dynAlloc` sites of each slot. -/
def siteCounts (sites : List SlotId) : Std.HashMap SlotId Nat :=
  sites.foldl (fun m s => m.insert s (m.getD s 0 + 1)) {}

/-- `OneSite`, decided with a count per slot. -/
def oneSiteB (f : Func) : Bool :=
  let c := siteCounts f.dynSites
  f.dynIds.all fun s => c.getD s 0 == 1

/-- **The checker**: a function with no dynamic form passes; a dynamic one
needs one site per slot, its entry recorded with the empty stack, and
every block recorded and well formed from its recorded stack. -/
def check (f : Func) : Bool :=
  !f.hasDyn ||
    (oneSiteB f &&
      let D : Std.HashSet SlotId := .ofList f.dynIds
      let ann := explore D.contains f.name f.index {} [(f.entry, [])]
      ann[f.entry]? == some [] &&
        f.blocks.all fun lb => ann.contains lb.1 && blockOk D.contains f.name (fun l => ann.getD l []) (ann.getD lb.1 []) lb.2)

/-- The unit checker. -/
def checkUnit (g : Unit) : Bool := g.funcs.all check

/-! ### Soundness -/

theorem isD_eq (f : Func) : (fun s => (Std.HashSet.ofList f.dynIds).contains s) = f.isDynSlot := by
  funext s; simp [Func.isDynSlot, Std.HashSet.contains_ofList]

theorem siteCounts_go : ∀ (sites : List SlotId) (m : Std.HashMap SlotId Nat) (s : SlotId),
    (sites.foldl (fun m s => m.insert s (m.getD s 0 + 1)) m).getD s 0 = m.getD s 0 + sites.count s
  | [], m, s => by simp
  | x :: xs, m, s => by
    rw [List.foldl_cons, siteCounts_go xs, Std.HashMap.getD_insert, List.count_cons]
    by_cases h : x = s
    · subst h; simp; omega
    · have : (x == s) = false := by simpa using h
      simp [this]

theorem oneSiteB_iff (f : Func) : oneSiteB f = true ↔ OneSite f := by
  simp only [oneSiteB, siteCounts, List.all_eq_true, beq_iff_eq, OneSite]
  constructor <;> intro h s hs <;> have := h s hs <;> rw [siteCounts_go] at * <;> simpa using this

/-- **The checker's acceptance is sound**, for any function. -/
theorem check_sound {f : Func} (h : check f = true) : DynOk f := by
  unfold check at h
  cases hd : f.hasDyn with
  | false => exact .inl hd
  | true =>
    simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, isD_eq] at h
    obtain ⟨hs, he, hb⟩ := h
    refine .inr ⟨(oneSiteB_iff f).1 hs, _, ⟨?_, fun l b hlb _ => (hb (l, b) (Func.block_mem hlb)).2⟩⟩
    rw [Std.HashMap.getD_eq_getD_getElem?, he]; rfl

/-! ### The worklist's records -/

section
variable {isD : SlotId → Bool} {fn : SymRef} {f : Func}

/-- Every label the worklist records was on it, or recorded before. -/
theorem explore_reach (P : Label → Prop) (hsc : ∀ l b, f.index[l]? = some b → P l → ∀ e ∈ b.term.edges, P e.target) :
    ∀ (ann : Std.HashMap Label (List SlotId)) (ws : List (Label × List SlotId)),
      (∀ x, ann.contains x = true → P x) → (∀ p ∈ ws, P p.1) →
        ∀ x, (explore isD fn f.index ann ws).contains x = true → P x := by
  intro ann ws
  induction ann, ws using explore.induct (isD := isD) (fn := fn) (bm := f.index) with
  | case1 ann => intro ha _; rw [explore_nil]; exact ha
  | case2 ann l S ws h ih =>
    intro ha hw; rw [explore_seen h]
    exact ih ha fun p hp => hw p (List.mem_cons_of_mem _ hp)
  | case3 ann l S ws h blk hb _ S' hS ih =>
    intro ha hw; rw [explore_some h hb hS]
    have hl : P l := hw (l, S) List.mem_cons_self
    refine ih (fun x hx => ?_) fun p hp => ?_
    · rw [Std.HashMap.contains_insert] at hx
      rcases Bool.or_eq_true_iff.mp hx with hx | hx
      · rw [beq_iff_eq] at hx; exact hx ▸ hl
      · exact ha x hx
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        exact hsc l blk hb hl e he
      · exact hw p (List.mem_cons_of_mem _ hp)
  | case4 ann l S ws h blk hb _ hS ih =>
    intro ha hw; rw [explore_stuck h hb hS]
    have hl : P l := hw (l, S) List.mem_cons_self
    refine ih (fun x hx => ?_) fun p hp => hw p (List.mem_cons_of_mem _ hp)
    rw [Std.HashMap.contains_insert] at hx
    rcases Bool.or_eq_true_iff.mp hx with hx | hx
    · rw [beq_iff_eq] at hx; exact hx ▸ hl
    · exact ha x hx
  | case5 ann l S ws h hb ih =>
    intro ha hw; rw [explore_none h hb]
    exact ih ha fun p hp => hw p (List.mem_cons_of_mem _ hp)

/-- **Completeness of the worklist**: if the stacks `σ` are a valid
assignment along the edges it follows (every label it expands with the
stack `σ` gives each edge's target `σ`), then it records exactly `σ`,
keeps what was recorded, records or skips (no block) every label of its
worklist, and its records are closed under the edges of their blocks
(a target recorded or with no block). -/
theorem explore_complete (σ : Label → List SlotId) (P : Label → Prop)
    (hstep : ∀ l b, f.index[l]? = some b → P l → ∃ S', bodyStep isD fn (σ l) b.body = some S' ∧
      ∀ e ∈ b.term.edges, σ e.target = S' ∧ P e.target) :
    ∀ (ann : Std.HashMap Label (List SlotId)) (ws : List (Label × List SlotId)),
      (∀ x S, ann[x]? = some S → S = σ x) → (∀ p ∈ ws, p.2 = σ p.1 ∧ P p.1) →
      (∀ x, ann.contains x = true → ∀ b, f.index[x]? = some b → ∀ e ∈ b.term.edges,
        ann.contains e.target = true ∨ (∃ S, (e.target, S) ∈ ws) ∨ f.index[e.target]? = none) →
      let r := explore isD fn f.index ann ws
      (∀ x S, r[x]? = some S → S = σ x) ∧ (∀ x, ann.contains x = true → r.contains x = true) ∧
        (∀ p ∈ ws, r.contains p.1 = true ∨ f.index[p.1]? = none) ∧
        (∀ x, r.contains x = true → ∀ b, f.index[x]? = some b → ∀ e ∈ b.term.edges,
          r.contains e.target = true ∨ f.index[e.target]? = none) := by
  intro ann ws
  induction ann, ws using explore.induct (isD := isD) (fn := fn) (bm := f.index) with
  | case1 ann =>
    intro h1 _ h3
    rw [explore_nil]
    refine ⟨h1, fun _ h => h, by simp, fun x hx b hb e he => ?_⟩
    rcases h3 x hx b hb e he with h | ⟨_, h⟩ | h
    · exact .inl h
    · cases h
    · exact .inr h
  | case2 ann l S ws h ih =>
    intro h1 h2 h3
    rw [explore_seen h]
    obtain ⟨r1, r2, r3, r4⟩ := ih h1 (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) fun x hx b hb e he => by
      rcases h3 x hx b hb e he with h' | ⟨S', h'⟩ | h'
      · exact .inl h'
      · rcases List.mem_cons.mp h' with h' | h'
        · simp only [Prod.mk.injEq] at h'; exact .inl (h'.1 ▸ h)
        · exact .inr (.inl ⟨S', h'⟩)
      · exact .inr (.inr h')
    refine ⟨r1, r2, fun p hp => ?_, r4⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl (r2 _ h)
    · exact r3 p hp
  | case3 ann l S ws h blk hb _ S' hS ih =>
    intro h1 h2 h3
    rw [explore_some h hb hS]
    obtain ⟨hSl, hPl⟩ := h2 (l, S) List.mem_cons_self
    simp only at hSl hPl
    obtain ⟨S₀, hS₀, hed⟩ := hstep l blk hb hPl
    rw [← hSl, hS] at hS₀
    cases hS₀
    have h1' : ∀ x T, (ann.insert l S)[x]? = some T → T = σ x := by
      intro x T hx
      rw [Std.HashMap.getElem?_insert] at hx
      split at hx
      · rename_i e; rw [beq_iff_eq] at e; subst e; cases hx; exact hSl
      · exact h1 x T hx
    have h2' : ∀ p ∈ blk.term.edges.map (fun e => (e.target, S')) ++ ws, p.2 = σ p.1 ∧ P p.1 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        exact ⟨(hed e he).1.symm, (hed e he).2⟩
      · exact h2 p (List.mem_cons_of_mem _ hp)
    have h3' : ∀ x, (ann.insert l S).contains x = true → ∀ b, f.index[x]? = some b → ∀ e ∈ b.term.edges,
        (ann.insert l S).contains e.target = true ∨
          (∃ T, (e.target, T) ∈ blk.term.edges.map (fun e => (e.target, S')) ++ ws) ∨ f.index[e.target]? = none := by
      intro x hx b hbx e he
      rw [Std.HashMap.contains_insert] at hx
      rcases Bool.or_eq_true_iff.mp hx with hx | hx
      · rw [beq_iff_eq] at hx; subst hx
        rw [hb] at hbx; cases hbx
        exact .inr (.inl ⟨S', List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)⟩)
      · rcases h3 x hx b hbx e he with h' | ⟨T, h'⟩ | h'
        · exact .inl (by rw [Std.HashMap.contains_insert, h']; simp)
        · rcases List.mem_cons.mp h' with h' | h'
          · simp only [Prod.mk.injEq] at h'
            exact .inl (by rw [Std.HashMap.contains_insert, h'.1]; simp)
          · exact .inr (.inl ⟨T, List.mem_append_right _ h'⟩)
        · exact .inr (.inr h')
    obtain ⟨r1, r2, r3, r4⟩ := ih h1' h2' h3'
    refine ⟨r1, fun x hx => r2 x (by rw [Std.HashMap.contains_insert, hx]; simp), fun p hp => ?_, r4⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl (r2 _ (by rw [Std.HashMap.contains_insert]; simp))
    · exact r3 p (List.mem_append_right _ hp)
  | case4 ann l S ws h blk hb _ hS ih =>
    intro _ h2 _
    obtain ⟨hSl, hPl⟩ := h2 (l, S) List.mem_cons_self
    simp only at hSl hPl
    obtain ⟨S₀, hS₀, -⟩ := hstep l blk hb hPl
    rw [← hSl, hS] at hS₀
    cases hS₀
  | case5 ann l S ws h hb ih =>
    intro h1 h2 h3
    rw [explore_none h hb]
    obtain ⟨r1, r2, r3, r4⟩ := ih h1 (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) fun x hx b hbx e he => by
      rcases h3 x hx b hbx e he with h' | ⟨T, h'⟩ | h'
      · exact .inl h'
      · rcases List.mem_cons.mp h' with h' | h'
        · simp only [Prod.mk.injEq] at h'; exact .inr (.inr (h'.1 ▸ hb))
        · exact .inr (.inl ⟨T, h'⟩)
      · exact .inr (.inr h')
    refine ⟨r1, r2, fun p hp => ?_, r4⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr hb
    · exact r3 p hp

end

/-! ### Completeness and the decision -/

/-- `termOk` reads the stacks only at the edges' targets. -/
theorem termOk_congr {isD : SlotId → Bool} {fn : SymRef} {σ σ' : Label → List SlotId} {S : List SlotId} {t : Term}
    (h : ∀ e ∈ t.edges, σ e.target = σ' e.target) : termOk isD fn σ S t = termOk isD fn σ' S t := by
  unfold termOk
  congr 2
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, beq_iff_eq]
  exact ⟨fun H e he => (h e he) ▸ H e he, fun H e he => (h e he).symm ▸ H e he⟩

theorem blockOk_congr {isD : SlotId → Bool} {fn : SymRef} {σ σ' : Label → List SlotId} {S : List SlotId} {b : Block}
    (h : ∀ e ∈ b.term.edges, σ e.target = σ' e.target) : blockOk isD fn σ S b = blockOk isD fn σ' S b := by
  unfold blockOk
  split <;> simp only [termOk_congr h]

/-- A label a path reaches, with a block, is recorded by a worklist whose
records contain the entry and are closed under the edges. -/
theorem contains_of_path {f : Func} {r : Std.HashMap Label (List SlotId)} (he : r.contains f.entry = true)
    (hc : ∀ x, r.contains x = true → ∀ b, f.index[x]? = some b → ∀ e ∈ b.term.edges,
      r.contains e.target = true ∨ f.index[e.target]? = none) :
    ∀ {ls l}, Path f f.entry ls l → (∃ b, f.block l = some b) → r.contains l = true := by
  intro ls l hp
  induction hp with
  | refl => intro _; exact he
  | @step ls l l' hp hs ih =>
    intro ⟨b', hb'⟩
    obtain ⟨b, hb, e, he', rfl⟩ := hs
    rcases hc l (ih ⟨b, hb⟩) b (by rw [Func.index_get]; exact hb) e he' with h | h
    · exact h
    · rw [Func.index_get, hb'] at h; cases h

/-- **Completeness of the checker**, for a well-formed function whose
blocks are all reachable when it has a dynamic form. -/
theorem check_complete {f : Func} (hf : FuncOk f) (hr : f.hasDyn = true → AllReach f) (h : DynOk f) :
    check f = true := by
  unfold check
  cases hd : f.hasDyn with
  | false => rfl
  | true =>
    have hall := hr hd
    rcases h with h | ⟨hs, σ, hσ⟩
    · rw [hd] at h; cases h
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, isD_eq]
    -- The worklist's run, with the valid stacks `σ` along the reachable labels.
    have hstep : ∀ l b, f.index[l]? = some b → Reachable f l → ∃ S', bodyStep f.isDynSlot f.name (σ l) b.body = some S' ∧
        ∀ e ∈ b.term.edges, σ e.target = S' ∧ Reachable f e.target := by
      intro l b hb hl
      rw [Func.index_get] at hb
      have hk := hσ.blocks l b hb hl
      unfold blockOk at hk
      split at hk
      · rename_i S' hS'
        refine ⟨S', hS', fun e he => ⟨?_, ?_⟩⟩
        · simp only [termOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
          exact hk.1.2 e he
        · obtain ⟨ls, hp⟩ := hl
          exact ⟨_, .step hp ⟨b, hb, e, he, rfl⟩⟩
      · cases hk
    obtain ⟨r1, -, r3, r4⟩ := explore_complete (isD := f.isDynSlot) (fn := f.name) σ (Reachable f) hstep {}
      [(f.entry, [])] (by simp) (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨hσ.entry.symm, _, .refl⟩)
      (by simp)
    generalize explore f.isDynSlot f.name f.index {} [(f.entry, [])] = r at r1 r3 r4 ⊢
    have hent : r.contains f.entry = true := by
      rcases r3 (f.entry, []) (List.mem_singleton_self _) with h | h
      · exact h
      · obtain ⟨eb, heb, -⟩ := hf.entry
        rw [Func.index_get, heb] at h; cases h
    have hin : ∀ l b, (l, b) ∈ f.blocks → r.contains l = true := fun l b hlb => by
      obtain ⟨ls, hp⟩ := hall l b hlb
      exact contains_of_path hent r4 hp ⟨b, Func.block_of_mem hf.labels hlb⟩
    have hget : ∀ l, r.contains l = true → r.getD l [] = σ l := by
      intro l hl
      rw [Std.HashMap.getD_eq_getD_getElem?]
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (Std.HashMap.contains_eq_isSome_getElem?.symm.trans hl)
      rw [hS, r1 l S hS]; rfl
    refine ⟨(oneSiteB_iff f).2 hs, ?_, fun lb hlb => ⟨hin lb.1 lb.2 hlb, ?_⟩⟩
    · obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (Std.HashMap.contains_eq_isSome_getElem?.symm.trans hent)
      rw [hS, r1 _ S hS, hσ.entry]
    · have hb := Func.block_of_mem hf.labels hlb
      have hl := hall lb.1 lb.2 hlb
      rw [hget _ (hin lb.1 lb.2 hlb), blockOk_congr (σ' := σ) fun e he => ?_]
      · exact hσ.blocks _ _ hb hl
      · obtain ⟨b', hb', -⟩ := hf.edges lb.1 lb.2 hlb e he
        obtain ⟨ls, hp⟩ := hl
        exact hget _ (contains_of_path hent r4 (.step hp ⟨lb.2, hb, e, he, rfl⟩) ⟨b', hb'⟩)

/-- **The decision theorem** (docs/design/VLA.md section 4.3): for a
well-formed function (`Cfg.FuncOk`) with `AllReach` whenever it has a
dynamic form (`Cfg.prune` is one way to establish it,
`Proof.Prune.pruneFunc_allReach`), the checker accepts exactly the
functions that are `Cfg.DynOk`. -/
theorem check_iff {f : Func} (hf : FuncOk f) (hr : f.hasDyn = true → AllReach f) : check f = true ↔ DynOk f :=
  ⟨check_sound, check_complete hf hr⟩

/-- **Rejection outside `AllReach`**: on a function with a dynamic form,
the checker rejects whenever some block is unreached, whether or not the
function satisfies `Cfg.DynOk` (so the decision, `check_iff`, assumes
`AllReach` when `hasDyn` holds; pruning is one way to establish it, and
outside it acceptance is still sound, `check_sound`). -/
theorem check_unreached {f : Func} (hd : f.hasDyn = true) (hu : ∃ l b, (l, b) ∈ f.blocks ∧ ¬ Reachable f l) :
    check f = false := by
  obtain ⟨l, b, hlb, hn⟩ := hu
  cases h : check f with
  | false => rfl
  | true =>
    exfalso
    unfold check at h
    simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    have hc := (h.2.2 (l, b) hlb).1
    refine hn (explore_reach (Reachable f) ?_ {} [(f.entry, [])] (by simp) ?_ l hc)
    · intro l' b' hb' hl' e he
      rw [Func.index_get] at hb'
      obtain ⟨ls, hp⟩ := hl'
      exact ⟨_, .step hp ⟨b', hb', e, he, rfl⟩⟩
    · simp only [List.mem_singleton]; rintro _ rfl; exact ⟨_, .refl⟩

/-- **The unit checker decides `Unit.DynOk`** for a well-formed unit whose
dynamic functions have all their blocks reachable. -/
theorem checkUnit_iff {g : Unit} (hok : Cfg.Ok g) (hr : ∀ f ∈ g.funcs, f.hasDyn = true → AllReach f) :
    checkUnit g = true ↔ g.DynOk := by
  simp only [checkUnit, List.all_eq_true, Unit.DynOk]
  exact ⟨fun h f hf => (check_iff (hok f hf) (hr f hf)).1 (h f hf), fun h f hf => (check_iff (hok f hf) (hr f hf)).2 (h f hf)⟩

/-- The unit checker's acceptance is sound. -/
theorem checkUnit_sound {g : Unit} (h : checkUnit g = true) : g.DynOk :=
  fun f hf => check_sound (List.all_eq_true.1 h f hf)

/-- **The fast path**: a function with no dynamic form passes. -/
theorem check_static {f : Func} (h : f.hasDyn = false) : check f = true := by
  simp [check, h]

end DynOk

end VerifiedCC.IR.Cfg
