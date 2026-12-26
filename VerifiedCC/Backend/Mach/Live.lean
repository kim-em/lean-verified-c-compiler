/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Mach.Lang
import VerifiedCC.IR.Live

/-!
# Liveness of the virtual registers of a machine language

docs/design/SSA.md, sections 5.2 and 7, over any machine language `L`
(docs/design/AARCH64.md, R5): the registers live before the rest of a
block (`liveBefore`), given each block's live-in set; and the live-in
sets themselves (`liveIn`), the generic solver's post-fixpoint
(`liveIn_fix`).

A definition kills its register: on a continuing step, an instruction
replaces the whole value of each register it defines, so there is no
partial-register liveness. A language whose instruction keeps some old
bits of a destination must list that register among the instruction's
uses too. (In x86-64's `Mx` every write replaces all 64 bits: an
ordinary write zero- or sign-extends its value; a call's result
register receives a value whose upper bits, beyond a narrow result, are
unspecified, or, when the callee returns no value of the expected
shape, any 64 bits.)

An edge from a block to `c` needs `c`'s live-in registers other than
`c`'s parameters, which the edge assigns, and its own arguments, which
the terminator reads (`termUses`).
-/

namespace VerifiedCC.Backend.Mach

open VerifiedCC.IR

variable (L : Lang)

/-- Add `x` to a set unless it is there. -/
def ins (x : L.Reg) (s : List L.Reg) : List L.Reg := if x ∈ s then s else x :: s

/-- Add every element of `xs`. -/
def insAll (xs s : List L.Reg) : List L.Reg := xs.foldr (ins L) s

variable {L}

theorem mem_ins {x v : L.Reg} {s : List L.Reg} : v ∈ ins L x s ↔ v = x ∨ v ∈ s := by
  unfold ins
  by_cases h : x ∈ s
  · simp only [h, ↓reduceIte]
    constructor
    · exact Or.inr
    · rintro (rfl | h') <;> assumption
  · simp [h]

theorem mem_insAll {xs s : List L.Reg} {v : L.Reg} : v ∈ insAll L xs s ↔ v ∈ xs ∨ v ∈ s := by
  unfold insAll
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, mem_ins, ih, List.mem_cons, or_assoc]

variable (L)

/-- The worker of `dedup`: with `seen` the registers kept so far and
`acc` the kept list, the last first, it puts on the front of `acc` each
element of the rest not in `seen` (nor kept before it), then returns
`acc` reversed: the kept list in order, then the new elements in
order. -/
def dedupGo (seen : Std.HashSet L.Reg) (acc : List L.Reg) : List L.Reg → List L.Reg
  | [] => acc.reverse
  | x :: xs => if seen.contains x then dedupGo seen acc xs else dedupGo (seen.insert x) (x :: acc) xs

/-- `xs` without repetitions, in order of first occurrence, by one pass
with a hash set of what is kept (`insAll` would scan the kept list for
each element). -/
def dedup (xs : List L.Reg) : List L.Reg := dedupGo L {} [] xs

variable {L}

theorem mem_dedupGo {v : L.Reg} : ∀ (xs : List L.Reg) {seen : Std.HashSet L.Reg} {acc : List L.Reg},
    (∀ y, seen.contains y = true → y ∈ acc) → (v ∈ dedupGo L seen acc xs ↔ v ∈ acc ∨ v ∈ xs)
  | [], _, _, _ => by simp [dedupGo]
  | x :: xs, seen, acc, h => by
    unfold dedupGo
    split
    · rename_i hx
      rw [mem_dedupGo xs h]
      have := h x hx
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl this
          · exact .inr h
    · rw [mem_dedupGo xs (fun y hy => by
        rw [Std.HashSet.contains_insert] at hy
        rcases Bool.or_eq_true _ _ ▸ hy with hy | hy
        · exact List.mem_cons.mpr (.inl (eq_of_beq hy).symm)
        · exact List.mem_cons_of_mem _ (h y hy))]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact .inr (.inl rfl)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr h

theorem mem_dedup {v : L.Reg} {xs : List L.Reg} : v ∈ dedup L xs ↔ v ∈ xs := by
  unfold dedup; rw [mem_dedupGo xs (fun y hy => by simp at hy)]; simp

variable (L)

/-! ### Liveness over a block lookup

The equations take the lookup of a block by label as a parameter `bk`:
the solver and the allocator run them over a hash-map index of the
function's blocks (`index`), the proofs over `Lang.block`, which
the index agrees with (`index_get`). `Lang.block` scans the block
list, so running the equations over it would make a liveness pass
quadratic in the number of blocks. -/

/-- A lookup of blocks by label. -/
abbrev Blocks := Label → Option L.Block

/-- The parameters of block `l` (none if there is no such block). -/
def paramsIn (bk : Blocks L) (l : Label) : List L.Reg := ((bk l).map L.bParams).getD []

/-- The registers live at a terminator, before it reads its operands,
with the live-in sets `Lv`: a set, without repetitions (the successors'
sets are merged by `dedup`, not concatenated: a register live through
both arms of each of a chain of diamonds would otherwise appear
exponentially often; and `dedup` tests membership in a hash set). It
visits every edge and builds a hash set of each successor's parameters,
so its cost is linear in the terminator's uses, its edges, their
targets' parameter lists and their live-in sets, when the registers'
hashes spread them, as `Mx`'s, by number, do. -/
def liveOutIn (bk : Blocks L) (Lv : Label → List L.Reg) (t : L.Term) : List L.Reg :=
  -- Each successor's parameters as a hash set, built once per edge.
  dedup L (L.termUses t ++ (L.edges t).flatMap fun e =>
    let ps := Std.HashSet.ofList (paramsIn L bk (L.target e))
    (Lv (L.target e)).filter fun v => !ps.contains v)

/-- `acc` without the registers `ds` defines; `acc` itself, not a scan of
it, when `ds` is empty (a store, say), so a run of instructions that
define nothing costs nothing per live register. -/
def dropDefs (ds acc : List L.Reg) : List L.Reg := if ds.isEmpty then acc else acc.filter (· ∉ ds)

variable {L}

theorem dropDefs_eq {ds acc : List L.Reg} : dropDefs L ds acc = acc.filter (· ∉ ds) := by
  unfold dropDefs
  split
  · rename_i h; rw [List.isEmpty_iff.mp h]; exact (List.filter_eq_self.mpr (fun _ _ => by simp)).symm
  · rfl

variable (L)

/-! ### Live sets with a membership index

Within a block the live set is a list (what the proofs reason about)
paired with a hash set of the same registers (`LS.Good`), so that adding
an instruction's uses tests membership in the hash set (in expected
constant time, when the hashes spread the registers) rather than by
scanning the list, and removing its definitions erases them from the
hash set; only the list's filter, when the instruction defines
something, scans the set, testing each register against the
instruction's few definitions. Each operation is shown to compute the
list operation it replaces (`insAll`, `dropDefs`). -/

/-- A live set: the list and a hash set of its elements. -/
abbrev LS := List L.Reg × Std.HashSet L.Reg

variable {L}

/-- The hash set holds exactly the list's elements. -/
def LS.Good (p : LS L) : Prop := ∀ v, p.2.contains v = true ↔ v ∈ p.1

def LS.ofList (l : List L.Reg) : LS L := (l, Std.HashSet.ofList l)

theorem LS.good_ofList (l : List L.Reg) : (LS.ofList l).Good := fun v => by
  simp [LS.ofList, Std.HashSet.contains_ofList]

def LS.ins (x : L.Reg) (p : LS L) : LS L := if p.2.contains x then p else (x :: p.1, p.2.insert x)

def LS.insAll (xs : List L.Reg) (p : LS L) : LS L := xs.foldr LS.ins p

def LS.drop (ds : List L.Reg) (p : LS L) : LS L :=
  if ds.isEmpty then p else (p.1.filter (· ∉ ds), ds.foldl (fun s d => s.erase d) p.2)

theorem LS.ins_spec {x : L.Reg} {p : LS L} (h : p.Good) : (LS.ins x p).1 = Mach.ins L x p.1 ∧ (LS.ins x p).Good := by
  unfold LS.ins Mach.ins
  by_cases hx : x ∈ p.1
  · have : p.2.contains x = true := (h x).mpr hx
    simp only [this, ↓reduceIte, hx]; exact ⟨trivial, h⟩
  · have : p.2.contains x = false := by simpa using fun e => hx ((h x).mp e)
    simp only [this, hx, ↓reduceIte, Bool.false_eq_true]
    refine ⟨trivial, fun v => ?_⟩
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons, h v]
    constructor <;> rintro (e | e) <;> first | exact .inl e.symm | exact .inr e

theorem LS.insAll_spec : ∀ (xs : List L.Reg) {p : LS L}, p.Good →
    (LS.insAll xs p).1 = Mach.insAll L xs p.1 ∧ (LS.insAll xs p).Good
  | [], _, h => ⟨rfl, h⟩
  | x :: xs, p, h => by
    obtain ⟨e, g⟩ := LS.insAll_spec xs h
    have := LS.ins_spec (x := x) g
    simp only [LS.insAll, List.foldr_cons, Mach.insAll] at this ⊢
    exact ⟨by rw [this.1]; unfold LS.insAll at e; rw [e]; rfl, this.2⟩

theorem foldl_erase_contains : ∀ (ds : List L.Reg) (s : Std.HashSet L.Reg) (v : L.Reg),
    (ds.foldl (fun s d => s.erase d) s).contains v = (s.contains v && !ds.contains v)
  | [], s, v => by simp
  | d :: ds, s, v => by
    rw [List.foldl_cons, foldl_erase_contains ds, Std.HashSet.contains_erase]
    by_cases e : d = v
    · subst e; simp
    · have : (d == v) = false := by simpa using e
      simp only [this, Bool.not_false, Bool.true_and, List.contains_cons]
      have : (v == d) = false := by simpa using Ne.symm e
      simp [this]

theorem LS.drop_spec {ds : List L.Reg} {p : LS L} (h : p.Good) : (LS.drop ds p).1 = dropDefs L ds p.1 ∧ (LS.drop ds p).Good := by
  unfold LS.drop dropDefs
  split
  · exact ⟨rfl, h⟩
  · refine ⟨rfl, fun v => ?_⟩
    simp only [foldl_erase_contains, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, h v, List.mem_filter, decide_eq_true_eq]

variable (L)

/-- One instruction, backward, on a live set. -/
def LS.step (i : L.Instr) (p : LS L) : LS L := LS.insAll (L.uses i) (LS.drop (L.defs i) p)

variable {L}

theorem LS.step_spec {i : L.Instr} {p : LS L} (h : p.Good) :
    (LS.step L i p).1 = Mach.insAll L (L.uses i) (dropDefs L (L.defs i) p.1) ∧ (LS.step L i p).Good := by
  obtain ⟨e, g⟩ := LS.drop_spec (ds := L.defs i) h
  obtain ⟨e', g'⟩ := LS.insAll_spec (L.uses i) g
  exact ⟨by unfold LS.step; rw [e', e], g'⟩

variable (L)

/-- The registers live before `is` and then `t`, as a list operation (the
proofs' form). -/
def liveBeforeL (bk : Blocks L) (Lv : Label → List L.Reg) (is : List L.Instr) (t : L.Term) : List L.Reg :=
  is.foldr (fun i acc => insAll L (L.uses i) (dropDefs L (L.defs i) acc)) (liveOutIn L bk Lv t)

variable {L}

theorem foldr_step_spec (lo : List L.Reg) : ∀ is : List L.Instr,
    (is.foldr (LS.step L) (LS.ofList lo)).1 = is.foldr (fun i acc => insAll L (L.uses i) (dropDefs L (L.defs i) acc)) lo ∧
      (is.foldr (LS.step L) (LS.ofList lo)).Good
  | [] => ⟨rfl, LS.good_ofList lo⟩
  | i :: is => by
    obtain ⟨e, g⟩ := foldr_step_spec lo is
    obtain ⟨e', g'⟩ := LS.step_spec (i := i) g
    simp only [List.foldr_cons]
    exact ⟨by rw [e', e], g'⟩

variable (L)

/-- The registers live before `is` and then `t`: a backward fold over
live sets with a membership index (the compiled `List.foldr` runs over
an array, so a block of any length needs no stack per instruction). -/
def liveBeforeIn (bk : Blocks L) (Lv : Label → List L.Reg) (is : List L.Instr) (t : L.Term) : List L.Reg :=
  (is.foldr (LS.step L) (LS.ofList (liveOutIn L bk Lv t))).1

variable {L}

theorem liveBeforeIn_eq {bk : Blocks L} {Lv : Label → List L.Reg} {is : List L.Instr} {t : L.Term} :
    liveBeforeIn L bk Lv is t = liveBeforeL L bk Lv is t :=
  (foldr_step_spec _ is).1

variable (L)

/-- A block's transfer: what is live at the start of its body. -/
def transferIn (bk : Blocks L) (Lv : Label → List L.Reg) (l : Label) : List L.Reg :=
  match bk l with
  | some b => liveBeforeIn L bk Lv (L.body b) (L.term b)
  | none => []

/-- The parameters of block `l` of `f`. -/
def paramsOf (f : L.Func) : Label → List L.Reg := paramsIn L (L.block f)

/-- `liveOutIn` over `f`'s blocks. -/
def liveOut (f : L.Func) : (Label → List L.Reg) → L.Term → List L.Reg := liveOutIn L (L.block f)

/-- `liveBeforeIn` over `f`'s blocks. -/
def liveBefore (f : L.Func) : (Label → List L.Reg) → List L.Instr → L.Term → List L.Reg := liveBeforeIn L (L.block f)

/-- `transferIn` over `f`'s blocks. -/
def transfer (f : L.Func) : (Label → List L.Reg) → Label → List L.Reg := transferIn L (L.block f)

variable {L}

theorem paramsOf_def {f : L.Func} {l : Label} : paramsOf L f l = ((L.block f l).map L.bParams).getD [] := rfl

theorem mem_liveOut {f : L.Func} {Lv : Label → List L.Reg} {t : L.Term} {v : L.Reg} :
    v ∈ liveOut L f Lv t ↔ v ∈ L.termUses t ∨
      v ∈ (L.edges t).flatMap fun e => (Lv (L.target e)).filter (· ∉ paramsOf L f (L.target e)) := by
  unfold liveOut liveOutIn paramsOf; simp [mem_dedup, Std.HashSet.contains_ofList]

theorem liveBefore_nil {f : L.Func} {Lv : Label → List L.Reg} {t : L.Term} :
    liveBefore L f Lv [] t = liveOut L f Lv t := rfl

theorem liveBefore_cons {f : L.Func} {Lv : Label → List L.Reg} {i : L.Instr} {is : List L.Instr} {t : L.Term} :
    liveBefore L f Lv (i :: is) t = insAll L (L.uses i) ((liveBefore L f Lv is t).filter (· ∉ L.defs i)) := by
  unfold liveBefore
  rw [liveBeforeIn_eq, liveBeforeIn_eq, ← dropDefs_eq]
  rfl

theorem transfer_def {f : L.Func} {Lv : Label → List L.Reg} {l : Label} :
    transfer L f Lv l = match L.block f l with
      | some b => liveBefore L f Lv (L.body b) (L.term b)
      | none => [] := rfl

variable (L)

/-- The blocks of `f` indexed by label; the first block with a label
wins, as in `Lang.block`. -/
def index (f : L.Func) : Std.HashMap Label L.Block :=
  (L.blocks f).foldr (fun lb m => m.insert lb.1 lb.2) {}

variable {L}

theorem index_get (f : L.Func) (l : Label) : (index L f)[l]? = L.block f l := by
  unfold index Lang.block
  induction L.blocks f with
  | nil => simp
  | cons lb bs ih =>
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.find?_cons]
    by_cases h : lb.1 = l
    · simp [h]
    · have : (lb.1 == l) = false := by simpa using h
      simp [this]

theorem index_lookup (f : L.Func) : (fun l => (index L f)[l]?) = L.block f := funext (index_get f)

/-! ### The live-in sets are a post-fixpoint -/

theorem liveBefore_sub {f : L.Func} {Lv : Label → List L.Reg} {U : List L.Reg} (hL : ∀ l, ∀ v ∈ Lv l, v ∈ U)
    {t : L.Term} (ht : ∀ v ∈ L.termVregs t, v ∈ U) :
    ∀ {is : List L.Instr}, (∀ i ∈ is, ∀ v ∈ L.vregs i, v ∈ U) → ∀ v ∈ liveBefore L f Lv is t, v ∈ U
  | [], _, v, hv => by
    rw [liveBefore_nil] at hv
    rcases mem_liveOut.mp hv with h | h
    · exact ht v (L.termUses_sub t v h)
    · simp only [List.mem_flatMap, List.mem_filter] at h
      obtain ⟨e, _, h, _⟩ := h
      exact hL _ v h
  | i :: is, hi, v, hv => by
    rw [liveBefore_cons] at hv
    rcases mem_insAll.mp hv with h | h
    · exact hi i List.mem_cons_self v (L.uses_sub i v h)
    · exact liveBefore_sub hL ht (fun j hj => hi j (List.mem_cons_of_mem _ hj)) v (List.mem_filter.mp h).1

theorem transfer_closed (f : L.Func) : Live.Closed (L.funcVregs f) (transfer L f) := by
  intro Lv hL l v hv
  rw [transfer_def] at hv
  cases hb : L.block f l with
  | none => simp [hb] at hv
  | some b =>
    rw [hb] at hv
    have hs := L.blockVregs_sub hb
    refine liveBefore_sub hL (fun v hv => hs v ?_) (fun i hi v hv => hs v ?_) v hv
    · unfold Lang.blockVregs; simp [hv]
    · unfold Lang.blockVregs; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hv⟩))

theorem index_mem (f : L.Func) {l : Label} {b : L.Block} (h : (index L f)[l]? = some b) :
    l ∈ (L.blocks f).map (·.1) := by
  rw [index_get] at h
  exact List.mem_map.mpr ⟨(l, b), L.block_mem h, rfl⟩

/-! ### The solver's initial worklist

Liveness flows backward, so the first pass should visit a block after
its successors: the blocks reachable from the entry in **postorder** of
a depth-first walk (each block after every successor it enters), from
the entry and then from every block not yet entered. The order affects
the number of visits and the order of the registers in each live-in
list, never the solution's properties (the solver's post-fixpoint
holds for any list that contains every block); a
chain of jumps converges in one pass however its blocks are stored,
each block then visited at most twice. -/

/-- A step of the depth-first walk: enter a block, or leave it once
every successor entered from it has been left. -/
inductive Visit where
  | enter (l : Label)
  | exit (l : Label)

variable (L)

/-- The walk: `vis` the blocks entered, `st` the steps to do, `acc` the
blocks left so far, the last first. It terminates because entering a
block marks one more of the function's blocks (`all`), and every other
step shortens `st`. -/
def postGo (ix : Std.HashMap Label L.Block) (all : List Label)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ all)
    (vis : Std.HashSet Label) (st : List Visit) (acc : List Label) : List Label :=
  match st with
  | [] => acc
  | .exit l :: st => postGo ix all hall vis st (l :: acc)
  | .enter l :: st =>
    match hv : vis.contains l, hb : ix[l]? with
    | true, _ | false, none => postGo ix all hall vis st acc
    | false, some b => postGo ix all hall (vis.insert l) ((L.edges (L.term b)).map (fun e => .enter (L.target e)) ++ .exit l :: st) acc
termination_by ((all.filter fun x => !vis.contains x).length, st.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ (Live.length_filter_lt_of (fun x _ hx => ?_) (hall hb) ?_ ?_)
    · simp only [Std.HashSet.contains_insert, Bool.not_or, Bool.and_eq_true] at hx
      exact hx.2
    · simpa using hv
    · simp [Std.HashSet.contains_insert]

/-- The initial worklist: with `ix` the function's index (`index`, as
`liveSol` passes), the blocks in postorder of a walk from the entry,
then from each block not yet entered, in storage order (so an
unreachable chain is in postorder too), and so every block is entered.
Over another lookup the walk may miss blocks; those follow in storage
order, so every block is listed whatever `ix` is (`mem_blockOrder`). -/
def blockOrder (f : L.Func) (ix : Std.HashMap Label L.Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ (L.blocks f).map (·.1)) : List Label :=
  let roots := .enter (L.entry f) :: (L.blocks f).map fun lb => .enter lb.1
  let po := (postGo L ix ((L.blocks f).map (·.1)) hall {} roots []).reverse
  let seen := Std.HashSet.ofList po
  po ++ ((L.blocks f).map (·.1)).filter fun l => !seen.contains l

variable {L}

theorem mem_blockOrder (f : L.Func) (ix : Std.HashMap Label L.Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ (L.blocks f).map (·.1)) {l : Label}
    (hl : l ∈ (L.blocks f).map (·.1)) : l ∈ blockOrder L f ix hall := by
  unfold blockOrder
  simp only
  by_cases h : (Std.HashSet.ofList (postGo L ix ((L.blocks f).map (·.1)) hall {}
    (.enter (L.entry f) :: (L.blocks f).map fun lb => .enter lb.1) []).reverse).contains l
  · rw [Std.HashSet.contains_ofList] at h
    exact List.mem_append_left _ (List.elem_iff.mp h)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by simpa using h⟩)

variable (L)

/-- The predecessors of each block: `l` is listed at the target of each
edge of its terminator. -/
def preds (f : L.Func) : Std.HashMap Label (List Label) :=
  ((L.blocks f).flatMap fun lb => (L.edges (L.term lb.2)).map fun e => (L.target e, lb.1)).foldl
    (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) {}

variable {L}

theorem preds_fold : ∀ (ps : List (Label × Label)) (m : Std.HashMap Label (List Label))
    {t k : Label}, ((t, k) ∈ ps ∨ k ∈ m.getD t []) →
    k ∈ (ps.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) m).getD t []
  | [], _, _, _, h => by simpa using h
  | p :: ps, m, t, k, h => by
    rw [List.foldl_cons]
    refine preds_fold ps _ ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (by simp)
      · exact .inl h
    · refine .inr ?_
      rw [Std.HashMap.getD_insert]
      split
      · rename_i e; simp only [beq_iff_eq] at e; subst e; exact List.mem_cons_of_mem _ h
      · exact h

theorem mem_preds {f : L.Func} {l : Label} {b : L.Block} (hb : (l, b) ∈ L.blocks f) {e : L.Edge}
    (he : e ∈ L.edges (L.term b)) : l ∈ (preds L f).getD (L.target e) [] :=
  preds_fold _ _ (.inl (List.mem_flatMap.mpr ⟨(l, b), hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩))

theorem liveOut_congr {f : L.Func} {Lv Lv' : Label → List L.Reg} {t : L.Term}
    (h : ∀ e ∈ L.edges t, Lv (L.target e) = Lv' (L.target e)) : liveOut L f Lv t = liveOut L f Lv' t := by
  unfold liveOut liveOutIn
  suffices ∀ es : List L.Edge, (∀ e ∈ es, Lv (L.target e) = Lv' (L.target e)) →
      (es.flatMap fun e => (Lv (L.target e)).filter fun v => !(Std.HashSet.ofList (paramsIn L (L.block f) (L.target e))).contains v) =
      (es.flatMap fun e => (Lv' (L.target e)).filter fun v => !(Std.HashSet.ofList (paramsIn L (L.block f) (L.target e))).contains v) by
    rw [this (L.edges t) h]
  intro es
  induction es with
  | nil => intro; rfl
  | cons e es ih =>
    intro h
    simp only [List.flatMap_cons]
    rw [h e List.mem_cons_self, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]

/-- A block's transfer reads the sets of its successors only, each of
which lists it among its predecessors. -/
theorem transfer_local (f : L.Func) :
    Live.Local (fun s => (preds L f).getD s []) (transferIn L fun l => (index L f)[l]?) := by
  intro l Lv Lv' h
  rw [index_lookup]
  show transfer L f Lv l = transfer L f Lv' l
  rw [transfer_def, transfer_def]
  cases hb : L.block f l with
  | none => rfl
  | some b =>
    simp only
    unfold liveBefore liveBeforeIn
    rw [show liveOutIn L (L.block f) Lv (L.term b) = liveOutIn L (L.block f) Lv' (L.term b) from
      liveOut_congr fun e he => h _ (mem_preds (L.block_mem hb) he)]

variable (L)

/-- The live-in sets, by the generic solver over the function's
registers, the blocks visited in `blockOrder` (liveness is backward, so
a block mostly sees its successors' sets before it is visited), a
grown set revisiting its block's predecessors (`preds`), the blocks
looked up in the index; the index and the predecessors built once. -/
def liveSol (f : L.Func) : Live.Sol L.Reg :=
  let ix := index L f
  let pm := preds L f
  Live.solve (blockOrder L f ix (index_mem f)) (L.funcVregs f) (transferIn L fun l => ix[l]?)
    (by rw [show (fun l => ix[l]?) = L.block f from index_lookup f]; exact transfer_closed f)
    (fun s => pm.getD s []) {}
    (fun l v hv => by rw [Live.get_empty] at hv; cases hv)

/-- The registers live at the start of block `l`'s body (after its
parameters are assigned). -/
def liveIn (f : L.Func) (l : Label) : List L.Reg := (liveSol L f).get l

variable {L}

theorem liveIn_sub (f : L.Func) : ∀ l, ∀ v ∈ liveIn L f l, v ∈ L.funcVregs f :=
  Live.solve_sub _ _ _ _ _ _ _

theorem transfer_sub (f : L.Func) (l : Label) : ∀ v ∈ transfer L f (liveIn L f) l, v ∈ L.funcVregs f :=
  transfer_closed f _ (liveIn_sub f) l

/-- **The live-in sets are a post-fixpoint** of the liveness equations:
everything live at the start of a block's body is in its live-in set. -/
theorem liveIn_fix {f : L.Func} {l : Label} {b : L.Block} (hb : L.block f l = some b) :
    ∀ v ∈ liveBefore L f (liveIn L f) (L.body b) (L.term b), v ∈ liveIn L f l := by
  intro v hv
  have ht : v ∈ transferIn L (fun l => (index L f)[l]?) (liveIn L f) l := by
    rw [index_lookup, ← transfer, transfer_def, hb]; exact hv
  exact Live.solve_fix _ _ _ _ _ (transfer_local f) _ _
    (mem_blockOrder f _ (index_mem f) (List.mem_map.mpr ⟨(l, b), L.block_mem hb, rfl⟩)) v ht

end VerifiedCC.Backend.Mach
