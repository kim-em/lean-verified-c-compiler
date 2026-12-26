/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Alloc
import VerifiedCC.IR.Live

/-!
# Liveness of the virtual registers of `Mx`

docs/design/SSA.md, sections 5.2 and 7. What each instruction and
terminator reads (`uses`) and writes (`defs`); the registers live before
the rest of a block (`liveBefore`), given each block's live-in set; and
the live-in sets themselves (`liveIn`), the generic solver's post-fixpoint
(`liveIn_fix`).

Every write in `Mx` defines all 64 bits of its destination (`Regs.setW`
zero-extends, `movx` and `lea` write all of them, `setcc` writes a 32-bit
result zero-extended), so a definition kills its register: there is no
partial-register liveness.

An edge from a block to `c` needs `c`'s live-in registers other than
`c`'s parameters, which the edge assigns, and its own arguments, which
the terminator reads (`Term.uses`).
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR

/-- The registers an instruction reads. -/
def Instr.uses : Instr → List VReg
  | .mov _ _ s | .movx _ _ _ s => s.vregs
  | .store _ a s => a.vregs ++ s.vregs
  | .lea _ a => a.vregs
  | .alu _ _ _ a b | .shift _ _ _ a b | .setcc _ _ _ a b => a :: b.vregs
  | .neg _ _ a | .not _ _ a => [a]
  | .div _ _ _ _ a b => [a, b]
  | .fbin _ _ _ a b | .fsetcc _ _ _ a b => [a, b]
  | .fneg _ _ a | .fcvt _ _ _ a | .itof _ _ _ _ a | .ftoi _ _ _ _ a | .ftest _ _ a => [a]
  | .call _ args _ => args.map (·.reg)
  | .callInd f args _ => f :: args.map (·.reg)
  | .vload _ _ a => a.vregs
  | .vstore _ a s => a.vregs ++ s.vregs
  | .aload _ _ a => a.vregs
  | .astore _ _ a s | .axchg _ _ a s | .axadd _ _ _ a s | .alock _ _ a s | .aloop _ _ _ a s => a.vregs ++ [s]
  | .afence => []
  | .dynAlloc _ _ n | .alloca _ n => [n]
  | .release mk => [mk]

/-- The registers an instruction writes. -/
def Instr.defs : Instr → List VReg
  | .mov _ d _ | .movx _ _ d _ | .lea d _ | .alu _ _ d _ _ | .neg _ d _ | .not _ d _
  | .shift _ _ d _ _ | .setcc _ _ d _ _ => [d]
  | .fbin _ _ d _ _ | .fneg _ d _ | .fcvt _ _ d _ | .itof _ _ _ d _ | .ftoi _ _ _ d _
  | .fsetcc _ _ d _ _ | .ftest _ d _ => [d]
  | .store .. => []
  | .div _ _ q r _ _ => q.toList ++ r.toList
  | .call _ _ ret | .callInd _ _ ret => (ret.bind (·.2.2)).toList
  | .vload _ d _ => [d]
  | .vstore .. => []
  | .aload _ d _ | .axchg _ d _ _ | .axadd _ _ d _ _ | .aloop _ _ d _ _ => [d]
  | .astore .. | .alock .. | .afence => []
  | .dynAlloc d mk _ => [mk, d]
  | .alloca d _ => [d]
  | .release _ => []

/-- A full-width register copy `d := s`: afterwards `d` and `s` hold the
same value, so they need not differ (Chaitin's copy rule). -/
def Instr.copy : Instr → Option (VReg × VReg)
  | .mov .b64 d (.reg s) => some (d, s)
  | _ => none

/-- The registers a terminator reads: its operands and its edges'
arguments. -/
def Term.uses : Term → List VReg
  | .jmp e => e.args
  | .br _ _ a b t f => a :: b.vregs ++ t.args ++ f.args
  | .ret v => (v.map (·.2)).toList
  | .trap => []

/-- Add `x` to a set unless it is there. -/
def ins (x : VReg) (s : List VReg) : List VReg := if x ∈ s then s else x :: s

/-- Add every element of `xs`. -/
def insAll (xs s : List VReg) : List VReg := xs.foldr ins s

theorem mem_ins {x v : VReg} {s : List VReg} : v ∈ ins x s ↔ v = x ∨ v ∈ s := by
  unfold ins
  by_cases h : x ∈ s
  · simp only [h, ↓reduceIte]
    constructor
    · exact Or.inr
    · rintro (rfl | h') <;> assumption
  · simp [h]

theorem mem_insAll {xs s : List VReg} {v : VReg} : v ∈ insAll xs s ↔ v ∈ xs ∨ v ∈ s := by
  unfold insAll
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, mem_ins, ih, List.mem_cons, or_assoc]

/-- Registers hash by identifier (for the solver's and `dedup`'s hash sets). -/
instance : Hashable VReg := ⟨fun v => hash v.id⟩

/-- `xs` without repetitions, in order of first occurrence, by one pass
with a hash set of what is kept (`insAll` would scan the kept list for
each element). -/
def dedupGo (seen : Std.HashSet VReg) (acc : List VReg) : List VReg → List VReg
  | [] => acc.reverse
  | x :: xs => if seen.contains x then dedupGo seen acc xs else dedupGo (seen.insert x) (x :: acc) xs

def dedup (xs : List VReg) : List VReg := dedupGo {} [] xs

theorem mem_dedupGo {v : VReg} : ∀ (xs : List VReg) {seen : Std.HashSet VReg} {acc : List VReg},
    (∀ y, seen.contains y = true → y ∈ acc) → (v ∈ dedupGo seen acc xs ↔ v ∈ acc ∨ v ∈ xs)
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

theorem mem_dedup {v : VReg} {xs : List VReg} : v ∈ dedup xs ↔ v ∈ xs := by
  unfold dedup; rw [mem_dedupGo xs (fun y hy => by simp at hy)]; simp

/-! ### Liveness over a block lookup

The equations take the lookup of a block by label as a parameter `bk`:
the solver and the allocator run them over a hash-map index of the
function's blocks (`Func.index`), the proofs over `Func.block`, which
the index agrees with (`Func.index_get`). `Func.block` scans the block
list, so running the equations over it would make a liveness pass
quadratic in the number of blocks. -/

/-- A lookup of blocks by label. -/
abbrev Blocks := IR.Label → Option Block

/-- The parameters of block `l` (none if there is no such block). -/
def paramsIn (bk : Blocks) (l : IR.Label) : List VReg := ((bk l).map (·.params)).getD []

/-- The registers live at a terminator, before it reads its operands,
with the live-in sets `L`: a set, without repetitions (the successors'
sets are merged by `dedup`, not concatenated: a register live through
both arms of each of a chain of diamonds would otherwise appear
exponentially often; and `dedup` tests membership in a hash set, so
merging is linear in the sets' sizes). -/
def liveOutIn (bk : Blocks) (L : IR.Label → List VReg) (t : Term) : List VReg :=
  -- Each successor's parameters as a hash set, built once per edge.
  dedup (t.uses ++ t.edges.flatMap fun e =>
    let ps := Std.HashSet.ofList (paramsIn bk e.target)
    (L e.target).filter fun v => !ps.contains v)

/-- `acc` without the registers `ds` defines; `acc` itself, not a scan of
it, when `ds` is empty (a store, say), so a run of instructions that
define nothing costs nothing per live register. -/
def dropDefs (ds acc : List VReg) : List VReg := if ds.isEmpty then acc else acc.filter (· ∉ ds)

theorem dropDefs_eq {ds acc : List VReg} : dropDefs ds acc = acc.filter (· ∉ ds) := by
  unfold dropDefs
  split
  · rename_i h; rw [List.isEmpty_iff.mp h]; exact (List.filter_eq_self.mpr (fun _ _ => by simp)).symm
  · rfl

/-! ### Live sets with a membership index

Within a block the live set is a list (what the proofs reason about)
paired with a hash set of the same registers (`LS.Good`), so that adding
an instruction's uses tests membership in constant time rather than by
scanning the list, and removing its definitions erases them from the
hash set; only the list's filter, when the instruction defines
something, is linear in the set. Each operation is shown to compute the
list operation it replaces (`insAll`, `dropDefs`). -/

/-- A live set: the list and a hash set of its elements. -/
abbrev LS := List VReg × Std.HashSet VReg

/-- The hash set holds exactly the list's elements. -/
def LS.Good (p : LS) : Prop := ∀ v, p.2.contains v = true ↔ v ∈ p.1

def LS.ofList (l : List VReg) : LS := (l, Std.HashSet.ofList l)

theorem LS.good_ofList (l : List VReg) : (LS.ofList l).Good := fun v => by
  simp [LS.ofList, Std.HashSet.contains_ofList]

def LS.ins (x : VReg) (p : LS) : LS := if p.2.contains x then p else (x :: p.1, p.2.insert x)

def LS.insAll (xs : List VReg) (p : LS) : LS := xs.foldr LS.ins p

def LS.drop (ds : List VReg) (p : LS) : LS :=
  if ds.isEmpty then p else (p.1.filter (· ∉ ds), ds.foldl (fun s d => s.erase d) p.2)

theorem LS.ins_spec {x : VReg} {p : LS} (h : p.Good) : (LS.ins x p).1 = Mx.ins x p.1 ∧ (LS.ins x p).Good := by
  unfold LS.ins Mx.ins
  by_cases hx : x ∈ p.1
  · have : p.2.contains x = true := (h x).mpr hx
    simp only [this, ↓reduceIte, hx]; exact ⟨trivial, h⟩
  · have : p.2.contains x = false := by simpa using fun e => hx ((h x).mp e)
    simp only [this, hx, ↓reduceIte, Bool.false_eq_true]
    refine ⟨trivial, fun v => ?_⟩
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons, h v]
    constructor <;> rintro (e | e) <;> first | exact .inl e.symm | exact .inr e

theorem LS.insAll_spec : ∀ (xs : List VReg) {p : LS}, p.Good →
    (LS.insAll xs p).1 = Mx.insAll xs p.1 ∧ (LS.insAll xs p).Good
  | [], _, h => ⟨rfl, h⟩
  | x :: xs, p, h => by
    obtain ⟨e, g⟩ := LS.insAll_spec xs h
    have := LS.ins_spec (x := x) g
    simp only [LS.insAll, List.foldr_cons, Mx.insAll] at this ⊢
    exact ⟨by rw [this.1]; unfold LS.insAll at e; rw [e]; rfl, this.2⟩

theorem foldl_erase_contains : ∀ (ds : List VReg) (s : Std.HashSet VReg) (v : VReg),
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

theorem LS.drop_spec {ds : List VReg} {p : LS} (h : p.Good) : (LS.drop ds p).1 = dropDefs ds p.1 ∧ (LS.drop ds p).Good := by
  unfold LS.drop dropDefs
  split
  · exact ⟨rfl, h⟩
  · refine ⟨rfl, fun v => ?_⟩
    simp only [foldl_erase_contains, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, h v, List.mem_filter, decide_eq_true_eq]

/-- One instruction, backward, on a live set. -/
def LS.step (i : Instr) (p : LS) : LS := LS.insAll i.uses (LS.drop i.defs p)

theorem LS.step_spec {i : Instr} {p : LS} (h : p.Good) :
    (LS.step i p).1 = Mx.insAll i.uses (dropDefs i.defs p.1) ∧ (LS.step i p).Good := by
  obtain ⟨e, g⟩ := LS.drop_spec (ds := i.defs) h
  obtain ⟨e', g'⟩ := LS.insAll_spec i.uses g
  exact ⟨by unfold LS.step; rw [e', e], g'⟩

/-- The registers live before `is` and then `t`, as a list operation (the
proofs' form). -/
def liveBeforeL (bk : Blocks) (L : IR.Label → List VReg) (is : List Instr) (t : Term) : List VReg :=
  is.foldr (fun i acc => insAll i.uses (dropDefs i.defs acc)) (liveOutIn bk L t)

theorem foldr_step_spec (lo : List VReg) : ∀ is : List Instr,
    (is.foldr LS.step (LS.ofList lo)).1 = is.foldr (fun i acc => insAll i.uses (dropDefs i.defs acc)) lo ∧
      (is.foldr LS.step (LS.ofList lo)).Good
  | [] => ⟨rfl, LS.good_ofList lo⟩
  | i :: is => by
    obtain ⟨e, g⟩ := foldr_step_spec lo is
    obtain ⟨e', g'⟩ := LS.step_spec (i := i) g
    simp only [List.foldr_cons]
    exact ⟨by rw [e', e], g'⟩

/-- The registers live before `is` and then `t`: a backward fold over
live sets with a membership index (the compiled `List.foldr` runs over
an array, so a block of any length needs no stack per instruction). -/
def liveBeforeIn (bk : Blocks) (L : IR.Label → List VReg) (is : List Instr) (t : Term) : List VReg :=
  (is.foldr LS.step (LS.ofList (liveOutIn bk L t))).1

theorem liveBeforeIn_eq {bk : Blocks} {L : IR.Label → List VReg} {is : List Instr} {t : Term} :
    liveBeforeIn bk L is t = liveBeforeL bk L is t :=
  (foldr_step_spec _ is).1

/-- A block's transfer: what is live at the start of its body. -/
def transferIn (bk : Blocks) (L : IR.Label → List VReg) (l : IR.Label) : List VReg :=
  match bk l with
  | some b => liveBeforeIn bk L b.body b.term
  | none => []

/-- The parameters of block `l` of `f`. -/
def Func.paramsOf (f : Func) : IR.Label → List VReg := paramsIn f.block

/-- `liveOutIn` over `f`'s blocks. -/
def liveOut (f : Func) : (IR.Label → List VReg) → Term → List VReg := liveOutIn f.block

/-- `liveBeforeIn` over `f`'s blocks. -/
def liveBefore (f : Func) : (IR.Label → List VReg) → List Instr → Term → List VReg := liveBeforeIn f.block

/-- `transferIn` over `f`'s blocks. -/
def transfer (f : Func) : (IR.Label → List VReg) → IR.Label → List VReg := transferIn f.block

theorem Func.paramsOf_def {f : Func} {l : IR.Label} : f.paramsOf l = ((f.block l).map (·.params)).getD [] := rfl

theorem mem_liveOut {f : Func} {L : IR.Label → List VReg} {t : Term} {v : VReg} :
    v ∈ liveOut f L t ↔ v ∈ t.uses ∨ v ∈ t.edges.flatMap fun e => (L e.target).filter (· ∉ f.paramsOf e.target) := by
  unfold liveOut liveOutIn Func.paramsOf; simp [mem_dedup, Std.HashSet.contains_ofList]

theorem liveBefore_nil {f : Func} {L : IR.Label → List VReg} {t : Term} :
    liveBefore f L [] t = liveOut f L t := rfl

theorem liveBefore_cons {f : Func} {L : IR.Label → List VReg} {i : Instr} {is : List Instr} {t : Term} :
    liveBefore f L (i :: is) t = insAll i.uses ((liveBefore f L is t).filter (· ∉ i.defs)) := by
  unfold liveBefore
  rw [liveBeforeIn_eq, liveBeforeIn_eq, ← dropDefs_eq]
  rfl

theorem transfer_def {f : Func} {L : IR.Label → List VReg} {l : IR.Label} :
    transfer f L l = match f.block l with
      | some b => liveBefore f L b.body b.term
      | none => [] := rfl

/-- The blocks of `f` indexed by label; the first block with a label
wins, as in `Func.block`. -/
def Func.index (f : Func) : Std.HashMap IR.Label Block :=
  f.blocks.foldr (fun lb m => m.insert lb.1 lb.2) {}

theorem Func.index_get (f : Func) (l : IR.Label) : f.index[l]? = f.block l := by
  unfold Func.index Func.block
  induction f.blocks with
  | nil => simp
  | cons lb bs ih =>
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.find?_cons]
    by_cases h : lb.1 = l
    · simp [h]
    · have : (lb.1 == l) = false := by simpa using h
      simp [this]

theorem Func.index_lookup (f : Func) : (fun l => f.index[l]?) = f.block := funext f.index_get

/-! ### The live-in sets are a post-fixpoint -/

theorem Instr.uses_sub {i : Instr} {v : VReg} (h : v ∈ i.uses) : v ∈ i.vregs := by
  cases i <;> simp_all [Instr.uses, Instr.vregs]
  rcases h with h | h <;> simp [h]

theorem Term.uses_sub {t : Term} {v : VReg} (h : v ∈ t.uses) : v ∈ t.vregs := by
  cases t <;> simp_all [Term.uses, Term.vregs, Edge.vregs] <;> omega

theorem liveBefore_sub {f : Func} {L : IR.Label → List VReg} {U : List VReg} (hL : ∀ l, ∀ v ∈ L l, v ∈ U)
    {t : Term} (ht : ∀ v ∈ t.vregs, v ∈ U) :
    ∀ {is : List Instr}, (∀ i ∈ is, ∀ v ∈ i.vregs, v ∈ U) → ∀ v ∈ liveBefore f L is t, v ∈ U
  | [], _, v, hv => by
    rw [liveBefore_nil] at hv
    rcases mem_liveOut.mp hv with h | h
    · exact ht v (Term.uses_sub h)
    · simp only [List.mem_flatMap, List.mem_filter] at h
      obtain ⟨e, _, h, _⟩ := h
      exact hL _ v h
  | i :: is, hi, v, hv => by
    rw [liveBefore_cons] at hv
    rcases mem_insAll.mp hv with h | h
    · exact hi i List.mem_cons_self v (Instr.uses_sub h)
    · exact liveBefore_sub hL ht (fun j hj => hi j (List.mem_cons_of_mem _ hj)) v (List.mem_filter.mp h).1

theorem Func.block_mem {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) : (l, b) ∈ f.blocks := by
  unfold Func.block at h
  cases hf : f.blocks.find? (·.1 == l) with
  | none => rw [hf] at h; cases h
  | some lb =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hl := List.find?_some hf
    simp only [beq_iff_eq] at hl
    subst h; subst hl
    exact hm

theorem block_vregs_sub {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) :
    ∀ v ∈ b.vregs, v ∈ f.vregs := fun v hv => by
  unfold Func.vregs
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(l, b), Func.block_mem h, hv⟩)

theorem transfer_closed (f : Func) : Live.Closed f.vregs (transfer f) := by
  intro L hL l v hv
  rw [transfer_def] at hv
  cases hb : f.block l with
  | none => simp [hb] at hv
  | some b =>
    rw [hb] at hv
    have hs := block_vregs_sub hb
    refine liveBefore_sub hL (fun v hv => hs v ?_) (fun i hi v hv => hs v ?_) v hv
    · unfold Block.vregs; simp [hv]
    · unfold Block.vregs; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hv⟩))

theorem Func.index_mem (f : Func) {l : IR.Label} {b : Block} (h : f.index[l]? = some b) :
    l ∈ f.blocks.map (·.1) := by
  rw [Func.index_get] at h
  exact List.mem_map.mpr ⟨(l, b), Func.block_mem h, rfl⟩

/-! ### The solver's initial worklist

Liveness flows backward, so the first pass should visit a block after
its successors: the blocks reachable from the entry in **postorder** of
a depth-first walk (each block after every successor it enters), from
the entry and then from every block not yet entered. The order affects
the number of visits only, never the solution's properties (the
solver's post-fixpoint holds for any list that contains every block); a
chain of jumps converges in one pass however its blocks are stored,
each block then visited at most twice. -/

/-- A step of the depth-first walk: enter a block, or leave it once
every successor entered from it has been left. -/
inductive Visit where
  | enter (l : IR.Label)
  | exit (l : IR.Label)

/-- The walk: `vis` the blocks entered, `st` the steps to do, `acc` the
blocks left so far, the last first. It terminates because entering a
block marks one more of the function's blocks (`all`), and every other
step shortens `st`. -/
def postGo (ix : Std.HashMap IR.Label Block) (all : List IR.Label)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ all)
    (vis : Std.HashSet IR.Label) (st : List Visit) (acc : List IR.Label) : List IR.Label :=
  match st with
  | [] => acc
  | .exit l :: st => postGo ix all hall vis st (l :: acc)
  | .enter l :: st =>
    match hv : vis.contains l, hb : ix[l]? with
    | true, _ | false, none => postGo ix all hall vis st acc
    | false, some b => postGo ix all hall (vis.insert l) (b.term.edges.map (fun e => .enter e.target) ++ .exit l :: st) acc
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

/-- The initial worklist: the blocks in postorder of a walk from the
entry, then from each block not yet entered, in storage order (so an
unreachable chain is in postorder too). Every block is entered; the
blocks the walk missed, if any, would follow (`mem_blockOrder` needs no
proof that there are none). -/
def blockOrder (f : Func) (ix : Std.HashMap IR.Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) : List IR.Label :=
  let roots := .enter f.entry :: f.blocks.map fun lb => .enter lb.1
  let po := (postGo ix (f.blocks.map (·.1)) hall {} roots []).reverse
  let seen := Std.HashSet.ofList po
  po ++ (f.blocks.map (·.1)).filter fun l => !seen.contains l

theorem mem_blockOrder (f : Func) (ix : Std.HashMap IR.Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) {l : IR.Label}
    (hl : l ∈ f.blocks.map (·.1)) : l ∈ blockOrder f ix hall := by
  unfold blockOrder
  simp only
  by_cases h : (Std.HashSet.ofList (postGo ix (f.blocks.map (·.1)) hall {}
    (.enter f.entry :: f.blocks.map fun lb => .enter lb.1) []).reverse).contains l
  · rw [Std.HashSet.contains_ofList] at h
    exact List.mem_append_left _ (List.elem_iff.mp h)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by simpa using h⟩)

/-- The predecessors of each block: `l` is listed at the target of each
edge of its terminator. -/
def Func.preds (f : Func) : Std.HashMap IR.Label (List IR.Label) :=
  (f.blocks.flatMap fun lb => lb.2.term.edges.map fun e => (e.target, lb.1)).foldl
    (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) {}

theorem preds_fold : ∀ (ps : List (IR.Label × IR.Label)) (m : Std.HashMap IR.Label (List IR.Label))
    {t k : IR.Label}, ((t, k) ∈ ps ∨ k ∈ m.getD t []) →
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

theorem Func.mem_preds {f : Func} {l : IR.Label} {b : Block} (hb : (l, b) ∈ f.blocks) {e : Edge}
    (he : e ∈ b.term.edges) : l ∈ f.preds.getD e.target [] :=
  preds_fold _ _ (.inl (List.mem_flatMap.mpr ⟨(l, b), hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩))

theorem liveOut_congr {f : Func} {L L' : IR.Label → List VReg} {t : Term}
    (h : ∀ e ∈ t.edges, L e.target = L' e.target) : liveOut f L t = liveOut f L' t := by
  unfold liveOut liveOutIn
  suffices ∀ es : List Edge, (∀ e ∈ es, L e.target = L' e.target) →
      (es.flatMap fun e => (L e.target).filter fun v => !(Std.HashSet.ofList (paramsIn f.block e.target)).contains v) =
      (es.flatMap fun e => (L' e.target).filter fun v => !(Std.HashSet.ofList (paramsIn f.block e.target)).contains v) by
    rw [this t.edges h]
  intro es
  induction es with
  | nil => intro; rfl
  | cons e es ih =>
    intro h
    simp only [List.flatMap_cons]
    rw [h e List.mem_cons_self, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]

/-- A block's transfer reads the sets of its successors only, each of
which lists it among its predecessors. -/
theorem transfer_local (f : Func) :
    Live.Local (fun s => f.preds.getD s []) (transferIn fun l => f.index[l]?) := by
  intro l L L' h
  rw [f.index_lookup]
  show transfer f L l = transfer f L' l
  rw [transfer_def, transfer_def]
  cases hb : f.block l with
  | none => rfl
  | some b =>
    simp only
    unfold liveBefore liveBeforeIn
    rw [show liveOutIn f.block L b.term = liveOutIn f.block L' b.term from
      liveOut_congr fun e he => h _ (Func.mem_preds (Func.block_mem hb) he)]

/-- The live-in sets, by the generic solver over the function's
registers, the blocks visited in `blockOrder` (liveness is backward, so
a block mostly sees its successors' sets before it is visited), a
grown set revisiting its block's predecessors (`Func.preds`), the blocks
looked up in the index; the index and the predecessors built once. -/
def liveSol (f : Func) : Live.Sol VReg :=
  let ix := f.index
  let pm := f.preds
  Live.solve (blockOrder f ix f.index_mem) f.vregs (transferIn fun l => ix[l]?)
    (by rw [show (fun l => ix[l]?) = f.block from f.index_lookup]; exact transfer_closed f)
    (fun s => pm.getD s []) {}
    (fun l v hv => by rw [Live.get_empty] at hv; cases hv)

/-- The registers live at the start of block `l`'s body (after its
parameters are assigned). -/
def liveIn (f : Func) (l : IR.Label) : List VReg := (liveSol f).get l

theorem liveIn_sub (f : Func) : ∀ l, ∀ v ∈ liveIn f l, v ∈ f.vregs :=
  Live.solve_sub _ _ _ _ _ _ _

theorem transfer_sub (f : Func) (l : IR.Label) : ∀ v ∈ transfer f (liveIn f) l, v ∈ f.vregs :=
  transfer_closed f _ (liveIn_sub f) l

/-- **The live-in sets are a post-fixpoint** of the liveness equations:
everything live at the start of a block's body is in its live-in set. -/
theorem liveIn_fix {f : Func} {l : IR.Label} {b : Block} (hb : f.block l = some b) :
    ∀ v ∈ liveBefore f (liveIn f) b.body b.term, v ∈ liveIn f l := by
  intro v hv
  have ht : v ∈ transferIn (fun l => f.index[l]?) (liveIn f) l := by
    rw [f.index_lookup, ← transfer, transfer_def, hb]; exact hv
  exact Live.solve_fix _ _ _ _ _ (transfer_local f) _ _ (mem_blockOrder f _ f.index_mem (List.mem_map.mpr ⟨(l, b), Func.block_mem hb, rfl⟩)) v ht

end VerifiedCC.Backend.X64.Mx
