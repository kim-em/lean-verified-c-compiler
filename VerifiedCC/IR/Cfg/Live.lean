/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Live

/-!
# Liveness of the temporaries of `Cfg`

docs/design/SSA.md, sections 3.1 (step 1) and 7. What each expression,
instruction and terminator reads (`exprVars`, `instrUses`, `Term.uses`)
and writes (`instrDef`); the temporaries live before the rest of a block
(`liveBefore`), given each block's live-in set; and the live-in sets
themselves (`liveIn`), the shared solver's post-fixpoint (`liveIn_fix`),
as for `Mx` (`Backend/X64/Mx/Live.lean`).

A temporary is identified with its type (`ATemp`), as `Cfg.Temps` does.
An instruction writes its destination whole, so a definition kills its
temporary. A call's destination is written after the call returns; the
caller's temporaries live after the call other than the destination are
what the suspended frame must keep.

An edge from a block to `c` needs `c`'s live-in temporaries other than
`c`'s parameters, which the edge assigns, and its own arguments, which
the terminator reads (`Term.uses`).
-/

namespace VerifiedCC.IR

/-- Temporaries hash by index (temporaries of different types with one
index share a bucket). -/
instance : Hashable ATemp := ⟨fun x => hash x.2.idx⟩

namespace Cfg

/-- The temporaries an expression reads. -/
def exprVars : {t : Sty} → Expr t → List ATemp
  | t, .temp x => [⟨t, x⟩]
  | _, .const _ | _, .sym _ | _, .slot _ | _, .null | _, .fconst _ => []
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => exprVars a ++ exprVars b
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => exprVars a

def calleeVars : Callee → List ATemp
  | .direct _ => []
  | .indirect p => exprVars p

/-- The temporaries an instruction reads. -/
def instrUses : Instr → List ATemp
  | .set _ e | .load _ e _ _ | .ptrToInt _ e | .intToPtr _ e | .ptrTruth _ e | .fconv _ e => exprVars e
  | .store p v _ | .init p v _ => exprVars p ++ exprVars v
  | .ptrAdd _ p k _ _ => exprVars p ++ exprVars k
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ _ | .vaCopy p q | .farith _ _ p q => exprVars p ++ exprVars q
  | .call _ f _ args => calleeVars f ++ args.flatMap fun a => exprVars a.2
  | .vload _ p _ _ => exprVars p
  | .vstore p v _ => exprVars p ++ exprVars v
  | .ptrAddDyn _ p k _ st => exprVars p ++ exprVars k ++ exprVars st
  | .ptrDiffDyn _ p q st => exprVars p ++ exprVars q ++ exprVars st
  | .aload _ p _ _ _ => exprVars p
  | .astore p v _ _ | .armw _ _ p v _ _ _ => exprVars p ++ exprVars v
  | .afence _ | .asfence _ => []
  | .vaStart p | .vaEnd p | .vaArg _ p _ => exprVars p
  | .bfload _ p _ _ => exprVars p
  | .bfstore p v _ _ _ => exprVars p ++ exprVars v

/-- The temporary an instruction writes, if any. -/
def instrDef : Instr → Option ATemp
  | .set (t := t) x _ => some ⟨t, x⟩
  | .load (t := t) x _ _ _ => some ⟨t, x⟩
  | .ptrAdd x .. => some ⟨.ptr, x⟩
  | .ptrCmp x .. => some ⟨.cint, x⟩
  | .ptrDiff x .. => some ⟨.offset, x⟩
  | .ptrToInt (w := w) (s := s) x _ => some ⟨.int w s, x⟩
  | .intToPtr x _ => some ⟨.ptr, x⟩
  | .ptrTruth x _ => some ⟨.cint, x⟩
  | .farith (f := f) x .. => some ⟨.flt f, x⟩
  | .fconv (f' := f') x _ => some ⟨.flt f', x⟩
  | .call dst .. => dst
  | .store .. | .init .. | .copy .. | .vaCopy .. => none
  | .vload (t := t) x _ _ _ => some ⟨t, x⟩
  | .vstore .. => none
  | .ptrAddDyn x .. => some ⟨.ptr, x⟩
  | .ptrDiffDyn x .. => some ⟨.offset, x⟩
  | .aload (t := t) x _ _ _ _ | .armw (t := t) _ x _ _ _ _ _ | .vaArg (t := t) x _ _ => some ⟨t, x⟩
  | .astore .. | .afence _ | .asfence _ | .vaStart _ | .vaEnd _ => none
  | .bfload (w := w) (s := s) x .. => some ⟨.int w s, x⟩
  | .bfstore .. => none

def Inst.uses : Inst → List ATemp
  | .op i => instrUses i
  | .alloc _ | .free _ => []
  | .dynAlloc _ n dims => exprVars n ++ dims.flatMap exprVars
  | .alloca _ n => exprVars n
  | .callMem _ f _ _ _ args => calleeVars f ++ args.flatMap fun a => exprVars a.2
  | .endFull => []

def Inst.defs : Inst → List ATemp
  | .op i => (instrDef i).toList
  | .alloc _ | .free _ | .dynAlloc .. => []
  | .alloca x _ => [⟨.ptr, x⟩]
  | .callMem dst .. => [⟨.ptr, dst⟩]
  | .endFull => []

def Edge.uses (e : Edge) : List ATemp := e.args.flatMap fun a => exprVars a.2

/-- The temporaries a terminator reads: its operands and its edges'
arguments. -/
def Term.uses : Term → List ATemp
  | .jump e => e.uses
  | .branch c t f => exprVars c ++ t.uses ++ f.uses
  | .ret v _ => (v.map fun a => exprVars a.2).getD []
  | .trap => []

/-- Every temporary a block mentions. -/
def Block.vars (b : Block) : List ATemp :=
  b.params ++ b.body.flatMap (fun i => i.uses ++ i.defs) ++ b.term.uses

/-- Every temporary a function mentions. -/
def Func.vars (f : Func) : List ATemp := f.blocks.flatMap (·.2.vars)

/-! ### Sets as lists -/

/-- Add `x` to a set unless it is there. -/
def ins (x : ATemp) (s : List ATemp) : List ATemp := if x ∈ s then s else x :: s

def insAll (xs s : List ATemp) : List ATemp := xs.foldr ins s

theorem mem_ins {x v : ATemp} {s : List ATemp} : v ∈ ins x s ↔ v = x ∨ v ∈ s := by
  unfold ins
  by_cases h : x ∈ s
  · simp only [h, ↓reduceIte]
    constructor
    · exact Or.inr
    · rintro (rfl | h') <;> assumption
  · simp [h]

theorem mem_insAll {xs s : List ATemp} {v : ATemp} : v ∈ insAll xs s ↔ v ∈ xs ∨ v ∈ s := by
  unfold insAll
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, mem_ins, ih, List.mem_cons, or_assoc]

/-- `xs` without repetitions, by one pass with a hash set of what is
kept. -/
def dedupGo (seen : Std.HashSet ATemp) (acc : List ATemp) : List ATemp → List ATemp
  | [] => acc.reverse
  | x :: xs => if seen.contains x then dedupGo seen acc xs else dedupGo (seen.insert x) (x :: acc) xs

def dedup (xs : List ATemp) : List ATemp := dedupGo {} [] xs

theorem mem_dedupGo {v : ATemp} : ∀ (xs : List ATemp) {seen : Std.HashSet ATemp} {acc : List ATemp},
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

theorem mem_dedup {v : ATemp} {xs : List ATemp} : v ∈ dedup xs ↔ v ∈ xs := by
  unfold dedup; rw [mem_dedupGo xs (fun y hy => by simp at hy)]; simp

/-! ### Liveness over a block lookup -/

/-- A lookup of blocks by label. -/
abbrev Blocks := Label → Option Block

/-- The parameters of block `l` (none if there is no such block). -/
def paramsIn (bk : Blocks) (l : Label) : List ATemp := ((bk l).map (·.params)).getD []

/-- The temporaries live at a terminator, before it reads its operands,
with the live-in sets `L`. -/
def liveOutIn (bk : Blocks) (L : Label → List ATemp) (t : Term) : List ATemp :=
  dedup (t.uses ++ t.edges.flatMap fun e =>
    let ps := Std.HashSet.ofList (paramsIn bk e.target)
    (L e.target).filter fun v => !ps.contains v)

/-- The temporaries live before `is` and then `t`. -/
def liveBeforeIn (bk : Blocks) (L : Label → List ATemp) (is : List Inst) (t : Term) : List ATemp :=
  is.foldr (fun i acc => insAll i.uses (acc.filter (· ∉ i.defs))) (liveOutIn bk L t)

/-- A block's transfer: what is live at the start of its body. -/
def transferIn (bk : Blocks) (L : Label → List ATemp) (l : Label) : List ATemp :=
  match bk l with
  | some b => liveBeforeIn bk L b.body b.term
  | none => []

/-- `liveBeforeIn`, computed forwards in one pass for the solver: `K`
the temporaries defined so far, `G` the uses read before any definition
of theirs (the last instruction's first). Each instruction costs its own
uses and definitions, with hash-set tests, so a block with many live
temporaries is not quadratic; the result has the same members
(`mem_liveFastGo`), in another order. -/
def liveFastGo (K : Std.HashSet ATemp) (G : List ATemp) : List Inst → List ATemp → List ATemp
  | [], out => G ++ out.filter fun v => !K.contains v
  | i :: is, out =>
    -- The uses are read before `K` is extended, so that the extension
    -- owns `K` and is in place, not a copy.
    let G := i.uses.filter (fun u => !K.contains u) ++ G
    liveFastGo (K.insertMany i.defs) G is out

theorem mem_liveFastGo (bk : Blocks) (L : Label → List ATemp) (t : Term) {v : ATemp} :
    ∀ (is : List Inst) (K : Std.HashSet ATemp) (G : List ATemp),
      v ∈ liveFastGo K G is (liveOutIn bk L t) ↔
        v ∈ G ∨ (K.contains v = false ∧ v ∈ liveBeforeIn bk L is t)
  | [], K, G => by
    simp only [liveFastGo, liveBeforeIn, List.foldr_nil, List.mem_append, List.mem_filter,
      Bool.not_eq_true']
    exact or_congr_right and_comm
  | i :: is, K, G => by
    rw [liveFastGo, mem_liveFastGo bk L t is,
      show liveBeforeIn bk L (i :: is) t = insAll i.uses ((liveBeforeIn bk L is t).filter (· ∉ i.defs)) from rfl,
      mem_insAll, List.mem_filter, Std.HashSet.contains_insertMany_list]
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
      List.contains_iff_mem, decide_eq_true_eq, Bool.eq_false_iff]
    by_cases hK : K.contains v = true <;> by_cases hu : v ∈ i.uses <;> by_cases hd : v ∈ i.defs <;>
      simp [hK, hu, hd]

/-- The transfer the solver runs: `transferIn` by `liveFastGo`, with
the same members (`mem_transferFastIn`). -/
def transferFastIn (bk : Blocks) (L : Label → List ATemp) (l : Label) : List ATemp :=
  match bk l with
  | some b => dedup (liveFastGo {} [] b.body (liveOutIn bk L b.term))
  | none => []

theorem mem_transferFastIn {bk : Blocks} {L : Label → List ATemp} {l : Label} {v : ATemp} :
    v ∈ transferFastIn bk L l ↔ v ∈ transferIn bk L l := by
  unfold transferFastIn transferIn
  cases bk l with
  | none => exact Iff.rfl
  | some b =>
    simp only
    rw [mem_dedup, mem_liveFastGo]
    simp

/-- The parameters of block `l` of `f`. -/
def Func.paramsOf (f : Func) : Label → List ATemp := paramsIn f.block

/-- `liveOutIn` over `f`'s blocks. -/
def liveOut (f : Func) : (Label → List ATemp) → Term → List ATemp := liveOutIn f.block

/-- `liveBeforeIn` over `f`'s blocks. -/
def liveBefore (f : Func) : (Label → List ATemp) → List Inst → Term → List ATemp := liveBeforeIn f.block

/-- `transferIn` over `f`'s blocks. -/
def transfer (f : Func) : (Label → List ATemp) → Label → List ATemp := transferIn f.block

theorem Func.paramsOf_def {f : Func} {l : Label} : f.paramsOf l = ((f.block l).map (·.params)).getD [] := rfl

theorem mem_liveOut {f : Func} {L : Label → List ATemp} {t : Term} {v : ATemp} :
    v ∈ liveOut f L t ↔ v ∈ t.uses ∨ v ∈ t.edges.flatMap fun e => (L e.target).filter (· ∉ f.paramsOf e.target) := by
  unfold liveOut liveOutIn Func.paramsOf; simp [mem_dedup, Std.HashSet.contains_ofList]

theorem liveBefore_nil {f : Func} {L : Label → List ATemp} {t : Term} :
    liveBefore f L [] t = liveOut f L t := rfl

theorem liveBefore_cons {f : Func} {L : Label → List ATemp} {i : Inst} {is : List Inst} {t : Term} :
    liveBefore f L (i :: is) t = insAll i.uses ((liveBefore f L is t).filter (· ∉ i.defs)) := rfl

theorem mem_liveBefore_cons {f : Func} {L : Label → List ATemp} {i : Inst} {is : List Inst} {t : Term} {v : ATemp} :
    v ∈ liveBefore f L (i :: is) t ↔ v ∈ i.uses ∨ (v ∈ liveBefore f L is t ∧ v ∉ i.defs) := by
  rw [liveBefore_cons, mem_insAll, List.mem_filter]; simp

theorem transfer_def {f : Func} {L : Label → List ATemp} {l : Label} :
    transfer f L l = match f.block l with
      | some b => liveBefore f L b.body b.term
      | none => [] := rfl

theorem mem_of_lookup : ∀ {bs : List (Label × Block)} {l : Label} {b : Block}, bs.lookup l = some b → (l, b) ∈ bs
  | [], _, _, h => by simp [List.lookup] at h
  | (l', b') :: bs, l, b, h => by
    by_cases e : l = l'
    · subst e; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have : (l == l') = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem Func.block_mem {f : Func} {l : Label} {b : Block} (h : f.block l = some b) : (l, b) ∈ f.blocks :=
  mem_of_lookup h

theorem lookup_of_mem : ∀ {bs : List (Label × Block)}, (bs.map (·.1)).Nodup → ∀ {l : Label} {b : Block},
    (l, b) ∈ bs → bs.lookup l = some b
  | [], _, _, _, h => by cases h
  | ⟨l', b'⟩ :: bs, hl, l, b, h => by
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp h with e | h
    · cases e; rw [List.lookup, beq_self_eq_true]
    · have hne : l' ≠ l := fun e => hl.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      have : (l == l') = false := by simpa using Ne.symm hne
      simp only [List.lookup, this]
      exact lookup_of_mem hl.2 h

/-- With distinct labels, a block of the list is the block of its label. -/
theorem Func.block_of_mem {f : Func} (hl : (f.blocks.map (·.1)).Nodup) {l : Label} {b : Block}
    (h : (l, b) ∈ f.blocks) : f.block l = some b := lookup_of_mem hl h

/-! ### The live-in sets are a post-fixpoint -/

theorem Term.uses_sub {t : Term} {v : ATemp} (h : v ∈ t.uses) : v ∈ (Block.vars ⟨[], [], t⟩) := by
  simp [Block.vars, h]

theorem liveBefore_sub {f : Func} {L : Label → List ATemp} {U : List ATemp} (hL : ∀ l, ∀ v ∈ L l, v ∈ U)
    {t : Term} (ht : ∀ v ∈ t.uses, v ∈ U) :
    ∀ {is : List Inst}, (∀ i ∈ is, ∀ v ∈ i.uses, v ∈ U) → ∀ v ∈ liveBefore f L is t, v ∈ U
  | [], _, v, hv => by
    rw [liveBefore_nil] at hv
    rcases mem_liveOut.mp hv with h | h
    · exact ht v h
    · simp only [List.mem_flatMap, List.mem_filter] at h
      obtain ⟨e, _, h, _⟩ := h
      exact hL _ v h
  | i :: is, hi, v, hv => by
    rcases mem_liveBefore_cons.mp hv with h | h
    · exact hi i List.mem_cons_self v h
    · exact liveBefore_sub hL ht (fun j hj => hi j (List.mem_cons_of_mem _ hj)) v h.1

theorem block_vars_sub {f : Func} {l : Label} {b : Block} (h : f.block l = some b) :
    ∀ v ∈ b.vars, v ∈ f.vars := fun _ hv =>
  List.mem_flatMap.mpr ⟨(l, b), Func.block_mem h, hv⟩

theorem transfer_closed (f : Func) : Live.Closed f.vars (transfer f) := by
  intro L hL l v hv
  rw [transfer_def] at hv
  cases hb : f.block l with
  | none => simp [hb] at hv
  | some b =>
    rw [hb] at hv
    have hs := block_vars_sub hb
    refine liveBefore_sub hL (fun v hv => hs v ?_) (fun i hi v hv => hs v ?_) v hv
    · unfold Block.vars; simp [hv]
    · unfold Block.vars
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_append_left _ hv⟩))

/-- The predecessors of each block: `l` is listed at the target of each
edge of its terminator. -/
def Func.preds (f : Func) : Std.HashMap Label (List Label) :=
  (f.blocks.flatMap fun lb => lb.2.term.edges.map fun e => (e.target, lb.1)).foldl
    (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) {}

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

theorem Func.mem_preds {f : Func} {l : Label} {b : Block} (hb : (l, b) ∈ f.blocks) {e : Edge}
    (he : e ∈ b.term.edges) : l ∈ f.preds.getD e.target [] :=
  preds_fold _ _ (.inl (List.mem_flatMap.mpr ⟨(l, b), hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩))

theorem liveOut_congr {f : Func} {L L' : Label → List ATemp} {t : Term}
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

theorem transfer_local (f : Func) :
    Live.Local (fun s => f.preds.getD s []) (transferFastIn fun l => f.index[l]?) := by
  intro l L L' h
  rw [f.index_lookup]
  unfold transferFastIn
  cases hb : f.block l with
  | none => rfl
  | some b =>
    simp only
    rw [show liveOutIn f.block L b.term = liveOutIn f.block L' b.term from
      liveOut_congr fun e he => h _ (Func.mem_preds (Func.block_mem hb) he)]

/-- A step of the depth-first walk: enter a block, or leave it once
its successors are done. -/
inductive Visit where
  | enter (l : Label)
  | exit (l : Label)

/-- The walk: `vis` the blocks entered, `st` the steps to do, `acc` the
blocks left so far, the last first. It terminates because entering a
block marks one more of the function's blocks (`all`), and every other
step shortens `st`. -/
def postGo (ix : Std.HashMap Label Block) (all : List Label)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ all)
    (vis : Std.HashSet Label) (st : List Visit) (acc : List Label) : List Label :=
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
entry, then from each block not yet entered, in storage order, so that
liveness, a backward problem, sees a block after its successors except
along back edges (an acyclic function converges in one visit per
block). Every block is entered; the blocks the walk missed, if any,
would follow (`mem_blockOrder` needs no proof that there are none). The
order affects the number of visits only. -/
def blockOrder (f : Func) (ix : Std.HashMap Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) : List Label :=
  let roots := .enter f.entry :: f.blocks.map fun lb => .enter lb.1
  let po := (postGo ix (f.blocks.map (·.1)) hall {} roots []).reverse
  let seen := Std.HashSet.ofList po
  po ++ (f.blocks.map (·.1)).filter fun l => !seen.contains l

theorem mem_blockOrder (f : Func) (ix : Std.HashMap Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) {l : Label}
    (hl : l ∈ f.blocks.map (·.1)) : l ∈ blockOrder f ix hall := by
  unfold blockOrder
  simp only
  by_cases h : (Std.HashSet.ofList (postGo ix (f.blocks.map (·.1)) hall {}
    (.enter f.entry :: f.blocks.map fun lb => .enter lb.1) []).reverse).contains l
  · rw [Std.HashSet.contains_ofList] at h
    exact List.mem_append_left _ (List.elem_iff.mp h)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by simpa using h⟩)

theorem index_mem (f : Func) {l : Label} {b : Block} (h : f.index[l]? = some b) : l ∈ f.blocks.map (·.1) :=
  List.mem_map.mpr ⟨(l, b), Func.block_mem (f.index_get l ▸ h), rfl⟩

/-- The live-in sets, by the shared solver over the function's
temporaries, a grown set revisiting its block's predecessors. -/
def liveSol (f : Func) : Live.Sol ATemp :=
  let ix := f.index
  let pm := f.preds
  Live.solve (blockOrder f ix (index_mem f)) f.vars (transferFastIn fun l => ix[l]?)
    (by
      rw [show (fun l => ix[l]?) = f.block from f.index_lookup]
      exact fun L hL l v hv => transfer_closed f L hL l v (mem_transferFastIn.mp hv))
    (fun s => pm.getD s []) {}
    (fun l _ hv => by rw [Live.get_empty] at hv; cases hv)

/-- The temporaries live at the start of block `l`'s body (after its
parameters are assigned). -/
def liveIn (f : Func) (l : Label) : List ATemp := (liveSol f).get l

theorem liveIn_sub (f : Func) : ∀ l, ∀ v ∈ liveIn f l, v ∈ f.vars :=
  Live.solve_sub _ _ _ _ _ _ _

/-- **The live-in sets are a post-fixpoint** of the liveness equations:
everything live at the start of a block's body is in its live-in set. -/
theorem liveIn_fix {f : Func} {l : Label} {b : Block} (hb : f.block l = some b) :
    ∀ v ∈ liveBefore f (liveIn f) b.body b.term, v ∈ liveIn f l := by
  intro v hv
  have ht : v ∈ transferFastIn (fun l => f.index[l]?) (liveIn f) l := by
    rw [f.index_lookup, mem_transferFastIn, ← transfer, transfer_def, hb]; exact hv
  exact Live.solve_fix _ _ _ _ _ (transfer_local f) _ _
    (mem_blockOrder f _ _ (List.mem_map.mpr ⟨(l, b), Func.block_mem hb, rfl⟩)) v ht

theorem liveOut_mono {f : Func} {L L' : Label → List ATemp} (h : ∀ l, ∀ x ∈ L l, x ∈ L' l) {t : Term} {v : ATemp}
    (hv : v ∈ liveOut f L t) : v ∈ liveOut f L' t := by
  rw [mem_liveOut] at hv ⊢
  refine hv.imp id fun hv => ?_
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hv
  obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
  exact List.mem_flatMap.mpr ⟨e, he, List.mem_filter.mpr ⟨h _ _ hx, hp⟩⟩

theorem liveBefore_mono {f : Func} {L L' : Label → List ATemp} (h : ∀ l, ∀ x ∈ L l, x ∈ L' l) {t : Term} :
    ∀ {is : List Inst} {v : ATemp}, v ∈ liveBefore f L is t → v ∈ liveBefore f L' is t
  | [], _, hv => liveOut_mono h hv
  | _ :: _, _, hv => by
    rw [mem_liveBefore_cons] at hv ⊢
    exact hv.imp id fun ⟨h1, h2⟩ => ⟨liveBefore_mono h h1, h2⟩

/-- **The live-in sets are the least post-fixpoint**: they lie inside
every solution `M` of the liveness equations. So a temporary is live at
a block only if some path from the block reads it before writing it
(`Live.solve_least`). -/
theorem liveIn_least {f : Func} (M : Label → List ATemp)
    (hM : ∀ l b, f.block l = some b → ∀ v ∈ liveBefore f M b.body b.term, v ∈ M l) :
    ∀ l, ∀ v ∈ liveIn f l, v ∈ M l := by
  refine Live.solve_least _ _ _ _ _ _ _ ?_ M ?_ (fun l v hv => by rw [Live.get_empty] at hv; cases hv)
  · intro L L' h l v hv
    rw [f.index_lookup, mem_transferFastIn, ← transfer, transfer_def] at hv ⊢
    split at hv
    · exact liveBefore_mono h hv
    · cases hv
  · intro l _ v hv
    rw [f.index_lookup, mem_transferFastIn, ← transfer, transfer_def] at hv
    split at hv
    · rename_i b hb; exact hM l b hb v hv
    · cases hv

end Cfg

end VerifiedCC.IR
