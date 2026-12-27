/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.CmpBranch
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Proof.Opt.ExprMap
import VerifiedCC.IR.Cfg.Ssa

/-!
# Compare-and-branch: the rewritten code

docs/design/OPT.md, section 3.3 (*B3*). The facts about the code
compare-and-branch (`Compile/Opt/CmpBranch.lean`) writes that its
simulation (`Proof/Opt/CmpBranch.lean`) and its other obligations read.
The rewriting is stated on or off (`cbF en`): off for a unit the pass
leaves (mixed levels) and a function it does not change.

* A rewritten block is its input with the last instruction, `x := c`
  for a comparison `c`, dropped and the branch on `x` made a branch on
  `c` (`cbCode_cases`); on the rest of a block after some of its
  instructions ran it is the rest of the rewritten block (`cbC_cons`).
* Every read of the output is one of the input's but the dropped
  branch's read of `x`, so a temporary whose assignment was dropped is
  read nowhere in the output (`not_read`): the output's temporaries need
  agree with the input's only on the temporaries the output reads
  (`Read`).
* The labels, block parameters, edges, slots and headers are kept.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

/-! ## The rewriting, on or off -/

/-- The rest of a block of `f`, rewritten if `en`. -/
def cbC (en : Bool) (f : Func) (body : List Inst) (term : Term) : List Inst × Term :=
  if en then cbCode f body term else (body, term)

/-- A block of `f`, rewritten if `en`. -/
def cbB (en : Bool) (f : Func) (b : Block) : Block :=
  { b with body := (cbC en f b.body b.term).1, term := (cbC en f b.body b.term).2 }

/-- A function, rewritten if `en`. -/
def cbF (en : Bool) (f : Func) : Func :=
  { f with blocks := f.blocks.map fun lb => (lb.1, cbB en f lb.2), pos := if en then cbPos f else f.pos }

/-- Counting into a map, one read at a time, adds each temporary's count. -/
theorem foldl_counts (l : List ATemp) (m : Std.HashMap ATemp Nat) (y : ATemp) :
    (l.foldl (fun m x => m.insert x (m.getD x 0 + 1)) m).getD y 0 = m.getD y 0 + l.count y := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.count_cons]
    by_cases h : x = y
    · subst h; simp; omega
    · have : (x == y) = false := by simpa using h
      simp [this]

/-- **The one walk's counts are `useCount`'s.** -/
theorem useCounts_getD (f : Func) (y : ATemp) : (useCounts f).getD y 0 = useCount f y := by
  rw [useCounts, foldl_counts, Std.HashMap.getD_empty, Nat.zero_add, useCount]

theorem cbF_true (f : Func) : cbF true f = cbFunc f := by
  have : (fun x => (useCounts f).getD x 0) = useCount f := funext (useCounts_getD f)
  simp only [cbFunc, this]
  rfl

theorem cbF_false (f : Func) : cbF false f = f := by
  have : (fun lb : Label × Block => (lb.1, cbB false f lb.2)) = id := by
    funext lb; obtain ⟨l, b⟩ := lb; rfl
  simp only [cbF, this, List.map_id, Bool.false_eq_true, if_false]

@[simp] theorem cbF_name (en : Bool) (f : Func) : (cbF en f).name = f.name := rfl
@[simp] theorem cbF_sig (en : Bool) (f : Func) : (cbF en f).sig = f.sig := rfl
@[simp] theorem cbF_slots (en : Bool) (f : Func) : (cbF en f).slots = f.slots := rfl
@[simp] theorem cbF_tables (en : Bool) (f : Func) : (cbF en f).tables = f.tables := rfl
@[simp] theorem cbF_dyns (en : Bool) (f : Func) : (cbF en f).dyns = f.dyns := rfl
@[simp] theorem cbF_params (en : Bool) (f : Func) : (cbF en f).params = f.params := rfl
@[simp] theorem cbF_resParam (en : Bool) (f : Func) : (cbF en f).resParam = f.resParam := rfl
@[simp] theorem cbF_va (en : Bool) (f : Func) : (cbF en f).va = f.va := rfl
@[simp] theorem cbF_entry (en : Bool) (f : Func) : (cbF en f).entry = f.entry := rfl
@[simp] theorem cbF_abiParams (en : Bool) (f : Func) : (cbF en f).abiParams = f.abiParams := rfl
@[simp] theorem cbB_params (en : Bool) (f : Func) (b : Block) : (cbB en f b).params = b.params := rfl

theorem header_cbF (en : Bool) (f : Func) : Header (cbF en f) = Header f := rfl

/-! ## A candidate -/

theorem eq_dropLast_append {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : l = l.dropLast ++ [a] := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
  rw [← h, List.dropLast_concat_getLast hne]

/-- **A candidate** (`cbSplit`): the body ends with `x := cmp op a b`,
the terminator branches on `x`; the candidate's code drops the
assignment and branches on the comparison. -/
theorem cbSplit_some {body : List Inst} {term : Term} {x : ATemp} {body' : List Inst} {term' : Term}
    (h : cbSplit body term = some (x, body', term')) :
    ∃ (y : Temp .cint) (w : Bits) (s : Bool) (op : Cmp) (a b : Expr (.int w s)) (tE fE : Edge),
      x = ⟨.cint, y⟩ ∧ body = body' ++ [.op (.set y (.cmp op a b))] ∧ term = .branch (.temp y) tE fE ∧
        term' = .branch (.cmp op a b) tE fE := by
  unfold cbSplit at h
  split at h
  · next y' op a b w s y tE fE hl =>
    split at h
    · next he =>
      cases he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, _, _, op, a, b, tE, fE, rfl, eq_dropLast_append hl, rfl, rfl⟩
    · cases h
  · cases h

/-- **The two cases of a rewritten block**: unchanged, or a candidate
whose temporary is read once in `f`. -/
theorem cbCode_cases (f : Func) (body : List Inst) (term : Term) :
    cbCode f body term = (body, term) ∨
      ∃ (y : Temp .cint) (w : Bits) (s : Bool) (op : Cmp) (a b : Expr (.int w s)) (tE fE : Edge) (body' : List Inst),
        body = body' ++ [.op (.set y (.cmp op a b))] ∧ term = .branch (.temp y) tE fE ∧
          useCount f ⟨.cint, y⟩ = 1 ∧ cbCode f body term = (body', .branch (.cmp op a b) tE fE) := by
  unfold cbCode cbCodeWith
  split
  · next x body' term' hs =>
    split
    · next hc =>
      obtain ⟨y, w, s, op, a, b, tE, fE, rfl, hb, ht, rfl⟩ := cbSplit_some hs
      exact .inr ⟨y, w, s, op, a, b, tE, fE, body', hb, ht, hc, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem cbC_cases (en : Bool) (f : Func) (body : List Inst) (term : Term) :
    cbC en f body term = (body, term) ∨
      ∃ (y : Temp .cint) (w : Bits) (s : Bool) (op : Cmp) (a b : Expr (.int w s)) (tE fE : Edge) (body' : List Inst),
        en = true ∧ body = body' ++ [.op (.set y (.cmp op a b))] ∧ term = .branch (.temp y) tE fE ∧
          useCount f ⟨.cint, y⟩ = 1 ∧ cbC en f body term = (body', .branch (.cmp op a b) tE fE) := by
  unfold cbC
  cases en
  · exact .inl rfl
  · rcases cbCode_cases f body term with h | ⟨y, w, s, op, a, b, tE, fE, body', h1, h2, h3, h4⟩
    · exact .inl h
    · exact .inr ⟨y, w, s, op, a, b, tE, fE, body', rfl, h1, h2, h3, h4⟩

theorem cbSplit_nil (term : Term) : cbSplit [] term = none := by
  unfold cbSplit; rfl

theorem cbC_nil (en : Bool) (f : Func) (term : Term) : cbC en f [] term = ([], term) := by
  unfold cbC cbCode cbCodeWith; cases en <;> simp [cbSplit_nil]

theorem cbSplit_cons {i : Inst} {rest : List Inst} (h : rest ≠ []) (term : Term) :
    cbSplit (i :: rest) term = (cbSplit rest term).map fun p => (p.1, i :: p.2.1, p.2.2) := by
  have hl : (i :: rest).getLast? = rest.getLast? := by
    rw [List.getLast?_cons, List.getLast?_eq_some_getLast h]; rfl
  have hd : (i :: rest).dropLast = i :: rest.dropLast := by
    obtain ⟨r, a, rfl⟩ := List.eq_nil_or_concat rest |>.resolve_left h
    rw [List.concat_eq_append, ← List.cons_append, List.dropLast_concat, List.dropLast_concat]
  unfold cbSplit
  rw [hl, hd]
  split
  · split <;> rfl
  · rfl

/-- **The rest of a rewritten block, after its first instruction**: the
instruction, then the rest of the rest; or the instruction is the
dropped assignment. -/
theorem cbC_cons (en : Bool) (f : Func) (i : Inst) (rest : List Inst) (term : Term) :
    cbC en f (i :: rest) term = (i :: (cbC en f rest term).1, (cbC en f rest term).2) ∨
      ∃ (y : Temp .cint) (w : Bits) (s : Bool) (op : Cmp) (a b : Expr (.int w s)) (tE fE : Edge),
        en = true ∧ rest = [] ∧ i = .op (.set y (.cmp op a b)) ∧ term = .branch (.temp y) tE fE ∧
          useCount f ⟨.cint, y⟩ = 1 ∧ cbC en f (i :: rest) term = ([], .branch (.cmp op a b) tE fE) := by
  by_cases hr : rest = []
  · subst hr
    rcases cbC_cases en f [i] term with h | ⟨y, w, s, op, a, b, tE, fE, body', h1, h2, h3, h4, h5⟩
    · left; rw [h, cbC_nil]
    · right
      have : body' = [] ∧ i = .op (.set y (.cmp op a b)) := by
        cases body' with
        | nil => simpa using h2
        | cons _ _ => simp at h2
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨y, w, s, op, a, b, tE, fE, h1, rfl, rfl, h3, h4, h5⟩
  · left
    unfold cbC cbCode cbCodeWith
    cases en
    · rfl
    · simp only [ite_true, cbSplit_cons hr]
      cases cbSplit rest term with
      | none => rfl
      | some p =>
        obtain ⟨x, b', t'⟩ := p
        simp only [Option.map_some]
        split <;> rfl

/-! ## Blocks, edges and instructions kept -/

theorem mem_cbF_blocks {en : Bool} {f : Func} {l : Label} {blk' : Block} :
    (l, blk') ∈ (cbF en f).blocks ↔ ∃ blk, (l, blk) ∈ f.blocks ∧ blk' = cbB en f blk := by
  simp only [cbF, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨l', b⟩, h, rfl, rfl⟩; exact ⟨b, h, rfl⟩
  · rintro ⟨b, h, rfl⟩; exact ⟨(l, b), h, rfl, rfl⟩

theorem cbF_blocks_fst (en : Bool) (f : Func) : (cbF en f).blocks.map (·.1) = f.blocks.map (·.1) := by
  simp [cbF, List.map_map, Function.comp_def]

theorem block_cbF (en : Bool) (f : Func) (l : Label) : (cbF en f).block l = (f.block l).map (cbB en f) := by
  simp only [Func.block, cbF]
  induction f.blocks with
  | nil => rfl
  | cons lb bs ih =>
    obtain ⟨l', b⟩ := lb
    by_cases h : l = l'
    · subst h; simp [List.lookup]
    · have : (l == l') = false := beq_false_of_ne h
      simp [List.lookup, this, ih]

theorem cbC_sub {en : Bool} {f : Func} {body : List Inst} {term : Term} {i : Inst}
    (h : i ∈ (cbC en f body term).1) : i ∈ body := by
  rcases cbC_cases en f body term with he | ⟨y, w, s, op, a, b, tE, fE, body', -, rfl, -, -, he⟩
  · rw [he] at h; exact h
  · rw [he] at h; exact List.mem_append_left _ h

theorem cbC_edges (en : Bool) (f : Func) (body : List Inst) (term : Term) :
    (cbC en f body term).2.edges = term.edges := by
  rcases cbC_cases en f body term with he | ⟨y, w, s, op, a, b, tE, fE, body', -, -, rfl, -, he⟩
  · rw [he]
  · rw [he]; rfl

theorem cbC_first (en : Bool) (f : Func) (body : List Inst) (term : Term) :
    (cbC en f body term).2.first = term.first := by
  rcases cbC_cases en f body term with he | ⟨y, w, s, op, a, b, tE, fE, body', -, -, rfl, -, he⟩
  · rw [he]
  · rw [he]; rfl

theorem cbC_retTyped (en : Bool) (f fn' : Func) (h : fn'.sig = f.sig) (body : List Inst) (term : Term) :
    Bridge.RetTyped fn' (cbC en f body term).2 ↔ Bridge.RetTyped f term := by
  rcases cbC_cases en f body term with he | ⟨y, w, s, op, a, b, tE, fE, body', -, -, rfl, -, he⟩
  · rw [he]
    rcases term with _ | _ | ⟨_ | _, _⟩ | _ <;> simp [Bridge.RetTyped, h]
  · rw [he]; simp [Bridge.RetTyped]

theorem edgeOk_cbF {en : Bool} {f : Func} {e : Edge} : EdgeOk (cbF en f) e ↔ EdgeOk f e := by
  unfold EdgeOk
  rw [block_cbF]
  constructor
  · rintro ⟨blk', hb, hp⟩
    obtain ⟨blk, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨blk, hb', hp⟩
  · rintro ⟨blk, hb, hp⟩
    exact ⟨cbB en f blk, by rw [hb]; rfl, hp⟩

theorem funcOk_cbF (en : Bool) {f : Func} (h : FuncOk f) : FuncOk (cbF en f) where
  labels := by rw [cbF_blocks_fst]; exact h.labels
  entry := by
    obtain ⟨blk, hb, hp⟩ := h.entry
    exact ⟨cbB en f blk, by rw [cbF_entry, block_cbF, hb]; rfl, hp⟩
  edges := by
    intro l blk' hm e he
    obtain ⟨blk, hm', rfl⟩ := mem_cbF_blocks.mp hm
    simp only [cbB, cbC_edges] at he
    exact edgeOk_cbF.mpr (h.edges l blk hm' e he)
  slotIds := h.slotIds
  dynIds := h.dynIds
  disjoint := h.disjoint
  slots := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := mem_cbF_blocks.mp hm
    exact h.slots l blk hm' i (cbC_sub hi) s hs
  allocs := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := mem_cbF_blocks.mp hm
    exact h.allocs l blk hm' i (cbC_sub hi) s hs
  dynAllocs := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := mem_cbF_blocks.mp hm
    exact h.dynAllocs l blk hm' i (cbC_sub hi) s hs
  firsts := by
    intro l blk' hm s hs
    obtain ⟨blk, hm', rfl⟩ := mem_cbF_blocks.mp hm
    simp only [cbB, cbC_first] at hs
    exact h.firsts l blk hm' s hs
  params := h.params
  paramsNodup := h.paramsNodup
  sig := h.sig
  resVa := h.resVa

theorem tailOk_snoc_op (A : Label → List SlotId) (t : Term) (i : Instr) :
    ∀ (D : List SlotId) (body : List Inst), tailOk A D (body ++ [.op i]) t = tailOk A D body t
  | D, [] => rfl
  | D, .op _ :: body => by simp only [List.cons_append, tailOk]; exact tailOk_snoc_op A t i D body
  | D, .alloc _ :: body => by simp only [List.cons_append, tailOk, tailOk_snoc_op A t i _ body]
  | D, .free _ :: body => by simp only [List.cons_append, tailOk]; exact tailOk_snoc_op A t i _ body
  | D, .dynAlloc .. :: body | D, .alloca .. :: body => by
    simp only [List.cons_append, tailOk]; exact tailOk_snoc_op A t i D body
  | D, .callMem .. :: body | D, .endFull :: body => by
    simp only [List.cons_append, tailOk]; exact tailOk_snoc_op A t i D body

theorem tailOk_edges (A : Label → List SlotId) {t t' : Term} (he : t'.edges = t.edges) :
    ∀ (D : List SlotId) (body : List Inst), tailOk A D body t' = tailOk A D body t
  | D, [] => by simp only [tailOk, he]
  | D, .op _ :: body => by simp only [tailOk]; exact tailOk_edges A he D body
  | D, .alloc _ :: body => by simp only [tailOk, tailOk_edges A he _ body]
  | D, .free _ :: body => by simp only [tailOk]; exact tailOk_edges A he _ body
  | D, .dynAlloc .. :: body | D, .alloca .. :: body => by simp only [tailOk]; exact tailOk_edges A he D body
  | D, .callMem .. :: body | D, .endFull :: body => by simp only [tailOk]; exact tailOk_edges A he D body

theorem tailOk_cbC (A : Label → List SlotId) (D : List SlotId) (en : Bool) (f : Func) (body : List Inst) (term : Term) :
    tailOk A D (cbC en f body term).1 (cbC en f body term).2 = tailOk A D body term := by
  rcases cbC_cases en f body term with he | ⟨y, w, s, op, a, b, tE, fE, body', -, rfl, rfl, -, he⟩
  · rw [he]
  · rw [he, tailOk_snoc_op]
    exact tailOk_edges A (t := .branch (.temp y) tE fE) (t' := .branch (.cmp op a b) tE fE) rfl D body'

theorem funcDisc_cbF (en : Bool) {f : Func} (h : FuncDisc f) : FuncDisc (cbF en f) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  simp only [Compile.Opt.funcOk, cbF, List.all_map, Function.comp_def, cbB, tailOk_cbC] at hA ⊢
  exact hA

/-! ## References kept -/

theorem mem_funcRefs_cbF (en : Bool) (f : Func) (k : RefKey) : k ∈ funcRefs (cbF en f) ↔ k ∈ funcRefs f := by
  have hb : ∀ b : Block, ∀ k, (k ∈ (cbC en f b.body b.term).1.flatMap (instRefs f.name) ++
      termRefs f.name (cbC en f b.body b.term).2) ↔ k ∈ b.body.flatMap (instRefs f.name) ++ termRefs f.name b.term := by
    intro b k
    rcases cbC_cases en f b.body b.term with he | ⟨y, w, s, op, a, c, tE, fE, body', -, h1, h2, -, he⟩
    · rw [he]
    · rw [he, h1, h2]
      simp only [termRefs, instRefs, instrRefs, exprRefs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.mem_append, List.append_nil, List.nil_append, or_assoc]
  simp only [funcRefs, cbF, List.flatMap_map, List.mem_flatMap, cbB]
  constructor
  · rintro ⟨lb, hlb, hk⟩; exact ⟨lb, hlb, (hb lb.2 k).mp hk⟩
  · rintro ⟨lb, hlb, hk⟩; exact ⟨lb, hlb, (hb lb.2 k).mpr hk⟩

/-! ## Reads -/

/-- **The temporaries the output function reads.** -/
def Read (en : Bool) (f : Func) (y : ATemp) : Prop := y ∈ (cbF en f).blocks.flatMap fun lb => blockUses lb.2

/-- **Code that is the rest of a block of `fn`**: its terminator, and a
suffix of its body. -/
def CodeIn (fn : Func) (body : List Inst) (term : Term) : Prop :=
  ∃ l b, (l, b) ∈ fn.blocks ∧ term = b.term ∧ body <:+ b.body

theorem CodeIn.tail {fn : Func} {i : Inst} {body : List Inst} {term : Term} (h : CodeIn fn (i :: body) term) :
    CodeIn fn body term := by
  obtain ⟨l, b, hb, ht, hs⟩ := h
  exact ⟨l, b, hb, ht, (List.suffix_cons i body).trans hs⟩

theorem codeIn_block {fn : Func} {l : Label} {b : Block} (h : fn.block l = some b) : CodeIn fn b.body b.term :=
  ⟨l, b, Func.block_mem h, rfl, List.suffix_refl _⟩

/-- The instructions of code in the output read only what the output reads. -/
theorem CodeIn.read_inst {en : Bool} {f : Func} {i : Inst} {body : List Inst} {term : Term}
    (h : CodeIn (cbF en f) (i :: body) term) {y : ATemp} (hy : y ∈ i.uses) : Read en f y := by
  obtain ⟨l, b, hb, -, hs⟩ := h
  simp only [Read, List.mem_flatMap]
  exact ⟨(l, b), hb, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hs.subset (List.mem_cons_self ..), hy⟩)⟩

/-- A terminator of code in the output reads only what the output reads. -/
theorem CodeIn.read_term {en : Bool} {f : Func} {body : List Inst} {term : Term}
    (h : CodeIn (cbF en f) body term) {y : ATemp} (hy : y ∈ term.uses) : Read en f y := by
  obtain ⟨l, b, hb, rfl, -⟩ := h
  simp only [Read, List.mem_flatMap]
  exact ⟨(l, b), hb, List.mem_append_right _ hy⟩

theorem cbSplit_eq {w : Bits} {s : Bool} (body' : List Inst) (y : Temp .cint) (op : Cmp) (a b : Expr (.int w s))
    (tE fE : Edge) :
    cbSplit (body' ++ [.op (.set y (.cmp op a b))]) (.branch (.temp y) tE fE) =
      some (⟨.cint, y⟩, body', .branch (.cmp op a b) tE fE) := by
  simp [cbSplit]

theorem count_blockUses_cbB_le (en : Bool) (f : Func) (b : Block) (x : ATemp) :
    (blockUses (cbB en f b)).count x ≤ (blockUses b).count x := by
  rcases cbC_cases en f b.body b.term with he | ⟨y, w, s, op, a, c, tE, fE, body', -, h1, h2, -, he⟩
  · simp only [blockUses, cbB, he]; exact Nat.le_refl _
  · simp only [blockUses, cbB]
    rw [he, h1, h2]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      Term.uses, Inst.uses, instrUses, exprVars, List.count_append, List.append_nil]
    omega

theorem count_blockUses_cbB_lt {f : Func} {b : Block} {w : Bits} {s : Bool} {body' : List Inst} {y : Temp .cint}
    {op : Cmp} {a c : Expr (.int w s)} {tE fE : Edge} (h1 : b.body = body' ++ [.op (.set y (.cmp op a c))])
    (h2 : b.term = .branch (.temp y) tE fE) (h3 : useCount f ⟨.cint, y⟩ = 1) :
    (blockUses (cbB true f b)).count ⟨.cint, y⟩ < (blockUses b).count ⟨.cint, y⟩ := by
  have he : cbC true f b.body b.term = (body', .branch (.cmp op a c) tE fE) := by
    simp only [cbC, ite_true, cbCode, cbCodeWith, h1, h2, cbSplit_eq, h3]
  simp only [blockUses, cbB]
  rw [he, h1, h2]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    Term.uses, Inst.uses, instrUses, exprVars, List.count_append, List.append_nil, List.count_singleton_self]
  omega

theorem sum_le_of_le {α : Type} {g g' : α → Nat} :
    ∀ {L : List α}, (∀ x ∈ L, g' x ≤ g x) → (L.map g').sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl _
  | x :: L, hle => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_le_of_le (fun u hu => hle u (List.mem_cons_of_mem _ hu))
    have := hle x List.mem_cons_self
    omega

theorem sum_lt_of_le {α : Type} {g g' : α → Nat} :
    ∀ {L : List α}, (∀ x ∈ L, g' x ≤ g x) → ∀ {x₀}, x₀ ∈ L → g' x₀ < g x₀ → (L.map g').sum < (L.map g).sum
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | x :: L, hle, x₀, hm, hlt => by
    simp only [List.map_cons, List.sum_cons]
    have hL := sum_le_of_le (fun u hu => hle u (List.mem_cons_of_mem _ hu))
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := sum_lt_of_le (fun u hu => hle u (List.mem_cons_of_mem _ hu)) hm hlt
      have := hle x List.mem_cons_self
      omega

/-- **A dropped assignment's temporary is read nowhere in the output**:
it was read once in the input, by the branch the rewriting removed it
from. -/
theorem not_read {f : Func} {l : Label} {b : Block} (hb : (l, b) ∈ f.blocks) {w : Bits} {s : Bool}
    {body' : List Inst} {y : Temp .cint} {op : Cmp} {a c : Expr (.int w s)} {tE fE : Edge}
    (h1 : b.body = body' ++ [.op (.set y (.cmp op a c))]) (h2 : b.term = .branch (.temp y) tE fE)
    (h3 : useCount f ⟨.cint, y⟩ = 1) : ¬ Read true f ⟨.cint, y⟩ := by
  intro hr
  have hpos := List.count_pos_iff.mpr hr
  have hlt : ((cbF true f).blocks.flatMap fun lb => blockUses lb.2).count ⟨.cint, y⟩ <
      (f.blocks.flatMap fun lb => blockUses lb.2).count ⟨.cint, y⟩ := by
    simp only [cbF, List.flatMap_map, List.count_flatMap]
    exact sum_lt_of_le (fun lb _ => count_blockUses_cbB_le true f lb.2 _) hb (count_blockUses_cbB_lt h1 h2 h3)
  unfold useCount at h3
  omega

/-! ## The pass -/

/-- Whether the pass changes function `f`: the rewriting made it smaller. -/
def cbEn (f : Func) : Bool := decide (funcSize (cbFunc f) < funcSize f)

theorem cmpbr_func (g : Cfg.Unit) (f : Func) : cmpbr.func g f = cbF (cbEn f) f := by
  simp only [Pass.func, cmpbr, cbEn]
  split
  · next h => simp [Result.body, h, cbF_true]
  · next h => simp [Result.body, h, cbF_false]

theorem cmpbr_unit (g : Cfg.Unit) : cmpbr.unit g = { g with funcs := g.funcs.map fun f => cbF (cbEn f) f } := by
  simp only [Pass.unit]
  congr 1
  exact List.map_congr_left fun f _ => cmpbr_func g f

theorem cmpbr_pre (g : Cfg.Unit) (h : Pre g) : Pre (cmpbr.unit g) := by
  rw [cmpbr_unit]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact funcOk_cbF _ (h.ok f hf)
  · intro f' hf' lb hlb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := mem_cbF_blocks.mp hlb
    exact h.nodup f hf (l, blk) hm
  · intro f' hf' d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact h.prog.slotPos f hf d hd
  · intro f' hf' l blk' hm i hi
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨blk, hm', rfl⟩ := mem_cbF_blocks.mp hm
    exact h.prog.calls f hf l blk hm' i (cbC_sub hi)
  · intro f' hf' l blk' hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨blk, hm', rfl⟩ := mem_cbF_blocks.mp hm
    exact (cbC_retTyped _ f _ rfl blk.body blk.term).mpr (h.prog.rets f hf l blk hm')
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact funcDisc_cbF _ (h.slots f hf)

theorem cmpbr_refs (g : Cfg.Unit) (k : RefKey) : Refs (cmpbr.unit g) k ↔ Refs g k := by
  rw [cmpbr_unit]
  simp only [Refs, List.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hk⟩
    exact ⟨f, hf, (mem_funcRefs_cbF _ f k).mp hk⟩
  · rintro ⟨f, hf, hk⟩
    exact ⟨_, ⟨f, hf, rfl⟩, (mem_funcRefs_cbF _ f k).mpr hk⟩

theorem cmpbr_defines (g : Cfg.Unit) (r : SymRef) : Defines (cmpbr.unit g) r ↔ Defines g r := by
  rw [cmpbr_unit]
  simp only [Defines, List.mem_map]
  constructor
  · rintro (⟨_, ⟨f, hf, rfl⟩, hn⟩ | hy)
    · exact .inl ⟨f, hf, hn⟩
    · exact .inr hy
  · rintro (⟨f, hf, hn⟩ | hy)
    · exact .inl ⟨_, ⟨f, hf, rfl⟩, hn⟩
    · exact .inr hy

theorem cmpbr_foreign (g : Cfg.Unit) (k : SymRef × ForeignKind) : Foreign (cmpbr.unit g) k ↔ Foreign g k := by
  obtain ⟨r, _ | _⟩ := k <;> simp only [Foreign, cmpbr_refs, cmpbr_defines, Pass.unit_imports]

/-! ## SSA of the non-floating temporaries kept

The rewriting keeps the labels, block parameters and edges, so the paths,
reachability and dominance; every definition site of the output is one
of the input's, and every use of the output one of the input's, at the
same position or, for a branch's edge argument, at the input's
terminator just after it. -/

section
variable {en : Bool} {f : Func}

theorem succ_cbF {l l' : Label} : Succ (cbF en f) l l' ↔ Succ f l l' := by
  simp only [Succ, block_cbF, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, e, he, rfl⟩
    simp only [cbB, cbC_edges] at he
    exact ⟨b, hb, e, he, rfl⟩
  · rintro ⟨b, hb, e, he, rfl⟩
    exact ⟨cbB en f b, ⟨b, hb, rfl⟩, e, by simp only [cbB, cbC_edges]; exact he, rfl⟩

theorem path_cbF {l₀ l : Label} {ls : List Label} : Path (cbF en f) l₀ ls l ↔ Path f l₀ ls l := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | step _ hs ih => exact .step ih (by first | exact succ_cbF.mp hs | exact succ_cbF.mpr hs)

theorem reachable_cbF {l : Label} : Reachable (cbF en f) l ↔ Reachable f l := by
  simp only [Reachable, cbF_entry, path_cbF]

theorem dominates_cbF {d l : Label} : Dominates (cbF en f) d l ↔ Dominates f d l := by
  simp only [Dominates, cbF_entry, path_cbF]

theorem getElem?_cbB {b : Block} {j : Nat} {ins : Inst} (h : (cbB en f b).body[j]? = some ins) :
    b.body[j]? = some ins := by
  rcases cbC_cases en f b.body b.term with he | ⟨y, w, s, op, a, c, tE, fE, body', -, h1, -, -, he⟩
  · simp only [cbB, he] at h; exact h
  · simp only [cbB, he] at h
    rw [h1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h

theorem defAt_cbF {x : ATemp} {l : Label} {pos : Option Nat} (h : DefAt (cbF en f) x l pos) : DefAt f x l pos := by
  cases pos with
  | none =>
    obtain ⟨_, hb, hx⟩ := h
    rw [block_cbF, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact ⟨b, hb, hx⟩
  | some j =>
    obtain ⟨_, hb, ins, hi, hx⟩ := h
    rw [block_cbF, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact ⟨b, hb, ins, getElem?_cbB hi, hx⟩

theorem useAt_cbF {x : ATemp} {l : Label} {i : Nat} (h : UseAt (cbF en f) x l i) :
    ∃ i', UseAt f x l i' ∧ (i' = i ∨ ∃ b', (cbF en f).block l = some b' ∧ i = b'.body.length) := by
  obtain ⟨_, hb, hu⟩ := h
  have hb' := hb
  rw [block_cbF, Option.map_eq_some_iff] at hb
  obtain ⟨b, hb, rfl⟩ := hb
  rcases hu with ⟨ins, hi, hx⟩ | ⟨hi, hx⟩
  · exact ⟨i, ⟨b, hb, .inl ⟨ins, getElem?_cbB hi, hx⟩⟩, .inl rfl⟩
  · rcases cbC_cases en f b.body b.term with he | ⟨y, w, s, op, a, c, tE, fE, body', -, h1, h2, -, he⟩
    · simp only [cbB, he] at hi hx
      exact ⟨i, ⟨b, hb, .inr ⟨hi, hx⟩⟩, .inl rfl⟩
    · simp only [cbB, he] at hi hx
      subst hi
      simp only [Term.uses, exprVars, List.mem_append] at hx
      have hset : x ∈ exprVars a ∨ x ∈ exprVars c →
          ∃ i', UseAt f x l i' ∧ (i' = body'.length ∨ ∃ b', (cbF en f).block l = some b' ∧ body'.length = b'.body.length) := by
        intro hx
        refine ⟨body'.length, ⟨b, hb, .inl ⟨.op (.set y (.cmp op a c)), ?_, ?_⟩⟩, .inl rfl⟩
        · rw [h1]; simp
        · simpa [Inst.uses, instrUses, exprVars] using hx
      have hterm : x ∈ b.term.uses →
          ∃ i', UseAt f x l i' ∧ (i' = body'.length ∨ ∃ b', (cbF en f).block l = some b' ∧ body'.length = b'.body.length) :=
        fun hx => ⟨b.body.length, ⟨b, hb, .inr ⟨rfl, hx⟩⟩, .inr ⟨_, hb', by simp [cbB, he]⟩⟩
      rcases hx with ((hx | hx) | hx) | hx
      · exact hset (.inl hx)
      · exact hset (.inr hx)
      · exact hterm (by rw [h2]; simp [Term.uses, hx])
      · exact hterm (by rw [h2]; simp [Term.uses, hx])

end

/-- **The rewriting keeps `Cfg.SsaIntF`** of a function. -/
theorem ssaIntF_cbF (en : Bool) {f : Func} (h : SsaIntF f) : SsaIntF (cbF en f) where
  ok := funcOk_cbF en h.ok
  params l b hb := by
    rw [block_cbF, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact h.params l b hb
  oneDef x l pos l' pos' hx h₁ h₂ := h.oneDef x l pos l' pos' hx (defAt_cbF h₁) (defAt_cbF h₂)
  dom x l i l' pos hx hr hu hd := by
    obtain ⟨i', hu', hi'⟩ := useAt_cbF hu
    rcases h.dom x l i' l' pos hx (reachable_cbF.mp hr) hu' (defAt_cbF hd) with ⟨rfl, hb⟩ | ⟨hne, hdom⟩
    · left
      refine ⟨rfl, ?_⟩
      rcases hi' with rfl | ⟨b', hb', rfl⟩
      · exact hb
      · cases pos with
        | none => trivial
        | some j =>
          obtain ⟨b'', hb'', ins, hj, -⟩ := hd
          rw [hb'] at hb''; cases hb''
          exact (List.getElem?_eq_some_iff.mp hj).1
    · exact .inr ⟨hne, dominates_cbF.mpr hdom⟩

theorem cmpbr_keepsSsa (g : Cfg.Unit) (h : Cfg.SsaInt g) : Cfg.SsaInt (cmpbr.unit g) := by
  rw [cmpbr_unit]
  intro f' hf'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
  exact ssaIntF_cbF _ (h f hf)

end VerifiedCC.Proof.Opt
