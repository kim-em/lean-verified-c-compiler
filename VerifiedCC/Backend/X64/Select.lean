/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Rules.Baseline
import VerifiedCC.IR.Cfg.Live

/-!
# Instruction selection: `Cfg` to `Mx`, by proved rules

docs/design/COMPILER-ARCH.md, *Instruction selection*; docs/design/SSA.md,
section 6. A total function with no error type: every operation of
`Cfg` at every type is lowered by a rule (`Backend/X64/Rules.lean`), a
baseline rule of the table (`Rules.baselineFor`, by its signature) or a
fixed rule (`Rules.fixedFor`: calls, slot lifetimes, terminators), so
selection never depends on a side condition holding (PLAN.md).

**The tiler** is maximal munch over each expression tree (SSA.md 6.3):
at each node it tries the optional rules `opt`, largest pattern first
(the first of the largest, in list order), takes one whose pattern
matches at the top (`Pat.matchTop`) and whose side condition accepts the
match, and otherwise the baseline rule of the node's signature. It then
tiles the holes left to right from the scratch index (`tileHoles`: an
`?e` hole by the tiler, an `?r` hole by the tiler and `toReg`, an `?a`
hole as a memory operand: a symbol or slot address as its base
itself, any other pointer in a register; an `?x` or `?c` hole as
its register or immediate, with no code) and runs the rule's code on the
holes' operands from the scratch index after them. A match binds strict
subterms (`matchTop_size`), so the tiler is well-founded on the
expression's size, with no fuel. An instruction is tiled the same way
from scratch index 0 (no instruction pattern is a hole, so every match
is at the top), with its destination temporary's register as the
rule's destination. `select` has no optional rules: its code is the
baseline's, today's tiles.

**Registers.** Each temporary of `Cfg` becomes one virtual register
(`tempReg`, injective in the temporary's type and index), block
parameters become `Mx` block parameters, slots are kept. A tile's
intermediate values go to scratch registers (`tmpReg k`), numbered from 0
in each instruction's tile and threaded through it, so that a
subexpression's tile never overwrites a value an enclosing tile still
needs. The function's arguments arrive in parameter registers
(`paramReg i`). The three families are disjoint (`id` modulo 3).

**Functions.** A new entry block (label one above every label of the
function) zeroes the register of every temporary live at the start of
the function's entry block (`entryTemps`, the least solution of `Cfg`
liveness: the temporaries some path reads before writing; the flat
`Cfg` semantics' temporaries start at zero, and a temporary not live
there is written before it is read on every path), stores each
argument into its parameter slot (the flat `Cfg` semantics' entry: the
parameter slots hold the arguments) and jumps to `Cfg`'s entry.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR

namespace Select

open Rules

/-! ### Choosing a rule -/

/-- A rule chosen for an expression, with its top-level match. -/
structure Pick {t : Sty} (e : Expr t) where
  rule : Rule
  m : Match
  hmatch : rule.pat.matchTop e = some m
  acc : accepts rule.side m = true

/-- A rule chosen for an instruction, with its match. -/
structure IPick (i : IR.Instr) where
  rule : Rule
  m : Match
  hmatch : rule.pat.matchI i = some m
  acc : accepts rule.side m = true

/-- The larger of two picks by pattern size; the first on a tie. -/
def larger {α : Type} (size : α → Nat) : Option α → α → Option α
  | none, p => some p
  | some q, p => if size q < size p then some p else some q

/-- The optional rules that match an expression at the top and accept. -/
def candidates (opt : List Rule) {t : Sty} (e : Expr t) : List (Pick e) :=
  opt.filterMap fun r =>
    match h : r.pat.matchTop e with
    | some m => if ha : accepts r.side m = true then some ⟨r, m, h, ha⟩ else none
    | none => none

/-- The optional rules that match an instruction and accept. -/
def icandidates (opt : List Rule) (i : IR.Instr) : List (IPick i) :=
  opt.filterMap fun r =>
    match h : r.pat.matchI i with
    | some m => if ha : accepts r.side m = true then some ⟨r, m, h, ha⟩ else none
    | none => none

/-- The baseline rule of an expression, by its signature. -/
def basePick {t : Sty} (e : Expr t) (s : TSig) (hs : sigOf e = .table s) : Pick e :=
  match hm : (baselineFor s).pat.matchTop e with
  | some m => ⟨baselineFor s, m, hm, by rw [baselineFor_side]; rfl⟩
  | none => absurd hm (by
      obtain ⟨m, h⟩ := matchTop_of_covers (baselineFor_covers s) hs
      rw [h]; simp)

/-- The baseline rule of a straight-line instruction, by its signature. -/
def baseIPick (i : IR.Instr) (s : TSig) (hs : sigOf i = .table s) : IPick i :=
  match hm : (baselineFor s).pat.matchI i with
  | some m => ⟨baselineFor s, m, hm, by rw [baselineFor_side]; rfl⟩
  | none => absurd hm (by
      obtain ⟨m, h⟩ := matchI_of_covers (baselineFor_covers s) hs
      rw [h]; simp)

/-- Maximal munch over the optional rules, then the baseline. -/
def munch (opt : List Rule) {t : Sty} (e : Expr t) (s : TSig) (hs : sigOf e = .table s) : Pick e :=
  match (candidates opt e).foldl (larger fun p => p.rule.pat.size) none with
  | some p => p
  | none => basePick e s hs

/-- The rule of an expression: a temporary is a leaf, its register, by its
baseline rule whatever the optional rules (a branch's edge arguments are
temporaries, and the branch has no code for them); any other expression by
maximal munch. -/
def pick (opt : List Rule) : {t : Sty} → (e : Expr t) → (s : TSig) → sigOf e = .table s → Pick e
  | _, .temp x, s, hs => basePick (.temp x) s hs
  | _, e, s, hs => munch opt e s hs

/-- The rule of a straight-line instruction. -/
def ipick (opt : List Rule) (i : IR.Instr) (s : TSig) (hs : sigOf i = .table s) : IPick i :=
  match (icandidates opt i).foldl (larger fun p => p.rule.pat.size) none with
  | some p => p
  | none => baseIPick i s hs

/-! ### Tiling holes -/

/-- Tile one hole, with a tiler for the expressions no larger than the
hole's. -/
def tileHoleR (b : Bound) (T : (t : Sty) → (e : Expr t) → sizeOf e ≤ b.size → Nat → Tile) (k : Nat) :
    List Mx.Instr × Oper × Nat :=
  match b, T with
  | .expr t e false, T =>
    let (is, o, k') := T t e (Nat.le_refl _) k
    (is, .opnd o, k')
  | .expr t e true, T =>
    let (is, r, k') := toReg (T t e (Nat.le_refl _) k)
    (is, .opnd (.reg r), k')
  | .addr p, T =>
    match p, T with
    | .sym g, _ => ([], .addr { base := .sym g }, k)
    | .slot s, _ => ([], .addr { base := .slot s }, k)
    | p, T =>
      let (is, r, k') := toReg (T .ptr p (Nat.le_refl _) k)
      (is, .addr { base := .reg r }, k')
  | .temp _ x, _ => ([], .opnd (.reg (tempReg x)), k)
  | .const _ _ v, _ => ([], .opnd (.imm (v.setWidth 64)), k)

/-- Tile the holes left to right, threading the scratch index. -/
def tileHolesR : (l : List Bound) → ((b : Bound) → b ∈ l → Nat → List Mx.Instr × Oper × Nat) → Nat →
    List Mx.Instr × Operands × Nat
  | [], _, k => ([], [], k)
  | b :: l, f, k =>
    let (i₁, o, k₁) := f b (List.mem_cons_self ..) k
    let (i₂, os, k₂) := tileHolesR l (fun b' h => f b' (List.mem_cons_of_mem _ h)) k₁
    (i₁ ++ i₂, o :: os, k₂)

/-- Tile one hole with an expression tiler. -/
def tileHole (T : ETiler) (b : Bound) (k : Nat) : List Mx.Instr × Oper × Nat :=
  tileHoleR b (fun t e _ => T t e) k

/-- Tile holes with an expression tiler. -/
def tileHoles (T : ETiler) (l : List Bound) (k : Nat) : List Mx.Instr × Operands × Nat :=
  tileHolesR l (fun b _ => tileHole T b) k

/-! ### The tiler -/

/-- The holes of a pick bind smaller expressions. -/
theorem Pick.hole_lt {t : Sty} {e : Expr t} (p : Pick e) {b : Bound} (hb : b ∈ p.m.holes) {t' : Sty} {e' : Expr t'}
    (h : sizeOf e' ≤ b.size) : sizeOf e' < sizeOf e :=
  Nat.lt_of_le_of_lt h (matchTop_size p.hmatch b hb)

/-- The tile of a pure expression, with scratch registers from `k`. An
expression of a refused signature (a floating operation) is not lowered:
its tile is a placeholder that computes nothing (the pipeline refuses such
a unit before selection, `funcFltFree`). -/
def selExpr (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) : Tile :=
  match hs : sigOf e with
  | .table s =>
    let p := pick opt e s hs
    let (ih, os, k₁) := tileHolesR p.m.holes (fun b _ k => tileHoleR b (fun _ e' _ k => selExpr opt e' k) k) k
    let (ic, out, k₂) := p.rule.code p.m os .none k₁
    (ih ++ ic.map (·.val), out.toOpnd, k₂)
  | .fixed f => absurd hs (sigOf_expr_ne_fixed e f)
  | .refused _ => ([], .imm 0, k)
termination_by sizeOf e
decreasing_by
  exact Pick.hole_lt (pick opt e s hs) ‹_› ‹_›

/-- The expression tiler with optional rules `opt`. -/
abbrev ET (opt : List Rule) : ETiler := fun _ e k => selExpr opt e k

theorem selExpr_eq (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) {s : TSig} (hs : sigOf e = .table s) :
    selExpr opt e k =
      let p := pick opt e s hs
      let (ih, os, k₁) := tileHoles (ET opt) p.m.holes k
      let (ic, out, k₂) := p.rule.code p.m os .none k₁
      (ih ++ ic.map (·.val), out.toOpnd, k₂) := by
  rw [selExpr]; split
  · next s' hs' => obtain rfl : s = s' := OpSig.table.inj (hs.symm.trans hs'); rfl
  · next f hs' => exact absurd hs' (sigOf_expr_ne_fixed e f)
  · next r hs' => cases hs.symm.trans hs'

/-- An expression of a refused signature has the placeholder tile. -/
theorem selExpr_refused (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) {r : RSig} (hs : sigOf e = .refused r) :
    selExpr opt e k = ([], .imm 0, k) := by
  rw [selExpr]; split
  · next s' hs' => cases hs.symm.trans hs'
  · next f hs' => exact absurd hs' (sigOf_expr_ne_fixed e f)
  · rfl

/-- An expression's signature is a table one or a refused one. -/
theorem sigOf_expr_cases {t : Sty} (e : Expr t) : (∃ s, sigOf e = .table s) ∨ ∃ r, sigOf e = .refused r := by
  cases h : sigOf e with
  | table s => exact .inl ⟨s, rfl⟩
  | fixed f => exact absurd h (sigOf_expr_ne_fixed e f)
  | refused r => exact .inr ⟨r, rfl⟩

/-- A temporary's tile is its register, with no code. -/
theorem selExpr_temp (opt : List Rule) {t : Sty} (x : Temp t) (k : Nat) :
    selExpr opt (.temp x) k = ([], .reg (tempReg x), k) := by
  rw [selExpr_eq (hs := rfl)]
  rcases t with ⟨w, s⟩ | _ | f <;> (try cases w) <;> (try cases s) <;> (try cases f) <;> rfl

/-- The tile of a straight-line instruction by its rule: the holes from
scratch index 0, then the rule's code with the instruction's
destination. -/
def tileInstr (opt : List Rule) (i : IR.Instr) : List Mx.Instr :=
  match hs : sigOf i with
  | .table s =>
    let p := ipick opt i s hs
    let (ih, os, k₁) := tileHoles (ET opt) p.m.holes 0
    ih ++ (p.rule.code p.m os (destOf i) k₁).1.map (·.val)
  | .fixed _ => []
  | .refused _ => []

/-- The tile of an instruction: a call by its fixed rule, any other
instruction by its rule. A call whose signature returns a floating value,
and a floating instruction, are refused: no code (`tileInstr`). -/
def selInstr (opt : List Rule) : IR.Instr → List Mx.Instr
  | .call dst (.direct f) sig args => match sig.ret with
    | some (.flt _) => []
    | r => (fixedFor (.callDirect r)).lower (ET opt) (dst, f, args)
  | .call dst (.indirect p) sig args => match sig.ret with
    | some (.flt _) => []
    | r => (fixedFor (.callInd r)).lower (ET opt) (dst, p, args)
  | i => tileInstr opt i

/-- The tile of a block instruction: slot lifetimes by their fixed rules
(no code). -/
def selInst (opt : List Rule) : Cfg.Inst → List Mx.Instr
  | .op i => selInstr opt i
  | .alloc ss => (fixedFor .alloc).lower (ET opt) ss
  | .free ss => (fixedFor .free).lower (ET opt) ss

/-- The code before a terminator, and the terminator, by its fixed rule.
The return of a floating value is refused: a placeholder `trap`. -/
def selTerm (opt : List Rule) : Cfg.Term → List Mx.Instr × Mx.Term
  | .jump e => (fixedFor .jump).lower (ET opt) e
  | .branch (w := w) (s := s) c t f => (fixedFor (.branch w s)).lower (ET opt) (c, t, f)
  | .ret none => (fixedFor (.ret none)).lower (ET opt) ()
  | .ret (some ⟨.flt _, _⟩) => ([], .trap)
  | .ret (some ⟨t, e⟩) => (fixedFor (.ret (some t))).lower (ET opt) e
  | .trap => (fixedFor .trap).lower (ET opt) ()

/-! ### Equations -/

theorem selInstr_direct (opt : List Rule) (dst : Option ATemp) (f : SymRef) (sig : Sig) (args : List AExpr)
    (hr : sig.ret.all (!·.isFlt) = true) :
    selInstr opt (.call dst (.direct f) sig args) =
      (selArgs (ET opt) args 0).1 ++ [.call f (selArgs (ET opt) args 0).2.1 (selDst dst)] := by
  rcases sig with ⟨ps, _ | ⟨⟨w, s⟩ | _ | f⟩⟩ <;> first | rfl | cases hr

theorem selInstr_indirect (opt : List Rule) (dst : Option ATemp) (p : Expr .ptr) (sig : Sig) (args : List AExpr)
    (hr : sig.ret.all (!·.isFlt) = true) :
    selInstr opt (.call dst (.indirect p) sig args) =
      (toReg (ET opt _ p 0)).1 ++ (selArgs (ET opt) args (toReg (ET opt _ p 0)).2.2).1 ++
        [.callInd (toReg (ET opt _ p 0)).2.1 (selArgs (ET opt) args (toReg (ET opt _ p 0)).2.2).2.1 (selDst dst)] := by
  rcases sig with ⟨ps, _ | ⟨⟨w, s⟩ | _ | f⟩⟩ <;> first | rfl | cases hr

/-- A call whose signature returns a floating value is refused: no code. -/
theorem selInstr_call_flt (opt : List Rule) (dst : Option ATemp) (c : Callee) (sig : Sig) (args : List AExpr)
    (hr : sig.ret.all (!·.isFlt) = false) : selInstr opt (.call dst c sig args) = [] := by
  rcases sig with ⟨ps, _ | ⟨⟨w, s⟩ | _ | f⟩⟩ <;> cases c <;> first | rfl | cases hr

/-- The return of a floating value is refused: a placeholder `trap`. -/
theorem selTerm_ret_flt (opt : List Rule) {t : Sty} (e : Expr t) (ht : t.isFlt = true) :
    selTerm opt (.ret (some ⟨t, e⟩)) = ([], .trap) := by
  rcases t with ⟨w, s⟩ | _ | f
  · cases ht
  · cases ht
  · rfl

theorem selTerm_jump (opt : List Rule) (e : Cfg.Edge) :
    selTerm opt (.jump e) = ((selEdge (ET opt) e 0).1, .jmp (selEdge (ET opt) e 0).2.1) := rfl

theorem selTerm_branch (opt : List Rule) {w : Bits} {s : Bool} (c : Expr (.int w s)) (t f : Cfg.Edge) :
    selTerm opt (.branch c t f) =
      ((toReg (ET opt _ c 0)).1 ++ (selEdge (ET opt) t (toReg (ET opt _ c 0)).2.2).1 ++
          (selEdge (ET opt) f (selEdge (ET opt) t (toReg (ET opt _ c 0)).2.2).2.2).1,
        .br w .ne (toReg (ET opt _ c 0)).2.1 (.imm 0) (selEdge (ET opt) t (toReg (ET opt _ c 0)).2.2).2.1
          (selEdge (ET opt) f (selEdge (ET opt) t (toReg (ET opt _ c 0)).2.2).2.2).2.1) := rfl

theorem selTerm_retNone (opt : List Rule) : selTerm opt (.ret none) = ([], .ret none) := rfl

theorem selTerm_ret (opt : List Rule) {t : Sty} (e : Expr t) (ht : t.isFlt = false) :
    selTerm opt (.ret (some ⟨t, e⟩)) =
      ((toReg (ET opt t e 0)).1, .ret (some (Mx.width t, (toReg (ET opt t e 0)).2.1))) := by
  rcases t with ⟨w, s⟩ | _ | f
  · rfl
  · rfl
  · cases ht

theorem selTerm_trap (opt : List Rule) : selTerm opt .trap = ([], .trap) := rfl

theorem selInst_alloc (opt : List Rule) (ss : List SlotId) : selInst opt (.alloc ss) = [] := rfl

theorem selInst_free (opt : List Rule) (ss : List SlotId) : selInst opt (.free ss) = [] := rfl

theorem selInst_op (opt : List Rule) (i : IR.Instr) : selInst opt (.op i) = selInstr opt i := rfl

/-- Any instruction other than a call is tiled by its rule. -/
theorem selInstr_tile (opt : List Rule) {i : IR.Instr} (hi : ∀ dst f sig args, i ≠ .call dst f sig args) :
    selInstr opt i = tileInstr opt i := by
  cases i with
  | call => exact absurd rfl (hi _ _ _ _)
  | _ => rfl

def selBlock (opt : List Rule) (b : Cfg.Block) : Mx.Block :=
  let (it, t) := selTerm opt b.term
  { params := b.params.map (fun x => tempReg x.2), body := b.body.flatMap (selInst opt) ++ it, term := t }


/-- The label of the new entry block: above every label of the function. -/
def entryLabel (f : Cfg.Func) : IR.Label := (f.blocks.map (·.1)).foldl max 0 + 1

/-- The temporaries a terminator mentions, with their types. -/
def termTemps : Cfg.Term → List (Nat × Sty)
  | .jump e => e.args.flatMap (·.2.temps)
  | .branch c t f => c.temps ++ t.args.flatMap (·.2.temps) ++ f.args.flatMap (·.2.temps)
  | .ret none => []
  | .ret (some e) => e.2.temps
  | .trap => []

def instTemps : Cfg.Inst → List (Nat × Sty)
  | .op i => i.temps
  | .alloc _ | .free _ => []

/-- The temporaries a block mentions: its parameters, its instructions'
and its terminator's. -/
def blockTemps (b : Cfg.Block) : List (Nat × Sty) :=
  b.params.map (fun p => (p.2.idx, p.1)) ++ b.body.flatMap instTemps ++ termTemps b.term

section Dedup
variable {β : Type} [BEq β] [LawfulBEq β]

/-- The bucket key of a temporary's number: Fibonacci hashing (the
number times 2⁶⁴/φ modulo 2⁶⁴, its high bits), so that numbers in an
arithmetic progression (as SSA's numbering of consecutive definitions
gives) spread over the buckets instead of sharing one. -/
def mixT (x : Nat) : Nat := (x * 0x9E3779B97F4A7C15 % 2 ^ 64) / 2 ^ 24

/-- Record `p` in bucket `mixT p.1 % m` of the table, once. -/
def addH (m : Nat) (t : Array (List (Nat × β))) (p : Nat × β) : Array (List (Nat × β)) :=
  t.modify (mixT p.1 % m) fun ss => if ss.contains p then ss else p :: ss

/-- The list without duplicates, in linear expected time (`List.eraseDups`
is quadratic): each element is recorded once in a table of `length + 1`
buckets, by its mixed number (`mixT`) modulo the size, and the buckets are read in
order. The numbers may be sparse (SSA numbers a definition by its
position), so the table is sized by the mentions, not the numbers. -/
def hashDedup (l : List (Nat × β)) : List (Nat × β) :=
  let m := l.length + 1
  let t := l.foldl (addH m) (Array.replicate m [])
  (List.range m).flatMap fun i => t.getD i []

theorem mem_foldl_addH (m : Nat) : ∀ (l : List (Nat × β)) (t : Array (List (Nat × β))), t.size = m → 0 < m →
    ∀ i x, x ∈ (l.foldl (addH m) t).getD i [] ↔ (x ∈ t.getD i [] ∨ (x ∈ l ∧ mixT x.1 % m = i))
  | [], _, _, _, i, x => by simp
  | p :: l, t, hs, hm, i, x => by
    simp only [List.foldl_cons]
    rw [mem_foldl_addH m l (addH m t p) (by simp [addH, hs]) hm i x]
    simp only [Array.getD_eq_getD_getElem?, addH, Array.getElem?_modify, List.mem_cons]
    by_cases hi : mixT p.1 % m = i
    · subst hi
      have hlt : mixT p.1 % m < t.size := by rw [hs]; exact Nat.mod_lt _ hm
      simp only [ite_true, Array.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      split
      · rename_i hc
        have hp : p ∈ t[mixT p.1 % m] := by simpa using hc
        constructor
        · rintro (h1 | ⟨h1, h2⟩)
          · exact .inl h1
          · exact .inr ⟨.inr h1, h2⟩
        · rintro (h1 | ⟨h1 | h1, h2⟩)
          · exact .inl h1
          · subst h1; exact .inl hp
          · exact .inr ⟨h1, h2⟩
      · simp only [List.mem_cons]
        constructor
        · rintro ((h1 | h1) | ⟨h1, h2⟩)
          · subst h1; exact .inr ⟨.inl rfl, rfl⟩
          · exact .inl h1
          · exact .inr ⟨.inr h1, h2⟩
        · rintro (h1 | ⟨h1 | h1, h2⟩)
          · exact .inl (.inr h1)
          · exact .inl (.inl h1)
          · exact .inr ⟨h1, h2⟩
    · simp only [hi, ite_false]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact .inl h1
        · exact .inr ⟨.inr h1, h2⟩
      · rintro (h1 | ⟨h1 | h1, h2⟩)
        · exact .inl h1
        · subst h1; exact absurd h2 hi
        · exact .inr ⟨h1, h2⟩

theorem mem_hashDedup {l : List (Nat × β)} {x : Nat × β} : x ∈ hashDedup l ↔ x ∈ l := by
  unfold hashDedup
  simp only [List.mem_flatMap, List.mem_range]
  have hm : 0 < l.length + 1 := Nat.succ_pos _
  have h0 : ∀ n i, (Array.replicate n ([] : List (Nat × β))).getD i [] = [] := fun n i => by
    unfold Array.getD; split <;> simp
  constructor
  · rintro ⟨i, _, hx⟩
    rcases (mem_foldl_addH _ l _ (by simp) hm i x).mp hx with h | h
    · rw [h0] at h; exact absurd h List.not_mem_nil
    · exact h.1
  · intro hx
    exact ⟨mixT x.1 % (l.length + 1), Nat.mod_lt _ hm, (mem_foldl_addH _ l _ (by simp) hm _ x).mpr (.inr ⟨hx, rfl⟩)⟩

end Dedup

/-- The temporaries a function mentions, each once (`hashDedup`: a
function with a long string initialiser has a temporary per store, so
removing the duplicates must not be quadratic). -/
def funcTemps (f : Cfg.Func) : List (Nat × Sty) := hashDedup (f.blocks.flatMap (blockTemps ·.2))

theorem mem_funcTemps_iff {f : Cfg.Func} {p : Nat × Sty} :
    p ∈ funcTemps f ↔ p ∈ f.blocks.flatMap (blockTemps ·.2) := by
  unfold funcTemps; exact mem_hashDedup

/-- The temporaries live at the start of the function's entry block, each
once, with their types: those some path from the entry reads before
writing (`Cfg.liveIn`, the solver's least solution, `Live.solve_least`). -/
def entryTemps (f : Cfg.Func) : List (Nat × Sty) :=
  (Cfg.dedup (Cfg.liveIn f f.entry)).map fun v => (v.2.idx, v.1)

/-- Set the register of every temporary live at the entry to zero: the
flat `Cfg` semantics starts an activation with every temporary zero
(`FTemps.zero`), an `Mx` activation's registers hold anything, and only
the live temporaries' initial values can be observed (the selection
proof's relation holds on the live temporaries, `Proof/Select/Live.lean`).
Zeroing no more than the least solution adds no second definition of a
`Cfg` temporary (SSA.md 5.4): in strict SSA, no temporary live at the
entry has a definition. (Machine SSA also needs per-function scratch
registers, which PR 7 adds: until then two tiles can define the same
scratch register.) -/
def zeroTemps (f : Cfg.Func) : List Mx.Instr :=
  (entryTemps f).map fun p => .mov (Mx.width p.2) (tempReg (⟨p.1⟩ : Temp p.2)) (.imm 0)

/-- Store each argument into its parameter slot. -/
def paramStores (f : Cfg.Func) : List Mx.Instr :=
  f.params.zipIdx.map fun p => .store (Mx.width p.1.2) { base := .slot p.1.1 } (.reg (paramReg p.2))

/-- The new entry block: zero the live temporaries' registers, store each
argument into its parameter slot, then jump to `Cfg`'s entry. -/
def entryBlock (f : Cfg.Func) : Mx.Block :=
  { params := [],
    body := zeroTemps f ++ paramStores f,
    term := .jmp { target := f.entry, args := [] } }

def selFunc (opt : List Rule) (f : Cfg.Func) : Mx.Func :=
  { name := f.name, sig := f.sig, slots := f.slots,
    params := f.params.zipIdx.map fun p => (Mx.width p.1.2, paramReg p.2),
    entry := entryLabel f,
    blocks := (entryLabel f, entryBlock f) :: f.blocks.map fun lb => (lb.1, selBlock opt lb.2) }

end Select

/-- Select one unit with optional rules `opt`. Total, and correct (for
any list of sound optional rules) only for a unit with both of
`Select.correct`'s premises on the CFG: `Cfg.Ok` (the CFG's own
well-formedness: every edge to a block of the function, with its arity,
the entry block, declared slots, parameters matching the signature) and
`ShapeExtra` (`Proof/Select/Ok.lean`: distinct block parameters and function names,
declared slots, and `FuncExtra`, which includes having no floating
operation, `funcFltFree`). `ShapeExtra` is no substitute for `Cfg.Ok`. In the compile
pipeline, linearisation gives `Cfg.Ok` (`Linearise.ok`), and the pipeline
refuses a unit without `ShapeExtra` (`checkLinearised`) before
selecting. Called directly on a unit without either, `selectWith` may give
wrong code: a jump to a missing label, or a placeholder for a node of a
refused signature (`Rules.Sigs.refused`: a floating operation, a call
returning a floating value, a floating return). -/
def selectWith (opt : List Rules.Rule) (u : Cfg.Unit) : Mx.Unit :=
  { target := u.target, globals := u.globals, decls := u.decls, funcs := u.funcs.map (Select.selFunc opt) }

/-- Select one unit: the baseline rules only (see `selectWith` for the
premises of its correctness). -/
def select (u : Cfg.Unit) : Mx.Unit := selectWith [] u

end VerifiedCC.Backend.X64
