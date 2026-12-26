/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Rules.Baseline
import VerifiedCC.Backend.X64.Rules.Opt
import VerifiedCC.IR.Cfg.Live
import VerifiedCCSpec.Compile.Error

/-!
# Instruction selection: `Cfg` to `Mx`, by proved rules

docs/design/COMPILER-ARCH.md, *Instruction selection*; docs/design/SSA.md,
section 6. A total function with no error type: every operation of
`Cfg` at every type is lowered by a rule (`Backend/X64/Rules.lean`), a
baseline rule of the table (`Rules.baselineFor`, by its signature) or a
fixed rule (`Rules.fixedFor`: calls, slot lifetimes, terminators,
volatile accesses), so
selection never depends on a side condition holding (PLAN.md). In
compare-and-branch mode (B3, docs/design/OPT.md section 3.3; on at every
level but `-O0`, `cmpBrFor`) a branch on a comparison tests the
comparison's condition itself (`Select.cmpBranchK`) instead of its fixed
rule's `setcc` and compare with 0.

**The tiler** is maximal munch over each expression tree (SSA.md 6.3):
at each expression root it visits (not a temporary, which `pick` gives
its baseline rule, nor a subterm a hole takes directly, `tileHoleR`) it
takes the optional rule of `opt` with the largest pattern among those
that match at the top and whose side condition accepts the match
(`candidates`, `munch`: the first of the largest), and otherwise the
baseline rule of the node's signature. It then
tiles the holes left to right from the scratch index (`tileHoles`: an
`?e` hole by the tiler, an `?r` hole by the tiler and `toReg`, an `?a`
hole as a memory operand: a symbol or slot address as its base
itself, any other pointer in a register; an `?x` or `?c` hole as
its register or immediate, with no code) and runs the rule's code on the
holes' operands from the scratch index after them. A match binds strict
subterms (`matchTop_size`), so the tiler is well-founded on the
expression's size, with no fuel. An instruction is tiled the same way
(no instruction pattern is a hole, so every match is at the top), with
its destination temporary's register as the rule's destination. `select` runs the
optional rules `Rules.opt` (`Backend/X64/Rules/Opt.lean`) before the
baseline.

**Registers.** Each temporary of `Cfg` becomes one virtual register
(`tempReg`, injective in the temporary's type and index), block
parameters become `Mx` block parameters, slots are kept. A tile's
intermediate values go to scratch registers (`tmpReg k`), numbered per
function: the scratch index is threaded through every tile of the
function, block by block in the function's order (`selBody`,
`selBlocks`), starting from 0. So a subexpression's tile never
overwrites a value an enclosing tile still needs, and no two tiles of a
function share a scratch register: each is defined once (machine SSA,
SSA.md 5.4 and S3). The function's arguments arrive in parameter registers
(`paramReg i`). The three families are disjoint (`id` modulo 3).

**Functions.** A new entry block (label one above every label of the
function) zeroes the register of every temporary live at the start of
the function's entry block but the temp entry parameter
(`Cfg.Func.resParam`, if the function has one) (`entryTemps`, the least
solution of `Cfg` liveness: the temporaries some path reads before
writing; the flat `Cfg` semantics' temporaries start at zero but for
the temp entry parameter, and a temporary not live there is written
before it is read on every path), moves the first argument's register
into the temp entry parameter's (`resMov`), stores each other argument
into its parameter slot (the flat `Cfg` semantics' entry: the
parameter slots hold the arguments after the temp entry parameter's)
and jumps to `Cfg`'s entry.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR

namespace Select

open Rules

/-- A function's variadic offsets, `gp_offset`, `fp_offset` and the
overflow offset past its named parameters (`Cfg.Func.va`, `none` for a
function that is not variadic): what `va_start`'s code stores
(`Rules.vaStartRule`). Selection threads the function's offsets through
its instructions. -/
abbrev VaOffs := Option (Nat × Nat × Nat)

/-- A function with no blocks and variadic offsets `va`: the context the
unit tests give selection of a single instruction or body. -/
def vaFn (va : VaOffs) : Cfg.Func :=
  { name := { name := "" }, sig := { params := [], ret := none }, slots := [], params := [], va := va, entry := 0,
    blocks := [] }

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

/-- The tile of a pure expression, with scratch registers from `k` (every
expression has a table signature: `sigOf_expr_table`). -/
def selExpr (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) : Tile :=
  match hs : sigOf e with
  | .table s =>
    let p := pick opt e s hs
    let (ih, os, k₁) := tileHolesR p.m.holes (fun b _ k => tileHoleR b (fun _ e' _ k => selExpr opt e' k) k) k
    let (ic, out, k₂) := p.rule.code p.m os .none k₁
    (ih ++ ic.map (·.val), out.toOpnd, k₂)
  | .fixed f => absurd hs (sigOf_expr_ne_fixed e f)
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

/-- A temporary's tile is its register, with no code. -/
theorem selExpr_temp (opt : List Rule) {t : Sty} (x : Temp t) (k : Nat) :
    selExpr opt (.temp x) k = ([], .reg (tempReg x), k) := by
  rw [selExpr_eq (hs := rfl)]
  rcases t with ⟨w, s⟩ | _ | f <;> (try cases w) <;> (try cases s) <;> (try cases f) <;> rfl

/-- The tile of a straight-line instruction by its rule: the holes from
scratch index `k`, then the rule's code with the instruction's
destination; and the next free scratch index. -/
def tileInstr (opt : List Rule) (i : IR.Instr) (k : Nat) : List Mx.Instr × Nat :=
  match hs : sigOf i with
  | .table s =>
    let p := ipick opt i s hs
    let (ih, os, k₁) := tileHoles (ET opt) p.m.holes k
    let c := p.rule.code p.m os (destOf i) k₁
    (ih ++ c.1.map (·.val), c.2.2)
  | .fixed _ => ([], k)

/-- The temporaries a terminator mentions, with their types. -/
def termTemps : Cfg.Term → List (Nat × Sty)
  | .jump e => e.args.flatMap (·.2.temps)
  | .branch c t f => c.temps ++ t.args.flatMap (·.2.temps) ++ f.args.flatMap (·.2.temps)
  | .ret none _ => []
  | .ret (some e) _ => e.2.temps
  | .trap => []

def instTemps : Cfg.Inst → List (Nat × Sty)
  | .op i => i.temps
  | .alloc _ | .free _ => []
  | .dynAlloc _ n dims => n.temps ++ dims.flatMap (·.temps)
  | .alloca x n => (x.idx, .ptr) :: n.temps

/-- The temporaries a block mentions: its parameters, its instructions'
and its terminator's. -/
def blockTemps (b : Cfg.Block) : List (Nat × Sty) :=
  b.params.map (fun p => (p.2.idx, p.1)) ++ b.body.flatMap instTemps ++ termTemps b.term

/-- The temporaries a function mentions, each once. -/
def funcTemps (f : Cfg.Func) : List (Nat × Sty) := (f.blocks.flatMap (blockTemps ·.2)).eraseDups

/-- An instruction that may mention a write-only temporary `p`
(`wonlyB`): a bitwise read-modify-write (`!armwSel op`) whose destination
is `p` and whose address and operand do not read it. -/
def wonlyAt (p : Nat × Sty) : Cfg.Inst → Bool
  | .op (.armw (t := t) op x a v ..) => !armwSel op && (x.idx, t) == p && !(a.temps ++ v.temps).contains p
  | _ => false

/-- `p` is write-only in `f`: no block lists it as a parameter, no
terminator mentions it, and every instruction that mentions it is a
bitwise read-modify-write whose destination it is and that does not read
it (`wonlyAt`). It holds vacuously of a pair no block mentions;
`selTemps` filters only the pairs in `funcTemps`, so it drops exactly
the mentioned pairs whose every mention is such a write. Their registers
need not hold their values. -/
def wonlyB (f : Cfg.Func) (p : Nat × Sty) : Bool :=
  f.blocks.all fun lb =>
    !(lb.2.params.map fun q => (q.2.idx, q.1)).contains p && !(termTemps lb.2.term).contains p &&
    lb.2.body.all fun i => !(instTemps i).contains p || wonlyAt p i

/-- The tile of an instruction from scratch index `k`, and the next free
index, in function `vf` (its variadic offsets `vf.va`): a call, a volatile
access, an atomic operation (`aload`, `astore`, `armw`, `afence`), a
varargs builtin or a bit-field access by its fixed rule (`va_start`'s
given `vf.va`), any other instruction by its rule. -/
def selInstr (opt : List Rule) (vf : Cfg.Func) : IR.Instr → Nat → List Mx.Instr × Nat
  | .call dst (.direct f) sig args, k => (fixedFor (.callDirect sig.ret)).lower (ET opt) (dst, f, args) k
  | .call dst (.indirect p) sig args, k => (fixedFor (.callInd sig.ret)).lower (ET opt) (dst, p, args) k
  | .vload (t := t) x p _ _, k => (fixedFor (.vload t)).lower (ET opt) (x, p) k
  | .vstore (t := t) p v _, k => (fixedFor (.vstore t)).lower (ET opt) (p, v) k
  | .vaStart p, k => (fixedFor .vaStart).lower (ET opt) (p, vf.va) k
  | .vaEnd _, k => (fixedFor .vaEnd).lower (ET opt) () k
  | .vaCopy d s, k => (fixedFor .vaCopy).lower (ET opt) (d, s) k
  | .vaArg (t := t) x p _, k => (fixedFor (.vaArg t)).lower (ET opt) (x, p) k
  | .bfload (w := w) (s := s) x p bf _, k => (fixedFor (.bfload w s)).lower (ET opt) (x, p, bf) k
  | .bfstore (w := w) (s := s) p v bf _ _, k => (fixedFor (.bfstore w s)).lower (ET opt) (p, v, bf) k
  | .aload (t := t) x p _ _ _, k => (fixedFor (.aload t)).lower (ET opt) (x, p) k
  | .astore (t := t) p v _ o, k => (fixedFor (.astore t)).lower (ET opt) (p, v, o) k
  | .armw (t := t) op x p v _ _ _, k => (fixedFor (.armw t)).lower (ET opt) (op, x, p, v, wonlyB vf (x.idx, t)) k
  | .afence o, k => (fixedFor .afence).lower (ET opt) o k
  | .asfence _, k => ([], k)
  | .ptrAddDyn .., k | .ptrDiffDyn .., k => (fixedFor .dyn).lower (ET opt) () k
  | i, k => tileInstr opt i k

/-- The tile of a block instruction: slot lifetimes by their fixed rules
(no code). -/
def selInst (opt : List Rule) (vf : Cfg.Func) : Cfg.Inst → Nat → List Mx.Instr × Nat
  | .op i, k => selInstr opt vf i k
  | .alloc ss, k => (fixedFor .alloc).lower (ET opt) ss k
  | .free ss, k => (fixedFor .free).lower (ET opt) ss k
  | .dynAlloc .., k | .alloca .., k => (fixedFor .dyn).lower (ET opt) () k

/-- The comparison an expression is at its root, if it is one (`Expr.cmp`):
its operands' width and signedness, its operator and its operands. -/
def condCmp : {t : Sty} → Expr t → Option ((w : Bits) × (s : Bool) × Cmp × Expr (.int w s) × Expr (.int w s))
  | _, .cmp (w := w) (s := s) op a b => some ⟨w, s, op, a, b⟩
  | _, _ => none

/-- **Compare-and-branch** (B3, docs/design/OPT.md section 3.3): a branch
on the comparison `a op b` of integers of width `w` and signedness `s`:
`a`'s code into a register and `b`'s as an operand (the baseline `cmp`
rule's holes, `?r` and `?e`), each edge's argument code, then
`br w (cmpCond s op)` on that register and operand. The outer
comparison's result is neither materialised (`setcc`) nor tested again
against 0. -/
def cmpBranchK (T : ETiler) {w : Bits} {s : Bool} (op : Cmp) (a b : Expr (.int w s)) (t f : Cfg.Edge) (k : Nat) :
    (List Mx.Instr × Mx.Term) × Nat :=
  let (ia, ra, k₁) := toReg (T _ a k)
  let (ib, ob, k₂) := T _ b k₁
  let (it, et, k₃) := selEdge T t k₂
  let (iF, ef, k₄) := selEdge T f k₃
  ((ia ++ ib ++ it ++ iF, .br w (cmpCond s op) ra ob et ef), k₄)

/-- A branch's code and terminator: with the compare-and-branch mode `cb`
on, a branch on a comparison by `cmpBranchK`; otherwise, and on any other
condition, by its fixed rule. -/
def branchK (opt : List Rule) (cb : Bool) {w : Bits} {s : Bool} (c : Expr (.int w s)) (t f : Cfg.Edge) (k : Nat) :
    (List Mx.Instr × Mx.Term) × Nat :=
  match cb, condCmp c with
  | true, some ⟨_, _, op, a, b⟩ => cmpBranchK (ET opt) op a b t f k
  | _, _ => (fixedFor (.branch w s)).lower (ET opt) (c, t, f) k

/-- The code before a terminator, and the terminator, by its fixed rule
(a branch by `branchK`, in compare-and-branch mode `cb`), from scratch
index `k`; and the next free index. -/
def selTermK (opt : List Rule) (cb : Bool) : Cfg.Term → Nat → (List Mx.Instr × Mx.Term) × Nat
  | .jump e, k => (fixedFor .jump).lower (ET opt) e k
  | .branch c t f, k => branchK opt cb c t f k
  | .ret none _, k => (fixedFor (.ret none)).lower (ET opt) () k
  | .ret (some ⟨t, e⟩) _, k => (fixedFor (.ret (some t))).lower (ET opt) e k
  | .trap, k => (fixedFor .trap).lower (ET opt) () k

/-- The code before a terminator, and the terminator. -/
def selTerm (opt : List Rule) (cb : Bool) (t : Cfg.Term) (k : Nat) : List Mx.Instr × Mx.Term := (selTermK opt cb t k).1

/-- A block body's tiles, the scratch index threaded through them. -/
def selBody (opt : List Rule) (vf : Cfg.Func) : List Cfg.Inst → Nat → List Mx.Instr × Nat
  | [], k => ([], k)
  | i :: is, k =>
    let (c, k₁) := selInst opt vf i k
    let (c', k₂) := selBody opt vf is k₁
    (c ++ c', k₂)

/-! ### Equations -/

theorem selInstr_direct (opt : List Rule) (vf : Cfg.Func) (dst : Option ATemp) (f : SymRef) (sig : Sig) (args : List AExpr)
    (k : Nat) :
    selInstr opt vf (.call dst (.direct f) sig args) k =
      ((selArgs (ET opt) args k).1 ++ [.call f (selArgs (ET opt) args k).2.1 (selDst sig.ret dst)],
        (selArgs (ET opt) args k).2.2) := rfl

theorem selInstr_indirect (opt : List Rule) (vf : Cfg.Func) (dst : Option ATemp) (p : Expr .ptr) (sig : Sig) (args : List AExpr)
    (k : Nat) :
    selInstr opt vf (.call dst (.indirect p) sig args) k =
      ((toReg (ET opt _ p k)).1 ++ (selArgs (ET opt) args (toReg (ET opt _ p k)).2.2).1 ++
        [.callInd (toReg (ET opt _ p k)).2.1 (selArgs (ET opt) args (toReg (ET opt _ p k)).2.2).2.1 (selDst sig.ret dst)],
        (selArgs (ET opt) args (toReg (ET opt _ p k)).2.2).2.2) := rfl

theorem selInstr_vload (opt : List Rule) (vf : Cfg.Func) {t : Sty} (x : Temp t) (p : Expr .ptr) (al : Nat) (q : LoadKind)
    (k : Nat) :
    selInstr opt vf (.vload x p al q) k =
      ((selAddr (ET opt) p k).1 ++ [.vload (Mx.width t) (tempReg x) (selAddr (ET opt) p k).2.1],
        (selAddr (ET opt) p k).2.2) := rfl

theorem selInstr_vstore (opt : List Rule) (vf : Cfg.Func) {t : Sty} (p : Expr .ptr) (v : Expr t) (al : Nat) (k : Nat) :
    selInstr opt vf (.vstore p v al) k =
      ((selAddr (ET opt) p k).1 ++ (ET opt t v (selAddr (ET opt) p k).2.2).1 ++
        [.vstore (Mx.width t) (selAddr (ET opt) p k).2.1 (ET opt t v (selAddr (ET opt) p k).2.2).2.1],
        (ET opt t v (selAddr (ET opt) p k).2.2).2.2) := rfl

theorem selTerm_jump (opt : List Rule) (cb : Bool) (e : Cfg.Edge) (k : Nat) :
    selTerm opt cb (.jump e) k = ((selEdge (ET opt) e k).1, .jmp (selEdge (ET opt) e k).2.1) := rfl

theorem selTerm_branch (opt : List Rule) (cb : Bool) {w : Bits} {s : Bool} (c : Expr (.int w s)) (t f : Cfg.Edge) (k : Nat)
    (h : cb = false ∨ condCmp c = none) :
    selTerm opt cb (.branch c t f) k =
      ((toReg (ET opt _ c k)).1 ++ (selEdge (ET opt) t (toReg (ET opt _ c k)).2.2).1 ++
          (selEdge (ET opt) f (selEdge (ET opt) t (toReg (ET opt _ c k)).2.2).2.2).1,
        .br w .ne (toReg (ET opt _ c k)).2.1 (.imm 0) (selEdge (ET opt) t (toReg (ET opt _ c k)).2.2).2.1
          (selEdge (ET opt) f (selEdge (ET opt) t (toReg (ET opt _ c k)).2.2).2.2).2.1) := by
  rcases h with rfl | h
  · rfl
  · simp only [selTerm, selTermK, branchK, h]; rfl

/-- A branch on a comparison in compare-and-branch mode (B3). -/
theorem selTerm_cmpBranch (opt : List Rule) {w : Bits} {s : Bool} (op : Cmp) (a b : Expr (.int w s)) (t f : Cfg.Edge)
    (k : Nat) :
    selTerm opt true (.branch (.cmp op a b) t f) k = (cmpBranchK (ET opt) op a b t f k).1 := rfl

/-- A comparison found by `condCmp` is the branch condition itself, at
the C `int` type. -/
theorem condCmp_some {w : Bits} {s : Bool} {c : Expr (.int w s)} {w' : Bits} {s' : Bool} {op : Cmp}
    {a b : Expr (.int w' s')} (h : condCmp c = some ⟨w', s', op, a, b⟩) :
    ∃ (hw : w = .b32) (hs : s = true), hw ▸ hs ▸ c = .cmp op a b := by
  match c, h with
  | .cmp op' a' b', h =>
    simp only [condCmp, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; simp only [heq_eq_eq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

/-- **A branch's two lowerings**: by its fixed rule, or, in
compare-and-branch mode on a comparison, by `cmpBranchK`. -/
theorem selTerm_branch_cases (opt : List Rule) (cb : Bool) {w : Bits} {s : Bool} (c : Expr (.int w s)) (t f : Cfg.Edge)
    (k : Nat) :
    (cb = false ∨ condCmp c = none) ∨
      ∃ (w' : Bits) (s' : Bool) (op : Cmp) (a b : Expr (.int w' s')), cb = true ∧
        condCmp c = some ⟨w', s', op, a, b⟩ ∧
        selTerm opt cb (.branch c t f) k = (cmpBranchK (ET opt) op a b t f k).1 := by
  cases cb with
  | false => exact .inl (.inl rfl)
  | true =>
    cases h : condCmp c with
    | none => exact .inl (.inr rfl)
    | some x =>
      obtain ⟨w', s', op, a, b⟩ := x
      refine .inr ⟨w', s', op, a, b, rfl, rfl, ?_⟩
      simp only [selTerm, selTermK, branchK, h]

theorem selTerm_retNone (opt : List Rule) (cb : Bool) (k : Nat) {first : List SlotId} :
    selTerm opt cb (.ret none first) k = ([], .ret none) := rfl

theorem selTerm_ret (opt : List Rule) (cb : Bool) {t : Sty} (e : Expr t) (k : Nat) {first : List SlotId} :
    selTerm opt cb (.ret (some ⟨t, e⟩) first) k =
      ((toReg (ET opt t e k)).1, .ret (some (Mx.width t, (toReg (ET opt t e k)).2.1))) := rfl

theorem selTerm_trap (opt : List Rule) (cb : Bool) (k : Nat) : selTerm opt cb .trap k = ([], .trap) := rfl

theorem selInst_alloc (opt : List Rule) (vf : Cfg.Func) (ss : List SlotId) (k : Nat) : selInst opt vf (.alloc ss) k = ([], k) := rfl

theorem selInst_free (opt : List Rule) (vf : Cfg.Func) (ss : List SlotId) (k : Nat) : selInst opt vf (.free ss) k = ([], k) := rfl

theorem selInst_op (opt : List Rule) (vf : Cfg.Func) (i : IR.Instr) (k : Nat) : selInst opt vf (.op i) k = selInstr opt vf i k := rfl

theorem selInstr_vaStart (opt : List Rule) (vf : Cfg.Func) (p : Expr .ptr) (k : Nat) :
    selInstr opt vf (.vaStart p) k =
      match vf.va with
      | some (gp, fp, o) =>
        ((selAddr (ET opt) p k).1 ++ vaStartCode (selAddr (ET opt) p k).2.1 gp fp o (selAddr (ET opt) p k).2.2,
          (selAddr (ET opt) p k).2.2 + 2)
      | none => ([], k) := by
  unfold selInstr; cases vf.va <;> rfl

theorem selInstr_vaEnd (opt : List Rule) (vf : Cfg.Func) (p : Expr .ptr) (k : Nat) :
    selInstr opt vf (.vaEnd p) k = ([], k) := rfl

theorem selInstr_vaCopy (opt : List Rule) (vf : Cfg.Func) (d s : Expr .ptr) (k : Nat) :
    selInstr opt vf (.vaCopy d s) k =
      ((selAddr (ET opt) d k).1 ++ (selAddr (ET opt) s (selAddr (ET opt) d k).2.2).1 ++
          vaCopyCode (selAddr (ET opt) d k).2.1 (selAddr (ET opt) s (selAddr (ET opt) d k).2.2).2.1
            (selAddr (ET opt) s (selAddr (ET opt) d k).2.2).2.2,
        (selAddr (ET opt) s (selAddr (ET opt) d k).2.2).2.2 + 3) := rfl

theorem selInstr_vaArg (opt : List Rule) (vf : Cfg.Func) {t : Sty} (x : Temp t) (p : Expr .ptr) (fn : Bool) (k : Nat) :
    selInstr opt vf (.vaArg x p fn) k =
      ((selAddr (ET opt) p k).1 ++ vaArgCode t (tempReg x) (selAddr (ET opt) p k).2.1 (selAddr (ET opt) p k).2.2,
        (selAddr (ET opt) p k).2.2 + 15) := rfl

theorem selInstr_bfload (opt : List Rule) (vf : Cfg.Func) {w : Bits} {s : Bool} (x : Temp (.int w s))
    (p : Expr .ptr) (bf : LeanCFrontend.Ast.BitFieldLayout) (sz : Nat) (k : Nat) :
    selInstr opt vf (.bfload x p bf sz) k =
      ((selAddr (ET opt) p k).1 ++ bfLoadCode bf (tempReg x)
          { (selAddr (ET opt) p k).2.1 with disp := (selAddr (ET opt) p k).2.1.disp + (C.bfCoverOff bf : Int) }
          (selAddr (ET opt) p k).2.2,
        (selAddr (ET opt) p k).2.2 + bfLoadScratch (C.bfCoverLen bf)) := rfl

theorem selInstr_bfstore (opt : List Rule) (vf : Cfg.Func) {w : Bits} {s : Bool} (p : Expr .ptr)
    (v : Expr (.int w s)) (bf : LeanCFrontend.Ast.BitFieldLayout) (sz : Nat) (ini : Bool) (k : Nat) :
    selInstr opt vf (.bfstore p v bf sz ini) k =
      ((selAddr (ET opt) p k).1 ++ (ET opt (.int w s) v (selAddr (ET opt) p k).2.2).1 ++
          bfStoreCode bf w s (ET opt (.int w s) v (selAddr (ET opt) p k).2.2).2.1
            { (selAddr (ET opt) p k).2.1 with disp := (selAddr (ET opt) p k).2.1.disp + (C.bfCoverOff bf : Int) }
            (ET opt (.int w s) v (selAddr (ET opt) p k).2.2).2.2,
        (ET opt (.int w s) v (selAddr (ET opt) p k).2.2).2.2 + bfStoreScratch (C.bfCoverLen bf)) := rfl

theorem selInstr_aload (opt : List Rule) (vf : Cfg.Func) {t : Sty} (x : Temp t) (p : Expr .ptr) (al : Nat)
    (o : LeanCFrontend.Ast.MemOrder) (kd : LoadKind) (k : Nat) :
    selInstr opt vf (.aload x p al o kd) k =
      ((selAddr (ET opt) p k).1 ++ [.aload (Mx.width t) (tempReg x) (selAddr (ET opt) p k).2.1],
        (selAddr (ET opt) p k).2.2) := rfl

theorem selInstr_astore (opt : List Rule) (vf : Cfg.Func) {t : Sty} (p : Expr .ptr) (v : Expr t) (al : Nat)
    (o : LeanCFrontend.Ast.MemOrder) (k : Nat) :
    selInstr opt vf (.astore p v al o) k =
      ((selAddr (ET opt) p k).1 ++ (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).1 ++
          [.astore (Mx.width t) o (selAddr (ET opt) p k).2.1 (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).2.1],
        (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).2.2) := rfl

theorem selInstr_armw (opt : List Rule) (vf : Cfg.Func) {t : Sty} (op : ARmwOp) (x : Temp t) (p : Expr .ptr) (v : Expr t)
    (al : Nat) (o : LeanCFrontend.Ast.MemOrder) (kd : LoadKind) (k : Nat) :
    selInstr opt vf (.armw op x p v al o kd) k =
      ((selAddr (ET opt) p k).1 ++ (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).1 ++
          [armwInstr (Mx.width t) (tempReg x) (selAddr (ET opt) p k).2.1
            (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).2.1 (wonlyB vf (x.idx, t)) op],
        (toReg (ET opt t v (selAddr (ET opt) p k).2.2)).2.2) := rfl

theorem selInstr_afence (opt : List Rule) (vf : Cfg.Func) (o : LeanCFrontend.Ast.MemOrder) (k : Nat) :
    selInstr opt vf (.afence o) k = (fenceCode o, k) := rfl

/-- A signal fence has no code (docs/design/ATOMICS.md, section 2). -/
theorem selInstr_asfence (opt : List Rule) (vf : Cfg.Func) (o : LeanCFrontend.Ast.MemOrder) (k : Nat) :
    selInstr opt vf (.asfence o) k = ([], k) := rfl

/-- Any instruction other than a call, a volatile access, a varargs
builtin, an atomic operation or a bit-field access is tiled by its rule. -/
theorem selInstr_tile (opt : List Rule) (vf : Cfg.Func) {i : IR.Instr} (hi : ∀ dst f sig args, i ≠ .call dst f sig args)
    (hv : Cfg.isVol i = false) (hva : i.isVa = false) (ha : i.isAtomic = false) (hbf : i.isBf = false)
    (k : Nat) : selInstr opt vf i k = tileInstr opt i k := by
  cases i with
  | call => exact absurd rfl (hi _ _ _ _)
  | vload | vstore => cases hv
  | vaStart | vaEnd | vaCopy | vaArg => cases hva
  | bfload | bfstore => cases hbf
  | aload | astore | armw | afence => cases ha
  | _ => rfl

theorem selBody_nil (opt : List Rule) (vf : Cfg.Func) (k : Nat) : selBody opt vf [] k = ([], k) := rfl

theorem selBody_cons (opt : List Rule) (vf : Cfg.Func) (i : Cfg.Inst) (is : List Cfg.Inst) (k : Nat) :
    selBody opt vf (i :: is) k =
      ((selInst opt vf i k).1 ++ (selBody opt vf is (selInst opt vf i k).2).1, (selBody opt vf is (selInst opt vf i k).2).2) := rfl

/-! ### Tail-recursive versions for the compiled code

`selBody` and `selBlocks` keep a native stack frame per instruction and
per block; the compiled code runs accumulator versions instead
(`@[csimp]`), so a long body or a function with many blocks does not
grow the native stack. A `@[csimp]` lemma applies only to the code
compiled after it, so each is registered before the first definition
that calls its function (`selBlock`, `selFunc`). -/

/-- `selBody` with an accumulator. -/
def selBodyTR (opt : List Rule) (vf : Cfg.Func) : List Cfg.Inst → Nat → Array Mx.Instr → List Mx.Instr × Nat
  | [], k, acc => (acc.toList, k)
  | i :: is, k, acc =>
    let r := selInst opt vf i k
    selBodyTR opt vf is r.2 (acc.appendList r.1)

theorem selBodyTR_eq (opt : List Rule) (vf : Cfg.Func) (is : List Cfg.Inst) (k : Nat) (acc : Array Mx.Instr) :
    selBodyTR opt vf is k acc = (acc.toList ++ (selBody opt vf is k).1, (selBody opt vf is k).2) := by
  induction is generalizing k acc with
  | nil => simp [selBodyTR, selBody]
  | cons i is ih => simp [selBodyTR, selBody_cons, ih]

/-- `selBodyTR` from an empty accumulator. -/
def selBodyImpl (opt : List Rule) (vf : Cfg.Func) (is : List Cfg.Inst) (k : Nat) : List Mx.Instr × Nat := selBodyTR opt vf is k #[]

/-- The compiled code runs `selBodyTR`. -/
@[csimp] theorem selBody_eq_selBodyImpl : @selBody = @selBodyImpl := by
  funext opt vf is k
  simp [selBodyImpl, selBodyTR_eq]

/-- A block's `Mx` block, its body and terminator tiled from scratch
index `k`, and the next free index. -/
def selBlock (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (b : Cfg.Block) (k : Nat) : Mx.Block × Nat :=
  let bk := selBody opt vf b.body k
  let tk := selTermK opt cb b.term bk.2
  ({ params := b.params.map (fun x => tempReg x.2), body := bk.1 ++ tk.1.1, term := tk.1.2 }, tk.2)

theorem selBlock_params (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (b : Cfg.Block) (k : Nat) :
    (selBlock opt cb vf b k).1.params = b.params.map (fun x => tempReg x.2) := rfl

theorem selBlock_body (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (b : Cfg.Block) (k : Nat) :
    (selBlock opt cb vf b k).1.body = (selBody opt vf b.body k).1 ++ (selTerm opt cb b.term (selBody opt vf b.body k).2).1 := rfl

theorem selBlock_term (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (b : Cfg.Block) (k : Nat) :
    (selBlock opt cb vf b k).1.term = (selTerm opt cb b.term (selBody opt vf b.body k).2).2 := rfl

/-- A function's blocks, in order, the scratch index threaded from one
block to the next: every tile of the function has its own scratch
registers (SSA.md 5.4, S3). -/
def selBlocks (opt : List Rule) (cb : Bool) (vf : Cfg.Func) : List (IR.Label × Cfg.Block) → Nat → List (IR.Label × Mx.Block)
  | [], _ => []
  | (l, b) :: bs, k =>
    let r := selBlock opt cb vf b k
    (l, r.1) :: selBlocks opt cb vf bs r.2

/-- The scratch index block `l` is tiled from in `selBlocks opt cb vf bs k`
(the first block of that label). -/
def blockK (opt : List Rule) (cb : Bool) (vf : Cfg.Func) : List (IR.Label × Cfg.Block) → Nat → IR.Label → Nat
  | [], k, _ => k
  | (l', b) :: bs, k, l => if l' == l then k else blockK opt cb vf bs (selBlock opt cb vf b k).2 l

theorem selBlocks_labels (opt : List Rule) (cb : Bool) (vf : Cfg.Func) : ∀ (bs : List (IR.Label × Cfg.Block)) (k : Nat),
    (selBlocks opt cb vf bs k).map (·.1) = bs.map (·.1)
  | [], _ => rfl
  | (l, b) :: bs, k => by simp only [selBlocks, List.map_cons, selBlocks_labels opt cb vf bs]

theorem mem_selBlocks (opt : List Rule) (cb : Bool) (vf : Cfg.Func) {l : IR.Label} {mb : Mx.Block} :
    ∀ {bs : List (IR.Label × Cfg.Block)} {k : Nat}, (l, mb) ∈ selBlocks opt cb vf bs k →
      ∃ b k', (l, b) ∈ bs ∧ mb = (selBlock opt cb vf b k').1
  | [], _, h => by cases h
  | (l', b) :: bs, k, h => by
    simp only [selBlocks, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨b, k, List.mem_cons_self, rfl⟩
    · obtain ⟨b', k', hb, rfl⟩ := mem_selBlocks opt cb vf h
      exact ⟨b', k', List.mem_cons_of_mem _ hb, rfl⟩

/-- `selBlocks` with an accumulator. -/
def selBlocksTR (opt : List Rule) (cb : Bool) (vf : Cfg.Func) :
    List (IR.Label × Cfg.Block) → Nat → Array (IR.Label × Mx.Block) → List (IR.Label × Mx.Block)
  | [], _, acc => acc.toList
  | (l, b) :: bs, k, acc =>
    let r := selBlock opt cb vf b k
    selBlocksTR opt cb vf bs r.2 (acc.push (l, r.1))

theorem selBlocksTR_eq (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (bs : List (IR.Label × Cfg.Block)) (k : Nat)
    (acc : Array (IR.Label × Mx.Block)) : selBlocksTR opt cb vf bs k acc = acc.toList ++ selBlocks opt cb vf bs k := by
  induction bs generalizing k acc with
  | nil => simp [selBlocksTR, selBlocks]
  | cons lb bs ih => obtain ⟨l, b⟩ := lb; simp [selBlocksTR, selBlocks, ih]

/-- `selBlocksTR` from an empty accumulator. -/
def selBlocksImpl (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (bs : List (IR.Label × Cfg.Block)) (k : Nat) : List (IR.Label × Mx.Block) :=
  selBlocksTR opt cb vf bs k #[]

/-- The compiled code runs `selBlocksTR`. -/
@[csimp] theorem selBlocks_eq_selBlocksImpl : @selBlocks = @selBlocksImpl := by
  funext opt cb vf bs k
  simp [selBlocksImpl, selBlocksTR_eq]

/-- The label of the new entry block: above every label of the function. -/
def entryLabel (f : Cfg.Func) : IR.Label := (f.blocks.map (·.1)).foldl max 0 + 1

/-- The typed temporaries whose registers selection keeps holding their
flat values: those the function's blocks mention (`funcTemps`) but the
write-only ones (`wonlyB`). -/
def selTemps (f : Cfg.Func) : List (Nat × Sty) := (funcTemps f).filter fun p => !wonlyB f p

/-- The temporaries live at the start of the function's entry block, each
once, with their types: those some path from the entry reads before
writing (`Cfg.liveIn`, the solver's least solution, `Live.solve_least`). -/
def entryTemps (f : Cfg.Func) : List (Nat × Sty) :=
  (Cfg.dedup (Cfg.liveIn f f.entry)).map fun v => (v.2.idx, v.1)

/-- Set the register of every temporary live at the entry, but the temp
entry parameter (`Cfg.Func.resParam`, set by `resMov`), to zero: the
flat `Cfg` semantics starts an activation with every other temporary zero
(`FTemps.start`), an `Mx` activation's registers hold anything, and only
the live temporaries' initial values can be observed (the selection
proof's relation holds on the live temporaries, `Proof/Select/Live.lean`).
Zeroing no more than the least solution adds no second definition of a
`Cfg` temporary (SSA.md 5.4): in strict SSA, no temporary live at the
entry has a definition. (Machine SSA also needs per-function scratch
registers, which PR 7a added: no two tiles of a function define the same
scratch register.) -/
def zeroTemps (f : Cfg.Func) : List Mx.Instr :=
  ((entryTemps f).filter fun p => decide (f.resParam ≠ some ⟨p.2, ⟨p.1⟩⟩)).map fun p =>
    .mov (Mx.width p.2) (tempReg (⟨p.1⟩ : Temp p.2)) (.imm 0)

/-- The parameter registers of parameters of types `ts`, numbered from `k`
(`paramReg`), at their types' widths. -/
def pparams (ts : List Sty) (k : Nat) : List (Bits × Mx.VReg) :=
  (ts.zipIdx k).map fun p => (Mx.width p.1, paramReg p.2)

theorem pparams_snd (ts : List Sty) (k : Nat) : (pparams ts k).map (·.2) = (List.range' k ts.length).map paramReg := by
  simp only [pparams, List.map_map]
  rw [show (Prod.snd ∘ fun (p : Sty × Nat) => (Mx.width p.1, paramReg p.2)) = paramReg ∘ Prod.snd from rfl,
    ← List.map_map, List.zipIdx_map_snd]

theorem pparams_fst (ts : List Sty) (k : Nat) : (pparams ts k).map (·.1) = ts.map Mx.width := by
  simp only [pparams, List.map_map]
  rw [show (Prod.fst ∘ fun (p : Sty × Nat) => (Mx.width p.1, paramReg p.2)) = Mx.width ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst]

/-- Move the first argument into the register of the temp entry parameter
(`Cfg.Func.resParam`, Quake Q5 PR R0), which register allocation then
places, and spills, as any other temporary's. -/
def resMov (f : Cfg.Func) : List Mx.Instr :=
  f.resParam.toList.map fun x => .mov (Mx.width x.1) (tempReg x.2) (.reg (paramReg 0))

/-- Store each slot parameter's argument into its parameter slot: the
arguments after the temp entry parameter's (`resTys`). -/
def paramStores (f : Cfg.Func) : List Mx.Instr :=
  (f.params.zipIdx (resTys f.resParam).length).map fun p =>
    .store (Mx.width p.1.2) { base := .slot p.1.1 } (.reg (paramReg p.2))

/-- The new entry block: zero the live temporaries' registers but the temp
entry parameter's, move the first argument into that one's, store each
other argument into its parameter slot, then jump to `Cfg`'s entry. -/
def entryBlock (f : Cfg.Func) : Mx.Block :=
  { params := [],
    body := zeroTemps f ++ resMov f ++ paramStores f,
    term := .jmp { target := f.entry, args := [] } }

/-! ### Positions (M11 D1b1)

The positions of the selected code (`Mx.Func.pos`, `IR/Pos.lean`): each
instruction of a `Cfg` instruction's tile has that instruction's
position, and the instructions and terminator of a terminator's tile the
terminator's. The tiles are those of `selBlocks`: the same rules, from
the same scratch index (`selPosBody_length`, `selPosBlocks_shape`). The new entry block (the
prologue: `zeroTemps`, which leaves out the temp entry parameter,
`resMov` and `paramStores`) has no position. -/

/-- The positions of `selBody opt vf is k`, from the positions `ps` of `is`. -/
def selPosBody (opt : List Rule) (vf : Cfg.Func) : List Cfg.Inst → List (Option LinePos) → Nat → List (Option LinePos) × Nat
  | [], _, k => ([], k)
  | i :: is, ps, k =>
    let r := selInst opt vf i k
    let t := selPosBody opt vf is ps.tail r.2
    (List.replicate r.1.length ps.head?.join ++ t.1, t.2)

theorem selPosBody_length (opt : List Rule) (vf : Cfg.Func) : ∀ (is : List Cfg.Inst) (ps : List (Option LinePos)) (k : Nat),
    (selPosBody opt vf is ps k).1.length = (selBody opt vf is k).1.length ∧ (selPosBody opt vf is ps k).2 = (selBody opt vf is k).2
  | [], _, _ => ⟨rfl, rfl⟩
  | i :: is, ps, k => by
    obtain ⟨h1, h2⟩ := selPosBody_length opt vf is ps.tail (selInst opt vf i k).2
    simp only [selPosBody, selBody_cons, List.length_append, List.length_replicate, h1, h2]
    all_goals constructor <;> first | rfl | trivial

/-- `selPosBody` with an accumulator (as `selBodyTR`). -/
def selPosBodyTR (opt : List Rule) (vf : Cfg.Func) :
    List Cfg.Inst → List (Option LinePos) → Nat → Array (Option LinePos) → List (Option LinePos) × Nat
  | [], _, k, acc => (acc.toList, k)
  | i :: is, ps, k, acc =>
    let r := selInst opt vf i k
    selPosBodyTR opt vf is ps.tail r.2 (acc ++ Array.replicate r.1.length ps.head?.join)

theorem selPosBodyTR_eq (opt : List Rule) (vf : Cfg.Func) (is : List Cfg.Inst) (ps : List (Option LinePos)) (k : Nat)
    (acc : Array (Option LinePos)) :
    selPosBodyTR opt vf is ps k acc = (acc.toList ++ (selPosBody opt vf is ps k).1, (selPosBody opt vf is ps k).2) := by
  induction is generalizing ps k acc with
  | nil => simp [selPosBodyTR, selPosBody]
  | cons i is ih => simp [selPosBodyTR, selPosBody, ih]

def selPosBodyImpl (opt : List Rule) (vf : Cfg.Func) (is : List Cfg.Inst) (ps : List (Option LinePos)) (k : Nat) :
    List (Option LinePos) × Nat := selPosBodyTR opt vf is ps k #[]

/-- The compiled code runs `selPosBodyTR`. -/
@[csimp] theorem selPosBody_eq_selPosBodyImpl : @selPosBody = @selPosBodyImpl := by
  funext opt vf is ps k
  simp [selPosBodyImpl, selPosBodyTR_eq]

/-- The positions of `selBlock opt cb vf b k`, from those of `b`'s body, `bp`,
and terminator, `tp`, with the next scratch index. -/
def selPosBlock (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (b : Cfg.Block) (bp : List (Option LinePos)) (tp : Option LinePos) (k : Nat) :
    BlockPos × Nat :=
  let bk := selPosBody opt vf b.body bp k
  let tk := selTermK opt cb b.term bk.2
  ({ body := bk.1 ++ List.replicate tk.1.1.length tp, term := tp }, tk.2)

theorem selPosBlock_length (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (b : Cfg.Block) (bp : List (Option LinePos)) (tp : Option LinePos)
    (k : Nat) : (selPosBlock opt cb vf b bp tp k).1.body.length = (selBlock opt cb vf b k).1.body.length ∧
      (selPosBlock opt cb vf b bp tp k).2 = (selBlock opt cb vf b k).2 := by
  obtain ⟨h1, h2⟩ := selPosBody_length opt vf b.body bp k
  simp only [selPosBlock, selBlock, List.length_append, List.length_replicate, h1, h2]
  all_goals constructor <;> first | rfl | trivial

/-- The positions of `selBlocks opt cb vf bs k`, from the table `t` of `bs`. -/
def selPosBlocks (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (t : PosIndex) : List (IR.Label × Cfg.Block) → Nat → PosTable
  | [], _ => []
  | (l, b) :: bs, k =>
    let r := selPosBlock opt cb vf b (t.bodyOf l b.body.length) (t.termOf l) k
    (l, r.1) :: selPosBlocks opt cb vf t bs r.2

/-- **The table has the selected blocks' shape**: one entry per block, in
order, with as many body positions as the block has instructions. -/
theorem selPosBlocks_shape (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (t : PosIndex) : ∀ (bs : List (IR.Label × Cfg.Block)) (k : Nat),
    (selPosBlocks opt cb vf t bs k).map (fun lb => (lb.1, lb.2.body.length)) =
      (selBlocks opt cb vf bs k).map (fun lb => (lb.1, lb.2.body.length))
  | [], _ => rfl
  | (l, b) :: bs, k => by
    obtain ⟨h1, h2⟩ := selPosBlock_length opt cb vf b (t.bodyOf l b.body.length) (t.termOf l) k
    simp only [selPosBlocks, selBlocks, List.map_cons, h1, h2, selPosBlocks_shape opt cb vf t bs]

/-- `selPosBlocks` with an accumulator (as `selBlocksTR`). -/
def selPosBlocksTR (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (t : PosIndex) :
    List (IR.Label × Cfg.Block) → Nat → Array (IR.Label × BlockPos) → PosTable
  | [], _, acc => acc.toList
  | (l, b) :: bs, k, acc =>
    let r := selPosBlock opt cb vf b (t.bodyOf l b.body.length) (t.termOf l) k
    selPosBlocksTR opt cb vf t bs r.2 (acc.push (l, r.1))

theorem selPosBlocksTR_eq (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (t : PosIndex) (bs : List (IR.Label × Cfg.Block)) (k : Nat)
    (acc : Array (IR.Label × BlockPos)) : selPosBlocksTR opt cb vf t bs k acc = acc.toList ++ selPosBlocks opt cb vf t bs k := by
  induction bs generalizing k acc with
  | nil => simp [selPosBlocksTR, selPosBlocks]
  | cons lb bs ih => obtain ⟨l, b⟩ := lb; simp [selPosBlocksTR, selPosBlocks, ih]

def selPosBlocksImpl (opt : List Rule) (cb : Bool) (vf : Cfg.Func) (t : PosIndex) (bs : List (IR.Label × Cfg.Block)) (k : Nat) : PosTable :=
  selPosBlocksTR opt cb vf t bs k #[]

/-- The compiled code runs `selPosBlocksTR`. -/
@[csimp] theorem selPosBlocks_eq_selPosBlocksImpl : @selPosBlocks = @selPosBlocksImpl := by
  funext opt cb vf t bs k
  simp [selPosBlocksImpl, selPosBlocksTR_eq]

def selFunc (opt : List Rule) (cb : Bool) (f : Cfg.Func) : Mx.Func :=
  { name := f.name, sig := f.sig, slots := f.slots, tables := f.tables,
    params := pparams f.paramTys 0,
    entry := entryLabel f,
    blocks := (entryLabel f, entryBlock f) :: selBlocks opt cb f f.blocks 0,
    pos := selPosBlocks opt cb f f.pos.index f.blocks 0, declPos := f.declPos, va := f.va, callsVa := f.callsVa }

end Select

/-- Select one unit with optional rules `opt`, in compare-and-branch mode
`cb` (`Select.branchK`). Total, and correct (for
any list of sound optional rules) only for a unit with both of
`Select.correct`'s premises on the CFG: `Cfg.Ok` (the CFG's own
well-formedness: every edge to a block of the function, with its arity,
the entry block, declared slots, parameters matching the signature) and
`ShapeExtra` (`Proof/Select/Ok.lean`: distinct block parameters and function names,
declared slots, and `FuncExtra`). `ShapeExtra` is no substitute for `Cfg.Ok`. In the compile
pipeline, linearisation gives `Cfg.Ok` (`Linearise.ok`), and the pipeline
refuses a unit without `ShapeExtra` (`checkLinearised`) before
selecting. Called directly on a unit without either, `selectWith` may give
wrong code: a jump to a missing label, for one. -/
def selectWith (opt : List Rules.Rule) (cb : Bool) (u : Cfg.Unit) : Mx.Unit :=
  { target := u.target, globals := u.globals, decls := u.decls, funcs := u.funcs.map (Select.selFunc opt cb),
    visAttrs := u.visAttrs }

/-- Select one unit: with the optional rules `Rules.opt`
(`Backend/X64/Rules/Opt.lean`) and compare-and-branch on, as every level
but `-O0` (see `selectWith` for the premises of its correctness). -/
def select (u : Cfg.Unit) : Mx.Unit := selectWith Rules.opt true u

/-- The optional rules a unit compiled with options `o` is selected
with: none at `O0` (docs/design/OPT.md, F3: `-O0` runs no optional
optimisation), `Rules.opt` at every other level. -/
def rulesFor (o : Compile.Opts) : List Rules.Rule :=
  if o.optLevel = .O0 then [] else Rules.opt

/-- The compare-and-branch mode a unit compiled with options `o` is
selected in (B3, `Select.branchK`): off at `O0` (docs/design/OPT.md, F3:
`-O0` runs no optional optimisation), on at every other level. -/
def cmpBrFor (o : Compile.Opts) : Bool := o.optLevel != .O0

/-- **The selector the pipeline runs** for a unit compiled with options
`o`: `selectWith (rulesFor o) (cmpBrFor o)`. -/
def selectFor (o : Compile.Opts) (u : Cfg.Unit) : Mx.Unit := selectWith (rulesFor o) (cmpBrFor o) u

end VerifiedCC.Backend.X64
