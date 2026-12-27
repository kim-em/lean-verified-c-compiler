/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Live
import VerifiedCC.Compile.Linearise
import VerifiedCC.Compile.Prune

/-!
# SSA construction

docs/design/SSA.md, section 3.1. `Compile.ssa` puts every function of a
`Cfg` unit in SSA form, except its floating temporaries (see below: a
floating temporary keeps all its definitions, so the result is in SSA
form only when each has at most one, dominating its uses). It is a total
function with no error branch:

1. **Liveness** of the temporaries (`Cfg.liveIn`, the shared solver).
2. **Joins.** If the entry block has a predecessor, a fresh entry block
   jumping to it is added first (`addEntry`), so that the entry has no
   predecessor and stays parameterless. A block is a *join* unless it
   has exactly one predecessor block whose renaming environment is
   known when it is reached: the blocks are visited from the blocks with
   a number of predecessors other than one (`order`, each single-
   predecessor block after its predecessor), so the only single-
   predecessor blocks that become joins lie on or below a cycle of
   single-predecessor blocks, which is unreachable. Every join other
   than the entry gets one new parameter for each temporary live at its
   start that is not one of its own parameters: the placement is maximal
   over the joins and pruned by liveness.
3. **Renaming.** Version `k` of a temporary `x` of type `t` and index `i`
   is the temporary of type `t` and index `i + N·k` (`ver`), `N` one more
   than the largest index of the function, its blocks' and its temp
   entry parameter's (`modulus`), so a version's original is its index
   modulo `N` and its type. Version 0 is `x` itself. For a non-floating
   temporary no definition site of the body assigns it: it is the
   indeterminate value, but for the temp entry parameter
   (`Func.resParam`), which the activation's start assigns the first
   argument (a definition at the entry). A non-floating temporary's
   parameters get odd versions and its definitions in the body even ones
   (`defK`), each from its own counter, so each of its definition sites
   has its own version. A floating temporary is not renamed: every site
   of it keeps version 0 (SSA.md 3.4). The
   environment at the start of a block (`Cert.env`) maps each temporary
   live there to its version: at a join, its parameter (new or
   original); at a single-predecessor block, the version its predecessor
   ends with (`envAfter`). The body and the terminator are rewritten
   through it (`rwBlock`), each definition updating it, and each edge
   passes, after the original arguments, the current version of each new
   parameter's temporary.
4. **Removal of trivial parameters** (Braun et al., section 3.1, on the
   finished graph): a new parameter for `x` of `c` whose incoming
   versions are, besides itself, exactly one other version `v` is
   replaced by `v` everywhere (`substAt`, `removeBlock`), until no parameter is
   trivial (`removeLoop`, on the number of new parameters).
5. **Output**: the renamed blocks with the new parameters, and the
   function's header unchanged.

**Floating temporaries are not renamed** (`Env.get` reads version 0 for
them, and no join gets a parameter for one). Selection refused a
floating block parameter or edge argument when construction was written;
it takes them since #692's S3a, and renaming floating temporaries is
left to a later change (docs/design/FLOATS.md, section 16, the S3a
note). Correctness (`Ssa.correct`) holds for any renaming, so this only
leaves those temporaries out of SSA form: the output is in SSA form
when they already are (`Proof.Ssa.construct_ssa`, premise `FloatSsa`).

A function that is not `Cfg.FuncOk`, has a repeated block parameter, or
whose entry still has a predecessor after `addEntry` is returned
unchanged; no unit the pipeline builds is one.

The correctness of the result is `Proof.Ssa.correct` (any consistent
certificate refines) with the consistency of the certificate the
construction computes (`Proof.Ssa.cert_consistent`).
-/

namespace VerifiedCC.Compile

namespace Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-! ### Renaming temporaries -/

/-- Rename every temporary `⟨t, x⟩` of an expression to the temporary of
type `t` and index `r ⟨t, x⟩`. -/
def renE (r : ATemp → Nat) : {t : Sty} → Expr t → Expr t
  | t, .temp x => .temp ⟨r ⟨t, x⟩⟩
  | _, .const v => .const v
  | _, .bin op a b => .bin op (renE r a) (renE r b)
  | _, .shift op a n => .shift op (renE r a) (renE r n)
  | _, .un op a => .un op (renE r a)
  | _, .cmp op a b => .cmp op (renE r a) (renE r b)
  | _, .lnot a => .lnot (renE r a)
  | _, .conv a => .conv (renE r a)
  | _, .sym g => .sym g
  | _, .slot s => .slot s
  | _, .null => .null
  | _, .fconst b => .fconst b
  | _, .fneg a => .fneg (renE r a)
  | _, .fcmp op a b => .fcmp op (renE r a) (renE r b)
  | _, .ftruth a => .ftruth (renE r a)
  | _, .itof a => .itof (renE r a)
  | _, .ftoi a => .ftoi (renE r a)

def renA (r : ATemp → Nat) (a : AExpr) : AExpr := ⟨a.1, renE r a.2⟩

def renCallee (r : ATemp → Nat) : Callee → Callee
  | .direct f => .direct f
  | .indirect p => .indirect (renE r p)

/-- A destination renamed by `d`. -/
def renT (d : ATemp → Nat) {t : Sty} (x : Temp t) : Temp t := ⟨d ⟨t, x⟩⟩

/-- Rename an instruction: its operands by `u`, its destination by `d`. -/
def renI (u d : ATemp → Nat) : Instr → Instr
  | .set x e => .set (renT d x) (renE u e)
  | .load x p al ch => .load (renT d x) (renE u p) al ch
  | .store p v al => .store (renE u p) (renE u v) al
  | .init p v al => .init (renE u p) (renE u v) al
  | .ptrAdd x p k sc wh => .ptrAdd (renT d x) (renE u p) (renE u k) sc wh
  | .ptrCmp x op p q => .ptrCmp (renT d x) op (renE u p) (renE u q)
  | .ptrDiff x p q sc => .ptrDiff (renT d x) (renE u p) (renE u q) sc
  | .ptrToInt x p => .ptrToInt (renT d x) (renE u p)
  | .intToPtr x e => .intToPtr (renT d x) (renE u e)
  | .ptrTruth x p => .ptrTruth (renT d x) (renE u p)
  | .copy dd s n pad => .copy (renE u dd) (renE u s) n pad
  | .vaCopy dd s => .vaCopy (renE u dd) (renE u s)
  | .call dst f sig args => .call (dst.map fun x => ⟨x.1, ⟨d x⟩⟩) (renCallee u f) sig (args.map (renA u))
  | .farith x op a b => .farith (renT d x) op (renE u a) (renE u b)
  | .fconv x a => .fconv (renT d x) (renE u a)
  | .vload x p al ch => .vload (renT d x) (renE u p) al ch
  | .vstore p v al => .vstore (renE u p) (renE u v) al
  | .ptrAddDyn x p k sub st => .ptrAddDyn (renT d x) (renE u p) (renE u k) sub (renE u st)
  | .ptrDiffDyn x p q st => .ptrDiffDyn (renT d x) (renE u p) (renE u q) (renE u st)
  | .aload x p al o k => .aload (renT d x) (renE u p) al o k
  | .astore p v al o => .astore (renE u p) (renE u v) al o
  | .armw op x p v al o k => .armw op (renT d x) (renE u p) (renE u v) al o k
  | .afence o => .afence o
  | .asfence o => .asfence o
  | .vaStart p => .vaStart (renE u p)
  | .vaEnd p => .vaEnd (renE u p)
  | .vaArg x p fn => .vaArg (renT d x) (renE u p) fn
  | .bfload x p bf sz => .bfload (renT d x) (renE u p) bf sz
  | .bfstore p v bf sz ini => .bfstore (renE u p) (renE u v) bf sz ini

/-! ### Versions and environments -/

/-- The index of version `k` of the temporary `x`, modulo `N`. -/
def ver (N : Nat) (x : ATemp) (k : Nat) : Nat := x.2.idx + N * k

/-- Version `k` of `x`, as a temporary. -/
def verT (N : Nat) (x : ATemp) (k : Nat) : ATemp := ⟨x.1, ⟨ver N x k⟩⟩

/-- A renaming environment: the current version of each temporary. -/
abbrev Env := Std.HashMap ATemp Nat

/-- The current version of `x`: version 0 if `σ` has none, and always
for a floating temporary (see the module documentation). -/
def Env.get (σ : Env) (x : ATemp) : Nat := if x.1.isFlt then 0 else σ.getD x 0

/-- The version a definition at body position `n` gives (even, so no
parameter has it). -/
def defK (n : Nat) : Nat := 2 * n + 2

/-- The renaming of operands through `σ`. -/
def uRen (N : Nat) (σ : Env) : ATemp → Nat := fun x => ver N x (σ.get x)

/-- The environment after an instruction at position `n`. -/
def updEnv (σ : Env) (n : Nat) : Inst → Env
  | .op i => match instrDef i with
    | some x => σ.insert x (defK n)
    | none => σ
  | .alloc _ | .free _ | .dynAlloc .. | .endFull => σ
  | .alloca x _ => σ.insert ⟨_, x⟩ (defK n)
  | .callMem dst .. => σ.insert ⟨_, dst⟩ (defK n)

/-- The renaming of the destination of the instruction at position `n`:
its new version, `defK n`, or 0 for a floating temporary (`Env.get`). -/
def dRen (N : Nat) (n : Nat) : ATemp → Nat := fun x => ver N x (if x.1.isFlt then 0 else defK n)

/-- An instruction at position `n`, rewritten from `σ`: its operands
read their current versions, its destination is its new version. (The
destination's version is computed directly, not read back from the
updated environment, so that `σ` is not copied.) -/
def rwInst (N : Nat) (σ : Env) (n : Nat) : Inst → Inst
  | .op i => .op (renI (uRen N σ) (dRen N n) i)
  | .alloc ss => .alloc ss
  | .free ss => .free ss
  | .dynAlloc s e dims => .dynAlloc s (renE (uRen N σ) e) (dims.map (renE (uRen N σ)))
  | .alloca x e => .alloca (renT (dRen N n) x) (renE (uRen N σ) e)
  | .callMem dst f sig sz al args =>
    .callMem (renT (dRen N n) dst) (renCallee (uRen N σ) f) sig sz al (args.map (renA (uRen N σ)))
  | .endFull => .endFull

/-- `renI` reads its destination renaming only at the destination. -/
theorem renI_congr_d (u : ATemp → Nat) {d d' : ATemp → Nat} :
    ∀ (i : Instr), (∀ x, instrDef i = some x → d x = d' x) → renI u d i = renI u d' i := by
  intro i h
  cases i <;> simp only [renI, renT, instrDef] at h ⊢ <;>
    first
    | (congr 2; exact h _ rfl)
    | (congr 1; exact h _ rfl)
    | rfl
    | skip
  case call dst f sig args =>
    cases dst with
    | none => rfl
    | some x => simp only [Option.map_some, h x rfl]

/-- The destination renaming is the operand renaming after the
instruction. -/
theorem dRen_eq (N : Nat) (σ : Env) (n : Nat) (i : Instr) :
    renI (uRen N σ) (dRen N n) i = renI (uRen N σ) (uRen N (updEnv σ n (.op i))) i := by
  apply renI_congr_d
  intro x hx
  simp only [dRen, uRen, updEnv, hx, Env.get]
  split <;> simp

/-- `dRen_eq` for a call's destination. -/
theorem dRen_call (N : Nat) (σ : Env) (n : Nat) (dst : Option ATemp) (f : Callee) (sig : Sig)
    (args : List AExpr) :
    dst.map (fun x => (⟨x.1, ⟨dRen N n x⟩⟩ : ATemp)) =
      dst.map (fun x => ⟨x.1, ⟨uRen N (updEnv σ n (.op (.call dst f sig args))) x⟩⟩) := by
  have := dRen_eq N σ n (.call dst f sig args)
  simp only [renI, Instr.call.injEq] at this
  exact this.1

/-- A body from position `n`, rewritten from `σ`, and the environment at
its end. -/
def rwBody (N : Nat) : Env → Nat → List Inst → List Inst
  | _, _, [] => []
  | σ, n, i :: is => rwInst N σ n i :: rwBody N (updEnv σ n i) (n + 1) is

/-- `rwBody` with an accumulator: tail recursive, so a long block does not
grow the native stack. -/
def rwBodyTR (N : Nat) : Env → Nat → List Inst → Array Inst → List Inst
  | _, _, [], acc => acc.toList
  | σ, n, i :: is, acc =>
    -- The instruction is rewritten before `σ` is updated, so that the
    -- update owns `σ` and is in place, not a copy.
    let acc := acc.push (rwInst N σ n i)
    rwBodyTR N (updEnv σ n i) (n + 1) is acc

theorem rwBodyTR_eq (N : Nat) (σ : Env) (n : Nat) (is : List Inst) (acc : Array Inst) :
    rwBodyTR N σ n is acc = acc.toList ++ rwBody N σ n is := by
  induction is generalizing σ n acc with
  | nil => simp [rwBodyTR, rwBody]
  | cons i is ih => simp [rwBodyTR, rwBody, ih]

/-- `rwBodyTR` from an empty accumulator. -/
def rwBodyImpl (N : Nat) (σ : Env) (n : Nat) (is : List Inst) : List Inst :=
  rwBodyTR N σ n is #[]

/-- The compiled code runs `rwBodyTR`. -/
@[csimp] theorem rwBody_eq_rwBodyImpl : @rwBody = @rwBodyImpl := by
  funext N σ n is
  simp [rwBodyImpl, rwBodyTR_eq]

/-- The environment at the end of a body from position `n`, from `σ`. -/
def envAfter : Env → Nat → List Inst → Env
  | σ, _, [] => σ
  | σ, n, i :: is => envAfter (updEnv σ n i) (n + 1) is

/-- An edge rewritten from `σ`: the original arguments, then the current
version of each new parameter's temporary. -/
def rwEdge (N : Nat) (phi : Label → List ATemp) (σ : Env) (e : Edge) : Edge :=
  { target := e.target,
    args := e.args.map (renA (uRen N σ)) ++ (phi e.target).map fun x => ⟨x.1, .temp ⟨ver N x (σ.get x)⟩⟩ }

def rwTerm (N : Nat) (phi : Label → List ATemp) (σ : Env) : Term → Term
  | .jump e => .jump (rwEdge N phi σ e)
  | .branch c t f => .branch (renE (uRen N σ) c) (rwEdge N phi σ t) (rwEdge N phi σ f)
  | .ret v first => .ret (v.map (renA (uRen N σ))) first
  | .trap => .trap

/-! ### Certificates -/

/-- The construction's certificate (SSA.md 3.3): the modulus, the
environment at the start of each block, its new parameters (the
temporaries they stand for) and the position its body's definitions
count from. -/
structure Cert where
  N : Nat
  kIn : Std.HashMap Label Env
  phi : Std.HashMap Label (List ATemp)
  base : Std.HashMap Label Nat

def Cert.env (c : Cert) (l : Label) : Env := c.kIn.getD l {}
def Cert.phiOf (c : Cert) (l : Label) : List ATemp := c.phi.getD l []
def Cert.baseOf (c : Cert) (l : Label) : Nat := c.base.getD l 0

/-- Block `l` rewritten by the certificate: its parameters, original and
new, at their versions; its body and terminator rewritten. -/
def rwBlock (c : Cert) (l : Label) (b : Block) : Block :=
  { params := (b.params ++ c.phiOf l).map fun x => verT c.N x ((c.env l).get x),
    body := rwBody c.N (c.env l) (c.baseOf l) b.body,
    term := rwTerm c.N c.phiOf (envAfter (c.env l) (c.baseOf l) b.body) b.term }

def rwBlocks (c : Cert) (bs : List (Label × Block)) : List (Label × Block) :=
  bs.map fun lb => (lb.1, rwBlock c lb.1 lb.2)

/-! ### The entry block -/

/-- One more than the largest index of a temporary of `f`: of its blocks
(`Func.vars`) and of its temp entry parameter (`Func.resParam`), which
the body may not mention, so that no renamed definition lands on the
entry temporary's index. -/
def modulus (f : Func) : Nat :=
  f.vars.foldl (fun n x => max n (x.2.idx + 1)) (max 1 (f.resParam.elim 0 fun x => x.2.idx + 1))

def maxLabel (f : Func) : Label := (f.blocks.map (·.1)).foldl max 0

/-- A fresh entry block, without parameters, jumping to the entry. -/
def addEntry (f : Func) : Func :=
  { f with entry := maxLabel f + 1,
           blocks := f.blocks ++ [(maxLabel f + 1, { params := [], body := [], term := .jump ⟨f.entry, []⟩ })] }

/-- Block `l` has a predecessor. -/
def hasPred (f : Func) (l : Label) : Bool := f.blocks.any fun lb => lb.2.term.edges.any (·.target == l)

/-- The function construction renames: `f`, with a fresh entry if its
entry has a predecessor. -/
def pre (f : Func) : Func := if hasPred f f.entry then addEntry f else f

/-- What construction needs of its input: a well-formed function with
distinct block parameters, whose entry (after `pre`) has no
predecessor. -/
def ok (f : Func) : Bool :=
  checkFunc f && f.blocks.all (fun lb => nodupB {} lb.2.params) && !hasPred (pre f) (pre f).entry

/-! ### Joins and the visiting order -/

/-- Distinct labels, in order of first occurrence. -/
def dedupL (ls : List Label) : List Label :=
  (ls.foldl (fun (p : List Label × Std.HashSet Label) l =>
    if p.2.contains l then p else (l :: p.1, p.2.insert l)) ([], {})).1.reverse

/-- The predecessor blocks of each block, each once. -/
def predsOf (f : Func) : Std.HashMap Label (List Label) :=
  f.preds.map fun _ ps => dedupL ps

/-- The walk that gives the visiting order: a block is visited once; a
visited block's successors that are candidates (single-predecessor
blocks other than the entry) are visited after it. Terminates because
each visit marks one more of the function's labels, and every other
step shortens the stack. -/
def orderGo (all : Std.HashSet Label) (labels : List Label) (hall : ∀ l, all.contains l = true → l ∈ labels)
    (succ : Label → List Label) (cand : Label → Bool)
    (vis : Std.HashSet Label) (st : List Label) (acc : List Label) : List Label × Std.HashSet Label :=
  match st with
  | [] => (acc, vis)
  | l :: st =>
    if _h : all.contains l = true ∧ vis.contains l = false then
      orderGo all labels hall succ cand (vis.insert l) ((succ l).filter cand ++ st) (l :: acc)
    else orderGo all labels hall succ cand vis st acc
termination_by ((labels.filter fun x => !vis.contains x).length, st.length)
decreasing_by
  · refine Prod.Lex.left _ _ (Live.length_filter_lt_of (fun x _ hx => ?_) (hall l _h.1) ?_ ?_)
    · simp only [Std.HashSet.contains_insert, Bool.not_or, Bool.and_eq_true] at hx
      exact hx.2
    · simpa using _h.2
    · simp [Std.HashSet.contains_insert]
  · exact Prod.Lex.right _ (by simp)

/-- The visiting order: from the entry and every block with a number of
predecessors other than one, each single-predecessor block after its
predecessor; then every block in storage order (visiting skips those
already visited, so this reaches those on or below cycles of
single-predecessor blocks). -/
def order (f : Func) (pm : Std.HashMap Label (List Label)) : List Label :=
  let labels := f.blocks.map (·.1)
  let all := Std.HashSet.ofList labels
  -- A match, not `length`: a join's predecessor list is not walked once
  -- per incoming edge.
  let cand := fun l => l != f.entry && (match pm.getD l [] with | [_] => true | _ => false)
  let roots := labels.filter fun l => !cand l
  let ix := f.index
  let succ := fun l => (((ix[l]?).map fun b => b.term.edges.map (·.target)).getD [])
  let r := orderGo all labels (fun l h => by simpa [all, Std.HashSet.contains_ofList] using h) succ cand {} roots []
  r.1.reverse ++ labels

/-! ### The certificate -/

/-- `x` gets the next parameter version (odd). -/
def addParam (p : Env × Nat) (x : ATemp) : Env × Nat := (p.1.insert x (2 * p.2 + 1), p.2 + 1)

/-- The state of the environment computation: the environments so far,
the new parameters, and the parameter counter. -/
structure St where
  kIn : Std.HashMap Label Env
  phi : Std.HashMap Label (List ATemp)
  ctr : Nat

/-- The environment of block `l` when it is visited (the inputs: the
function `f`, its block index `ix`, its liveness `live`, its predecessor
blocks `pm`, the definitions of each body `ld`). -/
def visit (f : Func) (ix : Std.HashMap Label Block) (live : Label → List ATemp)
    (pm : Std.HashMap Label (List Label)) (ld : Std.HashMap Label Env) (s : St) (l : Label) : St :=
  if s.kIn.contains l then s else
  match ix[l]? with
  | none => s
  | some b =>
    -- The block's parameters as a hash set: tested once per live
    -- temporary, so a wide join is not quadratic.
    let bp : Std.HashSet ATemp := .ofList b.params
    let ps := pm.getD l []
    match ps with
    | [p] =>
      if l != f.entry && s.kIn.contains p then
        -- A single predecessor whose environment is known: the versions it ends with.
        let σp := s.kIn.getD p {}
        let ldp := ld.getD p {}
        let σ₀ : Env := (live l).foldl (fun σ x => if bp.contains x then σ else
          σ.insert x (((ldp[x]?).getD (σp.get x)))) {}
        let r := b.params.foldl addParam (σ₀, s.ctr)
        { kIn := s.kIn.insert l r.1, phi := s.phi.insert l [], ctr := r.2 }
      else
        let np := if l == f.entry then [] else dedup ((live l).filter fun x => !bp.contains x && !x.1.isFlt)
        let r := (b.params ++ np).foldl addParam ({}, s.ctr)
        { kIn := s.kIn.insert l r.1, phi := s.phi.insert l np, ctr := r.2 }
    | _ =>
      let np := if l == f.entry then [] else dedup ((live l).filter fun x => !bp.contains x && !x.1.isFlt)
      let r := (b.params ++ np).foldl addParam ({}, s.ctr)
      { kIn := s.kIn.insert l r.1, phi := s.phi.insert l np, ctr := r.2 }

/-- The position each block's body counts from: the instructions of the
blocks before it. -/
def bases (bs : List (Label × Block)) : Std.HashMap Label Nat :=
  (bs.foldl (fun (p : Std.HashMap Label Nat × Nat) lb => (p.1.insert lb.1 p.2, p.2 + lb.2.body.length)) ({}, 0)).1

/-- The versions each body's definitions leave, from positions `bs`. -/
def defsOf (f : Func) (bs : Std.HashMap Label Nat) : Std.HashMap Label Env :=
  f.index.map fun l b => envAfter {} (bs.getD l 0) b.body

/-- The certificate of steps 2 and 3. -/
def initCert (f : Func) (live : Label → List ATemp) (pm : Std.HashMap Label (List Label)) : Cert :=
  let ix := f.index
  let bs := bases f.blocks
  let ld := defsOf f bs
  let s := (order f pm).foldl (visit f ix live pm ld) ⟨{}, {}, 0⟩
  { N := modulus f, kIn := s.kIn, phi := s.phi, base := bs }

/-! ### Removal of trivial parameters -/

/-- The replacement of a parameter of version `kp` whose incoming versions
are `ws`: the one version other than `kp` among them, if there is exactly
one. -/
def trivialVal (kp : Nat) (ws : List Nat) : Option Nat :=
  match ws.filter (· != kp) with
  | [] => none
  | v :: rest => if rest.all (· == v) then some v else none

/-- The version block `l` ends with for a non-floating `x`, under the
certificate `c` (`ld` the definitions of each body). For a floating `x`
it is not: `defsOf` records a definition's `defK`, but the rewrite keeps
a floating temporary at version 0 (`dRen`); `tryRemove`, its only
caller, tests that `x` is not floating first. -/
def kOutFast (c : Cert) (ld : Std.HashMap Label Env) (l : Label) (x : ATemp) : Nat :=
  ((ld.getD l {})[x]?).getD ((c.env l).get x)

/-- For a temporary and a version, the blocks whose environment may give
the temporary that version (a superset: an entry is never removed). The
removal of a parameter rewrites only the environments its version's entry
names. -/
abbrev Occ := Std.HashMap (ATemp × Nat) (List Label)

/-- The blocks of each temporary's each version, from the environments. -/
def occOf (kIn : Std.HashMap Label Env) : Occ :=
  kIn.toList.foldl (fun o qσ => qσ.2.toList.foldl (fun o yk => o.insert yk (qσ.1 :: o.getD yk [])) o) {}

/-- The substitution of `v` for version `kp` of `x`, on one environment. -/
abbrev subE (x : ATemp) (kp v : Nat) (σ : Env) : Env := if σ.get x = kp then σ.insert x v else σ

/-- Replace version `kp` of `x` by `v` in every environment (those `occ`
names for it), and move their entries in `occ` from `kp` to `v`. The
certificate's fields are taken apart first, so that the environments are
updated in place. -/
def substAt (c : Cert) (occ : Occ) (x : ATemp) (kp v : Nat) : Cert × Occ :=
  let N := c.N
  let base := c.base
  let phi := c.phi
  let kIn := c.kIn
  let qs := occ.getD (x, kp) []
  -- Read before `occ` is changed, so that the changes are in place; the
  -- list of `kp` is dropped, as no environment gives `x` that version
  -- any more.
  let moved := qs ++ occ.getD (x, v) []
  ({ N, base, phi, kIn := qs.foldl (fun m q => m.modify q (subE x kp v)) kIn },
   (occ.erase (x, kp)).insert (x, v) moved)

/-- Set the new parameters of `l` to `ps` (in place, as `substAt`). -/
def setPhi (c : Cert) (l : Label) (ps : List ATemp) : Cert :=
  let N := c.N
  let base := c.base
  let phi := c.phi
  let kIn := c.kIn
  { N, base, kIn, phi := phi.insert l ps }

/-- Try to remove the new parameter for `x` of `l`: substitute its one
other incoming version, if it is trivial, and say whether it was.
`removeBlock` passes only the temporaries of new parameters of `l`, each
once, and drops the removed ones from `l`'s list afterwards; the test
that `x` is not floating is what the proof needs of it. -/
def tryRemove (pm : Std.HashMap Label (List Label)) (ld : Std.HashMap Label Env) (p : Cert × Occ) (l : Label)
    (x : ATemp) : (Cert × Occ) × Bool :=
  let kp := (p.1.env l).get x
  if kp % 2 = 1 ∧ x.1.isFlt = false then
    match trivialVal kp ((pm.getD l []).map fun q => kOutFast p.1 ld q x) with
    | some v => (substAt p.1 p.2 x kp v, true)
    | none => (p, false)
  else (p, false)

/-- Every new parameter of `l`, in order; those removed are then dropped
from its list in one pass (a removal does not search the list). -/
def removeBlock (pm : Std.HashMap Label (List Label)) (ld : Std.HashMap Label Env) (p : Cert × Occ)
    (l : Label) : Cert × Occ :=
  let xs := p.1.phiOf l
  let r := xs.foldl (fun (s : (Cert × Occ) × Std.HashSet ATemp) x =>
    let t := tryRemove pm ld s.1 l x
    (t.1, if t.2 then s.2.insert x else s.2)) (p, {})
  (setPhi r.1.1 l (xs.filter fun y => !r.2.contains y), r.1.2)

/-- One pass over every new parameter. -/
def removePass (labels : List Label) (pm : Std.HashMap Label (List Label)) (ld : Std.HashMap Label Env)
    (p : Cert × Occ) : Cert × Occ :=
  labels.foldl (removeBlock pm ld) p

/-- The number of new parameters. -/
def Cert.size (c : Cert) (labels : List Label) : Nat := (labels.map fun l => (c.phiOf l).length).sum

/-- Passes until one removes nothing. (The size is taken before the pass,
so that the pass owns the certificate.) -/
def removeLoop (labels : List Label) (pm : Std.HashMap Label (List Label)) (ld : Std.HashMap Label Env)
    (p : Cert × Occ) : Cert × Occ :=
  let n := p.1.size labels
  let p' := removePass labels pm ld p
  if _h : p'.1.size labels < n then removeLoop labels pm ld p' else p'
termination_by p.1.size labels
decreasing_by exact _h

/-- **The certificate** of `f₀` (a function construction renames). -/
def cert (f : Func) : Cert :=
  -- Solved once: each `liveIn f l` would run the solver again.
  let sol := liveSol f
  let live := fun l => sol.get l
  let pm := predsOf f
  let c := initCert f live pm
  let ld := defsOf f c.base
  -- In reverse postorder, a join's incoming versions are settled before
  -- it is visited, except along back edges, so an acyclic function's
  -- removals take one pass.
  (removeLoop (blockOrder f f.index (index_mem f)).reverse pm ld (c, occOf c.kIn)).1

/-! ### Construction -/

/-- The entry and the blocks of the constructed function. -/
def body (f : Func) : Label × List (Label × Block) :=
  if ok f then ((pre f).entry, rwBlocks (cert (pre f)) (pre f).blocks) else (f.entry, f.blocks)

/-- **SSA construction of a function**: its header unchanged. -/
def func (f : Func) : Func := { f with entry := (body f).1, blocks := (body f).2 }

end Ssa

/-- **SSA construction of a unit** (docs/design/SSA.md, 3.1). -/
def ssa (g : IR.Cfg.Unit) : IR.Cfg.Unit := { g with funcs := g.funcs.map Ssa.func }

/-- **SSA construction of the functions `q` selects**, the others left
as they are: what a pass whose rewriting breaks SSA form applies to the
functions it rewrote (docs/design/SSA.md, 3.6). -/
def ssaSel (q : IR.Cfg.Func → Bool) (g : IR.Cfg.Unit) : IR.Cfg.Unit :=
  { g with funcs := g.funcs.map fun f => if q f then Ssa.func f else f }

/-- A function through the middle end: linearised, pruned
(`Cfg.pruneFunc`), then in SSA form. -/
def middleFunc (f : IR.Lc.Func) : IR.Cfg.Func := Ssa.func (IR.Cfg.pruneFunc (lineariseFunc f))

/-- **The middle end**: linearisation, the prune (docs/design/VLA.md
section 4.3), then SSA construction. -/
def middle (lc : IR.Lc.Unit) : IR.Cfg.Unit := ssa (IR.Cfg.prune (linearise lc))

/-- The prune of a unit is the unit with each function pruned, and the
prune's import witnesses. -/
theorem prune_unit (g : IR.Cfg.Unit) :
    IR.Cfg.prune g = { g with funcs := g.funcs.map IR.Cfg.pruneFunc, imports := (IR.Cfg.prune g).imports } := by
  by_cases h : g.funcs.any IR.Cfg.Func.hasDyn = true
  · simp only [IR.Cfg.prune, h, ↓reduceIte]
  · have hs : g.funcs.map IR.Cfg.pruneFunc = g.funcs := by
      conv => rhs; rw [← List.map_id g.funcs]
      refine List.map_congr_left fun f hf => ?_
      have : f.hasDyn = false := by
        simpa using fun h' => h (List.any_eq_true.2 ⟨f, hf, h'⟩)
      simp [IR.Cfg.pruneFunc, this]
    simp only [IR.Cfg.prune, h, Bool.false_eq_true, ↓reduceIte, hs]

theorem middle_eq (lc : IR.Lc.Unit) :
    middle lc =
      ({ target := lc.target, syms := lc.syms, strs := lc.strs, globals := lc.globals, decls := lc.decls, funcs := lc.funcs.map middleFunc,
          visAttrs := lc.visAttrs, imports := (IR.Cfg.prune (linearise lc)).imports } :
        IR.Cfg.Unit) := by
  unfold middle
  rw [prune_unit]
  simp [ssa, linearise, middleFunc, List.map_map, Function.comp_def]

theorem mem_middle_funcs {lc : IR.Lc.Unit} {F : IR.Cfg.Func} :
    F ∈ (middle lc).funcs ↔ ∃ fn ∈ lc.funcs, middleFunc fn = F := by
  rw [middle_eq]; exact List.mem_map

theorem mem_middle_of {lc : IR.Lc.Unit} {fn : IR.Lc.Func} (h : fn ∈ lc.funcs) : middleFunc fn ∈ (middle lc).funcs :=
  mem_middle_funcs.2 ⟨fn, h, rfl⟩

@[simp] theorem middle_syms (lc : IR.Lc.Unit) : (middle lc).syms = (linearise lc).syms := by
  rw [middle_eq]; rfl
@[simp] theorem middle_strs (lc : IR.Lc.Unit) : (middle lc).strs = (linearise lc).strs := by
  rw [middle_eq]; rfl

theorem syms_middle (lcs : List IR.Lc.Unit) : IR.Cfg.syms (lcs.map middle) = IR.Cfg.syms (lcs.map linearise) := by
  simp only [IR.Cfg.syms, List.zipIdx_map, List.flatMap_map, Prod.map, id, middle_syms, middle_strs]

@[simp] theorem middleFunc_name (f : IR.Lc.Func) : (middleFunc f).name = f.name := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl
@[simp] theorem middleFunc_sig (f : IR.Lc.Func) : (middleFunc f).sig = f.sig := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl
@[simp] theorem middleFunc_params (f : IR.Lc.Func) : (middleFunc f).params = f.params := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl
@[simp] theorem middleFunc_va (f : IR.Lc.Func) : (middleFunc f).va = f.va := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl
@[simp] theorem middleFunc_resParam (f : IR.Lc.Func) : (middleFunc f).resParam = f.resParam := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl
@[simp] theorem middleFunc_resBytes (f : IR.Lc.Func) : (middleFunc f).resBytes = f.resBytes := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl
@[simp] theorem middleFunc_slots (f : IR.Lc.Func) : (middleFunc f).slots = f.slots := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl
@[simp] theorem middleFunc_tables (f : IR.Lc.Func) : (middleFunc f).tables = f.tables := by
  unfold middleFunc IR.Cfg.pruneFunc; split <;> rfl

end VerifiedCC.Compile
