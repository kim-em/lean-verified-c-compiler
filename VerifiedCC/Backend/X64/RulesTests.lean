/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Rules.Baseline
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# Tests of the rule table and the baseline rules

The checks of docs/design/SSA.md 6.2 on the table (`Rules.lean`,
`Rules/Baseline.lean`), and tests of the baseline tiles through the
selector.

* `sigs_complete_expr`, `sigs_complete_instr`, `sigs_complete_inst`,
  `sigs_complete_term`: every node of the IR has a signature of
  `Sigs.all` (by cases on the node and its types: a new constructor
  must be given a signature, and a new signature must be listed;
  `table_complete`, `refused_complete`: every table and refused
  signature is listed);
* `coverage`: every table signature has a side-condition-free baseline
  rule whose pattern covers it; `fixed_coverage`: every fixed signature
  has a fixed rule;
* `refuses_iff`: a signature is tagged refused exactly when it is one of
  `Sigs.refused` (a call returning a floating value, a floating return);
  `fltFree_expr`, `fltFree_instr`, `fltFree_term`: they and the
  floating operations' table signatures are exactly the nodes the
  pipeline's floating-point check (`funcFltFree`) refuses by their own
  constructor and recorded types;
* `load_sym`, `load_slot`, `store_sym`, `store_slot`: a load or store at
  a symbol or a slot addresses it in the memory operand, with no `lea`;
* `copy_0` … `copy_16`: the copy tile's shape at 0, 7, 8, 15 and 16
  bytes (eight-byte pieces, then single bytes, each through a fresh
  scratch register), and `copy_0_nonempty`: a copy of no bytes still
  has an instruction;
* `copy_overlap`: an overlapping 15-byte copy to `src + 1`, run in `Mx`,
  leaves the memory the flat semantics' `Cfg.copyBytes` does;
* `aliased_inc`: `i := i + 1` twice, in a hand-built `Cfg` function,
  selected and run, adds 2 (the destination is also an operand);
* `refused_instr_selected`, `refused_term_selected`: the selector's
  output at a node of a refused signature is the placeholder (no code,
  or a `trap`);
* floating point (`runExpr`): floating code, selected and run in `Mx`,
  computes the flat semantics' value, and an out-of-range `ftoi` does
  not run (C17 6.3.1.4p1);
* `munch_none` … `larger_fold`: maximal munch over optional rules (the
  first of equal size, a rejecting side condition skipped, a temporary
  always a leaf, a larger pattern preferred).
-/

namespace VerifiedCC.Backend.X64.RulesTests

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx
open VerifiedCC.Backend.X64.Select VerifiedCC.Backend.X64.Rules

/-! ### Signatures -/

theorem table_complete (s : TSig) : s ∈ Sigs.table := by
  cases s <;> (repeat' (rename_i a; cases a)) <;> decide +kernel

theorem refused_complete (s : RSig) : s ∈ Sigs.refused := by
  cases s <;> (repeat' (rename_i a; cases a)) <;> decide

theorem mem_table {s : TSig} (h : s ∈ Sigs.table) : OpSig.table s ∈ Sigs.all := by
  simp only [Sigs.all, List.mem_append, List.mem_map]
  exact .inl (.inl ⟨s, h, rfl⟩)

theorem mem_fixed {s : FSig} (h : s ∈ Sigs.fixed) : OpSig.fixed s ∈ Sigs.all := by
  simp only [Sigs.all, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨s, h, rfl⟩)

theorem mem_refused {s : RSig} (h : s ∈ Sigs.refused) : OpSig.refused s ∈ Sigs.all := by
  simp only [Sigs.all, List.mem_append, List.mem_map]
  exact .inr ⟨s, h, rfl⟩

theorem sigs_complete_expr {t : Sty} (e : Expr t) : sigOf e ∈ Sigs.all := by
  cases e <;> first | exact mem_table (table_complete _) | exact mem_refused (refused_complete _)

theorem sigs_complete_instr (i : IR.Instr) : sigOf i ∈ Sigs.all := by
  cases i with
  | call _ f sig _ =>
    rcases sig with ⟨ps, _ | ⟨⟨w, s⟩ | _ | fm⟩⟩ <;> cases f <;> (try cases w) <;> (try cases s) <;>
      (try cases fm) <;> simp only [sigOf] <;>
      first | exact mem_fixed (by decide) | exact mem_refused (refused_complete _)
  | _ => first | exact mem_table (table_complete _) | exact mem_refused (refused_complete _)

theorem sigs_complete_inst (i : Cfg.Inst) : sigOf i ∈ Sigs.all := by
  cases i with
  | op i => exact sigs_complete_instr i
  | _ => exact mem_fixed (by decide)

theorem sigs_complete_term (t : Cfg.Term) : sigOf t ∈ Sigs.all := by
  cases t with
  | ret e =>
    rcases e with _ | ⟨⟨w, s⟩ | _ | fm, e⟩ <;> (try cases w) <;> (try cases s) <;>
      (try cases fm) <;> simp only [sigOf] <;>
      first | exact mem_fixed (by decide) | exact mem_refused (refused_complete _)
  | @branch w s c =>
    cases w <;> cases s <;> exact mem_fixed (by decide)
  | _ => exact mem_fixed (by decide)

theorem coverage : ∀ s ∈ Sigs.table, baseline.any (fun r => r.pat.covers s && r.sideFree) = true := by
  decide +kernel

theorem fixed_coverage : ∀ s ∈ Sigs.fixed, fixed.any (·.covers s) = true := by decide +kernel

/-! ### Refusal

The selector refuses a node (gives it no code, or a placeholder) exactly
when its signature is refused, and the refused signatures are those of
`Sigs.refused` (`refuses_iff`). With the floating operations' table
signatures (`OpSig.isFltOp`, which the table lowers but emission does
not take yet), they are exactly what the pipeline's floating-point check
refuses by a node's own constructor and recorded types: `exprFltFree`,
`instrFltFree` and `termFltFree` hold exactly when no node has a refused
or floating operation's signature (`OpSig.fltFree`) and, besides, no
floating type occurs where no signature records one (a call's parameter
types, an edge's argument types; `fltFree_expr`, `fltFree_instr`,
`fltFree_term`). `funcFltFree` adds the function's and its blocks'
parameter types. -/

/-- A refused signature. -/
def _root_.VerifiedCC.Backend.X64.Rules.OpSig.isRefused : OpSig → Bool
  | .refused _ => true
  | _ => false

@[simp] theorem isRefused_table (s : TSig) : (OpSig.table s).isRefused = false := rfl
@[simp] theorem isRefused_fixed (s : FSig) : (OpSig.fixed s).isRefused = false := rfl
@[simp] theorem isRefused_refused (s : RSig) : (OpSig.refused s).isRefused = true := rfl

/-- A floating operation's table signature. -/
def _root_.VerifiedCC.Backend.X64.Rules.OpSig.isFltOp : OpSig → Bool
  | .table (.fconst _) | .table (.fneg _) | .table (.fcmp ..) | .table (.ftruth _) | .table (.itof ..)
  | .table (.ftoi ..) | .table (.farith ..) | .table (.fconv ..) => true
  | _ => false

/-- Neither refused nor a floating operation's. -/
def _root_.VerifiedCC.Backend.X64.Rules.OpSig.fltFree (s : OpSig) : Bool := !s.isRefused && !s.isFltOp

@[simp] theorem fltFree_fixed (s : FSig) : (OpSig.fixed s).fltFree = true := rfl
@[simp] theorem fltFree_refused (s : RSig) : (OpSig.refused s).fltFree = false := rfl

theorem refuses_iff (x : OpSig) : x.isRefused = true ↔ x ∈ Sigs.refused.map OpSig.refused := by
  constructor
  · cases x with
    | refused r => intro _; exact List.mem_map_of_mem (refused_complete r)
    | _ => intro h; cases h
  · intro h
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 h
    rfl

/-- The signatures of every node of an expression. -/
def exprSigs : {t : Sty} → Expr t → List OpSig
  | _, e@(.bin _ a b) | _, e@(.shift _ a b) | _, e@(.cmp _ a b) | _, e@(.fcmp _ a b) =>
      sigOf e :: (exprSigs a ++ exprSigs b)
  | _, e@(.un _ a) | _, e@(.lnot a) | _, e@(.conv a) | _, e@(.fneg a) | _, e@(.ftruth a) | _, e@(.itof a)
  | _, e@(.ftoi a) => sigOf e :: exprSigs a
  | _, e => [sigOf e]

def argsSigs : List AExpr → List OpSig
  | [] => []
  | ⟨_, e⟩ :: es => exprSigs e ++ argsSigs es

/-- The signatures of an instruction and of every node of its operands. -/
def instrSigs (i : IR.Instr) : List OpSig :=
  sigOf i :: match i with
    | .set _ e | .load _ e _ _ | .ptrToInt _ e | .intToPtr _ e | .ptrTruth _ e | .fconv _ e => exprSigs e
    | .store p v _ | .init p v _ => exprSigs p ++ exprSigs v
    | .ptrAdd _ p k _ _ => exprSigs p ++ exprSigs k
    | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ | .farith _ _ p q => exprSigs p ++ exprSigs q
    | .call _ (.direct _) _ args => argsSigs args
    | .call _ (.indirect p) _ args => exprSigs p ++ argsSigs args

/-- The signatures of a terminator and of every node of its operands. -/
def termSigs (t : Cfg.Term) : List OpSig :=
  sigOf t :: match t with
    | .jump e => argsSigs e.args
    | .branch c t f => exprSigs c ++ argsSigs t.args ++ argsSigs f.args
    | .ret (some e) => exprSigs e.2
    | .ret none | .trap => []

theorem fltFree_expr {t : Sty} (e : Expr t) : exprFltFree e = (exprSigs e).all (·.fltFree) := by
  induction e <;> simp_all [exprSigs, exprFltFree, sigOf, OpSig.fltFree, OpSig.isRefused, OpSig.isFltOp, List.all_append]

theorem fltFree_args (es : List AExpr) : es.all (exprFltFree ·.2) = (argsSigs es).all (·.fltFree) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, e⟩ := e
    rw [List.all_cons, ih]; simp [argsSigs, List.all_append, fltFree_expr]

theorem fltFree_instr (i : IR.Instr) :
    instrFltFree i = ((instrSigs i).all (·.fltFree) &&
      match i with | .call _ _ sig _ => sig.params.all (!·.isFlt) | _ => true) := by
  cases i with
  | call d c sig args =>
    rcases sig with ⟨ps, _ | ⟨⟨w, s⟩ | _ | fm⟩⟩ <;> cases c <;>
      simp [instrFltFree, instrSigs, sigOf, calleeFltFree, sigFltFree, Sty.isFlt, fltFree_fixed, fltFree_refused,
        List.all_append, fltFree_expr, ← fltFree_args, Bool.and_assoc] <;>
      simp only [Bool.and_comm]
  | _ => simp [instrFltFree, instrSigs, sigOf, OpSig.fltFree, OpSig.isRefused, OpSig.isFltOp, List.all_append,
      fltFree_expr]

theorem fltFree_args_typed (es : List AExpr) :
    es.all aexprFltFree = ((argsSigs es).all (·.fltFree) && es.all (!·.1.isFlt)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, e⟩ := e
    simp only [List.all_cons, aexprFltFree, argsSigs, List.all_append, ih, fltFree_expr]
    cases (exprSigs e).all (·.fltFree) <;> cases t.isFlt <;> simp

theorem fltFree_term (t : Cfg.Term) :
    termFltFree t = ((termSigs t).all (·.fltFree) &&
      match t with
        | .jump e => e.args.all (!·.1.isFlt)
        | .branch _ t f => t.args.all (!·.1.isFlt) && f.args.all (!·.1.isFlt)
        | _ => true) := by
  cases t with
  | ret v =>
    rcases v with _ | ⟨⟨w, s⟩ | _ | fm, e⟩ <;>
      simp [termFltFree, termSigs, sigOf, aexprFltFree, Sty.isFlt, fltFree_expr, OpSig.fltFree, OpSig.isRefused,
        OpSig.isFltOp]
  | jump e => simp [termFltFree, termSigs, sigOf, edgeFltFree, fltFree_args_typed]
  | branch c t f =>
    simp only [termFltFree, termSigs, sigOf, edgeFltFree, fltFree_fixed, fltFree_args_typed, fltFree_expr,
      List.all_cons, List.all_append, Bool.true_and]
    cases (exprSigs c).all (·.fltFree) <;> cases (argsSigs t.args).all (·.fltFree) <;>
      cases (argsSigs f.args).all (·.fltFree) <;> cases t.args.all (!·.1.isFlt) <;>
      cases f.args.all (!·.1.isFlt) <;> simp
  | trap => rfl

/-! ### Loads and stores at a symbol or a slot -/

def ti (i : Nat) : Temp .cint := ⟨i⟩
def g : SymRef := { name := "g" }

theorem load_sym :
    (selInstr [] (.load (ti 0) (.sym g) 4 false) 0).1 = [.mov .b32 (tempReg (ti 0)) (.mem { base := .sym g })] := by
  decide +kernel

theorem load_slot :
    (selInstr [] (.load (ti 0) (.slot 3) 4 false) 0).1 = [.mov .b32 (tempReg (ti 0)) (.mem { base := .slot 3 })] := by
  decide +kernel

theorem store_sym :
    (selInstr [] (.store (.sym g) (.temp (ti 0)) 4) 0).1 = [.store .b32 { base := .sym g } (.reg (tempReg (ti 0)))] := by
  decide +kernel

theorem store_slot :
    (selInstr [] (.store (.slot 3) (.temp (ti 0)) 4) 0).1 = [.store .b32 { base := .slot 3 } (.reg (tempReg (ti 0)))] := by
  decide +kernel

/-! ### Copies -/

def pd : Temp .ptr := ⟨0⟩
def ps : Temp .ptr := ⟨1⟩

/-- The tile of `*pd := *ps` for `n` bytes. -/
def copyOf (n : Nat) : List Mx.Instr := (selInstr [] (.copy (.temp pd) (.temp ps) n) 0).1

/-- One piece of width `w` at offset `o`, through scratch register `j`. -/
def piece (w : Bits) (o j : Nat) : List Mx.Instr :=
  [.mov w (tmpReg j) (.mem { base := .reg (tempReg ps), disp := o }),
    .store w { base := .reg (tempReg pd), disp := o } (.reg (tmpReg j))]

/-- No bytes: a `mov` into a scratch register, nothing else. -/
theorem copy_0 : copyOf 0 = [.mov .b64 (tmpReg 0) (.reg (tempReg pd))] := by decide +kernel

theorem copy_0_nonempty : copyOf 0 ≠ [] := by decide +kernel

theorem copy_7 : copyOf 7 = (List.range 7).flatMap (fun i => piece .b8 i i) := by decide +kernel

theorem copy_8 : copyOf 8 = piece .b64 0 0 := by decide +kernel

theorem copy_15 : copyOf 15 = piece .b64 0 0 ++ (List.range 7).flatMap (fun i => piece .b8 (8 + i) (1 + i)) := by
  decide +kernel

theorem copy_16 : copyOf 16 = piece .b64 0 0 ++ piece .b64 8 1 := by decide +kernel

/-! ### Running tiles -/

def dummyF : Mx.Func :=
  { name := { name := "d" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0, blocks := [] }

/-- The stack is `[0x100, 0x200)`: the bytes there are writable. -/
def memFL : FlatLayout := { symAddr := fun _ => none, frame := fun _ => none, stackLo := 0x100, top := 0x200 }

def dummyAct (ρ : Regs) : Act :=
  { unit := 0, fn := dummyF, base := 0, frame := { size := 0, slotOff := fun _ => none }, outSP := 0, regs := ρ,
    heap := [] }

/-- Run straight-line code from registers `ρ` and memory `m`. -/
def runMem (ρ : Regs) (m : FMem) : List Mx.Instr → Option (Regs × FMem)
  | [] => some (ρ, m)
  | i :: is =>
      match exec [] memFL (fun _ => false) (dummyAct ρ) m i with
      | .ok (ρ', m') => runMem ρ' m' is
      | _ => none

/-- Bytes `1, 2, …` at `0x100, 0x101, …` up to `0x120`. -/
def m0 : FMem := fun x => if 0x100 ≤ x ∧ x < 0x120 then some (BitVec.ofNat 8 (x - 0xFF)) else none

/-- The bytes around the copy. -/
def around (m : FMem) : List (Option (BitVec 8)) := (List.range 0x30).map fun i => m (0xF8 + i)

/-- `*(src + 1) := *src` for 15 bytes, `src = 0x100`, in `Mx`. -/
def overlapMx : Option (List (Option (BitVec 8))) :=
  (runMem (fun r => if r = tempReg pd then 0x101 else if r = tempReg ps then 0x100 else 0) m0 (copyOf 15)).map
    fun (_, m) => around m

/-- The same copy in the flat semantics. -/
def overlapCfg : Option (List (Option (BitVec 8))) :=
  (Cfg.copyBytes (fun _ => false) (fun _ => false) 0x101 0x100 15 m0).map around

/-- The overlapping copy is defined, and leaves the memory of the flat
semantics (the eight-byte piece moves bytes `1 … 8` up by one, then
each single byte copies the one just written). -/
theorem copy_overlap : overlapMx = overlapCfg ∧ overlapMx.isSome := by decide +kernel

/-! ### An aliased destination -/

/-- `i := i + 1; i := i + 1; return i`. -/
def incB : Cfg.Block :=
  { params := [],
    body := [.op (.set (ti 0) (.bin .add (.temp (ti 0)) (.const 1))),
      .op (.set (ti 0) (.bin .add (.temp (ti 0)) (.const 1)))],
    term := .ret (some ⟨.cint, .temp (ti 0)⟩) }

def incF : Cfg.Func :=
  { name := { name := "inc2" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, incB)] }

/-- `i`'s register after the selected block body, from `i = 41`. -/
def incRun : Option (BitVec 64) :=
  ((selFunc [] incF).block 0).bind fun b =>
    (runMem (fun r => if r = tempReg (ti 0) then 41 else 0) (fun _ => none) b.body).map fun (ρ, _) => ρ (tempReg (ti 0))

theorem aliased_inc : incRun = some 43 := by decide +kernel

/-! ### Floating point, selected and run

Each tile is run in `Mx` from registers holding 1.5 and 2.25 (binary64),
and its result is the flat semantics' value of the same node from
temporaries holding them (`Expr.feval`, `Cfg.FAct.instr`'s `farith`). -/

def xa : Temp (.flt .f64) := ⟨0⟩
def xb : Temp (.flt .f64) := ⟨1⟩
def xr : Temp (.flt .f64) := ⟨2⟩

/-- 1.5 and 2.25 as binary64 bits. -/
def b15 : BitVec 64 := 0x3FF8000000000000
def b225 : BitVec 64 := 0x4002000000000000

def fregs : Regs := fun r => if r = tempReg xa then b15 else if r = tempReg xb then b225 else 0

def fenv : FTemps := (FTemps.zero.set xa b15).set xb b225

/-- An expression's tile, run: the low bits of its result at its width. -/
def runExpr {t : Sty} (e : Expr t) : Option (BitVec (Mx.width t).n) :=
  let (is, o, _) := selExpr [] e 0
  (runMem fregs (fun _ => none) is).map fun (ρ, _) => low (Mx.width t) (opVal ρ o)

/-- The flat value at `Mx`'s width. -/
def flatExpr {t : Sty} (e : Expr t) : Option (BitVec (Mx.width t).n) :=
  (Expr.feval (fun _ => none) (fun _ => none) fenv e).map toW

-- `-1.5`.
#guard runExpr (.fneg (.temp xa)) == some 0xBFF8000000000000
#guard runExpr (.fneg (.temp xa)) == flatExpr (.fneg (.temp xa))
-- `1.5 < 2.25`, and `2.25 <= 1.5`.
#guard runExpr (.fcmp .lt (.temp xa) (.temp xb)) == some 1
#guard runExpr (.fcmp .le (.temp xb) (.temp xa)) == some 0
#guard runExpr (.fcmp .lt (.temp xa) (.temp xb)) == flatExpr (.fcmp .lt (.temp xa) (.temp xb))
-- `(int) 2.25` is 2, and `(_Bool) 1.5` (as `!= 0`) is 1.
#guard runExpr (.ftoi (w := .b32) (s := true) (.temp xb)) == some 2
#guard runExpr (.ftruth (.temp xa)) == some 1
-- `(double) 3`.
#guard runExpr (.itof (f := .f64) (.const (w := .b32) (s := true) 3)) == some 0x4008000000000000
-- A constant, and a constant negated through a register.
#guard runExpr (.fconst (f := .f64) b15) == some b15
#guard runExpr (.fneg (.fconst (f := .f64) b225)) == some 0xC002000000000000

-- `x := 1.5 + 2.25`: `x`'s register holds 3.75.
#guard ((runMem fregs (fun _ => none) (selInstr [] (.farith xr .add (.temp xa) (.temp xb)) 0).1).map
    fun (ρ, _) => ρ (tempReg xr)) == some 0x400E000000000000

-- `(float) 1.5` into a binary32 temporary: 1.5 as binary32, zero-extended.
#guard ((runMem fregs (fun _ => none) (selInstr [] (.fconv (⟨3⟩ : Temp (.flt .f32)) (.temp xa)) 0).1).map
    fun (ρ, _) => ρ (tempReg (⟨3⟩ : Temp (.flt .f32)))) == some 0x3FC00000

-- A floating-to-integer conversion out of range is undefined in `Mx`
-- as in C (C17 6.3.1.4p1): `(signed char) 2.25e300` does not run.
#guard runExpr (.ftoi (w := .b8) (s := true) (.fconst (f := .f64) 0x7E3D7EE8BCBBD352)) == none

/-! ### Refused nodes, as selected -/

/-- A refused instruction is selected to no code. -/
theorem refused_instr_selected (opt : List Rule) (i : IR.Instr) (h : (sigOf i).isRefused = true) (k : Nat) :
    selInstr opt i k = ([], k) := by
  cases i with
  | call d c sig args =>
    apply selInstr_call_flt
    rcases sig with ⟨ps, _ | ⟨⟨w, s⟩ | _ | f⟩⟩ <;> cases c <;> first | rfl | (simp [sigOf] at h)
  | _ => simp [sigOf] at h

/-- A refused return is selected to the placeholder `trap`. -/
theorem refused_term_selected (opt : List Rule) (t : Cfg.Term) (h : (sigOf t).isRefused = true) (k : Nat) :
    selTerm opt t k = ([], .trap) := by
  cases t with
  | ret v =>
    rcases v with _ | ⟨⟨w, s⟩ | _ | f, e⟩ <;>
      first | exact selTerm_ret_flt opt e rfl k | (simp [sigOf] at h)
  | _ => simp [sigOf] at h

/-! ### Optional rules: maximal munch

The optional rules here are copies of a baseline rule under another name
and with a side condition (`optCopy`; a side condition only narrows a
rule, so the copy is sound), so which rule the tiler chose shows in the
chosen rule's name. -/

/-- A side condition keeps a side-condition-free rule sound. -/
theorem RuleSound.withSide {pat : Pat} {code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat}
    (h : RuleSound pat none code) (side : Option (Match → Bool)) : RuleSound pat side code :=
  ⟨fun t e m hm _ => h.1 t e m hm rfl, fun i m hm _ => h.2 i m hm rfl⟩

theorem baseline_withSide (s : TSig) (side : Option (Match → Bool)) :
    RuleSound (baselineFor s).pat side (baselineFor s).code := by
  have h := (baselineFor s).sound
  rw [baselineFor_side] at h
  exact RuleSound.withSide h side

/-- A baseline rule under another name, with a side condition. -/
def optCopy (s : TSig) (name : String) (side : Option (Match → Bool)) : Rule :=
  { baselineFor s with name := name, side := side, sound := baseline_withSide s side }

/-- `i0 + i1`. -/
def addE : Expr .cint := .bin .add (.temp (ti 0)) (.temp (ti 1))

def addS : TSig := match sigOf addE with
  | .table s => s
  | _ => .temp .cint

theorem addS_eq : sigOf addE = .table addS := rfl

/-- The rule maximal munch picks for `addE` with optional rules `opt`. -/
def munchName (opt : List Rule) : String := (munch opt addE addS addS_eq).rule.name

/-- With no optional rule, the baseline. -/
theorem munch_none : munchName [] = (baselineFor addS).name := by decide +kernel

/-- Of two matching rules of the same size, the first in the list. -/
theorem munch_tie : munchName [optCopy addS "A" none, optCopy addS "B" none] = "A" ∧
    munchName [optCopy addS "B" none, optCopy addS "A" none] = "B" := by decide +kernel

/-- A rule whose side condition rejects the match is skipped; one that
accepts it is taken. -/
theorem munch_side : munchName [optCopy addS "A" (some fun _ => false), optCopy addS "B" (some fun _ => true)] = "B" ∧
    munchName [optCopy addS "A" (some fun _ => false)] = (baselineFor addS).name := by decide +kernel

/-- A rule whose pattern does not match is skipped. -/
theorem munch_nomatch : munchName [optCopy (.temp .cint) "T" none] = (baselineFor addS).name := by decide +kernel

/-- A temporary is a leaf: its baseline rule, whatever the optional
rules. -/
theorem pick_temp :
    (pick [optCopy (.temp .cint) "T" none] (.temp (ti 0)) (.temp .cint) rfl).rule.name =
      (baselineFor (.temp .cint)).name := by decide +kernel

/-- The choice among candidates: a strictly larger pattern replaces the
one kept, a tie keeps the earlier. -/
theorem larger_fold :
    [("a", 1), ("b", 3), ("c", 3), ("d", 2)].foldl (larger (·.2)) none = some ("b", 3) := by decide

end VerifiedCC.Backend.X64.RulesTests
