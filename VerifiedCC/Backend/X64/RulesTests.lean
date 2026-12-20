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
  `table_complete`: every table signature is listed);
* `coverage`: every table signature has a side-condition-free baseline
  rule whose pattern covers it; `fixed_coverage`: every fixed signature
  has a fixed rule;
* `fltFree_expr`, `fltFree_instr`: the lowering's floating-point
  invariant at the flag off refuses exactly the floating operations'
  table signatures and a floating type in a call's signature (a
  floating `load`, `store` or `set` passes);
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
* `call_flt_selected` (direct and indirect, result taken, `double` and
  `float`), `call_flt_discarded` (direct and indirect, result
  discarded): a call with floating arguments and result is selected
  with the SSE class (`Mx.Arg.flt`, the call's result class); `ret_flt_selected`: the return of a floating value is
  selected to its register and width (the return carries no class);
  `flt_func_selected`: a selected function keeps its floating signature,
  so its classes (`Mx.Func.pflt`, `Mx.Func.rflt`) are SSE where the
  source's are, in order, and its return is the value's register;
* floating point (`agree`, `agreeArith`, `agreeConv`): floating code,
  selected and run in `Mx` on signed zeros, NaNs, infinities and the
  conversions' boundaries, computes the flat semantics' value, and an
  `ftoi` whose truncated value does not fit, or of a NaN or an infinity,
  goes wrong in both (`wrongBoth`; C17 6.3.1.4p1, 4p2);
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

theorem mem_table {s : TSig} (h : s ∈ Sigs.table) : OpSig.table s ∈ Sigs.all := by
  simp only [Sigs.all, List.mem_append, List.mem_map]
  exact .inl ⟨s, h, rfl⟩

theorem mem_fixed {s : FSig} (h : s ∈ Sigs.fixed) : OpSig.fixed s ∈ Sigs.all := by
  simp only [Sigs.all, List.mem_append, List.mem_map]
  exact .inr ⟨s, h, rfl⟩

theorem sigs_complete_expr {t : Sty} (e : Expr t) : sigOf e ∈ Sigs.all := by
  cases e <;> exact mem_table (table_complete _)

theorem sigs_complete_instr (i : IR.Instr) : sigOf i ∈ Sigs.all := by
  cases i with
  | call _ f sig _ =>
    rcases sig with ⟨ps, _ | ⟨⟨w, s⟩ | _ | fm⟩⟩ <;> cases f <;> (try cases w) <;> (try cases s) <;>
      (try cases fm) <;> simp only [sigOf] <;> exact mem_fixed (by decide)
  | _ => exact mem_table (table_complete _)

theorem sigs_complete_inst (i : Cfg.Inst) : sigOf i ∈ Sigs.all := by
  cases i with
  | op i => exact sigs_complete_instr i
  | _ => exact mem_fixed (by decide)

theorem sigs_complete_term (t : Cfg.Term) : sigOf t ∈ Sigs.all := by
  cases t with
  | ret e =>
    rcases e with _ | ⟨⟨w, s⟩ | _ | fm, e⟩ <;> (try cases w) <;> (try cases s) <;>
      (try cases fm) <;> simp only [sigOf] <;> exact mem_fixed (by decide)
  | @branch w s c =>
    cases w <;> cases s <;> exact mem_fixed (by decide)
  | _ => exact mem_fixed (by decide)

theorem coverage : ∀ s ∈ Sigs.table, baseline.any (fun r => r.pat.covers s && r.sideFree) = true := by
  decide +kernel

theorem fixed_coverage : ∀ s ∈ Sigs.fixed, fixed.any (·.covers s) = true := by decide +kernel

/-! ### The floating-point check

With the floating operations' table signatures (`OpSig.isFltOp`, which
the table lowers to the floating `Mx` instructions, or for a constant to
an immediate), the signatures are exactly what the lowering's
floating-point invariant at the flag off refuses by a node's own
constructor: `exprFltFree` and `instrFltFree` hold exactly when no
node has a floating operation's signature (`OpSig.fltFree`), and
`instrFltFree` also when no floating type is a parameter or result type
of a call's signature (`fltFree_expr`, `fltFree_instr`). Other recorded
floating types pass: a load into a `double` temporary, for one. -/

/-- A floating operation's table signature. -/
def _root_.VerifiedCC.Backend.X64.Rules.OpSig.isFltOp : OpSig → Bool
  | .table (.fconst _) | .table (.fneg _) | .table (.fcmp ..) | .table (.ftruth _) | .table (.itof ..)
  | .table (.ftoi ..) | .table (.farith ..) | .table (.fconv ..) => true
  | _ => false

/-- Not a floating operation's. -/
def _root_.VerifiedCC.Backend.X64.Rules.OpSig.fltFree (s : OpSig) : Bool := !s.isFltOp

@[simp] theorem fltFree_fixed (s : FSig) : (OpSig.fixed s).fltFree = true := rfl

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
    | .vload _ p _ _ => exprSigs p
    | .vstore p v _ => exprSigs p ++ exprSigs v

theorem fltFree_expr {t : Sty} (e : Expr t) : exprFltFree e = (exprSigs e).all (·.fltFree) := by
  induction e <;> simp_all [exprSigs, exprFltFree, sigOf, OpSig.fltFree, OpSig.isFltOp, List.all_append]

theorem fltFree_args (es : List AExpr) : es.all (exprFltFree ·.2) = (argsSigs es).all (·.fltFree) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, e⟩ := e
    rw [List.all_cons, ih]; simp [argsSigs, List.all_append, fltFree_expr]

theorem fltFree_instr (i : IR.Instr) :
    instrFltFree i = ((instrSigs i).all (·.fltFree) &&
      match i with | .call _ _ sig _ => sig.params.all (!·.isFlt) && sig.ret.all (!·.isFlt) | _ => true) := by
  cases i with
  | call d c sig args =>
    cases c <;>
      simp [instrFltFree, instrSigs, sigOf, calleeFltFree, fltFree_fixed, sigFltFree,
        List.all_append, fltFree_expr, ← fltFree_args, Bool.and_assoc] <;>
      simp only [Bool.and_assoc, Bool.and_comm]
  | _ => simp [instrFltFree, instrSigs, sigOf, OpSig.fltFree, OpSig.isFltOp, List.all_append,
      fltFree_expr]

/-! ### Loads and stores at a symbol or a slot -/

def ti (i : Nat) : Temp .cint := ⟨i⟩
def g : SymRef := { name := "g" }

theorem load_sym :
    (selInstr [] (.load (ti 0) (.sym g) 4 .plain) 0).1 = [.mov .b32 (tempReg (ti 0)) (.mem { base := .sym g })] := by
  decide +kernel

theorem load_slot :
    (selInstr [] (.load (ti 0) (.slot 3) 4 .plain) 0).1 = [.mov .b32 (tempReg (ti 0)) (.mem { base := .slot 3 })] := by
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

Each tile is run in `Mx` from registers holding the samples below, and
compared with the flat semantics of the same node from temporaries
holding them: `Expr.feval` for an expression (`agree`), and for `farith`
and `fconv` the bit functions `Cfg.FAct.instr` applies to the operands'
flat values (`agreeArith`, `agreeConv`). Since both sides share the C
view's functions, agreement alone would miss a regression in a shared
one; the cases with an independent literal expectation say so. -/

/-- A binary64 temporary, and a binary32 one. -/
def d (i : Nat) : Temp (.flt .f64) := ⟨i⟩
def e32 (i : Nat) : Temp (.flt .f32) := ⟨i⟩

/-- The binary64 samples, by temporary. -/
def samples64 : List (Nat × BitVec 64) :=
  [(0, 0x3FF8000000000000),   -- 1.5
   (1, 0x4002000000000000),   -- 2.25
   (2, 0x0000000000000000),   -- +0.0
   (3, 0x8000000000000000),   -- -0.0
   (4, 0x7FF8000000000000),   -- a quiet NaN
   (5, 0x7FF4000000000000),   -- a signalling NaN
   (6, 0x7FF0000000000000),   -- +infinity
   (7, 0xBFE0000000000000),   -- -0.5
   (8, 0x405FE00000000000),   -- 127.5
   (9, 0xC060100000000000),   -- -128.5
   (10, 0x4060000000000000),  -- 128.0
   (11, 0xC060200000000000),  -- -129.0
   (12, 0x3FF0000000000000),  -- 1.0
   (13, 0x3FF0000010000000),  -- 1 + 2^-24, halfway between two binary32 values
   (14, 0x7E37E43C8800759C),  -- 1e300
   (15, 0x41E0000000000000),  -- 2^31
   (16, 0xC1E0000000200000),  -- -(2^31 + 1)
   (17, 0xC1E0000000000000),  -- -2^31
   (18, 0x43EFFFFFFFFFFFFF),  -- 2^64 - 2^11, the largest binary64 below 2^64
   (19, 0x43F0000000000000),  -- 2^64
   (32, 0xB58DEE7A4AD4B81F)]  -- -1e-50

/-- The binary32 samples, by temporary. -/
def samples32 : List (Nat × BitVec 32) :=
  [(20, 0x80000001),          -- -2^-149, the negative subnormal nearest 0
   (21, 0x7FA00000),          -- a signalling NaN
   (24, 0x3F800000),          -- 1.0f
   (25, 0x7FC00000),          -- a quiet NaN
   (26, 0x40000000),          -- 2.0f
   (27, 0x00000001),          -- 2^-149
   (28, 0x80000000),          -- -0.0f
   (29, 0x4B800000),          -- 2^24
   (30, 0x00000000),          -- +0.0f
   (33, 0x46FFFF00),          -- 32767.5f
   (34, 0x47000000)]          -- 32768.0f

/-- A binary32 destination whose register starts with dirty high bits. -/
def dirty : Temp (.flt .f32) := ⟨22⟩

def fregs : Regs := fun r =>
  match samples64.find? (fun p => tempReg (d p.1) = r) with
  | some p => p.2
  | none => match samples32.find? (fun p => tempReg (e32 p.1) = r) with
    | some p => p.2.setWidth 64
    | none => if r = tempReg dirty then 0xDEADBEEF00000000 else 0

def fenv : FTemps :=
  samples32.foldl (fun env p => env.set (e32 p.1) p.2) (samples64.foldl (fun env p => env.set (d p.1) p.2) FTemps.zero)

/-- An expression's tile, run: the low bits of its result at its width. -/
def runExpr {t : Sty} (e : Expr t) : Option (BitVec (Mx.width t).n) :=
  let (is, o, _) := selExpr [] e 0
  (runMem fregs (fun _ => none) is).map fun (ρ, _) => low (Mx.width t) (opVal ρ o)

/-- The whole 64-bit result of an expression's tile. -/
def runFull {t : Sty} (e : Expr t) : Option (BitVec 64) :=
  let (is, o, _) := selExpr [] e 0
  (runMem fregs (fun _ => none) is).map fun (ρ, _) => opVal ρ o

/-- The flat value at `Mx`'s width. -/
def flatExpr {t : Sty} (e : Expr t) : Option (BitVec (Mx.width t).n) :=
  (Expr.feval (fun _ => none) (fun _ => none) fenv e).map toW

/-- The tile runs and computes the flat value. -/
def agree {t : Sty} (e : Expr t) : Bool := (runExpr e).isSome && runExpr e == flatExpr e

/-- Run straight-line code, keeping `exec`'s result kind. -/
def runRes (ρ : Regs) (m : FMem) : List Mx.Instr → Res (Regs × FMem)
  | [] => .ok (ρ, m)
  | i :: is =>
      match exec [] memFL (fun _ => false) (dummyAct ρ) m i with
      | .ok (ρ', m') => runRes ρ' m' is
      | .wrong => .wrong
      | .stuck => .stuck

/-- The tile goes wrong (undefined, not stuck), and the flat node has no
value. -/
def wrongBoth {t : Sty} (e : Expr t) : Bool :=
  (match runRes fregs (fun _ => none) (selExpr [] e 0).1 with | .wrong => true | _ => false) &&
    (flatExpr e).isNone

/-- An instruction's code, run: the register `r` after it. -/
def runInstr (i : IR.Instr) (r : Mx.VReg) : Option (BitVec 64) :=
  (runMem fregs (fun _ => none) (selInstr [] i 0).1).map fun (ρ, _) => ρ r

def fv {t : Sty} (x : Temp t) : Option (BitVec t.width) := Expr.feval (fun _ => none) (fun _ => none) fenv (.temp x)

/-- `x := a op b` in binary64, run, against `farithBits` on the flat
operands. -/
def agreeArith (op : FBin) (a b : Nat) : Option (BitVec 64) :=
  let r := runInstr (.farith (d 40) op (.temp (d a)) (.temp (d b))) (tempReg (d 40))
  if r.isSome && r == ((fv (d a)).bind fun v => (fv (d b)).map fun w => farithBits op .f64 v w) then r else none

/-- `dirty := (float) a`, run: the whole register, if its low half is
`fconvBits` of the flat operand. -/
def agreeConv (a : Nat) : Option (BitVec 64) :=
  let r := runInstr (.fconv dirty (.temp (d a))) (tempReg dirty)
  if (r.map (·.setWidth 32)) == (fv (d a)).map (fconvBits .f64 .f32) then r else none

-- Negation flips only the sign: of a value, of +0.0, and of a
-- signalling NaN (its payload kept).
#guard runExpr (.fneg (.temp (d 0))) == some 0xBFF8000000000000
#guard runExpr (.fneg (.temp (d 2))) == some 0x8000000000000000
#guard runExpr (.fneg (.temp (d 5))) == some 0xFFF4000000000000
#guard [0, 2, 3, 4, 5, 6].all fun i => agree (.fneg (.temp (d i)))
-- In binary32, the whole register: only bit 31 flips, the upper half
-- stays zero, and a signalling NaN keeps its payload.
#guard runFull (.fneg (.temp (e32 20))) == some 0x0000000000000001
#guard runFull (.fneg (.temp (e32 21))) == some 0x00000000FFA00000
#guard [20, 21, 25, 28].all fun i => agree (.fneg (.temp (e32 i)))

-- Comparisons (C17 6.5.8p6, 6.5.9p3): equal operands, the two zeros
-- equal, and a NaN unordered (false, except `!=`).
#guard runExpr (.fcmp .lt (.temp (d 0)) (.temp (d 1))) == some 1
#guard runExpr (.fcmp .le (.temp (d 1)) (.temp (d 0))) == some 0
#guard runExpr (.fcmp .le (.temp (d 0)) (.temp (d 0))) == some 1
#guard runExpr (.fcmp .lt (.temp (d 0)) (.temp (d 0))) == some 0
#guard runExpr (.fcmp .eq (.temp (d 2)) (.temp (d 3))) == some 1
#guard runExpr (.fcmp .eq (.temp (d 4)) (.temp (d 4))) == some 0
#guard runExpr (.fcmp .ne (.temp (d 4)) (.temp (d 12))) == some 1
#guard runExpr (.fcmp .lt (.temp (d 4)) (.temp (d 12))) == some 0
#guard runExpr (.fcmp .gt (.temp (d 1)) (.temp (d 0))) == some 1
#guard runExpr (.fcmp .ge (.temp (d 0)) (.temp (d 0))) == some 1
#guard runExpr (.fcmp .gt (.temp (d 12)) (.temp (d 4))) == some 0
-- In binary32: ordered, and a quiet NaN on the right.
#guard runExpr (.fcmp .lt (.temp (e32 24)) (.temp (e32 26))) == some 1
#guard runExpr (.fcmp .ge (.temp (e32 26)) (.temp (e32 24))) == some 1
#guard runExpr (.fcmp .lt (.temp (e32 24)) (.temp (e32 25))) == some 0
#guard runExpr (.fcmp .ne (.temp (e32 24)) (.temp (e32 25))) == some 1
#guard runExpr (.fcmp .eq (.temp (e32 25)) (.temp (e32 25))) == some 0
#guard runExpr (.fcmp .eq (.temp (e32 28)) (.temp (e32 30))) == some 1
#guard [Cmp.eq, .ne, .lt, .le, .gt, .ge].all fun op =>
  [(24, 26), (26, 24), (24, 24), (24, 25), (25, 24), (28, 30)].all fun (a, b) =>
    agree (.fcmp op (.temp (e32 a)) (.temp (e32 b)))
#guard [Cmp.eq, .ne, .lt, .le, .gt, .ge].all fun op =>
  [(0, 1), (1, 0), (0, 0), (2, 3), (4, 4), (4, 12), (12, 4), (6, 12)].all fun (a, b) =>
    agree (.fcmp op (.temp (d a)) (.temp (d b)))

-- Truth (C17 6.3.1.2p1): both zeros false, a NaN true.
#guard runExpr (.ftruth (.temp (d 0))) == some 1
#guard runExpr (.ftruth (.temp (d 2))) == some 0
#guard runExpr (.ftruth (.temp (d 3))) == some 0
#guard runExpr (.ftruth (.temp (d 4))) == some 1
#guard runExpr (.ftruth (.temp (d 6))) == some 1
-- In binary32: a subnormal is true, -0.0f false, a NaN true.
#guard runExpr (.ftruth (.temp (e32 27))) == some 1
#guard runExpr (.ftruth (.temp (e32 28))) == some 0
#guard runExpr (.ftruth (.temp (e32 25))) == some 1
#guard [27, 28, 25, 30].all fun i => agree (.ftruth (.temp (e32 i)))
#guard [0, 2, 3, 4, 6].all fun i => agree (.ftruth (.temp (d i)))

-- Integer to floating: `(double) 3`, `(double)(int8_t) -1`,
-- `(double)(uint64_t) 2^63` and `(float) 16777217` (rounded to even).
#guard runExpr (.itof (f := .f64) (.const (w := .b32) (s := true) 3)) == some 0x4008000000000000
#guard runExpr (.itof (f := .f64) (.const (w := .b8) (s := true) 0xFF)) == some 0xBFF0000000000000
#guard runExpr (.itof (f := .f64) (.const (w := .b64) (s := false) 0x8000000000000000)) == some 0x43E0000000000000
#guard runExpr (.itof (f := .f32) (.const (w := .b32) (s := true) 16777217)) == some 0x4B800000
-- `(double) UINT32_MAX` (zero-extended, not sign-extended), and
-- `(float) UINT64_MAX` (rounded up to 2^64); a binary32 result fills
-- only the low half of its register.
#guard runExpr (.itof (f := .f64) (.const (w := .b32) (s := false) 0xFFFFFFFF)) == some 0x41EFFFFFFFE00000
#guard runExpr (.itof (f := .f32) (.const (w := .b64) (s := false) 0xFFFFFFFFFFFFFFFF)) == some 0x5F800000
#guard runFull (.itof (f := .f32) (.const (w := .b32) (s := true) 16777217)) == some 0x000000004B800000
#guard agree (.itof (f := .f64) (.const (w := .b32) (s := false) 0xFFFFFFFF)) &&
  agree (.itof (f := .f32) (.const (w := .b64) (s := false) 0xFFFFFFFFFFFFFFFF))
#guard agree (.itof (f := .f64) (.const (w := .b8) (s := true) 0xFF)) &&
  agree (.itof (f := .f64) (.const (w := .b64) (s := false) 0x8000000000000000)) &&
  agree (.itof (f := .f32) (.const (w := .b32) (s := true) 16777217))

-- Floating to integer (C17 6.3.1.4p1): the truncated value must fit.
-- `(int) 2.25` is 2, `(unsigned) -0.5` is 0, `(signed char) 127.5` is
-- 127, `(signed char) -128.5` is -128, and `(int) -2^31` is INT_MIN.
#guard runExpr (.ftoi (w := .b32) (s := true) (.temp (d 1))) == some 2
#guard runExpr (.ftoi (w := .b32) (s := false) (.temp (d 7))) == some 0
#guard runExpr (.ftoi (w := .b8) (s := true) (.temp (d 8))) == some 0x7F
#guard runExpr (.ftoi (w := .b8) (s := true) (.temp (d 9))) == some 0x80
#guard runExpr (.ftoi (w := .b32) (s := true) (.temp (d 17))) == some 0x80000000
-- The largest binary64 below 2^64 to `unsigned long`, and binary32
-- `32767.5f` to `short`.
#guard runExpr (.ftoi (w := .b64) (s := false) (.temp (d 18))) == some 0xFFFFFFFFFFFFF800
#guard runExpr (.ftoi (w := .b16) (s := true) (.temp (e32 33))) == some 0x7FFF
#guard agree (.ftoi (w := .b64) (s := false) (.temp (d 18))) && agree (.ftoi (w := .b16) (s := true) (.temp (e32 33)))
#guard agree (.ftoi (w := .b32) (s := false) (.temp (d 7))) && agree (.ftoi (w := .b8) (s := true) (.temp (d 8))) &&
  agree (.ftoi (w := .b8) (s := true) (.temp (d 9))) && agree (.ftoi (w := .b32) (s := true) (.temp (d 17)))
-- Undefined, in `Mx` (`.wrong`, not stuck) as in the flat semantics:
-- the first integral values out of `signed char`'s range, out of
-- `int`'s on both sides, 1e300, a NaN and an infinity (C17 6.3.1.4p1,
-- and 4p2 for the non-finite values).
#guard wrongBoth (.ftoi (w := .b8) (s := true) (.temp (d 10)))
#guard wrongBoth (.ftoi (w := .b8) (s := true) (.temp (d 11)))
#guard wrongBoth (.ftoi (w := .b32) (s := true) (.temp (d 15)))
#guard wrongBoth (.ftoi (w := .b32) (s := true) (.temp (d 16)))
#guard wrongBoth (.ftoi (w := .b8) (s := true) (.temp (d 14)))
#guard wrongBoth (.ftoi (w := .b32) (s := true) (.temp (d 4)))
#guard wrongBoth (.ftoi (w := .b64) (s := false) (.temp (d 6)))
#guard wrongBoth (.ftoi (w := .b64) (s := false) (.temp (d 19)))
#guard wrongBoth (.ftoi (w := .b16) (s := true) (.temp (e32 34)))
#guard wrongBoth (.ftoi (w := .b32) (s := true) (.temp (e32 25)))

-- Constants: their bits, a binary32 one with the sign bit set
-- zero-extended in the 64-bit immediate, and a NaN's payload kept. Moved
-- into a register (by `toReg`, under `fneg`), the binary32 constant's
-- register has a zero upper half.
#guard runExpr (.fconst (f := .f64) 0x3FF8000000000000) == some 0x3FF8000000000000
#guard runFull (.fconst (f := .f32) 0x80000001) == some 0x0000000080000001
#guard runFull (.fneg (.fconst (f := .f32) 0x80000001)) == some 0x0000000000000001
#guard runExpr (.fconst (f := .f64) 0x7FF4000000000001) == some 0x7FF4000000000001
#guard runExpr (.fneg (.fconst (f := .f64) 0x4002000000000000)) == some 0xC002000000000000
#guard agree (.fconst (f := .f32) 0x80000001) && agree (.fconst (f := .f64) 0x7FF4000000000001)

-- `x := a op b`: 1.5 + 2.25 = 3.75, 1.5 - 2.25 = -0.75 (operand order),
-- and 1.0 / -0.0 = -infinity (the profile's defined division by zero).
#guard agreeArith .add 0 1 == some 0x400E000000000000
#guard agreeArith .sub 0 1 == some 0xBFE8000000000000
#guard agreeArith .div 12 3 == some 0xFFF0000000000000
#guard agreeArith .mul 0 1 == some 0x400B000000000000
-- In binary32, aliased: `x := x + 1.0f` at `x = 2^24` rounds back to
-- 2^24 (ties to even); and `dirty := +0.0f / +0.0f` is the default NaN
-- (`farithBits`, the profile's F.3 choice), clearing the upper half.
#guard runInstr (.farith (e32 29) .add (.temp (e32 29)) (.temp (e32 24))) (tempReg (e32 29)) == some 0x000000004B800000
#guard runInstr (.farith dirty .div (.temp (e32 30)) (.temp (e32 30))) (tempReg dirty) ==
  ((fv (e32 30)).map fun v => (farithBits .div .f32 v v).setWidth 64)
#guard (runInstr (.farith dirty .div (.temp (e32 30)) (.temp (e32 30))) (tempReg dirty)).map (·.setWidth 32 &&& 0x7FC00000) == some 0x7FC00000
#guard runInstr (.farith (e32 29) .add (.temp (e32 29)) (.temp (e32 24))) (tempReg (e32 29)) ==
  ((fv (e32 29)).bind fun v => (fv (e32 24)).map fun w => (farithBits .add .f32 v w).setWidth 64)

-- `(float) a` into a register with dirty high bits: the result is
-- zero-extended. 1.5 exactly, 1 + 2^-24 rounded to even (1.0f), and
-- 1e300 overflowing to +infinity.
#guard agreeConv 0 == some 0x3FC00000
#guard agreeConv 13 == some 0x3F800000
#guard agreeConv 14 == some 0x7F800000
-- `(double) a` from binary32: -2^-149 exactly.
#guard runInstr (.fconv (d 31) (.temp (e32 20))) (tempReg (d 31)) == some 0xB6A0000000000000
#guard runInstr (.fconv (d 31) (.temp (e32 20))) (tempReg (d 31)) == (fv (e32 20)).map (fconvBits .f32 .f64)
-- The same format: the identity, a signalling NaN unchanged.
#guard runInstr (.fconv (d 31) (.temp (d 5))) (tempReg (d 31)) == some 0x7FF4000000000000
#guard runInstr (.fconv (e32 23) (.temp (e32 21))) (tempReg (e32 23)) == some 0x7FA00000
-- A NaN changing width, against the flat value, and a negative value
-- below half the least binary32 subnormal (-1e-50) narrowing to -0.0f.
#guard runInstr (.fconv (d 31) (.temp (e32 21))) (tempReg (d 31)) == (fv (e32 21)).map (fconvBits .f32 .f64)
#guard (runInstr (.fconv (d 31) (.temp (e32 21))) (tempReg (d 31))).map (· &&& 0x7FF8000000000000) == some 0x7FF8000000000000
#guard agreeConv 4 == (fv (d 4)).map fun v => (fconvBits .f64 .f32 v).setWidth 64
#guard agreeConv 32 == some 0x80000000

/-- A branch on `c`, selected and run: whether it takes the true edge. -/
def brTaken (c : Expr (.int .b32 true)) : Option Bool :=
  match selTerm [] (.branch c ⟨1, []⟩ ⟨2, []⟩) 0 with
  | (is, .br w cnd x y t f) =>
      if t.target = 1 ∧ f.target = 2 then
        (runMem fregs (fun _ => none) is).map fun (ρ, _) => cnd.eval (low w (ρ x)) (low w (opVal ρ y))
      else none
  | _ => none

-- `if (!(NaN < 1.0))` takes the true edge: the unordered comparison is 0,
-- its negation 1 (C17 6.5.8p6, 6.5.3.3p5, 6.8.4.1p2); `if (NaN < 1.0)`
-- takes the false one.
#guard brTaken (.lnot (.fcmp .lt (.temp (d 4)) (.temp (d 12)))) == some true
#guard brTaken (.fcmp .lt (.temp (d 4)) (.temp (d 12))) == some false
#guard brTaken (.fcmp .lt (.temp (d 0)) (.temp (d 1))) == some true

/-! ### Floating calls and returns, as selected -/

def fd (i : Nat) : Temp (.flt .f64) := ⟨i⟩
def fs (i : Nat) : Temp (.flt .f32) := ⟨i⟩

/-- `d = f(x, n)` with `double f(float, int)`: the floating argument
and the result are SSE, the integer argument INTEGER. -/
theorem call_flt_selected :
    selInstr [] (.call (some ⟨.flt .f64, fd 1⟩) (.direct g) { params := [.flt .f32, .cint], ret := some (.flt .f64) }
        [⟨.flt .f32, .temp (fs 2)⟩, ⟨.cint, .temp (ti 3)⟩]) 0 =
      ([.call g [⟨.b32, false, tempReg (fs 2), true⟩, ⟨.b32, true, tempReg (ti 3), false⟩]
        (some (.b64, true, some (tempReg (fd 1))))], 0) ∧
    selInstr [] (.call (some ⟨.flt .f32, fs 1⟩) (.indirect (.temp ⟨4⟩)) { params := [.cint, .flt .f64], ret := some (.flt .f32) }
        [⟨.cint, .temp (ti 3)⟩, ⟨.flt .f64, .temp (fd 2)⟩]) 0 =
      ([.callInd (tempReg (⟨4⟩ : Temp .ptr)) [⟨.b32, true, tempReg (ti 3), false⟩, ⟨.b64, false, tempReg (fd 2), true⟩]
        (some (.b32, true, some (tempReg (fs 1))))], 0) := by
  decide +kernel

/-- `return d` with a `double` `d`: the value's register, at 64 bits (its
class is the function's result type's, `Mx.Func.rflt`). -/
theorem ret_flt_selected :
    selTerm [] (.ret (some ⟨.flt .f64, .temp (fd 1)⟩)) 0 = ([], .ret (some (.b64, tempReg (fd 1)))) := by
  decide +kernel

/-- A discarded floating result keeps its class, directly and through
a pointer (`f(x, n)` and `(*p)(x, n)` with `double f(float, int)`). -/
theorem call_flt_discarded :
    selInstr [] (.call none (.direct g) { params := [.flt .f32, .cint], ret := some (.flt .f64) }
        [⟨.flt .f32, .temp (fs 2)⟩, ⟨.cint, .temp (ti 3)⟩]) 0 =
      ([.call g [⟨.b32, false, tempReg (fs 2), true⟩, ⟨.b32, true, tempReg (ti 3), false⟩]
        (some (.b64, true, none))], 0) ∧
    selInstr [] (.call none (.indirect (.temp ⟨4⟩)) { params := [.flt .f32, .cint], ret := some (.flt .f64) }
        [⟨.flt .f32, .temp (fs 2)⟩, ⟨.cint, .temp (ti 3)⟩]) 0 =
      ([.callInd (tempReg (⟨4⟩ : Temp .ptr)) [⟨.b32, false, tempReg (fs 2), true⟩, ⟨.b32, true, tempReg (ti 3), false⟩]
        (some (.b64, true, none))], 0) := by
  decide +kernel

/-- `float h(float x, int n) { return x; }`, selected whole: the
parameters in slots 0 and 1, `x` loaded into temporary 1. -/
def fltB : Cfg.Block :=
  { params := [], body := [.op (.load (fs 1) (.slot 0) 4 .plain)], term := .ret (some ⟨.flt .f32, .temp (fs 1)⟩) }

def fltF : Cfg.Func :=
  { name := { name := "h" }, sig := { params := [.flt .f32, .cint], ret := some (.flt .f32) },
    slots := [{ id := 0, size := 4, align := 4, volatile := [] }, { id := 1, size := 4, align := 4, volatile := [] }],
    params := [(0, .flt .f32), (1, .cint)], entry := 0, blocks := [(0, fltB)] }

-- The selected function passes `Mx.Func.check` (evaluated: its entry
-- block's zeroing does not reduce in the kernel) ...
#guard (selFunc [] fltF).check

/-- ... keeps the signature, so its classes are `[true, false]` and an
SSE result, has 32-bit parameters, loads slot 0 into the register, and
returns it at 32 bits. -/
theorem flt_func_selected :
      (selFunc [] fltF).sig = fltF.sig ∧
      ((selFunc [] fltF).block 0).map (·.body) = some [.mov .b32 (tempReg (fs 1)) (.mem { base := .slot 0 })] ∧ (selFunc [] fltF).pflt = [true, false] ∧ (selFunc [] fltF).rflt = true ∧
      (selFunc [] fltF).params.map (·.1) = [.b32, .b32] ∧
      ((selFunc [] fltF).block 0).map (·.term) = some (.ret (some (.b32, tempReg (fs 1)))) := by
  decide +kernel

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

/-! ### Volatile accesses: their own signatures and patterns -/

def vlI : IR.Instr := .vload (t := .cint) ⟨0⟩ (.temp ⟨1⟩) 4 .plain
def ldI : IR.Instr := .load (t := .cint) ⟨0⟩ (.temp ⟨1⟩) 4 .plain
def vsI : IR.Instr := .vstore (t := .cint) (.temp ⟨1⟩) (.temp ⟨2⟩) 4
def stI : IR.Instr := .store (t := .cint) (.temp ⟨1⟩) (.temp ⟨2⟩) 4

/-- A volatile load and store have their own table signatures, not the
ordinary load's and store's ... -/
theorem vol_sigs : sigOf vlI = .table (.vload .cint) ∧ sigOf vsI = .table (.vstore .cint) ∧
    sigOf vlI ≠ sigOf ldI ∧ sigOf vsI ≠ sigOf stI := by decide

/-- ... and their own patterns: each matches its instruction, binding
the alignment, and not the ordinary one, nor the ordinary patterns
them. -/
theorem vol_pats :
    ((Pat.vload .cint .expr).matchI vlI).map (·.metas) = some [.nat 4] ∧
    ((Pat.vstore .cint .expr .expr).matchI vsI).map (·.metas) = some [.nat 4] ∧
    (Pat.vload .cint .expr).matchI ldI = none ∧ (Pat.load .cint .expr).matchI vlI = none ∧
    (Pat.vstore .cint .expr .expr).matchI stI = none ∧ (Pat.store .cint .expr .expr).matchI vsI = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The alignment bound is the instruction's, not the type's: at
alignment 1 an `int` access binds `.nat 1`. -/
theorem vol_pats_align :
    ((Pat.vload .cint .expr).matchI (.vload (t := .cint) ⟨0⟩ (.temp ⟨1⟩) 1 .plain)).map (·.metas) = some [.nat 1] ∧
    ((Pat.vstore .cint .expr .expr).matchI (.vstore (t := .cint) (.temp ⟨1⟩) (.temp ⟨2⟩) 1)).map (·.metas) =
      some [.nat 1] :=
  ⟨rfl, rfl⟩

/-- A pattern matches only its scalar type: an `unsigned int` pattern
matches no `int` access of the same width, either way round. -/
theorem vol_pats_type :
    (Pat.vload (.int .b32 false) .expr).matchI vlI = none ∧
    (Pat.vstore (.int .b32 false) .expr .expr).matchI vsI = none ∧
    (Pat.vload .cint .expr).matchI (.vload (t := .int .b32 false) ⟨0⟩ (.temp ⟨1⟩) 4 .plain) = none ∧
    (Pat.vstore .cint .expr .expr).matchI (.vstore (t := .int .b32 false) (.temp ⟨1⟩) (.temp ⟨2⟩) 4) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Mx`'s volatile accesses are not straight-line instructions, so no
rule's code (`List Mx.Straight`) contains one; a load and a store are. -/
theorem vol_not_straight :
    (Mx.Instr.vload .b8 ⟨0⟩ { base := .slot 0 }).straight = false ∧
    (Mx.Instr.vstore .b8 { base := .slot 0 } (.imm 0)).straight = false ∧
    (Mx.Instr.mov .b8 ⟨0⟩ (.mem { base := .slot 0 })).straight = true ∧
    (Mx.Instr.store .b8 { base := .slot 0 } (.imm 0)).straight = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end VerifiedCC.Backend.X64.RulesTests
