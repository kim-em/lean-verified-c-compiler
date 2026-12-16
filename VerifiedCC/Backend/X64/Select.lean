/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx

/-!
# Baseline instruction selection: `Cfg` to `Mx`

docs/design/COMPILER-ARCH.md, *Instruction selection*. A total function,
structurally recursive, with no error type: every instruction of `Cfg` at
every type has a baseline tile (PLAN.md: selection never depends on a
side condition holding). Milestone 7 replaces the tiling by rules in a
DSL with a coverage check; these tiles are its baseline rules.

**Registers.** Each temporary of `Cfg` becomes one virtual register
(`tempReg`, injective in the temporary's type and index), block
parameters become `Mx` block parameters, slots are kept. A tile's
intermediate values go to scratch registers (`tmpReg k`), numbered from 0
in each tile and threaded through it, so that a subexpression's tile
never overwrites a value an enclosing tile still needs. The function's
arguments arrive in parameter registers (`paramReg i`). The three
families are disjoint (`id` modulo 3).

**Tiles.** Pure expressions compute into an operand (a register or an
immediate, never memory): a temporary is its register, a constant an
immediate, the null pointer the immediate 0. Integer operators at their
width (signed overflow is undefined in `Cfg`, so the wrapping machine
operation refines it); division and remainder as `Mx.div` (`Cfg`'s
undefined cases are where it is undefined); shifts as `Mx.shift`
(arithmetic for signed types; the hardware's masking is irrelevant
wherever `Cfg` is defined, as the count is then below the width);
comparisons fused with their test in `setcc`, at the signedness of
their type; narrowing conversions are no code (the value is the low
bits), widening ones `movx` by the source's signedness. Symbol and slot
addresses are `lea` of `Base.sym` and `Base.slot`; a load or store
through a symbol or slot address uses it as the memory operand's base.
Pointer operations are integer ones: `ptrAdd` a 64-bit multiply and add,
`ptrCmp` an unsigned `setcc`, `ptrDiff` the exact distance divided by the
scale rounding down, by unsigned 64-bit operations that never fault,
`ptrToInt` a `mov` at the integer's width, `intToPtr` a `movx` by the
integer's signedness, `ptrTruth` a `setcc ne` against 0, `copy` a
`mov` from the source and a `store` to the destination for every eight
bytes, then for every byte left (`selCopy`; a `mov` to a scratch
register for 0 bytes).
Calls are `Mx.call` (direct) and `Mx.callInd`; slot `alloc` and `free`
have no code.

**Functions.** A new entry block (label one above every label of the
function) zeroes the register of every temporary the function mentions
(the flat `Cfg` semantics' temporaries start at zero), stores each
argument into its parameter slot (the flat `Cfg` semantics' entry: the
parameter slots hold the arguments) and jumps to `Cfg`'s entry.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR

namespace Select

/-- A code for each integer and pointer type (`Temp`s of different types
are different temporaries). -/
def styCode : Sty → Nat
  | .int .b8 s => cond s 1 0
  | .int .b16 s => cond s 3 2
  | .int .b32 s => cond s 5 4
  | .int .b64 s => cond s 7 6
  | .ptr | .flt _ => 8

/-- The register number of temporary `i` of type `t`. Integer and pointer
temporaries take the multiples of 3, scratch registers the numbers 1
modulo 3 (`tmpReg`), and the arguments and floating temporaries share
the numbers 2 modulo 3, alternately (`paramReg`). So a function with no
floating temporary keeps the numbers of its temporaries and scratch
registers; only the argument registers' numbers double (`6 i + 2`). The
spill area of `spillAll`, which reserves a slot for every number up to
the highest one used, grows only when an argument register has the
highest number (a function with many parameters and few temporaries: six
unused parameters take it from 18 slots to 33). The pipeline runs the
register allocator (`Regalloc.unit`) before emission. It renames the
registers, so this numbering does not reach the frames. -/
def tempId : Sty → Nat → Nat
  | .int w s, i => 3 * (9 * i + styCode (.int w s))
  | .ptr, i => 3 * (9 * i + 8)
  | .flt .f32, i => 12 * i + 5
  | .flt .f64, i => 12 * i + 11

/-- A temporary's register number is a multiple of 3 (an integer or a
pointer) or 5 modulo 6 (a floating one). -/
theorem tempId_mod (t : Sty) (i : Nat) : tempId t i % 3 = 0 ∨ tempId t i % 6 = 5 := by
  rcases t with ⟨w, s⟩ | _ | f
  · left; simp only [tempId]; omega
  · left; simp only [tempId]; omega
  · right; cases f <;> simp only [tempId] <;> omega

/-- The register of temporary `x` of type `t`. -/
def tempReg {t : Sty} (x : Temp t) : Mx.VReg := ⟨tempId t x.idx⟩

/-- The `k`-th scratch register of a tile. -/
def tmpReg (k : Nat) : Mx.VReg := ⟨3 * k + 1⟩

/-- The register of the `i`-th argument. -/
def paramReg (i : Nat) : Mx.VReg := ⟨6 * i + 2⟩

/-- Code, its result operand, and the next free scratch index. -/
abbrev Tile := List Mx.Instr × Mx.Opnd × Nat

/-- Put a tile's result in a register (an immediate is moved into the
next scratch register). -/
def toReg : Tile → List Mx.Instr × Mx.VReg × Nat
  | (is, .reg r, k) => (is, r, k)
  | (is, o, k) => (is ++ [.mov .b64 (tmpReg k) o], tmpReg k, k + 1)

/-- The condition code of a comparison at a signedness. -/
def cmpCond (s : Bool) : Cmp → Mx.Cond
  | .eq => .e
  | .ne => .ne
  | .lt => if s then .l else .b
  | .le => if s then .le else .be
  | .gt => if s then .g else .a
  | .ge => if s then .ge else .ae

/-- The ALU operation of an integer operator; `none` for division and
remainder, which have their own tile. -/
def aluOf : IntBin → Option Mx.Alu
  | .add => some .add
  | .sub => some .sub
  | .mul => some .imul
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .div | .rem => none

/-! ### No floating point (the floats slice)

Selection does not take floating point yet (docs/design/FLOATS.md,
section 16, step 6): a function it selects has no floating type in its
signature, parameters, block parameters, call signatures, edge arguments
or returned values, and no floating operation in its code. (A temporary of
a floating type that only moves between memory and temporaries would
select correctly at its width; the types that cross a call or a return
are the ones the ABI passes in other registers.) -/

/-- No floating operation. -/
def exprFltFree : {t : Sty} → Expr t → Bool
  | _, .temp _ => true
  | _, .const _ | _, .sym _ | _, .slot _ | _, .null => true
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => exprFltFree a && exprFltFree b
  | _, .un _ a | _, .lnot a | _, .conv a => exprFltFree a
  | _, .fconst _ | _, .fneg _ | _, .fcmp .. | _, .ftruth _ | _, .itof _ | _, .ftoi _ => false

def aexprFltFree (e : AExpr) : Bool := !e.1.isFlt && exprFltFree e.2

def calleeFltFree : Callee → Bool
  | .direct _ => true
  | .indirect p => exprFltFree p

def sigFltFree (sig : Sig) : Bool := sig.params.all (!·.isFlt) && sig.ret.all (!·.isFlt)

/-- An instruction with no floating operation, and a call with no
floating type in its signature (so none in its arguments or destination,
which `Instr.sigOk` makes the signature's). -/
def instrFltFree : Instr → Bool
  | .set _ e | .load _ e _ => exprFltFree e
  | .store p v _ | .init p v _ => exprFltFree p && exprFltFree v
  | .ptrAdd _ p k _ _ => exprFltFree p && exprFltFree k
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ => exprFltFree p && exprFltFree q
  | .ptrToInt _ p | .ptrTruth _ p => exprFltFree p
  | .intToPtr _ e => exprFltFree e
  | .call _ f sig args => calleeFltFree f && sigFltFree sig && args.all (exprFltFree ·.2)
  | .farith .. | .fconv .. => false

def instFltFree : Cfg.Inst → Bool
  | .op i => instrFltFree i
  | .alloc _ | .free _ => true

def edgeFltFree (e : Cfg.Edge) : Bool := e.args.all aexprFltFree

def termFltFree : Cfg.Term → Bool
  | .jump e => edgeFltFree e
  | .branch c t f => exprFltFree c && edgeFltFree t && edgeFltFree f
  | .ret v => v.all aexprFltFree
  | .trap => true

/-- A function with no floating type or operation. -/
def funcFltFree (f : Cfg.Func) : Bool :=
  sigFltFree f.sig && f.params.all (!·.2.isFlt) &&
    f.blocks.all fun lb => lb.2.params.all (!·.1.isFlt) && lb.2.body.all instFltFree && termFltFree lb.2.term

/-- The tile of a pure expression, with scratch registers from `k`. -/
def selExpr : {t : Sty} → Expr t → Nat → Tile
  | _, .temp x, k => ([], .reg (tempReg x), k)
  | _, .const v, k => ([], .imm (v.setWidth 64), k)
  | _, .bin (w := w) (s := s) op a b, k =>
      let (ia, ra, k₁) := toReg (selExpr a k)
      match aluOf op with
      | some alu =>
          let (ib, ob, k₂) := selExpr b k₁
          let d := tmpReg k₂
          (ia ++ ib ++ [.alu alu w d ra ob], .reg d, k₂ + 1)
      | none =>
          let (ib, rb, k₂) := toReg (selExpr b k₁)
          let d := tmpReg k₂
          let q := if op = .div then some d else none
          let r := if op = .div then none else some d
          (ia ++ ib ++ [.div s w q r ra rb], .reg d, k₂ + 1)
  | _, .shift (w := w) (s := s) op a n, k =>
      let (ia, ra, k₁) := toReg (selExpr a k)
      let (ib, ob, k₂) := selExpr n k₁
      let d := tmpReg k₂
      let sop : Mx.ShiftOp := match op with
        | .shl => .shl
        | .shr => if s then .sar else .shr
      (ia ++ ib ++ [.shift sop w d ra ob], .reg d, k₂ + 1)
  | _, .un (w := w) op a, k =>
      let (ia, ra, k₁) := toReg (selExpr a k)
      let d := tmpReg k₁
      let i : Mx.Instr := match op with
        | .neg => .neg w d ra
        | .not => .not w d ra
      (ia ++ [i], .reg d, k₁ + 1)
  | _, .cmp (w := w) (s := s) op a b, k =>
      let (ia, ra, k₁) := toReg (selExpr a k)
      let (ib, ob, k₂) := selExpr b k₁
      let d := tmpReg k₂
      (ia ++ ib ++ [.setcc w (cmpCond s op) d ra ob], .reg d, k₂ + 1)
  | _, .lnot (w := w) a, k =>
      let (ia, ra, k₁) := toReg (selExpr a k)
      let d := tmpReg k₁
      (ia ++ [.setcc w .e d ra (.imm 0)], .reg d, k₁ + 1)
  | _, .conv (w := w) (w' := w') (s := s) a, k =>
      let (ia, oa, k₁) := selExpr a k
      if w'.n ≤ w.n then (ia, oa, k₁)
      else
        let d := tmpReg k₁
        (ia ++ [.movx (if s then .sign else .zero) w d oa], .reg d, k₁ + 1)
  | _, .sym g, k => ([.lea (tmpReg k) { base := .sym g }], .reg (tmpReg k), k + 1)
  | _, .slot s, k => ([.lea (tmpReg k) { base := .slot s }], .reg (tmpReg k), k + 1)
  | _, .null, k => ([], .imm 0, k)
  -- The floats slice: selection does not take floating point yet; the
  -- pipeline refuses a unit with a floating operation before selection
  -- (`FuncExtra.fltFree`, part of `ShapeExtra`), so these placeholder
  -- tiles, which compute nothing, are never run on compiled code.
  | _, .fconst _, k | _, .fneg _, k | _, .fcmp .., k | _, .ftruth _, k | _, .itof _, k | _, .ftoi _, k =>
      ([], .imm 0, k)

/-- The memory operand of a pointer expression: a symbol or slot address
directly, otherwise the register holding the pointer. -/
def selAddr (p : Expr .ptr) (k : Nat) : List Mx.Instr × Mx.Addr × Nat :=
  match p with
  | .sym g => ([], { base := .sym g }, k)
  | .slot s => ([], { base := .slot s }, k)
  | p =>
      let (is, r, k') := toReg (selExpr p k)
      (is, { base := .reg r }, k')

/-- The signedness of a scalar type's values (pointers: unsigned). -/
def stySigned : Sty → Bool
  | .int _ s => s
  | .ptr | .flt _ => false

/-- Compute a list of expressions into registers, with their widths and
signedness. -/
def selArgs : List AExpr → Nat → List Mx.Instr × List Mx.Arg × Nat
  | [], k => ([], [], k)
  | ⟨t, e⟩ :: es, k =>
      let (ie, r, k₁) := toReg (selExpr e k)
      let (is, rs, k₂) := selArgs es k₁
      (ie ++ is, ⟨Mx.width t, stySigned t, r⟩ :: rs, k₂)

/-- The register of the destination of a call, with its width. -/
def selDst : Option ATemp → Option (Bits × Mx.VReg)
  | none => none
  | some ⟨t, x⟩ => some (Mx.width t, tempReg x)

/-- Copy `q` pieces of width `w` from `[rs + o]` to `[rd + o]` and up
through the scratch register `t` (`Cfg.copyPieces`). -/
def selPieces (w : Bits) (rd rs t : Mx.VReg) : Nat → Nat → List Mx.Instr
  | _, 0 => []
  | o, q + 1 => .mov w t (.mem { base := .reg rs, disp := o }) ::
      .store w { base := .reg rd, disp := o } (.reg t) :: selPieces w rd rs t (o + w.bytes) q

/-- Copy `n` bytes from `[rs]` to `[rd]` through `t`, in the order of the
flat semantics (`Cfg.copyBytes`): eight bytes at a time while at least
eight remain, then one at a time. A copy of 0 bytes is a `mov` of `rd`
into `t`, which changes nothing but the scratch register, so that no
instruction's tile is empty. -/
def selCopy (rd rs t : Mx.VReg) (n : Nat) : List Mx.Instr :=
  if n = 0 then [.mov .b64 t (.reg rd)]
  else selPieces .b64 rd rs t 0 (n / 8) ++ selPieces .b8 rd rs t (8 * (n / 8)) (n % 8)

/-- The tile of an instruction. -/
def selInstr : Instr → List Mx.Instr
  | .set (t := t) x e =>
      let (is, o, _) := selExpr e 0
      is ++ [.mov (Mx.width t) (tempReg x) o]
  | .load (t := t) x p _ =>
      let (is, a, _) := selAddr p 0
      is ++ [.mov (Mx.width t) (tempReg x) (.mem a)]
  | .store (t := t) p v _ =>
      let (ip, a, k) := selAddr p 0
      let (iv, o, _) := selExpr v k
      ip ++ iv ++ [.store (Mx.width t) a o]
  -- An initialisation is a store in the compiled image (see `FAct.instr`).
  | .init (t := t) p v _ =>
      let (ip, a, k) := selAddr p 0
      let (iv, o, _) := selExpr v k
      ip ++ iv ++ [.store (Mx.width t) a o]
  | .ptrAdd x p n scale _ =>
      let (ip, rp, k₁) := toReg (selExpr p 0)
      let (iN, rn, k₂) := toReg (selExpr n k₁)
      let t := tmpReg k₂
      ip ++ iN ++ [.alu .imul .b64 t rn (.imm (BitVec.ofNat 64 scale)), .alu .add .b64 (tempReg x) rp (.reg t)]
  | .ptrCmp x op p q =>
      let (ip, rp, k₁) := toReg (selExpr p 0)
      let (iq, oq, _) := selExpr q k₁
      ip ++ iq ++ [.setcc .b64 (cmpCond false op) (tempReg x) rp oq]
  | .ptrDiff x p q scale =>
      let (ip, rp, k₁) := toReg (selExpr p 0)
      let (iq, rq, k₂) := toReg (selExpr q k₁)
      -- The exact distance `p - q` over the integers, divided by `scale`
      -- rounding down: with `M` all ones when `p < q` (unsigned) and zero
      -- otherwise, it is `((p - q) ^ M) / scale ^ M` in unsigned 64-bit
      -- arithmetic (`ptrDiff_math`), which never faults.
      let d := tmpReg k₂
      let c := tmpReg (k₂ + 1)
      let mk := tmpReg (k₂ + 2)
      let y := tmpReg (k₂ + 3)
      let sc := tmpReg (k₂ + 4)
      let u := tmpReg (k₂ + 5)
      ip ++ iq ++ [.alu .sub .b64 d rp (.reg rq), .setcc .b64 .b c rp (.reg rq), .neg .b64 mk c,
        .alu .xor .b64 y d (.reg mk), .mov .b64 sc (.imm (BitVec.ofNat 64 scale)),
        .div false .b64 (some u) none y sc, .alu .xor .b64 (tempReg x) u (.reg mk)]
  | .ptrToInt (w := w) x p =>
      let (ip, op, _) := selExpr p 0
      ip ++ [.mov w (tempReg x) op]
  | .intToPtr (w := w) (s := s) x e =>
      let (ie, oe, _) := selExpr e 0
      ie ++ [if w = .b64 then .mov .b64 (tempReg x) oe else .movx (if s then .sign else .zero) w (tempReg x) oe]
  | .ptrTruth x p =>
      let (ip, rp, _) := toReg (selExpr p 0)
      ip ++ [.setcc .b64 .ne (tempReg x) rp (.imm 0)]
  | .copy d s n =>
      let (id, rd, k₁) := toReg (selExpr d 0)
      let (is, rs, k₂) := toReg (selExpr s k₁)
      id ++ is ++ selCopy rd rs (tmpReg k₂) n
  | .call dst (.direct f) _ args =>
      let (ia, rs, _) := selArgs args 0
      ia ++ [.call f rs (selDst dst)]
  | .call dst (.indirect p) _ args =>
      let (ip, rp, k₁) := toReg (selExpr p 0)
      let (ia, rs, _) := selArgs args k₁
      ip ++ ia ++ [.callInd rp rs (selDst dst)]
  -- Not selected yet (see `selExpr`).
  | .farith .. | .fconv .. => []

/-- The tile of a block instruction: slot lifetimes have no code. -/
def selInst : Cfg.Inst → List Mx.Instr
  | .op i => selInstr i
  | .alloc _ | .free _ => []

/-- An edge: its arguments computed into registers first. -/
def selEdge (e : Cfg.Edge) (k : Nat) : List Mx.Instr × Mx.Edge × Nat :=
  let (is, rs, k') := selArgs e.args k
  (is, { target := e.target, args := rs.map (·.reg) }, k')

/-- The code before a terminator, and the terminator. -/
def selTerm : Cfg.Term → List Mx.Instr × Mx.Term
  | .jump e =>
      let (is, e', _) := selEdge e 0
      (is, .jmp e')
  | .branch (w := w) c t f =>
      let (ic, rc, k₁) := toReg (selExpr c 0)
      let (it, et, k₂) := selEdge t k₁
      let (iF, ef, _) := selEdge f k₂
      (ic ++ it ++ iF, .br w .ne rc (.imm 0) et ef)
  | .ret none => ([], .ret none)
  | .ret (some ⟨t, e⟩) =>
      let (is, r, _) := toReg (selExpr e 0)
      (is, .ret (some (Mx.width t, r)))
  | .trap => ([], .trap)

def selBlock (b : Cfg.Block) : Mx.Block :=
  let (it, t) := selTerm b.term
  { params := b.params.map (fun x => tempReg x.2), body := b.body.flatMap selInst ++ it, term := t }

/-- The label of the new entry block: above every label of the function. -/
def entryLabel (f : Cfg.Func) : Label := (f.blocks.map (·.1)).foldl max 0 + 1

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

/-- The temporaries a function mentions, each once. -/
def funcTemps (f : Cfg.Func) : List (Nat × Sty) := (f.blocks.flatMap (blockTemps ·.2)).eraseDups

/-- Set the register of every temporary of the function to zero: the flat
`Cfg` semantics starts an activation with every temporary zero
(`FTemps.zero`), and an `Mx` activation's registers hold anything. -/
def zeroTemps (f : Cfg.Func) : List Mx.Instr :=
  (funcTemps f).map fun p => .mov (Mx.width p.2) (tempReg (⟨p.1⟩ : Temp p.2)) (.imm 0)

/-- Store each argument into its parameter slot. -/
def paramStores (f : Cfg.Func) : List Mx.Instr :=
  f.params.zipIdx.map fun p => .store (Mx.width p.1.2) { base := .slot p.1.1 } (.reg (paramReg p.2))

/-- The new entry block: zero the temporaries' registers, store each
argument into its parameter slot, then jump to `Cfg`'s entry. -/
def entryBlock (f : Cfg.Func) : Mx.Block :=
  { params := [],
    body := zeroTemps f ++ paramStores f,
    term := .jmp { target := f.entry, args := [] } }

def selFunc (f : Cfg.Func) : Mx.Func :=
  { name := f.name, sig := f.sig, slots := f.slots,
    params := f.params.zipIdx.map fun p => (Mx.width p.1.2, paramReg p.2),
    entry := entryLabel f,
    blocks := (entryLabel f, entryBlock f) :: f.blocks.map fun lb => (lb.1, selBlock lb.2) }

end Select

/-- Select one unit. Total, and correct only for a unit with both of
`Select.correct`'s premises on the CFG: `Cfg.Ok` (the CFG's own
well-formedness: every edge to a block of the function, with its arity,
the entry block, declared slots, parameters matching the signature) and
`ShapeExtra` (`Proof/Select/Ok.lean`: distinct block parameters and function names,
declared slots, and `FuncExtra`, which includes having no floating
operation). `ShapeExtra` is no substitute for `Cfg.Ok`. In the compile
pipeline, linearisation gives `Cfg.Ok` (`Linearise.ok`), and the pipeline
refuses a unit without `ShapeExtra` (`checkLinearised`) before
selecting. Called directly on a unit without either, `select` may give
wrong code: a jump to a missing label, or a placeholder for a floating
operation. -/
def select (u : Cfg.Unit) : Mx.Unit :=
  { target := u.target, globals := u.globals, decls := u.decls, funcs := u.funcs.map Select.selFunc }

end VerifiedCC.Backend.X64
