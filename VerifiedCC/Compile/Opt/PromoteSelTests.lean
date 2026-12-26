/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.PromoteSel
import VerifiedCC.Compile.Opt.PromoteTests

/-!
# Tests of slot promotion's selection (`Compile/Opt/PromoteSel.lean`, M3-c-1)

C programs through the middle end (`SsaTests.middleOf`): the promoted
slots, and how many loads read a temporary (`promoSummary`); the search's
choice passes its check (`selOk`) on each.

* every candidate's load replaced: `inc`, a loop's counter and sum (`loop`, `deep`),
  a pointer from pointer arithmetic on a parameter (`ptrArith`), a copy
  loop whose stores are of values read back from promoted slots (`copyLoop`,
  claims justified circularly), a value from both arms of a branch
  (`bothArms`) or of a conditional expression (`tern`, a block
  parameter's edges' arguments), a `switch` (`sw`);
* loads kept: a read before any store on one path (`readFirst`), a copy
  of a parameter (`fromParam`: a memory load's result is not claimed
  determinate), of a call's result (`fromCall`), a store on one arm of a
  value that is not determinate (`mixArms`);
* not a candidate: a slot whose address is passed (`addrCall`);
* parameters (M3-d-1, with `pm`): promoted integer and enumeration
  parameters, and not an `int` parameter whose address is passed
  (`paddr`) or a pointer parameter; an entry block with no predecessor
  for loops and labels at a function's top, and a parameter refused
  when the entry has one or its slot is not referenced (M3-d-2).

Hand-built choices that the check refuses (`selOk`), each beside one it
accepts where the refusal is not otherwise forced: a claim on a call's
result, on a load the state does not make replaceable, on a block
parameter fed a call's result, on a temporary with no definition (of
one index with a defined one), on a floating temporary, on the temp
entry parameter; a start state saying more than its predecessor gives, a
nonzero entry state; two candidates with one bit, one slot listed twice,
an index not its position, an escaping address, a wrong declaration or
access type. And which loads are replaced, by position, across a `free`
and a new `alloc`, after an initialisation, and of two slots.
-/

namespace VerifiedCC.Compile.Opt.PromoteSelTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.SsaTests VerifiedCC.Compile.Opt.PromoteTests

/-- The promoted slots and replaced loads of the named function, and
whether the search's choice passes its check. -/
def summ (src fname : String) : Option (List SlotId × Nat × Bool) :=
  match middleOf src with
  | .ok g => (g.funcs.find? (·.name.name == fname)).map fun f =>
      let (a, b) := promoSummary f
      (a, b, selOk f (select f))
  | .error _ => none

/-! ### Every candidate's load replaced -/

#guard summ inc "inc" == some ([0], 2, true)
#guard summ loop "loop" == some ([1, 2], 5, true)
def deep := "int deep(int n) { int s = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) s += i * j; return s; }"
#guard summ deep "deep" == some ([1, 2, 3], 8, true)
def ptrArith := "int *ptrArith(int *q) { int *p = q + 1; return p; }"
#guard summ ptrArith "ptrArith" == some ([1], 1, true)
def copyLoop := "int copyLoop(int n) { int x = 1; int y; for (int i = 0; i < n; i++) { y = x; x = y; } return x; }"
#guard summ copyLoop "copyLoop" == some ([1, 2, 3], 5, true)
#guard summ bothArms "bothArms" == some ([1], 1, true)
def tern := "int tern(int c) { int x = c ? 3 : 4; return x; }"
#guard summ tern "tern" == some ([1], 1, true)
/- `tern`'s value reaches its store through a block parameter. -/
#guard match middleOf tern with
  | .ok g => g.funcs.any fun f => f.blocks.any fun lb => !lb.2.params.isEmpty
  | .error _ => false
def sw := "long sw(int c) { long r = 0; switch (c) { case 1: r = 5; break; case 2: r = 7; break; default: r = 9; } return r; }"
#guard summ sw "sw" == some ([1], 1, true)

/-! ### Loads kept -/

#guard summ readFirst "readFirst" == some ([1], 0, true)
def fromParam := "int fromParam(int p) { int x = p; return x; }"
#guard summ fromParam "fromParam" == some ([1], 0, true)
def fromCall := "int g(void); int fromCall(void) { int x = g(); return x + x; }"
#guard summ fromCall "fromCall" == some ([0], 0, true)
def mixArms := "int mixArms(int c, int p) { int x = 1; if (c) x = p; return x; }"
#guard summ mixArms "mixArms" == some ([2], 0, true)
#guard summ addrCall "addrCall" == some ([], 0, true)

/-! ### Hand-built choices the check refuses -/

def gSig0 : Sig := { params := [], ret := some .cint }
def cand0 : Cand := { slot := 0, idx := 0, ty := .cint, decl := decl (qt intTy) }
/-- Claims on the temporaries `xs`. -/
def cl (xs : List ATemp) : Claims := Std.HashSet.ofList (xs.map tkey)
/-- The replaced loads' count. -/
def nRep (f : Func) (σ : Sel) : Nat := ((σ.replaced f).map (·.2.length)).sum

/-- `alloc`; `*s := 1`; `y := *s`; `x := g()`; `*s := x`; return 1. -/
def callF : Func :=
  oneBlock (decl (qt intTy))
    [.alloc [0], .op plainStore, .op (.load yi (.slot 0) 4 .char),
     .op (.call (some ⟨.cint, xi⟩) (.direct ⟨"g", false⟩) gSig0 []), .op (.store (.slot 0) (.temp xi) 4)]

/-- The block's start state: no instance. -/
def ins0 : Std.HashMap IR.Label St := ({} : Std.HashMap IR.Label St).insert 0 .zero

def good : Sel := { cands := [cand0], claims := cl [⟨.cint, yi⟩], ins := ins0 }
/- The honest choice: `y` claimed, from the replaceable load. -/
#guard selOk callF good && nRep callF good == 1
/- The search finds one that passes. -/
#guard selOk callF (select callF)
/- A claim on the call's result `x`. -/
#guard !selOk callF { good with claims := cl [⟨.cint, yi⟩, ⟨.cint, xi⟩] }
/- A claim on a load before any store. -/
def loadFirstC : Func := oneBlock (decl (qt intTy)) [.alloc [0], .op plainLoad, .op plainStore]
#guard selOk loadFirstC { good with claims := {} }
#guard !selOk loadFirstC { good with claims := cl [⟨.cint, xi⟩] }
/- A nonzero entry state. -/
#guard !selOk callF { good with ins := ({} : Std.HashMap IR.Label St).insert 0 ⟨1, 1, 1⟩ }
/- A candidate's index not its position. -/
#guard !selOk callF { good with cands := [{ cand0 with idx := 1 }] }
/- A candidate whose address escapes (`x := &s`). -/
#guard !selOk (oneSlot (decl (qt intTy)) (more := [.set xp (.slot 0)])) { good with claims := {} }

/-! #### Two slots: one bit each, and each slot once -/

def decl1 : SlotDecl := { decl (qt intTy) with id := 1 }
def cand1 : Cand := { slot := 1, idx := 1, ty := .cint, decl := decl1 }
def twoSlots : Func :=
  fn [decl (qt intTy), decl1]
    [(0, { params := [], body := [.alloc [0, 1], .op plainStore, .op plainLoad,
             .op (.store (.slot 1) one 4), .op (.load yi (.slot 1) 4 .char)], term := ret1 })]
def twoSel (cs : List Cand) : Sel := { cands := cs, claims := cl [⟨.cint, xi⟩, ⟨.cint, yi⟩], ins := ins0 }
#guard selOk twoSlots (twoSel [cand0, cand1]) && nRep twoSlots (twoSel [cand0, cand1]) == 2
/- The second at the first's bit. -/
#guard !selOk twoSlots (twoSel [cand0, { cand1 with idx := 0 }])
/- One slot twice, the shadowed entry at another type (its accesses not
checked against it). -/
#guard !selOk twoSlots (twoSel [cand0, cand1, { cand0 with idx := 2, ty := .int .b32 false }])

/-! #### The declaration and the access type -/

/- A declaration of alignment 8: its own candidate passes; a candidate
that says alignment 4 (the accesses still dividing it) does not. -/
def al8 : SlotDecl := { decl (qt intTy) with align := 8 }
def al8F : Func := oneSlot al8
#guard selOk al8F { good with cands := [{ cand0 with decl := al8 }], claims := cl [⟨.cint, xi⟩] }
#guard !selOk al8F { good with cands := [cand0], claims := cl [⟨.cint, xi⟩] }
/- Unsigned accesses (the load in a second block): an unsigned candidate
passes, a signed one, of the same width, does not; and the other way. -/
def xu' : Temp (.int .b32 false) := ⟨7⟩
def u32 : Sty := .int .b32 false
def acrossU (st : IR.Instr) (ld : IR.Instr) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0], .op st], term := .jump { target := 1, args := [] } }),
     (1, { params := [], body := [.op ld], term := ret1 })]
def uF := acrossU (.store (.slot 0) (.const (w := .b32) (s := false) (BitVec.ofNat 32 1)) 4) (.load xu' (.slot 0) 4 .char)
def insU (b : Nat) : Std.HashMap IR.Label St := ins0.insert 1 ⟨1, 1, b⟩
#guard selOk uF { cands := [{ cand0 with ty := u32 }], claims := cl [⟨u32, xu'⟩], ins := insU 1 }
#guard !selOk uF { cands := [cand0], claims := {}, ins := insU 1 }
#guard !selOk (acrossU plainStore plainLoad) { cands := [{ cand0 with ty := u32 }], claims := {}, ins := insU 1 }

/-! #### The start states -/

/- A start state saying more than the predecessor gives: block 1's state
claims `set` for slot 0, which block 0 does not store. -/
def twoB : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0]], term := .jump { target := 1, args := [] } }),
     (1, { params := [], body := [.op plainLoad], term := ret1 })]
#guard selOk twoB { cands := [cand0], claims := {}, ins := ins0.insert 1 ⟨1, 0, 0⟩ }
#guard !selOk twoB { cands := [cand0], claims := {}, ins := ins0.insert 1 ⟨1, 1, 1⟩ }

/-! #### The claims' temporaries -/

/- A block parameter claimed, whose edge passes a call's result: refused;
with a constant: accepted. -/
def paramB (arg : Expr .cint) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.op (.call (some ⟨.cint, xi⟩) (.direct ⟨"g", false⟩) gSig0 [])],
           term := .jump { target := 1, args := [⟨.cint, arg⟩] } }),
     (1, { params := [⟨.cint, yi⟩], body := [], term := ret1 })]
#guard !selOk (paramB (.temp xi)) { cands := [], claims := cl [⟨.cint, yi⟩], ins := ins0 }
#guard selOk (paramB one) { cands := [], claims := cl [⟨.cint, yi⟩], ins := ins0 }

/- A temporary with no definition (`u8#2`, beside the defined `ptr#2` of
one index) initialising a one-byte slot: no claim on it passes, so its
load stays a memory load (a `char` load may pick the byte the
temporary's `.undef` would not give). -/
def u8 : Sty := .int .b8 false
def ub : Temp u8 := ⟨2⟩
def ub3 : Temp u8 := ⟨3⟩
def ucD : SlotDecl := decl (qt (.int .uchar)) 1
def undefF : Func := oneBlock ucD [.alloc [0], .op (.init (.slot 0) (.temp ub) 1), .op (.load ub3 (.slot 0) 1 .char)]
def ucC : Cand := { slot := 0, idx := 0, ty := u8, decl := ucD }
#guard selOk undefF { cands := [ucC], claims := cl [⟨.ptr, pp⟩], ins := ins0 }
#guard nRep undefF { cands := [ucC], claims := cl [⟨.ptr, pp⟩], ins := ins0 } == 0
#guard !selOk undefF { cands := [ucC], claims := cl [⟨.ptr, pp⟩, ⟨u8, ub⟩], ins := ins0 }
#guard selOk undefF (select undefF) && nRep undefF (select undefF) == 0
/- A floating temporary is never claimed (`f64#1 := f64#1`). -/
def f64 : Sty := .flt .f64
def fx : Temp f64 := ⟨1⟩
def fltSelf : Func := oneBlock (decl (qt intTy)) [.op (.set fx (.temp fx))]
#guard !selOk fltSelf { cands := [], claims := cl [⟨f64, fx⟩], ins := ins0 }
#guard selOk fltSelf (select fltSelf) && !(select fltSelf).claims.contains (tkey ⟨f64, fx⟩)
/- The temp entry parameter is never claimed, even with a definition in
a block as well (which `Cfg.SsaIntF` rules out, but the check does not
assume): claimed without the entry parameter, it passes. -/
def resBody : List Inst := [.op (.set xp .null)]
def resF : Func := { oneBlock (decl (qt intTy)) resBody with resParam := some ⟨.ptr, xp⟩ }
#guard selOk (oneBlock (decl (qt intTy)) resBody) { cands := [], claims := cl [⟨.ptr, xp⟩], ins := ins0 }
#guard !selOk resF { cands := [], claims := cl [⟨.ptr, xp⟩], ins := ins0 }
#guard !(select resF).claims.contains (tkey ⟨.ptr, xp⟩)

/-! #### Which loads: lifetimes and two slots, by position -/

/- Positions count `oneBlock`'s leading `pp := null`. A load after a
`free` and a new `alloc` stays (1 `alloc`, 2 store, 3 `free`, 4 `alloc`,
5 load, 6 store, 7 load); an initialisation as the only write makes its
load replaceable. -/
def lifeF : Func :=
  oneBlock (decl (qt intTy))
    [.alloc [0], .op plainStore, .free [0], .alloc [0], .op plainLoad, .op plainStore,
     .op (.load yi (.slot 0) 4 .char)]
#guard (select lifeF).replaced lifeF == [(0, [7])]
#guard selOk lifeF (select lifeF)
def initF : Func := oneBlock (decl (qt intTy)) [.alloc [0], .op (.init (.slot 0) one 4), .op plainLoad]
#guard (select initF).replaced initF == [(0, [3])] && selOk initF (select initF)
/- Slot 0 written, slot 1 not: 0's load replaced, 1's kept; then 1
written with a call's result: its load still kept, and a `plain` load of
0 after both still replaced. -/
def twoLife : Func :=
  fn [decl (qt intTy), decl1]
    [(0, { params := [], body := [.alloc [0, 1], .op plainStore, .op plainLoad,
             .op (.load yi (.slot 1) 4 .char),
             .op (.call (some ⟨.cint, ⟨11⟩⟩) (.direct ⟨"g", false⟩) gSig0 []),
             .op (.store (.slot 1) (.temp (⟨11⟩ : Temp .cint)) 4), .op (.load (⟨12⟩ : Temp .cint) (.slot 1) 4 .char),
             .op (.load (⟨13⟩ : Temp .cint) (.slot 0) 4 .plain)], term := ret1 })]
#guard (select twoLife).replaced twoLife == [(0, [2, 7])]
#guard selOk twoLife (select twoLife)
/- Of a C read-before-write whose slot is not `register`-like
(`_Alignas`): the load stays. -/
#guard summ readFirstAl "readFirstAl" == some ([1], 0, true)

/- A successor no block has (label 99, past `Cfg.Ok`'s premise): both
solvers keep the state its edge gives it, the slot's instance live and
not yet set after `alloc` (the checker's `flowIns`; the selection's
`flowSolveC`, read through `Sel.st`), rather than their defaults (`top`;
`zero`). -/
def danglingF : Func :=
  fn [decl (qt intTy)] [(0, ({ params := [], body := [.alloc [0]], term := .jump ⟨99, []⟩ } : Block))]
#guard flowIns danglingF 0 99 == ⟨true, false⟩
def danglingC : Cand := { slot := 0, idx := 0, ty := .cint, decl := decl (qt intTy) }
#guard
  let ins := flowSolveC danglingF (candTab [danglingC]) (∅ : Claims) .zero ⟨1, 1, 1⟩ ∅
  let σ : Sel := { cands := [danglingC], claims := ∅, ins := ins }
  σ.st 99 == ⟨1, 0, 0⟩ && σ.st 0 == .zero


/-! ### Parameters (M3-d-1; admitted with `pm`, off in the pass)

The selection's choice for C programs through the middle end, with
parameters admitted (what the rewrite then emits, PromoteRwTests'
prologue section tests):
an integer parameter read twice (`pinc`) is a parameter candidate both
of whose loads the choice marks replaceable (the entry's bits,
`entrySt`), and without parameters admitted it is no candidate; a
parameter copied into a local (`fromParam`) makes the local's load
replaceable too; a parameter written then read (`pw`); an enumeration
parameter (`pe`); parameters of two widths (`pl`); two parameters and a
local (`pa`); a write of a call's result ending the binding's value
(`pk`), a join with such a write (`pj`), a read in a successor (`ps`).
Not a candidate: an `int` parameter whose address is passed to a call
(`paddr`; the slot's privacy, M3-c's occurrence rule), and a pointer
parameter (`pp`; left out of M3-d-1 and M3-d-2). -/

/-- The candidates (slot and whether a parameter's) and replaced loads of
the named function's selection with or without parameters (`pm`), and
whether the search's choice passes its check. -/
def summP (src fname : String) (pm : Bool) : Option (List (SlotId × Bool) × Nat × Bool) :=
  match middleOf src with
  | .ok g => (g.funcs.find? (·.name.name == fname)).map fun f =>
      let σ := selection f pm
      (σ.cands.map (fun c => (c.slot, c.par)), ((σ.replaced f).map (·.2.length)).sum, selOk f (select f pm) pm)
  | .error _ => none

def pinc := "int pinc(int p) { return p + p; }"
#guard summP pinc "pinc" true == some ([(0, true)], 2, true)
#guard summP pinc "pinc" false == some ([], 0, true)
#guard summP fromParam "fromParam" true == some ([(0, true), (1, false)], 2, true)
#guard summP fromParam "fromParam" false == some ([(1, false)], 0, true)
#guard summP "int pw(int p) { p = p + 1; return p; }" "pw" true == some ([(0, true)], 2, true)
#guard summP "enum E { A, B }; int pe(enum E e) { return e + e; }" "pe" true == some ([(0, true)], 2, true)
#guard summP "long pl(char c, long l) { return c + l + c; }" "pl" true == some ([(0, true), (1, true)], 3, true)
#guard summP "int pa(int a, int b) { int s = a; s += b; return s * a; }" "pa" true ==
  some ([(0, true), (1, true), (2, false)], 5, true)
/- A write of a value not claimed determinate ends the binding's: the
read of `p` before it and the local's read are replaced, the read after
it kept. -/
#guard summP "int g(void); int pk(int p) { int a = p; p = g(); return a + p; }" "pk" true ==
  some ([(0, true), (1, false)], 2, true)
/- A join of a path that kept the binding's value and one that wrote a
call's result: the read after it kept, only `c`'s replaced. -/
#guard summP "int g(void); int pj(int c, int p) { if (c) p = g(); return p; }" "pj" true ==
  some ([(0, true), (1, true)], 1, true)
/- A parameter first read in a successor block: replaced. -/
#guard summP "int ps(int c, int p) { if (c) return p; return 0; }" "ps" true ==
  some ([(0, true), (1, true)], 2, true)
/-- Whether the named function of `src` has an instruction `pick` accepts. -/
def hasInst (src fname : String) (pick : Inst → Bool) : Bool :=
  match middleOf src with
  | .ok g => g.funcs.any fun f => f.name.name == fname && f.blocks.any fun lb => lb.2.body.any pick
  | .error _ => false
def loadsSlot0 : Inst → Bool
  | .op (.load _ (.slot 0) _ _) => true
  | _ => false
/- The address of `p` passed out: no candidate, with parameters admitted;
the lowered function both loads `p`'s slot and passes its address. -/
def paddr := "void h(int *); int paddr(int p) { h(&p); return p; }"
#guard summP paddr "paddr" true == some ([], 0, true)
#guard hasInst paddr "paddr" loadsSlot0 && hasInst paddr "paddr" fun
  | .op (.call _ _ _ args) => args.any fun a => slotsOf a.2 == [0]
  | _ => false
/- A pointer parameter: no candidate, though its slot is loaded. -/
def ppar := "int *pp(int *q) { return q; }"
#guard summP ppar "pp" true == some ([], 0, true)
#guard hasInst ppar "pp" loadsSlot0

/-! #### Hand-built parameter choices -/

/-- `x := *p; return 1`, `p` the parameter bound at `pt` (by default
`int`) to slot `0` (`ps` the parameters, `d` the slot's declaration). -/
def parF (body : List Inst := [.op plainLoad]) (pt : Sty := .cint) (ps : List (SlotId × Sty) := [(0, pt)])
    (d : SlotDecl := decl (qt intTy)) : Func :=
  let f := fn [d] [(0, { params := [], body, term := ret1 })]
  { f with params := ps, sig := { f.sig with params := ps.map (·.2) } }
def parC : Cand := { cand0 with par := true }
def parIns : Std.HashMap IR.Label St := ({} : Std.HashMap IR.Label St).insert 0 ⟨1, 1, 1⟩
def parSel : Sel := { cands := [parC], claims := cl [⟨.cint, xi⟩], ins := parIns }
/- The honest choice, with parameters admitted: the load replaced. -/
#guard selOk parF parSel true && nRep parF parSel == 1
/- Without parameters admitted. -/
#guard !selOk parF parSel
/- The entry state not the binding's (no instance). -/
#guard !selOk parF { parSel with ins := ins0, claims := {} } true
/- The parameter's slot as a local's candidate. -/
#guard !selOk parF { parSel with cands := [cand0], ins := ins0, claims := {} } true
/- Bound at another type than the candidate's access type. -/
#guard !selOk (parF (pt := .int .b32 false)) parSel true
/- A `free` of the parameter's slot in the body, or an `alloc`. -/
#guard !selOk (parF [.op plainLoad, .free [0]]) parSel true
#guard !selOk (parF [.op plainLoad, .alloc [0]]) parSel true
/- A slot no parameter binds, marked as a parameter's. -/
#guard !selOk (parF (ps := [])) parSel true
/- The address of the parameter's slot passed to a call. -/
def gSigP : Sig := { params := [.ptr], ret := none }
#guard !selOk (parF [.op plainLoad, .op (.call none (.direct ⟨"g", false⟩) gSigP [⟨.ptr, .slot 0⟩])]) parSel true
/- A pointer parameter, loaded at its own type and otherwise as the
honest choice: only the integer restriction refuses it. -/
def ptrParF : Func :=
  parF [.op (.load xp (.slot 0) 8 .plain)] .ptr (d := decl (qt (.pointer (qt intTy))) 8)
def ptrParC : Cand := { slot := 0, idx := 0, ty := .ptr, decl := decl (qt (.pointer (qt intTy))) 8, par := true }
#guard !selOk ptrParF { cands := [ptrParC], claims := cl [⟨.ptr, xp⟩], ins := parIns } true
/- The same at `int`, accepted: the control. -/
#guard selOk parF { cands := [parC], claims := cl [⟨.cint, xi⟩], ins := parIns } true
/- Each of the binding's three entry bits cleared in turn. -/
#guard !selOk parF { parSel with ins := ({} : Std.HashMap IR.Label St).insert 0 ⟨0, 1, 1⟩, claims := {} } true
#guard !selOk parF { parSel with ins := ({} : Std.HashMap IR.Label St).insert 0 ⟨1, 0, 1⟩, claims := {} } true
#guard !selOk parF { parSel with ins := ({} : Std.HashMap IR.Label St).insert 0 ⟨1, 1, 0⟩, claims := {} } true

/-! #### A parameter and a local -/

/-- `x := *p; alloc s; *s := 1; y := *s; return 1`, `p` the parameter at
slot `0`, `s` the local at slot `1`. -/
def parLocF : Func :=
  let f := fn [decl (qt intTy), decl1]
    [(0, { params := [], body := [.op plainLoad, .alloc [1], .op (.store (.slot 1) one 4),
             .op (.load yi (.slot 1) 4 .char)], term := ret1 })]
  { f with params := [(0, .cint)], sig := { f.sig with params := [.cint] } }
def parLocSel (en : St) : Sel :=
  { cands := [parC, cand1], claims := cl [⟨.cint, xi⟩, ⟨.cint, yi⟩],
    ins := ({} : Std.HashMap IR.Label St).insert 0 en }
/- The parameter's bits only: accepted, both loads replaced. -/
#guard selOk parLocF (parLocSel ⟨1, 1, 1⟩) true && nRep parLocF (parLocSel ⟨1, 1, 1⟩) == 2
/- An extra bit for the local, in each mask. -/
#guard !selOk parLocF (parLocSel ⟨3, 1, 1⟩) true
#guard !selOk parLocF (parLocSel ⟨1, 3, 1⟩) true
#guard !selOk parLocF (parLocSel ⟨1, 1, 3⟩) true
/- The search finds the honest choice. -/
#guard selOk parF (select parF true) true && nRep parF (select parF true) == 1

/-! #### The entry block with no predecessor (M3-d-2)

A parameter candidate needs an entry block no edge targets (`entryFree`):
the rewrite's prologue in the entry block then runs once, at the
activation's start. Lowering gives the entry no predecessor even for a
loop or label at the top of the function: for each shape below, the
linearised function's entry (before pruning and SSA construction, whose
`Ssa.pre` would add a fresh entry) and the middle end's have none, and
in the four with a parameter it is still a candidate. A hand-built entry
with a predecessor (a jump, or either arm of a branch) refuses the
parameter, beside the same function whose second block returns or
branches to itself; the search then proposes the local alone. And a
parameter whose slot nothing references (no load: the prologue's load
would be a new reference) is refused. -/

/-- The named function of the linearised unit, before pruning and SSA
construction. -/
def linOf (src fname : String) : Option Func :=
  match Lc.LowerTests.parse src with
  | .ok p => match lower p with
    | .ok lc => (linearise lc).funcs.find? (·.name.name == fname)
    | .error _ => none
  | .error _ => none

/-- Whether the named function's entry has no predecessor, linearised and
after the middle end, and whether its parameter `0` is a parameter
candidate with parameters admitted. -/
def entrySumm (src fname : String) : Option (Bool × Bool × Bool) :=
  match middleOf src, linOf src fname with
  | .ok g, some lf => (g.funcs.find? (·.name.name == fname)).map fun f =>
      (entryFree lf, entryFree f, (selection f true).cands.any fun c => c.slot == 0 && c.par)
  | _, _ => none

#guard entrySumm "int gt(int p) { top: if (p > 0) { p--; goto top; } return p; }" "gt" == some (true, true, true)
#guard entrySumm "int wh(int p) { while (p > 0) p--; return p; }" "wh" == some (true, true, true)
#guard entrySumm "int fe(int p) { for (;;) { if (p > 3) return p; p++; } }" "fe" == some (true, true, true)
#guard entrySumm "int dw(int p) { do p--; while (p > 0); return p; }" "dw" == some (true, true, true)
#guard (entrySumm "void k(void) { L: goto L; }" "k").map (fun r => (r.1, r.2.1)) == some (true, true)

/-- `parF` with a second block, ending in `t`. -/
def parF2 (t : Term) : Func :=
  { parF with blocks := parF.blocks ++ [(1, { params := [], body := [], term := t })] }
def parSel2 : Sel := { parSel with ins := parIns.insert 1 ⟨1, 1, 1⟩ }
def toL (l : IR.Label) : Edge := { target := l, args := [] }
/- The control: the second block returns. -/
#guard selOk (parF2 ret1) parSel2 true
/- The second block jumps to the entry: refused. -/
#guard !entryFree (parF2 (.jump (toL 0)))
#guard !selOk (parF2 (.jump (toL 0))) parSel2 true
/- A branch: the control branches to itself on both arms; with the entry
as either arm, refused. -/
#guard selOk (parF2 (.branch (.temp xi) (toL 1) (toL 1))) parSel2 true
#guard !entryFree (parF2 (.branch (.temp xi) (toL 0) (toL 1)))
#guard !entryFree (parF2 (.branch (.temp xi) (toL 1) (toL 0)))
#guard !selOk (parF2 (.branch (.temp xi) (toL 0) (toL 1))) parSel2 true
#guard !selOk (parF2 (.branch (.temp xi) (toL 1) (toL 0))) parSel2 true
/- No reference of the parameter's slot. -/
#guard !selOk (parF []) { parSel with claims := {} } true
/- `parLocF` with a second block jumping to the entry: the search
proposes the local alone, which the check accepts. -/
def parLocF2 : Func :=
  { parLocF with blocks := parLocF.blocks ++ [(1, { params := [], body := [], term := .jump (toL 0) })] }
#guard (select parLocF true).cands.map (fun c => (c.slot, c.par)) == [(0, true), (1, false)]
#guard (select parLocF2 true).cands.map (fun c => (c.slot, c.par)) == [(1, false)] &&
  selOk parLocF2 (select parLocF2 true) true
/- The entry jumping to itself (one block): refused, beside the control
returning. -/
def parSelf : Func := { parF with blocks := [(0, { params := [], body := [.op plainLoad], term := .jump (toL 0) })] }
#guard !entryFree parSelf && !selOk parSelf parSel true
/- A parameter only stored to (its slot referenced by the store): accepted. -/
#guard selOk (parF [.op (.store (.slot 0) one 4)]) { parSel with claims := {} } true

end VerifiedCC.Compile.Opt.PromoteSelTests
