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

* every load replaced: `inc`, a loop's counter and sum (`loop`, `deep`),
  a pointer from pointer arithmetic on a parameter (`ptrArith`), a copy
  loop whose stores are of values read back from promoted slots (`copyLoop`,
  claims justified circularly), a value from both arms of a branch
  (`bothArms`) or of a conditional expression (`tern`, a block
  parameter's edges' arguments), a `switch` (`sw`);
* loads kept: a read before any store on one path (`readFirst`), a copy
  of a parameter (`fromParam`: a memory load's result is not claimed
  determinate), of a call's result (`fromCall`), a store on one arm of a
  value that is not determinate (`mixArms`);
* not a candidate: a slot whose address is passed (`addrCall`).

Hand-built choices that the check refuses (`selOk`): a claim on a call's
result, a claim on a load the state does not make replaceable, a start
state saying more than its predecessor gives, a nonzero entry state, two
candidates with one bit, a candidate whose address escapes, a candidate
with a wrong declaration.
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

/-! ### Every load replaced -/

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

/-- `alloc`; `*s := 1`; `y := *s`; `x := g()`; `*s := x`; return 1. -/
def callF : Func :=
  oneBlock (decl (qt intTy))
    [.alloc [0], .op plainStore, .op (.load yi (.slot 0) 4 .char),
     .op (.call (some ⟨.cint, xi⟩) (.direct ⟨"g", false⟩) gSig0 []), .op (.store (.slot 0) (.temp xi) 4)]

/-- The block's start state: no instance. -/
def ins0 : Std.HashMap IR.Label St := ({} : Std.HashMap IR.Label St).insert 0 .zero

def good : Sel := { cands := [cand0], claims := ({} : Claims).insert 1, ins := ins0 }
/- The honest choice: `y` (index 1) claimed, from the replaceable load. -/
#guard selOk callF good
/- The search finds it, or one as good. -/
#guard selOk callF (select callF)
/- A claim on the call's result `x` (index 0). -/
#guard !selOk callF { good with claims := ({} : Claims).insert 1 |>.insert 0 }
/- A claim on a load before any store. -/
def loadFirstC : Func := oneBlock (decl (qt intTy)) [.alloc [0], .op plainLoad, .op plainStore]
#guard selOk loadFirstC { good with claims := {} }
#guard !selOk loadFirstC { good with claims := ({} : Claims).insert 0 }
/- A nonzero entry state. -/
#guard !selOk callF { good with ins := ({} : Std.HashMap IR.Label St).insert 0 ⟨1, 1, 1⟩ }
/- Two candidates with one bit (and the second slot undeclared, so also
its declaration). -/
#guard !selOk callF { good with cands := [cand0, { cand0 with slot := 1 }] }
/- A candidate's index not its position. -/
#guard !selOk callF { good with cands := [{ cand0 with idx := 1 }] }
/- A candidate whose address escapes (`x := &s`). -/
#guard !selOk (oneSlot (decl (qt intTy)) (more := [.set xp (.slot 0)])) { good with claims := {} }
/- A candidate with another declaration than the function's. -/
#guard !selOk callF { good with cands := [{ cand0 with decl := decl (qt intTy) 8 }] }
/- A candidate of another type than its accesses'. -/
#guard !selOk callF { good with cands := [{ cand0 with ty := .ptr }] }
/- A start state saying more than the predecessor gives: block 1's state
claims `set` for slot 0, which block 0 does not store. -/
def twoB : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0]], term := .jump { target := 1, args := [] } }),
     (1, { params := [], body := [.op plainLoad], term := ret1 })]
#guard selOk twoB { cands := [cand0], claims := {}, ins := ins0.insert 1 ⟨1, 0, 0⟩ }
#guard !selOk twoB { cands := [cand0], claims := {}, ins := ins0.insert 1 ⟨1, 1, 1⟩ }
/- A block parameter claimed, whose edge passes a call's result: refused;
with a constant: accepted. -/
def paramB (arg : Expr .cint) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.op (.call (some ⟨.cint, xi⟩) (.direct ⟨"g", false⟩) gSig0 [])],
           term := .jump { target := 1, args := [⟨.cint, arg⟩] } }),
     (1, { params := [⟨.cint, yi⟩], body := [], term := ret1 })]
#guard !selOk (paramB (.temp xi)) { cands := [], claims := ({} : Claims).insert 1, ins := ins0 }
#guard selOk (paramB one) { cands := [], claims := ({} : Claims).insert 1, ins := ins0 }

end VerifiedCC.Compile.Opt.PromoteSelTests
