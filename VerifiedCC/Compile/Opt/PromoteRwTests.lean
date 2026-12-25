/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.PromoteRw
import VerifiedCC.Compile.Opt.PromoteSelTests

/-!
# Tests of slot promotion's rewrite (`Compile/Opt/PromoteRw.lean`, M3-c-2)

C programs through the middle end (`SsaTests.middleOf`), then the
rewrite (`rwFunc`) and the pass's body (`promoteBody`, the rewrite in
SSA form):

* the memory loads before and after (`loadCount`): every replaced load
  gone, as `PromoteSelTests` counts them (`inc`, `loop`, `deep`,
  `copyLoop`, `tern`, `sw`, `bothArms`; the loads left read parameter
  slots, which are not candidates), none where no load is replaced
  (`readFirst`, `fromParam`, `fromCall`, `mixArms`), and the pass reports
  a change exactly when one is;
* SSA construction's premises on the rewrite's output, as
  `Proof/Opt/PromoteRw.lean` proves them (`funcOk_rwFuncWith`,
  `params_rwFuncWith`): the checker (`Cfg.checkFunc`, `checkFunc_iff`)
  accepts it, and every block's parameters are distinct, before and
  after SSA construction.

By hand: a write sets the candidate's temporary to its value converted
to the candidate's type (`roundExpr`), so an integer temporary holding a
value outside its type's range (`u8` holding 300) gives the temporary
the value a load of the stored byte reads back (44); a write whose value
`detE` does not certify sets no temporary.
-/

namespace VerifiedCC.Compile.Opt.PromoteRwTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.SsaTests VerifiedCC.Compile.Opt.PromoteTests
open VerifiedCC.Compile.Opt.PromoteSelTests

/-- The loads before and after the rewrite, whether the pass reports a
change, and SSA construction's premises on the rewrite's output and on
the pass's body. -/
def rwSumm (src fname : String) : Option (Nat × Nat × Bool × Bool) :=
  match middleOf src with
  | .ok g => (g.funcs.find? (·.name.name == fname)).map fun f =>
    let f' := rwFunc f
    let nd (h : Func) : Bool := h.blocks.all fun lb => lb.2.params.Nodup
    let changed := match promote.run (promote.prep g) f with
      | .changed .. => true
      | _ => false
    (loadCount f, loadCount f', changed,
      checkFunc f' && nd f' && checkFunc (promoteBody f) && nd (promoteBody f))
  | .error _ => none

/-! ### The replaced loads gone -/

#guard rwSumm inc "inc" == some (2, 0, true, true)
#guard rwSumm loop "loop" == some (6, 1, true, true)
#guard rwSumm deep "deep" == some (10, 2, true, true)
#guard rwSumm copyLoop "copyLoop" == some (6, 1, true, true)
#guard rwSumm tern "tern" == some (2, 1, true, true)
#guard rwSumm sw "sw" == some (2, 1, true, true)
#guard rwSumm bothArms "bothArms" == some (2, 1, true, true)

/-! ### No load replaced: no change -/

#guard rwSumm readFirst "readFirst" == some (2, 2, false, true)
#guard rwSumm fromParam "fromParam" == some (2, 2, false, true)
#guard rwSumm fromCall "fromCall" == some (2, 2, false, true)
#guard rwSumm mixArms "mixArms" == some (3, 3, false, true)

/-! ### A value outside its type's range -/

/-- A `u8` temporary, claimed determinate. -/
def x8 : Temp u8 := ⟨5⟩
def cU : Cand := { slot := 0, idx := 0, ty := u8, decl := ucD }
def CU : Std.HashMap SlotId Cand := candTab [cU]
def DU : Claims := cl [⟨u8, x8⟩]
def stU : St := ⟨1, 0, 0⟩

/- The store of `x8` also sets the candidate's temporary (index `9 + 0`)
to `x8` converted to `u8`; unclaimed, it sets none (`det_write_fail`). -/
#guard reprStr (rwInstP CU DU 9 stU (.op (.store (.slot 0) (.temp x8) 1))) ==
  reprStr ([.op (.store (.slot 0) (.temp x8) 1), .op (.set (promT 9 cU u8) (.conv (.temp x8)))] : List Inst)
#guard reprStr (rwInstP CU {} 9 stU (.op (.store (.slot 0) (.temp x8) 1))) ==
  reprStr ([.op (.store (.slot 0) (.temp x8) 1)] : List Inst)

/-- `x8` holding 300: the temporary gets 44. -/
def ρU : Cfg.Temps := fun y => if y = ⟨u8, x8⟩ then .int 300 else .undef
example : (roundExpr u8 (.temp x8)).eval { sym := fun _ => none, slot := fun _ => none } ρU = some (.int 44) := by
  decide

/-- The byte a store of 300 at `u8` writes (`Mem.encode`), read back
unsigned (`Mem.Decode`'s integer case, `intOfBytes`): 44, the
temporary's value (`PromoteRound.load_roundTrip`). -/
example : C.Mem.encode (chunkOf u8) (.int 300) = some ((C.bytesOfInt 1 300).map .int) := by decide
example : C.intOfBytes false (C.bytesOfInt 1 300) = 44 := by decide


end VerifiedCC.Compile.Opt.PromoteRwTests
