/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.Examples.CallNest

/-!
# naugraph.c:206's condition as the frontend gives it is `fix206Next`'s

A regression check of the shape `fix206Next` (`Examples/CallNest.lean`) claims: the condition of
`refine`'s first `while` (naugraph.c:206-208) in the frontend's tree of naugraph
(`TrackerTheorems.NautyCanonIO.naugraph`, the program the nauty theorems are about; its dump is
/var/tmp/wp4c-scratch/ast206.txt) is `cond206` with `nextelement`'s designator (`nextD`), its
arguments `(active, M, split1)` and `(active, M, -1)` (`actA`, `rdI`, `negOne`) and its type
(`nextFty`), the whole condition compared, `*numcells < n` included; only the source positions,
`D1`'s right operand `B1` (nauty's `ISELEMENT(active,split1)`) and `hint`'s read `H` are left free.
-/

namespace VerifiedCC.Logic.VCG.Examples.CallEx

open LeanCFrontend LeanCFrontend.Ast

/-- `refine`'s first `while` condition in the frontend's tree of naugraph (function 361, its
body's statement 29). -/
def refineCond : Option Ast.Expr :=
  match TrackerTheorems.NautyCanonIO.naugraph.functions[361]? with
  | some d => if d.symbol = "refine" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[29]? with
          | some (Stmt.while c _) => some c
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:206 condition is `fix206Next`'s.** -/
theorem refineCond_eq : ∃ (sbn : Bool) (l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv las l0 lg lv' las' l0' lg' lv₁ las₁ lcm
    lc lc' ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂ : SrcPos) (H B1 : Ast.Expr),
    refineCond = some (cond206 sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
      H B1 (nextD ld₁ ld₂) (nextD ld₁' ld₂') #[actA la₁ la₂ la₃, rdI "m" lm₁ lm₂, rdI "split1" lb lb']
      #[actA la₁' la₂' la₃', rdI "m" lm₁' lm₂', negOne ln₁ ln₂] nextFty false) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, rfl⟩

end VerifiedCC.Logic.VCG.Examples.CallEx
