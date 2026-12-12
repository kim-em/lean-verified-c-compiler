/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Fixtures

/-!
# Codegen proof: the folded NaN through the x86 machine

The NaN fixture of `Spike/Examples.lean` (`nanProg`, `0.0 / 0.0` under the
toy model `nanFM`, which permits two NaNs) after constant propagation:
`ConstProp.transfProg nanFM nanProg` has folded the division to the bits
`nanA` (and the returned variable to the same constant), so no
floating-point operation remains (`nan_folded_noFop`) and the
code generator compiles it without scalar SSE. Its compiled run on the x86
machine, checked by `arun` and turned into a `Star` run by `arun_sound`
(through `fix_runs`), returns exactly `nanA`: the pipeline preserves the
bits constant folding chose (`nan_folded_runs`). Runtime floating-point
instructions remain outside the spike.
-/

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout)

/-- The NaN fixture after constant propagation. -/
def nanFolded : Prog := ConstProp.transfProg Examples.nanFM Examples.nanProg

deriving instance DecidableEq for VerifiedCC.Spike.Expr, VerifiedCC.Spike.Stmt

/-- Folding left no floating-point operation: `main` is
`x = nanA; return nanA`. -/
theorem nan_folded_noFop : nanFolded.funcs.map (fun p => p.2.body) =
    [.seq (.assign "x" (.const Examples.nanA)) (.ret (.const Examples.nanA))] := by decide +kernel

theorem nan_compiles : (compile nanFolded (fun _ => none)).toBool = true := by decide +kernel

instance nanLayout : WellFormedLayout (fixOut nanFolded).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem nan_good : Good (fixImage nanFolded (fixOut nanFolded)) (fixOut nanFolded).code :=
  fix_good (fixOut_ok nan_compiles) (by decide) (by decide +kernel)

/-- **The compiled folded NaN fixture returns exactly `nanA`.** -/
theorem nan_folded_runs : ∃ t, Star (X64.lts (fixImage nanFolded (fixOut nanFolded)))
    (.wait tinyState []) [.callIn "main" [] [] [], .retOut Examples.nanA] t ∧
      (X64.lts (fixImage nanFolded (fixOut nanFolded))).final t :=
  fix_runs nan_good (n := 12) (sc := [callMain]) (by decide +kernel)

end VerifiedCC.Spike.CodegenProof
