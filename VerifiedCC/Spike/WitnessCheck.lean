/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.WitnessProbes

/-!
# The verdict of every witness probe, checked by elaboration

One line per probe in the overlap of tests/cerberus/: the probe's theorem
in `VerifiedCC.Spike.WitnessProbes`, used at the verdict predicate of the
probe's recorded `// spike-verdict:`. `lake build` elaborates this file
(`VerifiedCC.lean` imports it), so a theorem whose statement is not that
predicate fails the build. scripts/cerberus_witness.py checks that the
(probe, verdict) pairs listed here are exactly those of the probes in the
overlap, and refuses any line not of the fixed forms below
(docs/design/CERBERUS-WITNESS.md, *Lean check*).
-/

namespace VerifiedCC.Spike.WitnessProbes

example (fm : FloatModel) : VerdictNone fm p01 2 [] := probe_p01_none fm
example (fm : FloatModel) : VerdictEvery fm p02 := probe_p02_every fm
example (fm : FloatModel) : VerdictNone fm p03 11 [0] := probe_p03_none fm
example (fm : FloatModel) : VerdictSome fm p04 0 := probe_p04_some fm
example (fm : FloatModel) : VerdictNone fm p05 5 [] := probe_p05_none fm
example (fm : FloatModel) : VerdictNone fm p06 7 [0] := probe_p06_none fm
example (fm : FloatModel) : VerdictEvery fm p07 := probe_p07_every fm
example (fm : FloatModel) : VerdictNone fm p08 0 [] := probe_p08_none fm
example (fm : FloatModel) : VerdictEvery fm p09 := probe_p09_every fm
example (fm : FloatModel) : VerdictEvery fm p10 := probe_p10_every fm
example (fm : FloatModel) : VerdictEvery fm p11 := probe_p11_every fm
example (fm : FloatModel) : VerdictNone fm p12 0 [] := probe_p12_none fm
example (fm : FloatModel) : VerdictEvery fm p13 := probe_p13_every fm
example (fm : FloatModel) : VerdictEvery fm p14 := probe_p14_every fm
example (fm : FloatModel) : VerdictNone fm p15 42 [] := probe_p15_none fm
example (fm : FloatModel) : VerdictNone fm p16 1 [0] := probe_p16_none fm
example (fm : FloatModel) : VerdictNone fm p17 0 [] := probe_p17_none fm
example (fm : FloatModel) : VerdictEvery fm p19 := probe_p19_every fm

end VerifiedCC.Spike.WitnessProbes
