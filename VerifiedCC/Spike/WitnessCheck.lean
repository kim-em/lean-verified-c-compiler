/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.WitnessProbes

/-!
# The verdict of every witness probe, checked by elaboration

One line per probe in the overlap of tests/cerberus/: the probe's theorem
in `VerifiedCC.Spike.WitnessProbes`, used at the verdict predicate of the
probe's recorded `// spike-verdict:`, preceded by the SHA-256 of the
probe's C source that its translation was reviewed against (equal, by
`rfl`, to `pNN_source_sha256` beside the translation). `lake build`
elaborates this file (`VerifiedCC.lean` imports it), so a theorem whose
statement is not that predicate, or a hash that is not the one beside the
translation, fails the build. scripts/cerberus_witness.py checks that the
(probe, verdict) pairs listed here are exactly those of the probes in the
overlap, that each probe it runs has the hash listed here, and refuses any
line not of the fixed forms below (docs/design/CERBERUS-WITNESS.md, *Lean
check*).
-/

namespace VerifiedCC.Spike.WitnessProbes

example : p01_source_sha256 = "cc5540e901485a545830a0dafe6bbd9567ee3abacc0c22a71c4242e7638430be" := rfl
example (fm : FloatModel) : VerdictNone fm p01 2 [] := probe_p01_none fm
example : p02_source_sha256 = "4d2ad6289f49a49dc1d3a309bed4b6bd3a6174b3465c50f526ddccd4495b33a9" := rfl
example (fm : FloatModel) : VerdictEvery fm p02 := probe_p02_every fm
example : p03_source_sha256 = "994cbe051114cf9b9c2b478d6c26aac0ecdedec3d1fc7042e838a5f5761c4172" := rfl
example (fm : FloatModel) : VerdictNone fm p03 11 [0] := probe_p03_none fm
example : p04_source_sha256 = "94ef631cad6c8e8eaec8eafabacec5e8fc6f207592e049a1ccc5f53cd2cfbcb0" := rfl
example (fm : FloatModel) : VerdictSome fm p04 0 := probe_p04_some fm
example : p05_source_sha256 = "1936ae2eede63530ff56e678737c49da7556cdcf052952fd1e50a69b1772e60b" := rfl
example (fm : FloatModel) : VerdictNone fm p05 5 [] := probe_p05_none fm
example : p06_source_sha256 = "e194ac92dbdb37f3f25f9424f04ed6bdacdb04a3f12b8d85ff999899b358483e" := rfl
example (fm : FloatModel) : VerdictNone fm p06 7 [0] := probe_p06_none fm
example : p07_source_sha256 = "d0aff089aca3da1b751af9098dec20a722ecb04503af4443aaf5be3952bef1c4" := rfl
example (fm : FloatModel) : VerdictEvery fm p07 := probe_p07_every fm
example : p08_source_sha256 = "1cb0d943aaaffd17660709901886a4373ceac6e0719ce0ea2f288dfa981fbf44" := rfl
example (fm : FloatModel) : VerdictNone fm p08 0 [] := probe_p08_none fm
example : p09_source_sha256 = "a1e55e5b04825ff14507e76385cda05143170a9a43919a8e06814bfbcc1f03e5" := rfl
example (fm : FloatModel) : VerdictEvery fm p09 := probe_p09_every fm
example : p10_source_sha256 = "fa7d18a78275f99fcc493bee58ad4d6d2db7f0d1870c24205e8869d0b446b0ad" := rfl
example (fm : FloatModel) : VerdictEvery fm p10 := probe_p10_every fm
example : p11_source_sha256 = "aacd85fe9ae16cdcaf1621ff051318903eee0cf62ea18dd450d09607838b41f1" := rfl
example (fm : FloatModel) : VerdictEvery fm p11 := probe_p11_every fm
example : p12_source_sha256 = "697f7e420e9891d8188919849e2ecf739d948adeab33a907534b6abd9bbdf3ce" := rfl
example (fm : FloatModel) : VerdictNone fm p12 0 [] := probe_p12_none fm
example : p13_source_sha256 = "e26a627d4708213e955898841441720e6ae3d570a914acc92fb1f2c665b713ce" := rfl
example (fm : FloatModel) : VerdictEvery fm p13 := probe_p13_every fm
example : p14_source_sha256 = "df7a1d0dce1815bdd8d78e2708e50ffed289972f820d99e0e0b34d0984fe495e" := rfl
example (fm : FloatModel) : VerdictEvery fm p14 := probe_p14_every fm
example : p15_source_sha256 = "26aa69afd278c78f3246f41dae2f90590a1d287138ad7eefcce46472965f86ea" := rfl
example (fm : FloatModel) : VerdictNone fm p15 42 [] := probe_p15_none fm
example : p16_source_sha256 = "8d300780227e1ee2c97e9b931f11ec9510a649c658771c387cd6d7519338705a" := rfl
example (fm : FloatModel) : VerdictNone fm p16 1 [0] := probe_p16_none fm
example : p17_source_sha256 = "c92f1f6a094ef1491d69bb6eebe7ac7391965f680b501228f3d0914d058800b0" := rfl
example (fm : FloatModel) : VerdictNone fm p17 0 [] := probe_p17_none fm
example : p19_source_sha256 = "36e75b12c26b2f87bde93d13c0f1c38c4efe06729a14a5729c3016b9252eec95" := rfl
example (fm : FloatModel) : VerdictEvery fm p19 := probe_p19_every fm

end VerifiedCC.Spike.WitnessProbes
