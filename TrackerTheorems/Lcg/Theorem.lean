/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Whole
import TrackerTheorems.Lcg.Main
import TrackerTheorems.Lcg.Rand
import TrackerTheorems.Lcg.Math
import TrackerTheorems.Top.Full

/-!
# lcg: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome {} outputS`) and the first
space-separated piece of `output` (`output_piece0`: `16838`,
`TrackerTheorems/Lcg/Math.lean`). `c_run` is `c_run_of` of the proofs of
`main` and `rand_seeded`, `main_spec` (`Main.lean`) and `randSpecOK`
(`Rand.lean`); `c_run_of` is `Top.c_run` of the program's facts
(`facts_of`, over the options of its one unit, `Top.forOne`): its link
and the world's fit (`TrackerTheorems/Lcg/Whole.lean`), the memory at
`main`'s entry (`MainPre`, `mainPre_start`), and `main`'s specification
(`MainSpec`: the calls of `putchar` for `output`, and the continuation
at `return 0`; the internal calls of `rand_seeded` and `print_uint` are
in its proof, `Main.lean`, not in what it states), given
`rand_seeded`'s (`RandSpec`). `Top.c_run` gives the statement's other
conjuncts: the library calls are `putchar`'s (`Top.callsOK_of_reach`),
and the fact is not vacuous (`Top.realizable`).
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `main`'s precondition for the options of the unit. -/
def OptsPre : List Compile.Opts → (Nat → Prop) → Mem → Prop
  | [o], A, m => MainPre o A m
  | _, _, _ => False

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`), given `main`'s and `rand_seeded`'s specifications. -/
def facts_of (hm : MainSpecOK) (hr : RandSpecOK) : Top.Facts [program] outputS where
  mainUnit := 0
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 5
  blocks_eq := Top.forOne fun o _ => blocks_eq o
  worldFits := Top.forOne fun o _ => worldFits o
  mainDef := Top.forOne fun o _ => funDefIn_main o
  mainDefs := Top.forOne fun o _ => funDefs_main o
  vol := mainBody_vol
  noreturn := Top.forOne fun o _ => mainDecl_noreturn o
  startupOK := Top.forOne fun o _ => startupOK o
  wf := Top.forOne fun o _ => linked_wf o
  noCommon := by decide
  bytes := output_bytes
  memOK_start := Top.forOne fun _ _ _ _ hm hcs hca hpl => memOK_start hm hcs hca hpl
  Pre := OptsPre
  start := Top.forOne fun _ _ _ _ _ _ _ hm _ hok hops hr => mainPre_start hm hok hops hr
  main := Top.forOne fun o _ A _ log₀ _ _ _ hpre hok hW hP hk =>
    hm (link_main o A) (hr (link_rand o)) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
      (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂

/-! ### The theorem -/

/-- **The full description**, given `main`'s and `rand_seeded`'s
specifications: the link is well formed, the world `{}` fits it, the
fact is not vacuous, no undefined behaviour, the library calls are
`putchar`'s, and every behaviour is the run calling every character of
`output`, in order (each call answered as the contract allows, `EOF`
included), or one of the environment's stops, breaches and idles after
a prefix of it (`Common.Outcome`). -/
theorem c_run_of (hm : MainSpecOK) (hr : RandSpecOK) : Common.CSpecOf [program] {} (Common.Outcome {} outputS) :=
  Top.c_run (facts_of hm hr)

/-- **The full description**: `c_run_of` of the proofs of `main` and
`rand_seeded`. -/
theorem c_run : Common.CSpecOf [program] {} (Common.Outcome {} outputS) := c_run_of main_spec randSpecOK

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description. -/
theorem c_spec : CSpec := c_run.mono (Common.says_of_outcome output_bytes output_piece0)

end TrackerTheorems.Lcg
