/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Whole
import TrackerTheorems.Revcast.Spec
import TrackerTheorems.Revcast.Model
import TrackerTheorems.Revcast.Math
import TrackerTheorems.Top.Full

/-!
# revcast: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome {} outputS`) and the first
space-separated piece of `output` (`output_piece0`: `desserts`,
`TrackerTheorems/Revcast/Math.lean`). `c_run` is `Top.c_run` of the
program's facts (`facts`, over the options of its one unit,
`Top.forOne`): its link and the world's fit
(`TrackerTheorems/Revcast/Link.lean`, `TrackerTheorems/Revcast/Whole.lean`),
the memory at `main`'s entry (`MainPre`, `mainPre_start`), and `main`'s
proof (`main_spec`, which reverses each word of `text` in place by calls
of `reverse` (`rvSpecOK`) and makes the calls of `putchar` for
`output`, returning 0). `Top.c_run` gives the statement's other
conjuncts: the library calls are `putchar`'s (`Top.callsOK_of_reach`),
and the fact is not vacuous (`Top.realizable`).
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `main`'s precondition for the options of the unit. -/
def OptsPre : List Compile.Opts → (Nat → Prop) → Mem → Prop
  | [o], A, m => MainPre o A m
  | _, _, _ => False

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`). -/
def facts : Top.Facts [program] outputS where
  mainUnit := 0
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 4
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
    main_spec (link_main o A) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1
      (Nat.le_trans (by decide) hpre.2.2.2.2.2) (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k hw hok₂ => hk evs m k _ (outputS_toList ▸ hw) rfl rfl hok₂

/-! ### The theorem -/

/-- **The full description**: the link is well formed, the world `{}`
fits it, the fact is not vacuous, no undefined behaviour, the library
calls are `putchar`'s, and every behaviour is the run calling every
character of `output`, in order (each call answered as the contract
allows, `EOF` included), or one of the environment's stops, breaches
and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run : Common.CSpecOf [program] {} (Common.Outcome {} outputS) := Top.c_run facts

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description. -/
theorem c_spec : CSpec := c_run.mono (Common.says_of_outcome output_bytes output_piece0)

end TrackerTheorems.Revcast
