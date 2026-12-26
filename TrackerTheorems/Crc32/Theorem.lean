/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Whole
import TrackerTheorems.Crc32.Math
import TrackerTheorems.Top.Full

/-!
# crc32: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome {} outputS`) and line 0 of `output`
(`output_line0`, `TrackerTheorems/Crc32/Math.lean`: the CRC-32 of
`"123456789"`, computed from the Lean spec of the table and the byte
step, is `0xcbf43926`). The CRC of the 65536-byte buffer on line 1 is
never evaluated: the proofs name it. `c_run` is `Top.c_run` of the
program's facts (`facts`, over the options of its one unit,
`Top.forOne`): its link and the world's fit
(`TrackerTheorems/Crc32/Whole.lean`), the memory at `main`'s entry,
with no definition of `putchar` fixed, the function blocks `main` calls
alive and the statics as at startup (`MPre`, `mainPre_start`: the
environment's operations before the call in, which read no modeled
memory, keep them), and `main`'s proof (`main_spec`, which makes the
calls of `make_table`, `crc32`, `print_hex` and `putchar` for `output`,
each call of `putchar` answered as the contract allows, and returns 0).
The top-level caller calls in at `main`'s address only, so the callee is
`main` (`Top.callIn_target`), though `make_table` is also a definition
with no parameters. `Top.c_run` gives the statement's other conjuncts:
the library calls are `putchar`'s (`Top.callsOK_of_reach`), and the fact
is not vacuous (`Top.realizable`).
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `main`'s precondition for the options of the unit. -/
def OptsPre : List Compile.Opts → (Nat → Prop) → Mem → Prop
  | [o], A, m => MPre (linked o) (Common.env A) 0 ids m
  | _, _, _ => False

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`). -/
def facts : Top.Facts [program] outputS where
  mainUnit := 0
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 9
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
    main_spec (link_main o A) hW log₀ _ hok hpre (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂

/-! ### The theorem -/

/-- **The full description**: the link is well formed, the world `{}`
fits it, the fact is not vacuous, no undefined behaviour, the library
calls are `putchar`'s, and every behaviour is the run calling every
character of `output`, in order (each call answered as the contract
allows, `EOF` included), or one of the environment's stops, breaches
and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run : Common.CSpecOf [program] {} (Common.Outcome {} outputS) := Top.c_run facts

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description. -/
theorem c_spec : CSpec := c_run.mono (Common.says_of_outcome output_bytes output_line0)

end TrackerTheorems.Crc32
