/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Whole
import TrackerTheorems.Top.Program

/-!
# crc32: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome outputS`) and line 0 of `output`
(`output_line0`: the CRC-32 of `"123456789"`, computed from the Lean
spec of the table and the byte step, is `0xcbf43926`). The CRC of the
65536-byte buffer on line 1 is never evaluated: the proofs name it.
`c_run` is `Top.c_runM` of the program's facts (`facts`, a
`Top.FactsM`: `make_table` is a static function with no parameters, so
`main` is not the only definition with none, but it is the only one the
environment can call in to, `callIn_main`). The facts are its link
(`TrackerTheorems/Crc32/Whole.lean`), the memory at `main`'s entry,
with no definition of `putchar` fixed, the function blocks `main` calls
alive and the statics as at startup (`MPre`, `mainPre_start`: the
environment's operations before the call in, which read no modeled
memory, keep them), and `main`'s proof (`main_spec`, which makes the
calls of `make_table`, `crc32`, `print_hex` and `putchar` for `output`,
each call of `putchar` answered as the contract allows, and returns 0).
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `output` as a string, the form `Top.FactsM` takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

/-- **The program's facts**, from which its full descriptions follow
(`Top.FactsM`). -/
def facts : Top.FactsM program outputS where
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 9
  blocks_eq := blocks_eq
  ret_int := rfl
  params := mainBody_params
  vol := mainBody_vol
  noreturn := mainDecl_noreturn
  startupOK := startupOK
  wf := linked_wf
  memOK_start _ _ _ hm hcs hpl := memOK_start hm hcs hpl
  Pre o A m := MPre (linked o) (Common.env A) 0 ids m
  start _ _ _ _ _ _ hm hok hops hr := mainPre_start hm hok hops hr
  main o A _ log₀ _ _ _ hpre hok hW hP hk :=
    main_spec (link_main o A) hW log₀ _ hok hpre (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂
  callIn_main _ _ _ _ _ _ _ _ _ _ hm _ hops hr ht _ := callIn_main hm hops hr ht

/-! ### The theorem -/

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of
the environment's stops, breaches and idles after a prefix of it
(`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome outputS) := Top.c_runM facts

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description:
line 0 of the characters the program passes to `putchar` is `cbf43926`,
as far as it gets where the environment cuts it short (`Common.Says`). -/
theorem c_spec : CSpec :=
  c_run.mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line0))

end TrackerTheorems.Crc32
