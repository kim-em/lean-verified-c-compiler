/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.Whole
import TrackerTheorems.Endian.Spec
import TrackerTheorems.Top.Program

/-!
# endian: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome outputS`) and line 0 of `output`
(`output_line0`: the bytes of `0x0102030405060708` in memory order,
`0807060504030201`). `c_run` is `Top.c_run` of the program's facts
(`facts`): its link (`TrackerTheorems/Endian/Whole.lean`), the memory at
`main`'s entry (`MainPre`, `mainPre_start`), and `main`'s proof
(`main_spec`, which prints the bytes of the union's word, sums 1000
words' bytes through `sum_bytes` (`sbSpec`), and prints the total in
hexadecimal, returning 0).
-/

namespace TrackerTheorems.Endian

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`). -/
def facts : Top.Facts program outputS where
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 4
  blocks_eq o := blocks_eq o
  ret_int := rfl
  params := mainBody_params
  vol := mainBody_vol
  noreturn := mainDecl_noreturn
  funDefIn_main o _ _ _ _ h hp _ := funDefIn_main o h hp
  startupOK := startupOK
  wf := linked_wf
  memOK_start _ _ _ hm hcs hpl := memOK_start hm hcs hpl
  Pre := MainPre
  start _ _ _ _ _ _ hm hok hops hr := mainPre_start hm hok hops hr
  main o A _ log₀ _ _ _ hpre hok hW hP hk :=
    main_spec (link_sb o) (link_hex o A) (comps_eq o) (resolve_sb o) (fun _ _ h => resolve_lt o h) hW log₀ _ hok
      hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2 (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k hw hok₂ => hk evs m k _ (outputS_toList ▸ hw) rfl rfl hok₂

/-! ### The theorem -/

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of
the environment's stops, breaches and idles after a prefix of it
(`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome outputS) := Top.c_run facts

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description. -/
theorem c_spec : CSpec :=
  c_run.mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line0))

end TrackerTheorems.Endian
