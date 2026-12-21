/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Whole
import TrackerTheorems.Top.Program

/-!
# digits: the C theorem

`facts`: the program's facts (`Top.FactsM`: `next_digit` is a static
function with no parameters, so `main` is the only one the environment
can call in to, `callIn_main`), from `Whole.lean` and
`main`'s proof (`main_spec`, with `print_ulong`'s and `next_digit`'s
inside it). Their full description (`c_run`, `Top.c_runM`): no undefined
behaviour, and every behaviour is the run attempting every character of
`output`, in order, or one of the environment's stops, breaches and
idles after a prefix of it. The C theorem (`c_spec`) follows by
`Common.says_of_outcome`, as line 1 of `output` is `333328333350000`
(`output_line1`) and its characters are bytes (`output_bytes`).
-/

namespace TrackerTheorems.Digits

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
  blocks := 7
  blocks_eq o := blocks_eq o
  ret_int := rfl
  params := mainBody_params
  vol := mainBody_vol
  noreturn := mainDecl_noreturn
  startupOK := startupOK
  wf := linked_wf
  memOK_start _ _ _ hm hcs hpl := memOK_start hm hcs hpl
  Pre := MainPre
  start _ _ _ _ _ _ hm hok hops hr := mainPre_start hm hok hops hr
  main o A _ log₀ _ _ _ hpre hok hW hP hk :=
    main_spec (link_digits o A) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2
      (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂
  callIn_main _ _ _ _ _ _ _ _ _ _ hm _ hops hr ht _ := callIn_main hm hops hr ht

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of
the environment's stops, breaches and idles after a prefix of it
(`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome outputS) := Top.c_runM facts

/-- **The C theorem** (`Spec.lean`, `CSpec`): line 1 of the characters
the program passes to `putchar` is `333328333350000`, as far as it gets
where the environment cuts it short (`Common.Says`). -/
theorem c_spec : CSpec :=
  c_run.mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line1))

end TrackerTheorems.Digits
