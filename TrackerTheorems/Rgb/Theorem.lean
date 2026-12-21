/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Main
import TrackerTheorems.Rgb.Print
import TrackerTheorems.Rgb.Whole
import TrackerTheorems.Top.Program

/-!
# rgb: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome outputS`) and the first field of
`output` (`output_first`: the blend at weight 0, `#0040ff`). `c_run` is
`Top.c_run` of the program's facts (`facts`): its link
(`TrackerTheorems/Rgb/Whole.lean`), the memory at `main`'s entry
(`MainPre`, `mainPre_start`), and `main`'s proof (`main_spec`, which
makes the calls of `blend`, `print_rgb` and `putchar` for `output` and
returns 0), with `print_rgb`'s specification (`printSpecOK`).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := "#0040ff #334ccc #665999 #996666 #cc7333 #ff8000\n#81866f\n"

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := output_eq.symm

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`). -/
def facts : Top.Facts program outputS where
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 5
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
    main_spec (link_blend o) (link_pr o A) (printSpecOK (link_pr o A)) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1
      hpre.2.2.2 (fun p hp => hP p (outputS_toList ▸ hp))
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
  c_run.mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_first))

end TrackerTheorems.Rgb
