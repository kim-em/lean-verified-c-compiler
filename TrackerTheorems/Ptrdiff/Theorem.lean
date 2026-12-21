/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.Print
import TrackerTheorems.Ptrdiff.Whole
import TrackerTheorems.Top.Program
import TrackerTheorems.Ptrdiff.Main
import TrackerTheorems.Ptrdiff.Find

/-!
# ptrdiff: the C theorem

`c_spec_of : MainSpecOK → FindSpecOK → CSpec`, from the full description
`c_run_of` (every behaviour has the outcome `Common.Outcome outputS`)
and line 9 of `output` (`output_line9`: `9 5`). `c_run_of` is
`Top.c_run` of the program's facts (`facts_of`): its link
(`TrackerTheorems/Ptrdiff/Whole.lean`), the memory at `main`'s entry
(`MainPre`, `mainPre_start`), and `main`'s specification (`MainSpec`,
which makes the calls of `find`, `print_long` and `putchar` for
`output` and returns 0), given `print_long`'s (`printSpecOK`, proved)
and `find`'s (`FindSpec`). The proofs of `main` and `find` are the two
hypotheses; `c_spec` is `c_spec_of` of their proofs, `main_spec`
(`Main.lean`) and `findSpecOK` (`Find.lean`).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := "0 -1\n1 1\n2 6\n3 0\n4 2\n5 4\n6 7\n7 -1\n8 11\n9 5\n"

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := output_eq.symm

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`), given `main`'s and `find`'s specifications. -/
def facts_of (hm : MainSpecOK) (hf : FindSpecOK) : Top.Facts program outputS where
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
    hm (link_main o A) (printSpecOK (link_pl o A)) (hf (link_fd o)) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1
      hpre.2.2.2.1 hpre.2.2.2.2 (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂

/-! ### The theorem -/

/-- **The full description**, given `main`'s and `find`'s
specifications: no undefined behaviour, and every behaviour is the run
attempting every character of `output`, in order (each call answered as
the contract allows, `EOF` included), or one of the environment's
stops, breaches and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run_of (hm : MainSpecOK) (hf : FindSpecOK) : Common.CSpecOf program (Common.Outcome outputS) :=
  Top.c_run (facts_of hm hf)

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description,
given `main`'s and `find`'s specifications. -/
theorem c_spec_of (hm : MainSpecOK) (hf : FindSpecOK) : CSpec :=
  (c_run_of hm hf).mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line9))

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of
the environment's stops, breaches and idles after a prefix of it
(`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome outputS) := c_run_of main_spec findSpecOK

/-- **The C theorem** (`Spec.lean`, `CSpec`): line 9 of the characters
the program passes to `putchar` is `9 5`. -/
theorem c_spec : CSpec := c_spec_of main_spec findSpecOK

end TrackerTheorems.Ptrdiff
