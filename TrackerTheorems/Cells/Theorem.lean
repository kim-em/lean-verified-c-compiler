/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Print
import TrackerTheorems.Cells.Whole
import TrackerTheorems.Top.Program
import TrackerTheorems.Cells.Main
import TrackerTheorems.Cells.Sum

/-!
# cells: the C theorem

`c_spec_of : MainSpecOK → SumSpecOK → CSpec`, from the full description
`c_run_of` (every behaviour has the outcome `Common.Outcome outputS`)
and line 0 of `output` (`output_line0`: `63042`). `c_run_of` is
`Top.c_run` of the program's facts (`facts_of`): its link
(`TrackerTheorems/Cells/Whole.lean`), the memory at `main`'s entry
(`MainPre`, `mainPre_start`), and `main`'s specification (`MainSpec`:
the calls of `putchar` for `output`, and the continuation at `return 0`;
the internal calls of `sum_chain` and `print_long` are in its proof,
`Main.lean`, not in what it states), given `print_long`'s (`printSpecOK`, proved)
and `sum_chain`'s (`SumSpec`). The proofs of `main` and `sum_chain` are
the two hypotheses; `c_spec` is `c_spec_of` of their proofs,
`main_spec` (`Main.lean`) and `sumSpecOK` (`Sum.lean`).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := "63042\n54042\n45042\n36042\n27042\n18042\n9042\n42\n"

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := output_eq.symm

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`), given `main`'s and `sum_chain`'s specifications. -/
def facts_of (hm : MainSpecOK) (hs : SumSpecOK) : Top.Facts program outputS where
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
    hm (link_main o A) (printSpecOK (link_pl o A)) (hs (link_sum o)) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1
      hpre.2.2.2.1 hpre.2.2.2.2 (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂

/-! ### The theorem -/

/-- **The full description**, given `main`'s and `sum_chain`'s
specifications: no undefined behaviour, and every behaviour is the run
attempting every character of `output`, in order (each call answered as
the contract allows, `EOF` included), or one of the environment's
stops, breaches and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run_of (hm : MainSpecOK) (hs : SumSpecOK) : Common.CSpecOf program (Common.Outcome outputS) :=
  Top.c_run (facts_of hm hs)

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description,
given `main`'s and `sum_chain`'s specifications. -/
theorem c_spec_of (hm : MainSpecOK) (hs : SumSpecOK) : CSpec :=
  (c_run_of hm hs).mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line0))

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of
the environment's stops, breaches and idles after a prefix of it
(`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome outputS) := c_run_of main_spec sumSpecOK

/-- **The C theorem** (`Spec.lean`, `CSpec`): line 0 of the characters
the program passes to `putchar` is `63042`, as far as it gets where the
environment cuts it short (`Common.Says`). -/
theorem c_spec : CSpec := c_spec_of main_spec sumSpecOK

end TrackerTheorems.Cells
