/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.Whole
import TrackerTheorems.Top.Program

/-!
# gcdkr: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome outputS`) and line 12 of `output`
(`output_line12`, the least common multiple of 1 to 40, computed). The
sum on line 13 is never evaluated: the proofs name it. `c_run` is
`Top.c_run` of the program's facts (`facts`): its link
(`TrackerTheorems/Gcdkr/Whole.lean`), the memory at `main`'s entry,
which has the function blocks `main` calls alive and no definition of
`putchar` fixed (`MainPre`, `mainPre_start`: the environment's
operations before the call in, which read no modeled memory, keep
them), and `main`'s proof (`main_spec`, which makes the calls of `gcd`,
`lcm`, `print_ulong` and `putchar` for `output`, each answered as the
contract allows, and returns 0).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

/-- **`main`'s precondition at its entry**: no definition of `putchar`
fixed, the blocks of `print_ulong`, `putchar`, `gcd` and `lcm` alive,
and the next block id past the symbols'. -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 pcFty m ∧ PBlocks 0 3 0 m ∧ GBlocks 0 1 2 m ∧ 5 ≤ m.next

/-- The environment's operations on a startup memory before the call in
leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ :=
  ⟨Top.extInv_after hm hok hops hr,
    ⟨Top.defBlock_after hm hok hops hr (b := 3) (by rw [linked_syms]; rfl) (by rfl) (funDefs_pu o),
      Top.extBlock_after hm hok hops hr (b := 0) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o)⟩,
    ⟨Top.defBlock_after hm hok hops hr (b := 1) (by rw [linked_syms]; rfl) (by rfl) (funDefs_gcd o),
      Top.defBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl) (by rfl) (funDefs_lcm o)⟩,
    by have := Top.next_after hm hok hops hr; rw [linked_syms, linked_strs] at this; simpa using this⟩

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`). -/
def facts : Top.Facts program outputS where
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 5
  blocks_eq o := by rw [linked_syms, linked_strs]; rfl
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
    main_spec (link_main o A) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
      (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂

/-- The callee of a call in with no arguments is `main` (as `Top.callIn_main`). -/
theorem callIn_main {o : Compile.Opts} {m₁ : Mem} {f u : Nat} {d : FunctionDecl} {body : FunctionBody} {m₂ : Mem}
    {vs : List Val} (ht : CallInTarget (linked o) m₁ f u d body)
    (hof : OfAbiList (linked o).target ((linked o).comps u) ((linked o).enums u) m₁
      (body.params.toList.map (·.incoming.ty.nonAtomic)) [] m₂ vs) :
    u = 0 ∧ d = mainDecl ∧ body = mainBody ∧ m₂ = m₁ ∧ vs = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
  obtain ⟨hts, rfl, rfl⟩ := Top.ofAbiList_nil hof
  obtain ⟨rfl, rfl, rfl⟩ := funDefIn_main o hdef (List.map_eq_nil_iff.1 hts)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The theorem -/

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of
the environment's stops, breaches and idles after a prefix of it
(`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome outputS) := Top.c_run facts

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description:
line 12 of the characters the program passes to `putchar` is
`5342931457063200`, as far as it gets where the environment cuts it
short (`Common.Says`). -/
theorem c_spec : CSpec :=
  c_run.mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line12))

end TrackerTheorems.Gcdkr
