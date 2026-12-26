/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.Whole
import TrackerTheorems.Gcdkr.Math
import TrackerTheorems.Top.Full

/-!
# gcdkr: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome {} outputS`) and line 12 of `outputS`
(`output_line12`, the least common multiple of 1 to 40, computed,
`TrackerTheorems/Gcdkr/Math.lean`). The sum on line 13 is never
evaluated: the proofs name it. `c_run` is `Top.c_run` of the program's
facts (`facts`, over the options of its one unit, `Top.forOne`): its
link and the world's fit (`TrackerTheorems/Gcdkr/Whole.lean`), the
memory at `main`'s entry, which has the function blocks `main` calls
alive and no definition of `putchar` fixed (`MainPre`, `mainPre_start`:
the environment's operations before the call in, which read no modeled
memory, keep them), and `main`'s proof (`main_spec`, which makes the
calls of `gcd`, `lcm`, `print_ulong` and `putchar` for `output`, each
answered as the contract allows, and returns 0). `Top.c_run` gives the
statement's other conjuncts: the library calls are `putchar`'s
(`Top.callsOK_of_reach`), and the fact is not vacuous
(`Top.realizable`).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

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
  blocks := 5
  blocks_eq := Top.forOne fun o _ => by
    show (linked o).syms.length + (linked o).strs.length = 5
    rw [linked_syms, linked_strs]; rfl
  worldFits := Top.forOne fun _ _ => worldFits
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
    main_spec (link_main o A) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
      (fun p hp => hP p (outputS_toList ▸ hp))
      fun evs m k a hw ha hd hok₂ => hk evs m k a (outputS_toList ▸ hw) ha hd hok₂

/-! ### The theorem -/

/-- **The full description**: the link is well formed, the world `{}`
fits it, the fact is not vacuous, no undefined behaviour, the library
calls are `putchar`'s, and every behaviour is the run calling every
character of `outputS`, in order (each call answered as the contract
allows, `EOF` included), or one of the environment's stops, breaches
and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run : Common.CSpecOf [program] {} (Common.Outcome {} outputS) := Top.c_run facts

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description:
line 12 of the bytes the program writes is `5342931457063200`, as far as
it gets where a call fails or the environment cuts it short
(`Common.Says`). -/
theorem c_spec : CSpec := c_run.mono (Common.says_of_outcome output_bytes output_line12)

end TrackerTheorems.Gcdkr
