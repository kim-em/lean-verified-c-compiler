/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Whole
import TrackerTheorems.Top.Program

/-!
# fib: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome output`) and line 38 of `output`
(`output_line38`, computed with `fib` two at a time, `fibPair`).
`c_run` is `Top.c_run` of the program's facts (`facts`): its link
(`TrackerTheorems/Fib/Whole.lean`), the memory at `main`'s entry, which
has the function blocks `main` calls alive and no definition of
`putchar` fixed (`MainPre`, `mainPre_start`: the environment's
operations before the call in, which read no modeled memory, keep
them), and `main`'s proof (`main_spec`, which makes the calls of `fib`,
`print_ulong` and `putchar` for `output`, each answered as the contract
allows, and returns 0).
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- **`main`'s precondition at its entry**: no definition of `putchar`
fixed, the blocks of `print_ulong`, `putchar` and `fib` alive, and the
next block id past the symbols'. -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 pcFty m ∧ PBlocks 0 2 0 m ∧ FibBlock 0 1 m ∧ 4 ≤ m.next

/-- The environment's operations on a startup memory before the call in
leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ :=
  ⟨Top.extInv_after hm hok hops hr,
    ⟨Top.defBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl) (by rfl) (funDefs_pu o),
      Top.extBlock_after hm hok hops hr (b := 0) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o)⟩,
    Top.defBlock_after hm hok hops hr (b := 1) (by rw [linked_syms]; rfl) (by rfl) (funDefs_fib o),
    by have := Top.next_after hm hok hops hr; rw [linked_syms, linked_strs] at this; simpa using this⟩

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`). -/
def facts : Top.Facts program output where
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 4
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
    main_spec (link_fib o) (link_pu o A) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2 hP
      fun evs m k hw hsc hi => hk evs m k _ hw rfl rfl (by
        obtain ⟨blk, hb, hal, -⟩ := hi.iblk
        rw [hsc]; exact hi.ok.freeAll_one hb hal)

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
(each call answered as the contract allows, `EOF` included), or one of the environment's
stops, breaches and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome output) := Top.c_run facts

/-- `fib`, two at a time: `fibPair n = (fib n, fib (n + 1))`. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => ((fibPair n).2, (fibPair n).1 + (fibPair n).2)

theorem fibPair_eq : ∀ n, fibPair n = (fib n, fib (n + 1))
  | 0 => rfl
  | n + 1 => by rw [fibPair, fibPair_eq n]; simp only [fib, Nat.add_comm]

/-- **Line 38 of `output` is `fib 38`, `39088169`.** -/
theorem output_line38 : Common.Piece '\n' 38 "39088169" output.toList := by
  have : fib = fun n => (fibPair n).1 := funext fun n => by rw [fibPair_eq]
  simp only [Common.Piece, output, fibMax, this]
  decide +kernel

/-- `output`'s characters are bytes (ASCII digits and newlines). -/
theorem output_bytes : Common.Bytes output.toList := by
  have : fib = fun n => (fibPair n).1 := funext fun n => by rw [fibPair_eq]
  simp only [Common.Bytes, output, fibMax, this]
  decide +kernel

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description. -/
theorem c_spec : CSpec := c_run.mono (Common.says_of_outcome output_bytes output_line38)

end TrackerTheorems.Fib
