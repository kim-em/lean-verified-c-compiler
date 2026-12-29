/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Steps

/-!
# Calls in construction's simulation

docs/design/SSA.md, section 3.3: calls, returns and the environment are
the same on both sides, with the call's destination as a definition. A
call of the constructed units is a call of the original ones and
conversely (`callStep_back`, `callStep_fwd`), the callee starting at
related points (`start_rel`) and the caller suspended (`RunAt.susp`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

/-! ### Slot allocation and parameters depend on the slot declarations and the object tables only -/

theorem allocSlots_congr {f g : Func} (h : f.slotDecl = g.slotDecl) {u σ m ss σ' m' bs}
    (ha : AllocSlots f u σ m ss σ' m' bs) (ht : f.tables = g.tables := by rfl) : AllocSlots g u σ m ss σ' m' bs := by
  induction ha with
  | nil => exact .nil
  | cons hd hp _ ih => exact .cons (h ▸ hd) (by rw [← ht]; exact hp) (by rw [← ht]; exact ih)

theorem bindParams_congr {f g : Func} (h : f.slotDecl = g.slotDecl) {u σ m ps vs σ' m' bs}
    (ha : BindParams f u σ m ps vs σ' m' bs) (ht : f.tables = g.tables := by rfl) : BindParams g u σ m ps vs σ' m' bs := by
  induction ha with
  | nil => exact .nil
  | cons hd hp hi _ ih => exact .cons (h ▸ hd) (by rw [← ht]; exact hp) (by rw [← ht]; exact hi) (by rw [← ht]; exact ih)

theorem isCall_renI (u d : ATemp → Nat) (i : Instr) : isCall (renI u d i) = isCall i := by
  cases i <;> rfl

theorem isVol_renI (u d : ATemp → Nat) (i : Instr) : isVol (renI u d i) = isVol i := by
  cases i <;> rfl

theorem isVaArg_renI (u d : ATemp → Nat) (i : Instr) : (renI u d i).isVaArg = i.isVaArg := by
  cases i <;> rfl

theorem renA_fst (u : ATemp → Nat) (args : List AExpr) : (args.map (renA u)).map (·.1) = args.map (·.1) := by
  simp [renA, Function.comp_def]

/-- The functions the simulation constructs are all constructible. -/
def AllOk (En : Nat → Func → Bool) (gs : List Cfg.Unit) : Prop :=
  ∀ u sym fn, funcIn gs u sym = some fn → En u fn = true → ok fn = true

variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event}

theorem funcIn_back (hK : Mix En gs gs') {u : Nat} {sym : String} {fn' : Func} (h : funcIn gs' u sym = some fn') :
    ∃ fn, funcIn gs u sym = some fn ∧ fn' = swF (En u fn) fn := by
  rw [hK.funcIn] at h
  cases hf : funcIn gs u sym with
  | none => rw [hf] at h; cases h
  | some fn => rw [hf] at h; cases h; exact ⟨fn, rfl, rfl⟩

theorem funcIn_fwd (hK : Mix En gs gs') {u : Nat} {sym : String} {fn : Func} (h : funcIn gs u sym = some fn) :
    funcIn gs' u sym = some (swF (En u fn) fn) := by
  rw [hK.funcIn, h]; rfl

theorem entry_of_ok {fn : Func} (h : ok fn = true) : ∃ eb, fn.block fn.entry = some eb :=
  let ⟨eb, h1, _⟩ := (okFunc h).entry; ⟨eb, h1⟩

theorem entry'_of_ok {fn : Func} (h : ok fn = true) : ∃ eb', (func fn).block (func fn).entry = some eb' := by
  obtain ⟨eb, heb⟩ := entry_of_ok h
  rw [func_entry h, func_block h]
  rcases pre_entry heb with he | ⟨_, hpb, _⟩
  · rw [he, pre_block heb]; exact ⟨_, rfl⟩
  · rw [hpb]; exact ⟨_, rfl⟩

/-- A fresh activation of `func fn` and one of `fn`, as related states. -/
theorem sr_start (hG : Good) {fn : Func} (hok : ok fn = true) {eb eb' : Block} (heb : fn.block fn.entry = some eb)
    (heb' : (func fn).block (func fn).entry = some eb') (u : Nat) (σ : SlotId → Option C.BlockId)
    (bs : List C.BlockId) (vs : List C.Val) {va : Option C.VaFrame} {stk' stk : List Frame} (hs : StkRel stk' stk) (m : C.Mem) :
    ∃ j, SR j (.run eb'.body eb'.term { Act.start u (func fn) σ bs vs with va } stk' m)
      (.run eb.body eb.term { Act.start u fn σ bs vs with va } stk m) := by
  rcases start_rel hG hok heb heb' (a' := { Act.start u (func fn) σ bs vs with va })
    (a := { Act.start u fn σ bs vs with va }) ⟨rfl, rfl, rfl, rfl, hok, rfl, rfl⟩ rfl rfl with h | h
  · exact ⟨0, .run h hs⟩
  · exact ⟨1, .start h hs⟩

/-- The entry block of a function of the output units, given the input's. -/
theorem entry_swF (hall : AllOk En gs) {u : Nat} {sym : String} {fn : Func} (hfn : funcIn gs u sym = some fn)
    {eb : Block} (heb : fn.block fn.entry = some eb) :
    ∃ eb', (swF (En u fn) fn).block (swF (En u fn) fn).entry = some eb' := by
  cases hE : En u fn with
  | false => exact ⟨eb, heb⟩
  | true => exact entry'_of_ok (hall _ _ _ hfn hE)

/-- **A call of the output units is one of the inputs'**, for callers
that evaluate the callee and the arguments alike and are suspended as
related frames. -/
theorem callStep_gen (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {stk' stk : List Frame}
    (hs : StkRel stk' stk) {m : C.Mem} {a' a : Act} {dst' dst : Option ATemp} {g' g : Callee} {sig : Sig}
    {args' args : List AExpr} {body' body : List Inst} {term' term : Term}
    (hcv : calleeVal instrSem (a'.ctx gs') a'.temps g' = calleeVal instrSem (a.ctx gs) a.temps g)
    (hvs : evalList instrSem (a'.ctx gs') a'.temps args' = evalList instrSem (a.ctx gs) a.temps args)
    (hfst : args'.map (·.1) = args.map (·.1)) (hu : a'.unit = a.unit)
    (hfi : FrRel (.internal dst' body' term' a') (.internal dst body term a))
    (hfp : ∀ f abis, FrRel (.pending f abis [] sig.abiRet dst' body' term' a')
      (.pending f abis [] sig.abiRet dst body term a))
    {lb : Option C.Event} {s' : State}
    (hc : CallStep instrSem gs' log a' dst' g' sig args' body' term' stk' m lb s') :
    ∃ s, CallStep instrSem gs log a dst g sig args body term stk m lb s ∧ ∃ j, SR j s' s := by
  cases hc with
  | @internal _ _ _ _ u _ _ _ _ _ _ _ _ _ hp hv hn hb hal hk hf hsig hind hbp hva heb' =>
    rw [hcv] at hp
    rw [hvs] at hv
    rw [hu] at hva
    obtain ⟨fn, hfn, rfl⟩ := funcIn_back hK hf
    cases hE : En u fn with
    | false =>
      simp only [hE, swF_false] at hsig hbp hva heb' ⊢
      exact ⟨_, .internal hp hv hn hb hal hk hfn hsig hind hbp hva heb', 0, .runId (.cons hfi hs)⟩
    | true =>
      simp only [hE, swF_true] at hsig hbp hva heb' ⊢
      have hok := hall _ _ _ hfn hE
      obtain ⟨eb, heb⟩ := entry_of_ok hok
      obtain ⟨j, hj⟩ := sr_start hG hok heb heb' _ _ _ _ (.cons hfi hs) _
      exact ⟨_, .internal hp hv hn hb hal hk hfn hsig hind (bindParams_congr (func_slotDecl fn) hbp) hva heb, j, hj⟩
  | external hp hv hn hb hal hk hsig hab hlen hex hrs =>
    rw [hcv] at hp
    rw [hvs] at hv
    rw [hK.decls] at hsig
    rw [hfst] at hab
    exact ⟨_, .external hp hv hn hb hal hk hsig hab hlen hex hrs, 0, .wait (.cons (hfp _ _) hs)⟩
  | placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno =>
    rw [hcv] at hp
    rw [hvs] at hv
    rw [hK.decls] at hsig
    rw [hfst] at hab hno
    exact ⟨_, .placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno, 0, .refused⟩

/-- **A call of the inputs is one of the output units'**, for callers
that evaluate the callee and the arguments alike. -/
theorem callStep_genFwd (hK : Mix En gs gs') (hall : AllOk En gs) {stk' stk : List Frame} {m : C.Mem}
    {a' a : Act} {dst' dst : Option ATemp} {g' g : Callee} {sig : Sig}
    {args' args : List AExpr} {body' body : List Inst} {term' term : Term}
    (hcv : calleeVal instrSem (a'.ctx gs') a'.temps g' = calleeVal instrSem (a.ctx gs) a.temps g)
    (hvs : evalList instrSem (a'.ctx gs') a'.temps args' = evalList instrSem (a.ctx gs) a.temps args)
    (hfst : args'.map (·.1) = args.map (·.1)) (hu : a'.unit = a.unit)
    {lb : Option C.Event} {s : State} (hc : CallStep instrSem gs log a dst g sig args body term stk m lb s) :
    ∃ s', CallStep instrSem gs' log a' dst' g' sig args' body' term' stk' m lb s' := by
  cases hc with
  | @internal _ _ _ _ u _ fn _ _ _ _ _ _ _ hp hv hn hb hal hk hf hsig hind hbp hva heb =>
    rw [← hcv] at hp
    rw [← hvs] at hv
    obtain ⟨eb', heb'⟩ := entry_swF hall hf heb
    have hf' := funcIn_fwd hK hf
    rw [← hu] at hva
    cases hE : En u fn <;> simp only [hE, swF_false, swF_true] at hf' heb'
    · exact ⟨_, .internal (fn := fn) hp hv hn hb hal hk hf' hsig hind hbp hva heb'⟩
    · exact ⟨_, .internal (fn := func fn) hp hv hn hb hal hk hf' hsig hind
        (bindParams_congr (func_slotDecl fn).symm hbp) hva heb'⟩
  | external hp hv hn hb hal hk hsig hab hlen hex hrs =>
    rw [← hcv] at hp
    rw [← hvs] at hv
    rw [← hK.decls] at hsig
    rw [← hfst] at hab
    exact ⟨_, .external hp hv hn hb hal hk hsig hab hlen hex hrs⟩
  | placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno =>
    rw [← hcv] at hp
    rw [← hvs] at hv
    rw [← hK.decls] at hsig
    rw [← hfst] at hab hno
    exact ⟨_, .placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno⟩

/-- **A call returning in memory of the output units is one of the
inputs'**, for callers that evaluate the callee and the arguments alike
and are suspended, with the result object, as related frames. -/
theorem callMemStep_gen (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {stk' stk : List Frame}
    (hs : StkRel stk' stk) {m : C.Mem} {a' a : Act} {dst' dst : Temp .ptr} {g' g : Callee} {sig : Sig}
    {n al : Nat} {args' args : List AExpr} {body' body : List Inst} {term' term : Term}
    (hcv : calleeVal instrSem (a'.ctx gs') a'.temps g' = calleeVal instrSem (a.ctx gs) a.temps g)
    (hvs : evalList instrSem (a'.ctx gs') a'.temps args' = evalList instrSem (a.ctx gs) a.temps args)
    (hfst : args'.map (·.1) = args.map (·.1))
    (hfi : ∀ bt, FrRel (.internal none body' term' (a'.withRes dst' bt)) (.internal none body term (a.withRes dst bt)))
    (hfp : ∀ bt f abis, FrRel (.pending f abis [] (some memRetTy) none body' term' (a'.withRes dst' bt))
      (.pending f abis [] (some memRetTy) none body term (a.withRes dst bt)))
    {lb : Option C.Event} {s' : State}
    (hc : CallMemStep instrSem gs' log a' dst' g' sig n al args' body' term' stk' m lb s') :
    ∃ s, CallMemStep instrSem gs log a dst g sig n al args body term stk m lb s ∧ ∃ j, SR j s' s := by
  cases hc with
  | @internal _ _ _ _ u _ _ _ _ _ _ _ _ hp hv hn hb hal hk hf hva hsig hind hmal hcons hbp heb' =>
    rw [hcv] at hp
    rw [hvs] at hv
    obtain ⟨fn, hfn, rfl⟩ := funcIn_back hK hf
    cases hE : En u fn with
    | false =>
      simp only [hE, swF_false] at hva hsig hbp heb' ⊢
      exact ⟨_, .internal hp hv hn hb hal hk hfn hva hsig hind hmal hcons hbp heb', 0, .runId (.cons (hfi _) hs)⟩
    | true =>
      simp only [hE, swF_true] at hva hsig hbp heb' ⊢
      have hok := hall _ _ _ hfn hE
      obtain ⟨eb, heb⟩ := entry_of_ok hok
      obtain ⟨j, hj⟩ := sr_start (va := none) hG hok heb heb' _ _ _ _ (.cons (hfi _) hs) _
      exact ⟨_, .internal hp hv hn hb hal hk hfn hva hsig hind hmal hcons
        (bindParams_congr (func_slotDecl fn) hbp) heb, j, hj⟩
  | external hp hv hn hb hal hk hsig hab hlen hex hrs hmal hrv hbt =>
    rw [hcv] at hp
    rw [hvs] at hv
    rw [hK.decls] at hsig
    rw [hfst] at hab
    exact ⟨_, .external hp hv hn hb hal hk hsig hab hlen hex hrs hmal hrv hbt, 0, .wait (.cons (hfp _ _ _) hs)⟩
  | placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno =>
    rw [hcv] at hp
    rw [hvs] at hv
    rw [hK.decls] at hsig
    rw [hfst] at hab hno
    exact ⟨_, .placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno, 0, .refused⟩
  | placeMemRefused hp hv hn hb hal hk hsig hab hlen hex hrs hmal hno =>
    rw [hcv] at hp
    rw [hvs] at hv
    rw [hK.decls] at hsig
    rw [hfst] at hab
    exact ⟨_, .placeMemRefused hp hv hn hb hal hk hsig hab hlen hex hrs hmal hno, 0, .refused⟩

/-- **A call returning in memory of the inputs is one of the output
units'**, for callers that evaluate the callee and the arguments alike. -/
theorem callMemStep_genFwd (hK : Mix En gs gs') (hall : AllOk En gs) {stk' stk : List Frame} {m : C.Mem}
    {a' a : Act} {dst' dst : Temp .ptr} {g' g : Callee} {sig : Sig} {n al : Nat}
    {args' args : List AExpr} {body' body : List Inst} {term' term : Term}
    (hcv : calleeVal instrSem (a'.ctx gs') a'.temps g' = calleeVal instrSem (a.ctx gs) a.temps g)
    (hvs : evalList instrSem (a'.ctx gs') a'.temps args' = evalList instrSem (a.ctx gs) a.temps args)
    (hfst : args'.map (·.1) = args.map (·.1))
    {lb : Option C.Event} {s : State} (hc : CallMemStep instrSem gs log a dst g sig n al args body term stk m lb s) :
    ∃ s', CallMemStep instrSem gs' log a' dst' g' sig n al args' body' term' stk' m lb s' := by
  cases hc with
  | @internal _ _ _ _ u _ fn _ _ _ _ _ _ hp hv hn hb hal hk hf hva hsig hind hmal hcons hbp heb =>
    rw [← hcv] at hp
    rw [← hvs] at hv
    obtain ⟨eb', heb'⟩ := entry_swF hall hf heb
    have hf' := funcIn_fwd hK hf
    cases hE : En u fn <;> simp only [hE, swF_false, swF_true] at hf' heb'
    · exact ⟨_, .internal (fn := fn) hp hv hn hb hal hk hf' hva hsig hind hmal hcons hbp heb'⟩
    · exact ⟨_, .internal (fn := func fn) hp hv hn hb hal hk hf' hva hsig hind hmal hcons
        (bindParams_congr (func_slotDecl fn).symm hbp) heb'⟩
  | external hp hv hn hb hal hk hsig hab hlen hex hrs hmal hrv hbt =>
    rw [← hcv] at hp
    rw [← hvs] at hv
    rw [← hK.decls] at hsig
    rw [← hfst] at hab
    exact ⟨_, .external hp hv hn hb hal hk hsig hab hlen hex hrs hmal hrv hbt⟩
  | placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno =>
    rw [← hcv] at hp
    rw [← hvs] at hv
    rw [← hK.decls] at hsig
    rw [← hfst] at hab hno
    exact ⟨_, .placeRefused hp hv hn hb hal hk hsig hsa hab hlen hex hno⟩
  | placeMemRefused hp hv hn hb hal hk hsig hab hlen hex hrs hmal hno =>
    rw [← hcv] at hp
    rw [← hvs] at hv
    rw [← hK.decls] at hsig
    rw [← hfst] at hab
    exact ⟨_, .placeMemRefused hp hv hn hb hal hk hsig hab hlen hex hrs hmal hno⟩

section
variable {a' a : Act} {body' : List Inst} {term' term : Term} {l : Label} {b : Block} {done : List Inst}
  {dst : Option ATemp} {g : Callee} {sig : Sig} {args : List AExpr} {rest : List Inst}

theorem RunAt.callee (hr : resolve gs' = resolve gs)
    (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done) :
    calleeVal instrSem (a'.ctx gs') a'.temps (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) =
      calleeVal instrSem (a.ctx gs) a.temps g := by
  rw [h.same.ctx hr]
  exact calleeVal_ren fun x hx => h.uses x (by simp [Inst.uses, instrUses, hx])

theorem RunAt.callArgs (hr : resolve gs' = resolve gs)
    (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done) :
    evalList instrSem (a'.ctx gs') a'.temps (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done)))) =
      evalList instrSem (a.ctx gs) a.temps args := by
  rw [h.same.ctx hr]
  exact evalList_ren fun x hx => h.uses x (by simp only [Inst.uses, instrUses, List.mem_append]; exact .inr hx)

/-- **A call of the constructed units is one of the originals.** -/
theorem callStep_back (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {stk' stk : List Frame}
    (hs : StkRel stk' stk) {m : C.Mem}
    (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done)
    {lb : Option C.Event} {s' : State}
    (hc : CallStep instrSem gs' log a'
      (dst.map fun x => ⟨x.1, ⟨uRen (cf a.fn).N
        (updEnv (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) (.op (.call dst g sig args))) x⟩⟩)
      (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) sig
      (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done))))
      (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.op (.call dst g sig args)]))
        ((cf a.fn).baseOf l + (done ++ [Inst.op (.call dst g sig args)]).length) rest) term' stk' m lb s') :
    ∃ s, CallStep instrSem gs log a dst g sig args rest term stk m lb s ∧ ∃ j, SR j s' s :=
  have hsu := h.susp
  callStep_gen hK hG hall hs (h.callee hK.resolve) (h.callArgs hK.resolve) (renA_fst _ _) h.same.unit
    (.internal ⟨_, _, _, hsu⟩) (fun _ _ => .pending ⟨_, _, _, hsu⟩) hc

/-- **A call of the originals is one of the constructed units.** -/
theorem callStep_fwd (hK : Mix En gs gs') (hall : AllOk En gs) {stk' stk : List Frame} {m : C.Mem}
    (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done)
    {lb : Option C.Event} {s : State} (hc : CallStep instrSem gs log a dst g sig args rest term stk m lb s)
    (dst' : Option ATemp) (rest' : List Inst) :
    ∃ s', CallStep instrSem gs' log a' dst' (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) sig
      (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done)))) rest' term' stk' m lb s' :=
  callStep_genFwd hK hall (h.callee hK.resolve) (h.callArgs hK.resolve) (renA_fst _ _) h.same.unit hc

theorem RunAt.memCallee (hr : resolve gs' = resolve gs) {x : Temp .ptr} {n al : Nat}
    (h : RunAt a' body' term' a (.callMem x g sig n al args :: rest) term l b done) :
    calleeVal instrSem (a'.ctx gs') a'.temps (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) =
      calleeVal instrSem (a.ctx gs) a.temps g := by
  rw [h.same.ctx hr]
  exact calleeVal_ren fun y hy => h.uses y (by simp [Inst.uses, hy])

theorem RunAt.memArgs (hr : resolve gs' = resolve gs) {x : Temp .ptr} {n al : Nat}
    (h : RunAt a' body' term' a (.callMem x g sig n al args :: rest) term l b done) :
    evalList instrSem (a'.ctx gs') a'.temps (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done)))) =
      evalList instrSem (a.ctx gs) a.temps args := by
  rw [h.same.ctx hr]
  exact evalList_ren fun y hy => h.uses y (by simp only [Inst.uses, List.mem_append]; exact .inr hy)

/-- **A call returning in memory of the constructed units is one of the
originals.** -/
theorem callMemStep_back (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {stk' stk : List Frame}
    (hs : StkRel stk' stk) {m : C.Mem} {x : Temp .ptr} {n al : Nat}
    (h : RunAt a' body' term' a (.callMem x g sig n al args :: rest) term l b done)
    {lb : Option C.Event} {s' : State}
    (hc : CallMemStep instrSem gs' log a' (renT (dRen (cf a.fn).N ((cf a.fn).baseOf l + done.length)) x)
      (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) sig n al
      (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done))))
      (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.callMem x g sig n al args]))
        ((cf a.fn).baseOf l + (done ++ [Inst.callMem x g sig n al args]).length) rest) term' stk' m lb s') :
    ∃ s, CallMemStep instrSem gs log a x g sig n al args rest term stk m lb s ∧ ∃ j, SR j s' s :=
  callMemStep_gen hK hG hall hs (h.memCallee hK.resolve) (h.memArgs hK.resolve) (renA_fst _ _)
    (fun bt => .internal ⟨_, _, _, (h.callMem_next hG bt).toSusp⟩)
    (fun bt _ _ => .pending ⟨_, _, _, (h.callMem_next hG bt).toSusp⟩) hc

/-- **A call returning in memory of the originals is one of the
constructed units.** -/
theorem callMemStep_fwd (hK : Mix En gs gs') (hall : AllOk En gs) {stk' stk : List Frame} {m : C.Mem}
    {x : Temp .ptr} {n al : Nat}
    (h : RunAt a' body' term' a (.callMem x g sig n al args :: rest) term l b done)
    {lb : Option C.Event} {s : State} (hc : CallMemStep instrSem gs log a x g sig n al args rest term stk m lb s)
    (x' : Temp .ptr) (rest' : List Inst) :
    ∃ s', CallMemStep instrSem gs' log a' x' (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) sig n al
      (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done)))) rest' term' stk' m lb s' :=
  callMemStep_genFwd hK hall (h.memCallee hK.resolve) (h.memArgs hK.resolve) (renA_fst _ _) hc

end

/-- **A call from a function left as it is**, both ways. -/
theorem callStep_backId (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {stk' stk : List Frame}
    (hs : StkRel stk' stk) {m : C.Mem} {a : Act} {dst : Option ATemp} {g : Callee} {sig : Sig}
    {args : List AExpr} {body : List Inst} {term : Term} {lb : Option C.Event} {s' : State}
    (hc : CallStep instrSem gs' log a dst g sig args body term stk' m lb s') :
    ∃ s, CallStep instrSem gs log a dst g sig args body term stk m lb s ∧ ∃ j, SR j s' s :=
  callStep_gen hK hG hall hs (by rw [Act.ctx, hK.resolve]; rfl) (by rw [Act.ctx, hK.resolve]; rfl) rfl rfl
    .internalId (fun _ _ => .pendingId) hc

theorem callStep_fwdId (hK : Mix En gs gs') (hall : AllOk En gs) {stk' stk : List Frame} {m : C.Mem} {a : Act}
    {dst : Option ATemp} {g : Callee} {sig : Sig} {args : List AExpr} {body : List Inst} {term : Term}
    {lb : Option C.Event} {s : State} (hc : CallStep instrSem gs log a dst g sig args body term stk m lb s) :
    ∃ s', CallStep instrSem gs' log a dst g sig args body term stk' m lb s' :=
  callStep_genFwd hK hall (by rw [Act.ctx, hK.resolve]; rfl) (by rw [Act.ctx, hK.resolve]; rfl) rfl rfl hc

/-- **A call returning in memory from a function left as it is**, both
ways. -/
theorem callMemStep_backId (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {stk' stk : List Frame}
    (hs : StkRel stk' stk) {m : C.Mem} {a : Act} {dst : Temp .ptr} {g : Callee} {sig : Sig} {n al : Nat}
    {args : List AExpr} {body : List Inst} {term : Term} {lb : Option C.Event} {s' : State}
    (hc : CallMemStep instrSem gs' log a dst g sig n al args body term stk' m lb s') :
    ∃ s, CallMemStep instrSem gs log a dst g sig n al args body term stk m lb s ∧ ∃ j, SR j s' s :=
  callMemStep_gen hK hG hall hs (by rw [Act.ctx, hK.resolve]; rfl) (by rw [Act.ctx, hK.resolve]; rfl) rfl
    (fun _ => .internalId) (fun _ _ _ => .pendingId) hc

theorem callMemStep_fwdId (hK : Mix En gs gs') (hall : AllOk En gs) {stk' stk : List Frame} {m : C.Mem} {a : Act}
    {dst : Temp .ptr} {g : Callee} {sig : Sig} {n al : Nat} {args : List AExpr} {body : List Inst} {term : Term}
    {lb : Option C.Event} {s : State} (hc : CallMemStep instrSem gs log a dst g sig n al args body term stk m lb s) :
    ∃ s', CallMemStep instrSem gs' log a dst g sig n al args body term stk' m lb s' :=
  callMemStep_genFwd hK hall (by rw [Act.ctx, hK.resolve]; rfl) (by rw [Act.ctx, hK.resolve]; rfl) rfl hc

end VerifiedCC.Proof.Ssa
