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

/-- The functions the simulation meets are all constructible. -/
def AllOk (gs : List Cfg.Unit) : Prop := ∀ u sym fn, funcIn gs u sym = some fn → ok fn = true

variable {gs : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event}

theorem funcIn_back {u : Nat} {sym : String} {fn' : Func} (h : funcIn (gs.map ssa) u sym = some fn') :
    ∃ fn, funcIn gs u sym = some fn ∧ fn' = func fn := by
  rw [funcIn_ssa] at h
  cases hf : funcIn gs u sym with
  | none => rw [hf] at h; cases h
  | some fn => rw [hf] at h; cases h; exact ⟨fn, rfl, rfl⟩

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
    (a := { Act.start u fn σ bs vs with va }) ⟨rfl, rfl, rfl, rfl, hok, rfl⟩ rfl rfl with h | h
  · exact ⟨0, .run h hs⟩
  · exact ⟨1, .start h hs⟩

section
variable {a' a : Act} {body' : List Inst} {term' term : Term} {l : Label} {b : Block} {done : List Inst}
  {dst : Option ATemp} {g : Callee} {sig : Sig} {args : List AExpr} {rest : List Inst}

theorem RunAt.callee (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done) :
    calleeVal instrSem (a'.ctx (gs.map ssa)) a'.temps (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) =
      calleeVal instrSem (a.ctx gs) a.temps g := by
  rw [h.same.ctx]
  exact calleeVal_ren fun x hx => h.uses x (by simp [Inst.uses, instrUses, hx])

theorem RunAt.callArgs (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done) :
    evalList instrSem (a'.ctx (gs.map ssa)) a'.temps (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done)))) =
      evalList instrSem (a.ctx gs) a.temps args := by
  rw [h.same.ctx]
  exact evalList_ren fun x hx => h.uses x (by simp only [Inst.uses, instrUses, List.mem_append]; exact .inr hx)

/-- **A call of the constructed units is one of the originals.** -/
theorem callStep_back (hG : Good) (hall : AllOk gs) {stk' stk : List Frame} (hs : StkRel stk' stk) {m : C.Mem}
    (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done)
    {lb : Option C.Event} {s' : State}
    (hc : CallStep instrSem (gs.map ssa) log a'
      (dst.map fun x => ⟨x.1, ⟨uRen (cf a.fn).N
        (updEnv (σAt a.fn l done) ((cf a.fn).baseOf l + done.length) (.op (.call dst g sig args))) x⟩⟩)
      (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) sig
      (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done))))
      (rwBody (cf a.fn).N (σAt a.fn l (done ++ [Inst.op (.call dst g sig args)]))
        ((cf a.fn).baseOf l + (done ++ [Inst.op (.call dst g sig args)]).length) rest) term' stk' m lb s') :
    ∃ s, CallStep instrSem gs log a dst g sig args rest term stk m lb s ∧ ∃ j, SR j s' s := by
  have hsu := h.susp
  cases hc with
  | internal hp hvs hn hb hal hk hf hsig hind hbp hva heb' =>
    rw [h.callee] at hp
    rw [h.callArgs] at hvs
    obtain ⟨fn, hfn, rfl⟩ := funcIn_back hf
    have hok := hall _ _ _ hfn
    obtain ⟨eb, heb⟩ := entry_of_ok hok
    obtain ⟨j, hj⟩ := sr_start hG hok heb heb' _ _ _ _ (.cons (.internal ⟨_, _, _, hsu⟩) hs) _
    rw [h.same.unit] at hva
    exact ⟨_, .internal hp hvs hn hb hal hk hfn hsig hind (bindParams_congr (func_slotDecl fn) hbp) hva heb, j, hj⟩
  | external hp hvs hn hb hal hk hsig hab hlen hex hrs =>
    rw [h.callee] at hp
    rw [h.callArgs] at hvs
    rw [decls_ssa] at hsig
    rw [renA_fst] at hab
    exact ⟨_, .external hp hvs hn hb hal hk hsig hab hlen hex hrs, 0, .wait (.cons (.pending ⟨_, _, _, hsu⟩) hs)⟩
  | placeRefused hp hvs hn hb hal hk hsig hsa hab hlen hex hno =>
    rw [h.callee] at hp
    rw [h.callArgs] at hvs
    rw [decls_ssa] at hsig
    rw [renA_fst] at hab hno
    exact ⟨_, .placeRefused hp hvs hn hb hal hk hsig hsa hab hlen hex hno, 0, .refused⟩

/-- **A call of the originals is one of the constructed units.** -/
theorem callStep_fwd (hall : AllOk gs) {stk' stk : List Frame} {m : C.Mem}
    (h : RunAt a' body' term' a (.op (.call dst g sig args) :: rest) term l b done)
    {lb : Option C.Event} {s : State} (hc : CallStep instrSem gs log a dst g sig args rest term stk m lb s)
    (dst' : Option ATemp) (rest' : List Inst) :
    ∃ s', CallStep instrSem (gs.map ssa) log a' dst' (renCallee (uRen (cf a.fn).N (σAt a.fn l done)) g) sig
      (args.map (renA (uRen (cf a.fn).N (σAt a.fn l done)))) rest' term' stk' m lb s' := by
  cases hc with
  | @internal _ _ _ _ _ _ fn _ _ _ _ _ _ _ hp hvs hn hb hal hk hf hsig hind hbp hva heb =>
    rw [← h.callee] at hp
    rw [← h.callArgs] at hvs
    have hok := hall _ _ _ hf
    obtain ⟨eb', heb'⟩ := entry'_of_ok hok
    exact ⟨_, .internal (fn := func fn) hp hvs hn hb hal hk (by rw [funcIn_ssa, hf]; rfl) hsig hind
      (bindParams_congr (func_slotDecl fn).symm hbp) (by rw [h.same.unit]; exact hva) heb'⟩
  | external hp hvs hn hb hal hk hsig hab hlen hex hrs =>
    rw [← h.callee] at hp
    rw [← h.callArgs] at hvs
    rw [← decls_ssa] at hsig
    rw [← renA_fst (uRen (cf a.fn).N (σAt a.fn l done))] at hab
    exact ⟨_, .external hp hvs hn hb hal hk hsig hab hlen hex hrs⟩
  | placeRefused hp hvs hn hb hal hk hsig hsa hab hlen hex hno =>
    rw [← h.callee] at hp
    rw [← h.callArgs] at hvs
    rw [← decls_ssa] at hsig
    rw [← renA_fst (uRen (cf a.fn).N (σAt a.fn l done))] at hab hno
    exact ⟨_, .placeRefused hp hvs hn hb hal hk hsig hsa hab hlen hex hno⟩

end

end VerifiedCC.Proof.Ssa
