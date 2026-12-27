/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.VaEntry

/-!
# The memory bridge: calls

`CallSim` (`Bridge/StepCases.lean`): a flat step of a call instruction is
matched by the source's call.

* If the source has no call step, it is undefined (`Step.callUB`).
* Otherwise the source's step decides the callee: the function block it
  reaches is the symbol the flat machine resolves (`callee_sym`), and the
  block's kind says whether a unit defines it, as `findDef` does
  (`FunInv`).
* **An internal call** (`enter_sim`): the flat frame below the caller's
  aligned stack pointer is free of live blocks (`run_above`), so the
  source's parameter slots can be placed at the frame's slot addresses,
  and the flat stores of the arguments are the source's (`bind_sim`).
  If the frame would reach the guard, the flat machine faults, which
  the source's step permits.
* **An external call** (`ext_sim`): the source passes the flat machine's
  ABI values, exposing each pointer argument's block at its target
  address (`toAbiList_exists`), then shares the closure.
* A flat call that cannot be made (`callWrong`) has no source call step
  either: each source step gives a flat one.

Owner: lane C.
-/

namespace VerifiedCC.Bridge.CallStep

open C IR Flat IR.Cfg Sem
open VerifiedCC.Bridge

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

/-- The call instruction is typed (`ProgOk.calls`). -/
theorem call_typed (hok : ProgOk gs) {ca : Cfg.Act} {dst : Option ATemp} {g : Callee} {sig : Sig}
    {args : List AExpr} {body : List Inst} {term : Term}
    (hc : CodeAt gs ca.unit ca.fn (.op (.call dst g sig args) :: body) term) :
    args.map (·.1) = sig.params := by
  obtain ⟨hmem, l, blk, hlb, hsuf, -⟩ := hc
  exact (hok.calls _ _ hmem l blk hlb _ (hsuf.subset List.mem_cons_self)).1

theorem code_rest {u : Nat} {fn : Func} {i : Inst} {body : List Inst} {term : Term}
    (hc : CodeAt gs u fn (i :: body) term) : CodeAt gs u fn body term := by
  obtain ⟨hmem, l, blk, hlb, hsuf, ht⟩ := hc
  exact ⟨hmem, l, blk, hlb, (List.suffix_cons _ _).trans hsuf, ht⟩

theorem stkLive_cons (fr : Cfg.Frame) (stk : List Cfg.Frame) :
    stkLive (fr :: stk) = (frameAct fr).live ++ stkLive stk := by
  simp [stkLive]

/-- A function that makes a call out of the units may call out
(`Cfg.Func.callsOut`): the callee is a pointer, or a symbol of external
linkage, which is not the function itself (the units define that). -/
theorem callsOut_of_ext {u : Nat} {fn : Func} {fa : FAct} {dst : Option ATemp} {g : Callee} {sig : Sig}
    {args : List AExpr} {body : List Inst} {term : Term} {sym : C.Sym}
    (hc : CodeAt gs u fn (.op (.call dst g sig args) :: body) term) (hu : fa.unit = u)
    (hres : resolveCallee gs FL fa g = some sym) (hfd : findDef gs sym = none) (hsu : sym.unit = none) :
    fn.callsOut = true := by
  obtain ⟨hmem, l, blk, hlb, hsuf, -⟩ := hc
  unfold Func.callsOut
  rw [Bool.or_eq_true, List.any_eq_true]
  refine .inl ⟨(l, blk), hlb, List.any_eq_true.2 ⟨_, hsuf.subset List.mem_cons_self, ?_⟩⟩
  cases g with
  | indirect p => rfl
  | direct g' =>
    simp only [resolveCallee, Option.some.injEq] at hres
    subst hres
    have hint : g'.internal = false := by
      cases h : g'.internal
      · rfl
      · simp [symOfRef, h] at hsu
    simp only [hint, Bool.not_false, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine .inl ?_
    rintro rfl
    rw [hu] at hfd
    unfold findDef at hfd
    rw [List.find?_eq_none] at hfd
    exact hfd _ hmem (by simp)

/-- A pending call's activation has room for its argument window
(`FrameLayout.WF.out`). -/
theorem room_of_ext {ta : TA} {m : Mem} {ca : Cfg.Act} {fa : FAct} (ha : ActRel FL ta m ca fa)
    (h : ca.fn.callsOut = true) : fa.Room := by
  have hwf := ha.frame.2
  rw [← ha.fn] at h hwf
  refine ⟨by have := (hwf.out h).1; omega, (hwf.out h).2, fun hv r hr => ?_⟩
  obtain ⟨r', hr', -, -, h2, -⟩ := hwf.va hv
  rw [hr] at hr'; cases hr'
  rw [← hwf.outCalls h]; exact h2

/-- **An internal call**: the flat machine stores the arguments after the
temp entry parameter's (`Func.slotArgs`) in the callee's frame, and
starts the temp entry parameter with the first (`FTemps.start`), and the
source's step to the callee is related. -/
theorem enter_sim (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ Mem.addrBound) (hok : ProgOk gs) {ta : TA} {fa : FAct} {dst : Option ATemp}
    {g : Callee} {sig : Sig} {args : List AExpr} {body : List Inst} {term : Term} {fstk : List FFrame}
    {f : FMem} {ca : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.run fa (.op (.call dst g sig args) :: body) term fstk f)
      (.run (.op (.call dst g sig args) :: body) term ca stk m) log)
    {vs : List Val} {u : Nat} {fn : Func} {σ : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    {eb : Cfg.Block} {sym : C.Sym} {fl : FrameLayout} {fvs : List FVal}
    (hev : evalList instrSem (ca.ctx gs) ca.temps args = some vs) (hsig : fn.sig = sig)
    (hbp : BindParams fn u (fun _ => none) m fn.params (fn.slotArgs vs) σ m' bs) (hent : fn.block fn.entry = some eb)
    (hstep : Step instrSem gs E log (.run (.op (.call dst g sig args) :: body) term ca stk m) none
      (.run eb.body eb.term (Act.start u fn σ bs vs) (.internal dst body term ca :: stk) m'))
    (hfd : findDef gs sym = some (u, fn)) (hfr : FL.frame (symOfRef u fn.name) = some fl)
    (hfit : FL.stackLo + fl.size ≤ frameBase fa.sp) (hfev : fa.evalList FL args = some fvs) :
    ∃ f', bindParams (slotAddrAt fl (frameBase fa.sp)) f fn.params (fn.slotArgs fvs) = some f' ∧
      ∃ ta', Inv gs E FL m₀ ta' (.run ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.start fn.resParam fvs, fa.heap, frameBase fa.sp - fl.size, [], 0⟩ eb.body eb.term
          (.internal { fa with vaOut := 0 } dst body term :: fstk) f')
        (.run eb.body eb.term (Act.start u fn σ bs vs) (.internal dst body term ca :: stk) m') (log ++ []) := by
  obtain ⟨⟨tr, hreach⟩, hrel, ⟨hfits, hnest⟩, hown, hfun, ⟨hcode, hstkc⟩, hmapped, hheap, hcalls, hroom, hva⟩ := hI
  obtain ⟨-, -, hM, hsr, ha, hs, hfi⟩ := hrel
  have hmem := findDef_mem hfd
  have hfok := funcOk_of_mem hok hmem
  obtain ⟨fl', hfr', hflwf⟩ := hwf.frame u fn hmem
  rw [hfr] at hfr'; cases hfr'
  have h16 := hwf.stackLo; have := hwf.stackLo16
  have htop := hwf.top; have htopC := Nat.le_trans hwf.top.2.2 hab
  have hsp := fits_sp_le hfits
  have hstop := stkSp_le_top hnest
  have hBle := frameBase_le fa.sp
  -- The arguments, at the parameters' types.
  obtain ⟨fvs', hfev', hlr, hlen⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps args hev
  have hfev'' : fa.evalList FL args = some fvs' := hfev'
  rw [hfev] at hfev''; cases hfev''
  have htys : args.map (·.1) = fn.paramTys := by
    rw [call_typed hok hcode, hfok.sig, hsig]
  rw [htys] at hlr
  -- The temp entry parameter's argument, and the slot parameters'.
  obtain ⟨hlr, htr⟩ := argRel_split (r := fn.resParam) (ps := fn.params.map (·.2)) hlr
  -- The callee's frame is free.
  have hocc : Occ fn fl (frameBase fa.sp) ta m [] := by
    intro b blk x hb hal hx
    rcases run_above hown ha hs hfits hnest hva.2 (fun _ h1 h2 => run_below_held hfits hnest h1 h2) b blk x hb hal hx
      with hout | hge
    · unfold OutStack at hout; omega
    · omega
  obtain ⟨f', ta', hbind, hI', hext, hold, haddr', hmapeq, -, hnd, hL, hN, hσo, hdiff⟩ :=
    bind_sim hflwf (frameBase_mod _) (by omega) (by omega) (hok.slotPos u fn hmem) hbp hM hocc (by simp)
      hfok.paramsNodup hlr (fun _ _ h => by cases h) (fun x h1 h2 => hmapped x (by omega) (by omega))
  refine ⟨f', hbind, ta', ?_⟩
  -- The new state.
  have hact : ActRel FL ta' m' (Act.start u fn σ bs vs) ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.start fn.resParam fvs, fa.heap, frameBase fa.sp - fl.size, [], 0⟩ :=
    { unit := rfl, fn := rfl, frame := ⟨hfr, hflwf⟩,
      temps := htr.ext hext,
      slots := fun g b h => by
        simpa [FAct.slotAddr, FAct.isDynSlot, (hok.static u fn hmem).1] using haddr' g b h
      live := fun b hb => by
        obtain ⟨-, s, d, blk, h1, h2, h3, h4, h5, h6, -⟩ := hL b hb
        exact .inl ⟨s, d, blk, h1, h2, h3, h4, h5, h6⟩
      liveNodup := hnd
      slotLive := fun s b hsb => by
        rcases hσo s b hsb with h | hb
        · cases h
        · obtain ⟨-, -, -, blk, -, -, hblk, -⟩ := hL b hb
          exact ⟨blk, hblk, fun _ => hb⟩
      va := fun vf h => by cases h
      slotTy := fun b hb s d blk hsb hd hblk => by
        obtain ⟨-, s', d', blk', hs', hd', hb', -, -, -, hty⟩ := hL b hb
        have e := slot_unique hflwf (hok.slotPos u fn hmem) (by omega) haddr' hsb hs' hd hd'
        subst e; cases (hd'.symm.trans hd : some d' = some d); rw [hblk] at hb'; cases hb'; exact hty
      vaTy := fun vf h => by cases h
      tmps := rfl }
  -- The caller records no overflow area (`FAct.vaOut`): the callee is not variadic.
  have ha₁ := actRel_adds ha hext hold
  have ha₀ : ActRel FL ta' m' ca { fa with vaOut := 0 } :=
    ⟨ha₁.unit, ha₁.fn, ha₁.frame, ha₁.temps, ha₁.slots, ha₁.live, ha₁.liveNodup, ha₁.slotLive, ha₁.va, ha₁.slotTy, ha₁.vaTy, ha₁.tmps⟩
  have hstk : StackRel FL ta' m' (.internal dst body term ca :: stk) (.internal { fa with vaOut := 0 } dst body term :: fstk) :=
    .internal ha₀ (stackRel_adds hext hold hs)
  have hfits' : Fits FL ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.start fn.resParam fvs, fa.heap, frameBase fa.sp - fl.size, [], 0⟩
      (stkSp FL (.internal { fa with vaOut := 0 } dst body term :: fstk)) :=
    ⟨⟨rfl, rfl⟩, frameBase_mod _, hfit, frameBase_le _, Nat.le_refl _⟩
  have hnest' : Nested FL (.internal { fa with vaOut := 0 } dst body term :: fstk) :=
    ⟨⟨hfits.sp, hfits.base16, hfits.lo, hfits.caller, hfits.hi⟩, hnest⟩
  have hvaN : VaOutAt m' (Act.start u fn σ bs vs)
      ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.start fn.resParam fvs, fa.heap, frameBase fa.sp - fl.size, [], 0⟩
      (.internal { fa with vaOut := 0 } dst body term :: fstk) ∧
      VaOutStk m' (.internal dst body term ca :: stk) (.internal { fa with vaOut := 0 } dst body term :: fstk) :=
    ⟨VaOutAt.of_none rfl, VaOutAt.congr rfl rfl (VaOutAt.adds hold hva.1), VaOutStk.adds hold hva.2⟩
  -- A new block lies in the callee's frame.
  have hnew : ∀ b blk a, m'.blocks b = some blk → m.blocks b = none → ta' b = some a →
      FL.stackLo ≤ a ∧ a + blk.size ≤ FL.top := by
    intro b blk a hb hm hta
    obtain ⟨-, -, -, -, -, -, x, hx, h1, h2⟩ := hN b blk hb hm
    rw [hx] at hta; cases hta
    omega
  have hown' : StackOwn FL ta' m' ((Act.start u fn σ bs vs).live ++ stkLive (.internal dst body term ca :: stk))
      (callsOf FL none fa.base fstk) := by
    intro b blk x hb hal hx
    cases hm : m.blocks b with
    | none => exact .inr (.inl (List.mem_append_left _ (hN b blk hb hm).1))
    | some blk₀ =>
      have := hold b blk₀ hm
      rw [hb] at this; cases this
      rw [hext.ta_eq b (by simp [hm])] at hx
      rcases hown b blk x hm hal hx with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_append_right _ (by rw [stkLive_cons]; exact h)))
      · exact .inr (.inr h)
  have hro : Avoids ta' m' (readOnlyB gs FL) wSel := by
    intro b blk a i hb hal ho hw hta hi
    cases hm : m.blocks b with
    | none =>
      have := hnew b blk a hb hm hta
      exact readOnlyB_stack hwf (by omega) (by omega)
    | some blk₀ =>
      have := hold b blk₀ hm
      rw [hb] at this; cases this
      rw [hext.ta_eq b (by simp [hm])] at hta
      exact hfi.readOnly b blk a i hm hal ho hw hta hi
  have hvol : VolAt ta' m' FL.volB := by
    intro b blk a i hb hal ho hta hi hv
    cases hm : m.blocks b with
    | none =>
      have := hnew b blk a hb hm hta
      rw [hwf.volB_stack (by omega) (by omega)] at hv; cases hv
    | some blk₀ =>
      have := hold b blk₀ hm
      rw [hb] at this; cases this
      rw [hext.ta_eq b (by simp [hm])] at hta
      exact hfi.vol b blk a i hm hal ho hta hi hv
  have hcover : VolCoverStk FL ta' m' := by
    intro b blk a j k hb hal ho hta hv
    cases hm : m.blocks b with
    | none =>
      obtain ⟨-, -, how, -⟩ := hN b blk hb hm
      have := hnew b blk a hb hm hta
      have := volatileAt_lt_size hv
      exact .inr ⟨by rw [how]; nofun, by omega, by omega⟩
    | some blk₀ =>
      have := hold b blk₀ hm
      rw [hb] at this; cases this
      rw [hext.ta_eq b (by simp [hm])] at hta
      exact hfi.cover b blk a j k hm hal ho hta hv
  have hcov : Covered ta' m' (OwnedStk gs FL) := by
    intro b blk a hb hal hadd hta i hi
    cases hm : m.blocks b with
    | none =>
      have := hnew b blk a hb hm hta
      exact .inr ⟨by omega, by omega⟩
    | some blk₀ =>
      have := hold b blk₀ hm
      rw [hb] at this; cases this
      rw [hext.ta_eq b (by simp [hm])] at hta
      exact hfi.covered b blk a hm hal hadd hta i hi
  have hheap' : HeapInv gs FL ta' m' fa.heap := hheap.step fun b blk hb hal => by
    change m'.blocks b = some blk at hb
    cases hm : m.blocks b with
    | none =>
      obtain ⟨-, -, hown, -⟩ := hN b blk hb hm
      exact .inr ⟨by rw [hown]; nofun, fun y hy => hnew b blk y hb hm hy⟩
    | some blk₀ =>
      have := hold b blk₀ hm
      rw [hb] at this; cases this
      exact .inl ⟨blk, hm, hal, rfl, rfl, rfl, rfl, hext.ta_eq b (by simp [hm]), id⟩
  exact
    { reach := reach_step ⟨tr, hreach⟩ hstep
      rel := ⟨rfl, rfl, hI', hsr.ext hext, hact, hstk,
        ⟨run_avoids h16.2 hown' hact hstk hfits' hnest' hvaN (accReserved_heap (a := ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.start fn.resParam fvs, fa.heap, frameBase fa.sp - fl.size, [], 0⟩) hheap' hfits' hnest' hroom), hro, hcov, hvol, hcover⟩⟩
      geo := ⟨hfits', hnest'⟩
      own := hown'
      fn := funInv_adds hfun hext hold fun b blk hb hm => (hN b blk hb hm).2.1
      code := ⟨⟨hmem, fn.entry, eb, lookup_mem' hent, List.suffix_refl _, rfl⟩, code_rest hcode, hstkc⟩
      mapped := fun x h1 h2 => by rw [show fmemOf _ = f' from rfl, hmapeq x]; exact hmapped x h1 h2
      heap := hheap'
      calls := by show activeCalls _ = _; simp only [List.append_nil]; exact hcalls
      room := hroom
      va := hvaN }

/-- **An external call**: the source passes the flat machine's ABI
values, and its step to the environment is related. -/
theorem ext_sim (hwf : FL.WF gs) {ta : TA} {fa : FAct} {dst : Option ATemp}
    {g : Callee} {sig : Sig} {args : List AExpr} {body : List Inst} {term : Term} {fstk : List FFrame}
    {f : FMem} {ca : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.run fa (.op (.call dst g sig args) :: body) term fstk f)
      (.run (.op (.call dst g sig args) :: body) term ca stk m) log)
    {p : Ptr} {vs : List Val} {b : BlockId} {blk : C.Block} {sym : String}
    {fvs : List FVal} (hroom' : fa.Room)
    (hc : calleeVal instrSem (ca.ctx gs) ca.temps g = some (.ptr p))
    (hev : evalList instrSem (ca.ctx gs) ca.temps args = some vs)
    (hn : ∃ s, m.norm p = .blk b 0 s) (hb : m.blocks b = some blk) (hal : blk.alive)
    (hk : blk.kind = .function none sym) (hx : Lc.ExtSigOK (gs.map (·.decls)) sym sig)
    (hsh : ∀ tv ∈ (args.map (·.1)).zip vs, AbiShape m tv) (hfev : fa.evalList FL args = some fvs) :
    ∃ s', Rel gs E FL m₀ 0 (.wait (.pending fa dst sig.ret sym body term :: fstk) f fa.sp fa.heap) s' ∧
      Plus (Cfg.lts gs E) (.run (.op (.call dst g sig args) :: body) term ca stk m, log)
        [.extCall sym (fvs.map FVal.abi) (outWit FL fa.sp)] s' := by
  obtain ⟨⟨tr, hreach⟩, hrel, ⟨hfits, hnest⟩, hown, hfun, ⟨hcode, hstkc⟩, hmapped, hheap, hcalls, hroom, hva⟩ := hI
  obtain ⟨-, -, hM, hsr, ha, hs, hfi⟩ := hrel
  obtain ⟨fvs', hfev', hlr, hlen⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps args hev
  have hfev'' : fa.evalList FL args = some fvs' := hfev'
  rw [hfev] at hfev''; cases hfev''
  obtain ⟨m₁', hT', hI₁, hg₁⟩ := toAbiList_exists hM hlr hsh
  obtain ⟨m₂', hX, hI₂, hg₂⟩ := hI₁.exposeClosure_exists vs
  obtain ⟨m₃₀, hRS, hI₃₀, hg₃₀⟩ := hI₂.revealShared_exists _ rfl
  have hI₃ := hI₃₀.pushView
  have hg := ((hg₁.trans hg₂).trans hg₃₀).trans (Grow.pushView m₃₀)
  have he := hg.memExt ta
  have hk' := Keeps.ofGrow hg
  have hlen' : (fvs.map FVal.abi).length = vs.length := by
    have := hlr.length_eq
    simp only [List.length_zip, List.length_map] at this
    simp only [List.length_map, ← this, hlen, Nat.min_self]
  have hstep : Step instrSem gs E log (.run (.op (.call dst g sig args) :: body) term ca stk m)
      (some (.extCall sym (fvs.map FVal.abi) (outWit FL fa.sp)))
      (.wait (.pending sym (fvs.map FVal.abi) [] sig.abiRet dst body term ca :: stk) m₃₀.pushView) :=
    Step.call (CallStep.external hc hev hn hb hal hk hx hT' hlen' hX hRS)
  have hstk : StackRel FL ta m₃₀.pushView (.pending sym (fvs.map FVal.abi) [] sig.abiRet dst body term ca :: stk)
      (.pending fa dst sig.ret sym body term :: fstk) := by
    have h := StackRel.pending (f := sym) (args := fvs.map FVal.abi) (hist := []) (ret := sig.abiRet) (dst := dst)
      (body := body) (term := term) (ha.keeps he hk') (hs.keeps he hk')
    rwa [Sig.abiRet_ty] at h
  have hnest' : Nested FL (.pending fa dst sig.ret sym body term :: fstk) := ⟨hfits, hnest⟩
  have hown' : StackOwn FL ta m₃₀.pushView (stkLive (.pending sym (fvs.map FVal.abi) [] sig.abiRet dst body term ca :: stk))
      (callsOf FL (some (outWit FL fa.sp)) fa.base fstk) := by
    rw [stkLive_cons]
    exact (stackOwn_grow hown hg).weaken (callsOf_out_sub (fits_stackLo hfits) hwf.top.1)
  have hsz : ∀ b blk, m.blocks b = some blk → ∃ blk', m₃₀.pushView.blocks b = some blk' ∧ blk'.size = blk.size :=
    fun b blk h => by obtain ⟨blk', h', e, -⟩ := hk'.kept b blk h; exact ⟨blk', h', e⟩
  have hvaW : VaOutStk m₃₀.pushView (.pending sym (fvs.map FVal.abi) [] sig.abiRet dst body term ca :: stk)
      (.pending fa dst sig.ret sym body term :: fstk) := ⟨VaOutAt.sized hsz hva.1, VaOutStk.sized hsz hva.2⟩
  refine ⟨_, .inr (.inr ⟨ta, ?_⟩), plus1 hstep⟩
  exact
    { reach := reach_step ⟨tr, hreach⟩ hstep
      rel := ⟨hI₃, hsr.ext he, hstk, ⟨wait_avoids hwf.stackLo.2 hown' hstk hnest' hvaW
          (fun _ hy => envReserved_free hnest' ⟨hroom', hroom⟩ hy),
        hfi.readOnly.keeps hk' fun _ _ => rfl, hfi.covered.grow hg, VolAt.keeps hfi.vol hk' fun _ _ => rfl,
        VolCoverStk.keeps hfi.cover hk' fun _ _ => rfl⟩⟩
      geo := ⟨Nat.le_refl _, hnest'⟩
      own := hown'
      fn := funInv_grow hfun hg
      code := ⟨code_rest hcode, hstkc⟩
      mapped := hmapped
      heap := hheap.keeps hk'
      calls := by
        change activeCalls (log ++ [Event.extCall sym (List.map FVal.abi fvs) (outWit FL fa.sp)]) = _
        rw [activeCalls_snoc, show activeCalls log = _ from hcalls]
        show ActiveCall.next (callsOf FL none fa.base fstk) _ = callsOf FL (some (outWit FL fa.sp)) fa.base fstk
        rw [callsOf_setOut none (some (outWit FL fa.sp)) fa.base fstk]
        cases callsOf FL none fa.base fstk <;> rfl
      room := ⟨⟨hroom', hroom⟩, fun _ _ _ _ _ h => by cases h⟩
      va := hvaW }

/-- **An internal call into a variadic function**: the flat machine binds
the named parameters in the callee's frame (`enter_sim`), and writes the
register save area at its frame offset and the overflow area at the
caller's aligned stack pointer, in the caller's outgoing area
(`FVaEntry`); such an entry exists (`fvaEntry_exists`), and each is
related to the source's (`va_mem`): its two new blocks are placed there. -/
theorem enter_va_sim (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ Mem.addrBound) (hok : ProgOk gs) {ta : TA} {fa : FAct} {dst : Option ATemp}
    {g : Callee} {sig : Sig} {args : List AExpr} {body : List Inst} {term : Term} {fstk : List FFrame}
    {f : FMem} {ca : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.run fa (.op (.call dst g sig args) :: body) term fstk f)
      (.run (.op (.call dst g sig args) :: body) term ca stk m) log)
    {vs : List Val} {u : Nat} {fn : Func} {σ : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    {eb : Cfg.Block} {sym : C.Sym} {fl : FrameLayout} {fvs : List FVal} {gp fp o : Nat}
    {bvf : Option VaFrame} {bva : List BlockId} {m'' : Mem}
    (hev : evalList instrSem (ca.ctx gs) ca.temps args = some vs) (hvo : fn.va = some (gp, fp, o))
    (hrn : fn.resParam = none)
    (hsig : SigFits fn.va fn.sig sig)
    (hbp : BindParams fn u (fun _ => none) m fn.params (namedArgs fn.va fn.params.length vs) σ m' bs)
    (hva : VaEntry LeanCFrontend.Target.x86_64_linux ca.unit fn.va sig.vaTys (vs.drop fn.params.length) m' bs
      bvf bva m'')
    (hent : fn.block fn.entry = some eb)
    (hstep : Step instrSem gs E log (.run (.op (.call dst g sig args) :: body) term ca stk m) none
      (.run eb.body eb.term { Act.start u fn σ bva vs with va := bvf } (.internal dst body term ca :: stk) m''))
    (hfd : findDef gs sym = some (u, fn)) (hfr : FL.frame (symOfRef u fn.name) = some fl)
    (hfit : FL.stackLo + fl.size ≤ frameBase fa.sp) (hfev : fa.evalList FL args = some fvs) :
    (fvaSize fn.va (fvs.drop fn.params.length) ≤ argWindow →
        ∃ f₁ f₂, FVaEntry fl (frameBase fa.sp) fn.va (fvs.drop fn.params.length) f f₁ ∧
          bindParams (slotAddrAt fl (frameBase fa.sp)) f₁ fn.params (namedArgs fn.va fn.params.length fvs) = some f₂) ∧
      ∀ f₁ f₂, FVaEntry fl (frameBase fa.sp) fn.va (fvs.drop fn.params.length) f f₁ →
        bindParams (slotAddrAt fl (frameBase fa.sp)) f₁ fn.params (namedArgs fn.va fn.params.length fvs) = some f₂ →
        fvaSize fn.va (fvs.drop fn.params.length) ≤ argWindow →
      ∃ ta', Inv gs E FL m₀ ta' (.run ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.zero, fa.heap,
          frameBase fa.sp - fl.size, [], 0⟩ eb.body eb.term
          (.internal { fa with vaOut := fvaSize fn.va (fvs.drop fn.params.length) } dst body term :: fstk) f₂)
        (.run eb.body eb.term { Act.start u fn σ bva vs with va := bvf } (.internal dst body term ca :: stk) m'')
        (log ++ []) := by
  obtain ⟨⟨tr, hreach⟩, hrel, ⟨hfits, hnest⟩, hown, hfun, ⟨hcode, hstkc⟩, hmapped, hheap, hcalls, hroom, hvaI⟩ := hI
  obtain ⟨-, -, hM, hsr, ha, hs, hfi⟩ := hrel
  have hmem := findDef_mem hfd
  have hfok := funcOk_of_mem hok hmem
  obtain ⟨fl', hfr', hflwf⟩ := hwf.frame u fn hmem
  rw [hfr] at hfr'; cases hfr'
  have h16 := hwf.stackLo; have := hwf.stackLo16
  have htop := hwf.top; have htopC := Nat.le_trans hwf.top.2.2 hab
  have hsp := fits_sp_le hfits
  have hstop := stkSp_le_top hnest
  have hBle := frameBase_le fa.sp
  have hspE := hfits.sp_eq
  have hflo := hfits.lo
  have hcal := hfits.caller
  have hhi := hfits.hi
  have hAW : argWindow = 128 := rfl
  have hRS : vaRegSaveSize = 176 := rfl
  -- The caller keeps its outgoing area: the call is through a variadic type.
  have hvb : sig.va = true := hsig.va (by rw [hvo]; rfl)
  have hco : ca.fn.callsOut = true := callsOut_of_va hcode hvb
  have hroomc : fa.Room := room_of_ext ha hco
  have hcwf : fa.fl.WF FL.prof fa.fn := by rw [ha.fn]; exact ha.frame.2
  have hout : fa.fl.outArea = argWindow := hcwf.outCalls (by rw [ha.fn]; exact hco)
  have hrm := hroomc.1
  -- The arguments: the named ones, then the trailing ones.
  obtain ⟨fvs', hfev', hlr, hlen⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps args hev
  have hfev'' : fa.evalList FL args = some fvs' := hfev'
  rw [hfev] at hfev''; cases hfev''
  have htys : args.map (·.1) = sig.params := call_typed hok hcode
  rw [htys] at hlr
  have hn : (fn.params.map (·.2)).length = fn.params.length := List.length_map ..
  have hpt : fn.paramTys = fn.params.map (·.2) := by simp [Func.paramTys, hrn]
  have hpre : fn.params.map (·.2) <+: sig.params := by rw [← hpt, hfok.sig]; exact hsig.params
  have hslen : sig.params.length = vs.length := by rw [← htys, List.length_map, hlen]
  obtain ⟨hlr₁, hlr₂⟩ := LRel.zip_take_drop fn.params.length hlr hslen
  have htake : sig.params.take fn.params.length = fn.params.map (·.2) := by
    rw [← hn]; exact (List.prefix_iff_eq_take.1 hpre).symm
  rw [htake] at hlr₁
  have hna : ∀ {α : Type} (xs : List α), namedArgs fn.va fn.params.length xs = xs.take fn.params.length := by
    intro α xs; simp [namedArgs, hvo]
  rw [hna] at hbp
  rw [hna]
  -- The callee's frame is free.
  have hocc : Occ fn fl (frameBase fa.sp) ta m [] := by
    intro b blk x hb hal hx
    rcases run_above hown ha hs hfits hnest hvaI.2 (fun _ h1 h2 => run_below_held hfits hnest h1 h2) b blk x hb hal hx
      with hout' | hge
    · unfold OutStack at hout'; omega
    · omega
  -- The register save area's offset, and the vector cursor past the INTEGER registers.
  obtain ⟨r, hr, hr16, hrh, hro, hrd⟩ := hflwf.va (by rw [hvo]; rfl)
  have hfpG : vaGpEnd ≤ fp := by
    have h1 := hok.vaFix u fn hmem _ hvo
    have h2 := fvaFixed_fp fn.params
    rw [← h1] at h2; exact h2
  have hBm : (frameBase fa.sp) % 16 = 0 := frameBase_mod _
  -- The two areas are clear of the caller's blocks.
  have hcR₀ : Clear ta m (frameBase fa.sp - r) (frameBase fa.sp - r + vaRegSaveSize) := by
    intro b blk x hb hal hx
    rcases hocc b blk x hb hal hx with h | h | ⟨_, h, _⟩
    · left; omega
    · right; omega
    · cases h
  have hcO₀ : ∀ n, n ≤ argWindow → Clear ta m (frameBase fa.sp) (frameBase fa.sp + n) := by
    intro n hn b blk x hb hal hx
    rcases run_above_out hown ha hs hfits hnest hvaI.2 (fun _ h1 h2 => run_below_held hfits hnest h1 h2)
        (by omega) b blk x hb hal hx with h | h
    · unfold OutStack at h; omega
    · right; omega
  -- The flat entry's writes keep the invariant, and the parameters are then bound.
  have hpre₁ : ∀ f₁, FVaEntry fl (frameBase fa.sp) (some (gp, fp, o)) (fvs.drop fn.params.length) f f₁ →
      fvaSize (some (gp, fp, o)) (fvs.drop fn.params.length) ≤ argWindow →
      MemInv ta m f₁ ∧ ∀ x, (f₁ x).isSome = (f x).isSome := by
    intro f₁ hfe hw
    cases hfe with
    | @va _ _ _ _ _ r' rb ob f₀ _ hr' hrl hol hsl hw₁ hw₂ =>
    rw [hr] at hr'; cases hr'
    exact ⟨va_reflash hM hrl hol hcR₀ (hcO₀ _ hw) hw₁ hw₂,
      fun x => by rw [writeBytes_isSome hw₂, writeBytes_isSome hw₁]⟩
  have hbind₁ : ∀ f₁, MemInv ta m f₁ → (∀ x, (f₁ x).isSome = (f x).isSome) →
      ∃ f₂ ta', bindParams (slotAddrAt fl (frameBase fa.sp)) f₁ fn.params (fvs.take fn.params.length) = some f₂ ∧
        MemInv ta' m' f₂ ∧ MemExt ta ta' m m' ∧ (∀ b blk, m.blocks b = some blk → m'.blocks b = some blk) ∧
        AddrRel ta' m' σ (slotAddrAt fl (frameBase fa.sp)) ∧ (∀ x, (f₂ x).isSome = (f₁ x).isSome) ∧
        bs.Nodup ∧
        (∀ b ∈ bs, m.blocks b = none ∧ ∃ s d blk, σ s = some b ∧ fn.slotDecl s = some d ∧
          m'.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.size = d.size ∧
          blk.ty = fn.tables.declTy u d.type) ∧
        (∀ b blk, m'.blocks b = some blk → m.blocks b = none → b ∈ bs ∧ (∃ w, blk.kind = .object w) ∧
          blk.owner = .unit ∧ blk.addr = none ∧ blk.alive = true ∧
          (∃ d ∈ fn.slots, blk.ty = fn.tables.declTy u d.type) ∧
          ∃ x, ta' b = some x ∧ frameBase fa.sp - fl.size ≤ x ∧ x + blk.size ≤ frameBase fa.sp) ∧
        (∀ s b, σ s = some b → (fun _ => none) s = some b ∨ b ∈ bs) ∧
        (∀ x, f₂ x ≠ f₁ x → ∃ s ∈ fn.params.map (·.1), ∃ d o, fn.slotDecl s = some d ∧ fl.slotOff s = some o ∧
          frameBase fa.sp - o ≤ x ∧ x < frameBase fa.sp - o + d.size) := by
    intro f₁ hM₁ hm₁
    obtain ⟨f₂, ta', hbind, hI', hext, hold, haddr', hmapeq, -, hnd, hL, hN, hσo, hdiff⟩ :=
      bind_sim hflwf (frameBase_mod _) (by omega) (by omega) (hok.slotPos u fn hmem) hbp hM₁ hocc (by simp)
        hfok.paramsNodup hlr₁ (fun _ _ h => by cases h)
        (fun x h1 h2 => by rw [hm₁]; exact hmapped x (by omega) (by omega))
    exact ⟨f₂, ta', hbind, hI', hext, hold, haddr', hmapeq, hnd, hL, hN, hσo, hdiff⟩
  refine ⟨fun hw => ?_, fun f₁ f₂' hfe hbindf hw => ?_⟩
  · rw [hvo] at hw ⊢
    obtain ⟨f₁, hfe⟩ := fvaEntry_exists (B := frameBase fa.sp) (vs := fvs.drop fn.params.length) (gp := gp) (o := o)
      hr hfpG (m := f) (fun i hi => hmapped _ (by omega) (by omega))
      (fun i hi => hmapped _ (by omega) (by omega)) (by omega)
    obtain ⟨hM₁, hm₁⟩ := hpre₁ f₁ hfe hw
    obtain ⟨f₂, -, hb, -⟩ := hbind₁ f₁ hM₁ hm₁
    exact ⟨f₁, f₂, hfe, hb⟩
  rw [hvo] at hva hfe hw
  rw [hvo]
  obtain ⟨hM₁, hm₁⟩ := hpre₁ f₁ hfe hw
  obtain ⟨f', ta', hbind, hI', hext, hold, haddr', hmapeq, hnd, hL, hN, hσo, hdiff⟩ := hbind₁ f₁ hM₁ hm₁
  obtain rfl : f' = f₂' := Option.some.inj (hbind.symm.trans hbindf)
  cases hfe with
  | @va _ _ _ _ _ r' rb ob f₀ _ hr' hrl hol hsl hw₁ hw₂ =>
  rw [hr] at hr'; cases hr'
  cases hva with
  | @va _ _ _ _ _ _ _ lay osz hlay hpl =>
  -- The trailing arguments' layouts agree.
  have hvt := hsig.vaTys (by rw [hvo]; rfl)
  have hsn : fn.sig.params.length = fn.params.length := by rw [← hfok.sig, hpt, List.length_map]
  rw [hsn] at hvt
  have hlr₂' := hlr₂.imp (fun _ _ h => ArgRel.ext hext h)
  obtain ⟨hosz, hlay'⟩ := vaLayout_rel (u := ca.unit) hvt hlr₂' (by simp [List.length_drop, hslen]) hlay
  have hN' : fvaSize (some (gp, fp, o)) (fvs.drop fn.params.length) = max osz 1 := by
    simp only [fvaSize, hosz]
  rw [hN'] at hol hw ⊢
  have hS : ∀ s ∈ lay, FSlotOK ta' m' rb ob osz s := by
    intro s hs'
    obtain ⟨y, hy, hpl', hl', hr''⟩ := LRel.mem_left hlay' s hs'
    obtain ⟨hl8, hpf⟩ := fvaLayout_slot _ _ _ _ y hy
    rw [hosz] at hpf
    exact ⟨y.2, by rw [hpl']; exact hsl y hy, hl', hr'', hl8, by rw [hpl']; exact hpf⟩
  -- The two areas are clear, the parameters' blocks too.
  have hnx : ∀ b blk, m'.blocks b = some blk → b < m'.next := fun b blk h => (hI'.alloc b).1 (by simp [h])
  have hslot : ∀ s d o', fn.slotDecl s = some d → fl.slotOff s = some o' →
      (frameBase fa.sp - o' + d.size ≤ frameBase fa.sp - r ∨ frameBase fa.sp - r + vaRegSaveSize ≤ frameBase fa.sp - o') ∧
        d.size ≤ o' ∧ o' ≤ fl.size := by
    intro s d o' hd ho'
    obtain ⟨hdm, hdi⟩ := slotDecl_mem hd
    obtain ⟨o'', ho'', hdo, hos, -⟩ := hflwf.slot d hdm
    rw [hdi, ho'] at ho''; cases ho''
    have hmt := hrd d hdm o' (by rw [hdi]; exact ho')
    simp only [Meets] at hmt
    refine ⟨by omega, by omega, hos⟩
  have hcR : Clear ta' m' (frameBase fa.sp - r) (frameBase fa.sp - r + vaRegSaveSize) := by
    intro b blk x hb hal hx
    cases hm : m.blocks b with
    | some blk₀ =>
      have := hold b blk₀ hm; rw [hb] at this; cases this
      rw [hext.ta_eq b (by simp [hm])] at hx
      exact hcR₀ b blk x hm hal hx
    | none =>
      obtain ⟨hbs, -, -, -, -, -⟩ := hN b blk hb hm
      obtain ⟨-, s, d, blk', hσ, hd, hb', -, -, hsz, -⟩ := hL b hbs
      rw [hb] at hb'; cases hb'
      obtain ⟨blk₂, a, hb₂, hta, hsa⟩ := haddr' s b hσ
      rw [hx] at hta; cases hta
      simp only [slotAddrAt, Option.map_eq_some_iff] at hsa
      obtain ⟨o', ho', rfl⟩ := hsa
      rw [hsz]
      exact (hslot s d o' hd ho').1
  have hcO : Clear ta' m' (frameBase fa.sp) (frameBase fa.sp + max osz 1) := by
    intro b blk x hb hal hx
    cases hm : m.blocks b with
    | some blk₀ =>
      have := hold b blk₀ hm; rw [hb] at this; cases this
      rw [hext.ta_eq b (by simp [hm])] at hx
      exact hcO₀ _ hw b blk x hm hal hx
    | none =>
      obtain ⟨-, -, -, -, -, -, x', hx', h1, h2⟩ := hN b blk hb hm
      rw [hx] at hx'; cases hx'
      left; omega
  -- The flat bytes of the two areas: the entry's, which the parameters' stores keep.
  have hkeep : ∀ j, (frameBase fa.sp - r ≤ j ∧ j < frameBase fa.sp - r + vaRegSaveSize) ∨ frameBase fa.sp ≤ j →
      f' j = f₁ j := by
    intro j hj
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨s, -, d, o', hd, ho', h1, h2⟩ := hdiff j hne
    have := hslot s d o' hd ho'
    omega
  have hfR : ∀ j, frameBase fa.sp - r ≤ j → j < frameBase fa.sp - r + vaRegSaveSize → f' j = rb[j - (frameBase fa.sp - r)]? := by
    intro j h1 h2
    rw [hkeep j (.inl ⟨h1, h2⟩), writeBytes_eq hw₂, writeBytes_eq hw₁]
    split
    · omega
    · split
      · rfl
      · omega
  have hfO : ∀ j, frameBase fa.sp ≤ j → j < frameBase fa.sp + ob.length → f' j = ob[j - frameBase fa.sp]? := by
    intro j h1 h2
    rw [hkeep j (.inr h1), writeBytes_eq hw₂]
    split
    · rfl
    · omega
  have hmap₂ : ∀ x, FL.stackLo ≤ x → x < FL.top → (f' x).isSome := by
    intro x h1 h2; rw [hmapeq, hm₁]; exact hmapped x h1 h2
  obtain ⟨hI'', he₂, hsh⟩ := va_mem (xr := frameBase fa.sp - r) (B := frameBase fa.sp) hI' (by omega) (by omega)
    hBm (by omega) (by omega) hcR hcO (fun i hi => hmap₂ _ (by omega) (by omega))
    (fun i hi => hmap₂ _ (by omega) (by omega)) hrl hol hfR hfO hS
  refine ⟨extTa (extTa ta' m'.next (frameBase fa.sp - r)) (m'.next + 1) (frameBase fa.sp), ?_⟩
  -- The old blocks are kept; the areas are new.
  have hold₂ : Adds m' ((vaAlloc m' osz).1.vaInstall (vaAlloc m' osz).2.1 (vaAlloc m' osz).2.2 lay) := by
    intro b blk h
    have h1 := hnx b blk h
    have e1 : b ≠ m'.next := Nat.ne_of_lt h1
    have e2 : b ≠ m'.next + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt h1)
    refine (vaInstall_other (R := (vaAlloc m' osz).2.1) (O := (vaAlloc m' osz).2.2) e1 e2 lay _).trans ?_
    simp [vaAlloc, alloc_blocks, e1, e2, h]
  have hadds : Adds m ((vaAlloc m' osz).1.vaInstall (vaAlloc m' osz).2.1 (vaAlloc m' osz).2.2 lay) :=
    fun b blk h => hold₂ _ _ (hold b blk h)
  have hmext := hext.trans he₂
  obtain ⟨cR, hRb⟩ := hsh m'.next (newBlock m' vaRegSaveSize 16 .untyped (.object true) .unit false)
    (by simp [vaAlloc, alloc_blocks])
  obtain ⟨cO, hOb⟩ := hsh (m'.next + 1) (newBlock (m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1
    (max osz 1) 16 .untyped (.object true) .unit false) (by simp [vaAlloc, alloc_blocks])
  have hbsN : ∀ b ∈ bs, b < m'.next := by
    intro b hb
    obtain ⟨-, -, -, blk, -, -, hblk, -⟩ := hL b hb
    exact hnx b blk hblk
  -- The new blocks: the parameters' and the two areas, in the stack.
  have hNB : ∀ b blk, ((vaAlloc m' osz).1.vaInstall (vaAlloc m' osz).2.1 (vaAlloc m' osz).2.2 lay).blocks b = some blk →
      m.blocks b = none → b ∈ bs ++ [m'.next, m'.next + 1] ∧ (∃ w, blk.kind = .object w) ∧ blk.owner = .unit ∧
      (blk.ty = .untyped ∨ ∃ d ∈ fn.slots, blk.ty = fn.tables.declTy u d.type) ∧ ∃ x, extTa (extTa ta' m'.next (frameBase fa.sp - r)) (m'.next + 1) (frameBase fa.sp) b = some x ∧
        FL.stackLo ≤ x ∧ x + blk.size ≤ FL.top := by
    intro b blk hb hm
    by_cases eR : b = m'.next
    · subst eR
      rw [hRb] at hb; cases hb
      refine ⟨by simp, ⟨true, rfl⟩, rfl, .inl rfl, frameBase fa.sp - r, by simp [extTa], by omega, ?_⟩
      simp only [newBlock]; omega
    by_cases eO : b = m'.next + 1
    · subst eO
      rw [hOb] at hb; cases hb
      refine ⟨by simp, ⟨true, rfl⟩, rfl, .inl rfl, frameBase fa.sp, by simp [extTa], by omega, ?_⟩
      simp only [newBlock]; omega
    have hb' : m'.blocks b = some blk := by
      rw [vaInstall_other (R := (vaAlloc m' osz).2.1) (O := (vaAlloc m' osz).2.2) eR eO lay _] at hb
      simpa [vaAlloc, alloc_blocks, eR, eO] using hb
    obtain ⟨hbs, hk, how, -, -, hty, x, hx, h1, h2⟩ := hN b blk hb' hm
    exact ⟨List.mem_append_left _ hbs, hk, how, .inr hty, x, by simp [extTa, eR, eO, hx], by omega, by omega⟩
  generalize hMd : ((vaAlloc m' osz).1.vaInstall (vaAlloc m' osz).2.1 (vaAlloc m' osz).2.2 lay) = M at *
  generalize hTd : extTa (extTa ta' m'.next (frameBase fa.sp - r)) (m'.next + 1) (frameBase fa.sp) = ta'' at *
  have hRta : ta'' m'.next = some (frameBase fa.sp - r) := by rw [← hTd]; simp [extTa]
  have hOta : ta'' (m'.next + 1) = some (frameBase fa.sp) := by rw [← hTd]; simp [extTa]
  have hσN : ∀ s b, σ s = some b → b < m'.next := by
    intro s b h
    rcases hσo s b h with h | hb
    · cases h
    · exact hbsN b hb
  -- The callee's activation.
  have hact : ActRel FL ta'' M { Act.start u fn σ (bs ++ [(vaAlloc m' osz).2.1, (vaAlloc m' osz).2.2]) vs with
        va := some ⟨(vaAlloc m' osz).2.1, (vaAlloc m' osz).2.2, gp, fp, o⟩ }
      ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.zero, fa.heap, frameBase fa.sp - fl.size, [], 0⟩ :=
    { unit := rfl, fn := rfl, frame := ⟨hfr, hflwf⟩,
      temps := fun t x => by
        show TRel _ _ t (Cfg.Temps.start fn.resParam vs ⟨t, x⟩) _
        rw [hrn]; exact trel_undef _ _ t _,
      slots := fun g b h => by
        simpa [FAct.slotAddr, FAct.isDynSlot, (hok.static u fn hmem).1] using (haddr'.ext he₂) g b h
      live := fun b hb => by
        rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨-, s, d, blk, h1, h2, h3, h4, h5, h6, -⟩ := hL b hb
          exact .inl ⟨s, d, blk, h1, h2, hold₂ _ _ h3, h4, h5, h6⟩
        · refine .inr ⟨_, rfl, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          exact hb
      liveNodup := by
        refine List.nodup_append.2 ⟨hnd, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
          exact ⟨Nat.ne_of_lt (Nat.lt_succ_self _), not_false⟩
        · intro a ha b hb
          have := hbsN a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact Nat.ne_of_lt this
          · exact Nat.ne_of_lt (Nat.lt_succ_of_lt this)
      slotLive := fun s b hsb => by
        rcases hσo s b hsb with h | hb
        · cases h
        · obtain ⟨-, -, -, blk, -, -, hblk, -⟩ := hL b hb
          exact ⟨blk, hold₂ _ _ hblk, fun _ => List.mem_append_left _ hb⟩
      va := fun vf h => by
        cases h
        refine ⟨r, _, _, hvo, hr, hRb, rfl, rfl, rfl, hRta, hOb, rfl, rfl, ?_, hOta,
          Nat.ne_of_lt (Nat.lt_succ_self _), List.mem_append_right _ List.mem_cons_self,
          List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), fun s h => ?_, fun s h => ?_⟩
        · have := fvaLayout_mono gp fp o (fvs.drop fn.params.length)
          rw [hosz] at this
          show o ≤ max osz 1 ∧ max osz 1 ≤ argWindow; omega
        · have := hσN s _ h; exact Nat.lt_irrefl _ this
        · have := hσN s _ h; exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt this)
      slotTy := fun b hb s d blk hsb hd hblk => by
        have hbs : b ∈ bs := by
          rcases hσo s b hsb with h | h
          · cases h
          · exact h
        obtain ⟨-, s', d', blk', hs', hd', hb', -, -, -, hty⟩ := hL b hbs
        have e := slot_unique hflwf (hok.slotPos u fn hmem) (by omega) haddr' hsb hs' hd hd'
        subst e; cases (hd'.symm.trans hd : some d' = some d); rw [hold₂ _ _ hb'] at hblk; cases hblk; exact hty
      vaTy := fun vf h b _ hb' blk hblk => by
        cases h
        rcases hb' with rfl | rfl
        · have e := hblk.symm.trans hRb; cases e; rfl
        · have e := hblk.symm.trans hOb; cases e; rfl
      tmps := rfl }
  -- The caller records the overflow area (`FAct.vaOut`).
  have ha₁ := actRel_adds ha hmext hadds
  have ha₀ : ActRel FL ta'' M ca { fa with vaOut := max osz 1 } :=
    ⟨ha₁.unit, ha₁.fn, ha₁.frame, ha₁.temps, ha₁.slots, ha₁.live, ha₁.liveNodup, ha₁.slotLive, ha₁.va, ha₁.slotTy, ha₁.vaTy, ha₁.tmps⟩
  have hstk : StackRel FL ta'' M (.internal dst body term ca :: stk)
      (.internal { fa with vaOut := max osz 1 } dst body term :: fstk) :=
    .internal ha₀ (stackRel_adds hmext hadds hs)
  have hfits' : Fits FL ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.zero, fa.heap, frameBase fa.sp - fl.size, [], 0⟩
      (stkSp FL (.internal { fa with vaOut := max osz 1 } dst body term :: fstk)) :=
    ⟨⟨rfl, rfl⟩, frameBase_mod _, hfit, frameBase_le _, Nat.le_refl _⟩
  have hnest' : Nested FL (.internal { fa with vaOut := max osz 1 } dst body term :: fstk) :=
    ⟨⟨hfits.sp, hfits.base16, hfits.lo, hfits.caller, hfits.hi⟩, hnest⟩
  have hvaN : VaOutAt M { Act.start u fn σ (bs ++ [(vaAlloc m' osz).2.1, (vaAlloc m' osz).2.2]) vs with
        va := some ⟨(vaAlloc m' osz).2.1, (vaAlloc m' osz).2.2, gp, fp, o⟩ }
      ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.zero, fa.heap, frameBase fa.sp - fl.size, [], 0⟩
      (.internal { fa with vaOut := max osz 1 } dst body term :: fstk) ∧
      VaOutStk M (.internal dst body term ca :: stk) (.internal { fa with vaOut := max osz 1 } dst body term :: fstk) := by
    refine ⟨fun vf hvf => ?_, VaOutAt.congr rfl rfl (VaOutAt.adds hadds hvaI.1), VaOutStk.adds hadds hvaI.2⟩
    cases hvf
    refine ⟨_, hOb, rfl, Nat.le_refl _, ?_, ?_⟩
    · show frameBase fa.sp + max osz 1 ≤ fa.base; omega
    · show frameBase fa.sp + max osz 1 ≤ fa.sp + fa.fl.outArea; omega
  have hown' : StackOwn FL ta'' M
      ((({ Act.start u fn σ (bs ++ [(vaAlloc m' osz).2.1, (vaAlloc m' osz).2.2]) vs with
        va := some ⟨(vaAlloc m' osz).2.1, (vaAlloc m' osz).2.2, gp, fp, o⟩ } : Cfg.Act)).live ++
        stkLive (.internal dst body term ca :: stk)) (callsOf FL none fa.base fstk) := by
    intro b blk x hb hal hx
    cases hm : m.blocks b with
    | none => exact .inr (.inl (List.mem_append_left _ (hNB b blk hb hm).1))
    | some blk₀ =>
      have := hadds b blk₀ hm
      rw [hb] at this; cases this
      rw [hmext.ta_eq b (by simp [hm])] at hx
      rcases hown b blk x hm hal hx with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_append_right _ (by rw [stkLive_cons]; exact h)))
      · exact .inr (.inr h)
  have hnew : ∀ b blk a, M.blocks b = some blk → m.blocks b = none → ta'' b = some a →
      FL.stackLo ≤ a ∧ a + blk.size ≤ FL.top := by
    intro b blk a hb hm hta
    obtain ⟨-, -, -, -, x, hx, h1, h2⟩ := hNB b blk hb hm
    rw [hx] at hta; cases hta
    exact ⟨h1, h2⟩
  have hro : Avoids ta'' M (readOnlyB gs FL) wSel := by
    intro b blk a i hb hal ho hw hta hi
    cases hm : m.blocks b with
    | none =>
      have := hnew b blk a hb hm hta
      exact readOnlyB_stack hwf (by omega) (by omega)
    | some blk₀ =>
      have := hadds b blk₀ hm
      rw [hb] at this; cases this
      rw [hmext.ta_eq b (by simp [hm])] at hta
      exact hfi.readOnly b blk a i hm hal ho hw hta hi
  have hvol : VolAt ta'' M FL.volB := by
    intro b blk a i hb hal ho hta hi hv
    cases hm : m.blocks b with
    | none =>
      have := hnew b blk a hb hm hta
      rw [hwf.volB_stack (by omega) (by omega)] at hv; cases hv
    | some blk₀ =>
      have := hadds b blk₀ hm
      rw [hb] at this; cases this
      rw [hmext.ta_eq b (by simp [hm])] at hta
      exact hfi.vol b blk a i hm hal ho hta hi hv
  have hcover : VolCoverStk FL ta'' M := by
    intro b blk a j k hb hal ho hta hv
    cases hm : m.blocks b with
    | none =>
      obtain ⟨-, -, how, -⟩ := hNB b blk hb hm
      have := hnew b blk a hb hm hta
      have := volatileAt_lt_size hv
      exact .inr ⟨by rw [how]; nofun, by omega, by omega⟩
    | some blk₀ =>
      have := hadds b blk₀ hm
      rw [hb] at this; cases this
      rw [hmext.ta_eq b (by simp [hm])] at hta
      exact hfi.cover b blk a j k hm hal ho hta hv
  have hcov : Covered ta'' M (OwnedStk gs FL) := by
    intro b blk a hb hal hadd hta i hi
    cases hm : m.blocks b with
    | none =>
      have := hnew b blk a hb hm hta
      exact .inr ⟨by omega, by omega⟩
    | some blk₀ =>
      have := hadds b blk₀ hm
      rw [hb] at this; cases this
      rw [hmext.ta_eq b (by simp [hm])] at hta
      exact hfi.covered b blk a hm hal hadd hta i hi
  have hheap' : HeapInv gs FL ta'' M fa.heap := hheap.step fun b blk hb hal => by
    change M.blocks b = some blk at hb
    cases hm : m.blocks b with
    | none =>
      obtain ⟨-, -, hown, -⟩ := hNB b blk hb hm
      exact .inr ⟨by rw [hown]; nofun, fun y hy => hnew b blk y hb hm hy⟩
    | some blk₀ =>
      have := hadds b blk₀ hm
      rw [hb] at this; cases this
      exact .inl ⟨blk, hm, hal, rfl, rfl, rfl, rfl, hmext.ta_eq b (by simp [hm]), id⟩
  have hmap'' : StackMapped FL f' := hmap₂
  exact
    { reach := reach_step ⟨tr, hreach⟩ hstep
      rel := ⟨rfl, rfl, hI'', hsr.ext hmext, hact, hstk,
        ⟨run_avoids h16.2 hown' hact hstk hfits' hnest' hvaN
          (accReserved_heap (a := ⟨u, fn, fl, frameBase fa.sp, fa.sp, FTemps.zero, fa.heap, frameBase fa.sp - fl.size, [], 0⟩)
            hheap' hfits' hnest' hroom), hro, hcov, hvol, hcover⟩⟩
      geo := ⟨hfits', hnest'⟩
      own := hown'
      fn := funInv_adds hfun hmext hadds fun b blk hb hm => (hNB b blk hb hm).2.1
      code := ⟨⟨hmem, fn.entry, eb, lookup_mem' hent, List.suffix_refl _, rfl⟩, code_rest hcode, hstkc⟩
      mapped := hmap''
      heap := hheap'
      calls := by show activeCalls _ = _; simp only [List.append_nil]; exact hcalls
      room := hroom
      va := hvaN }

end VerifiedCC.Bridge.CallStep

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem CallStep

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

/-- **Calls**: every flat step of a call instruction is matched. -/
theorem callSim (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ Mem.addrBound) (hok : ProgOk gs) : CallSim gs E FL m₀ := by
  intro ta fa dst g sig args body term fstk f s log l t' hI hst
  cases s with
  | run body' term' ca stk m =>
    have hrel := hI.rel
    obtain ⟨rfl, rfl, hM, hsr, ha, hs, hfi⟩ := hrel
    by_cases hex : ∃ l s', CallStep instrSem gs log ca dst g sig args body term stk m l s'
    · obtain ⟨ls, s', hcs⟩ := hex
      cases hcs with
      | @internal p vs b blk u x fn σ m' bs eb va bva m'' hc hev hn hb hal hk hfi' hsig hind hbp hva hent =>
        obtain ⟨sym, hres, fn₀, hfd, hfi₀⟩ := callee_sym hwf hM hsr ha hI.fn hc hn hb hk
        rw [hfi'] at hfi₀; cases hfi₀
        cases hpl : fn.va with
        | some vo =>
          -- A variadic callee (`enter_va_sim`).
          obtain ⟨gp, fp, o⟩ := vo
          obtain ⟨fvs, hfev, -, -⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps args hev
          have hfev' : fa.evalList FL args = some fvs := hfev
          obtain ⟨fl, hfr, -⟩ := hwf.frame u fn (findDef_mem hfd)
          have hstep : Step instrSem gs E log (.run (.op (.call dst g sig args) :: body) term ca stk m) none
              (.run eb.body eb.term { Act.start u fn σ bva vs with va } (.internal dst body term ca :: stk) m'') :=
            Step.call (CallStep.internal hc hev hn hb hal hk hfi' hsig hind hbp hva hent)
          -- A variadic callee has no temp entry parameter (`Cfg.FuncOk.resVa`).
          have hrn : fn.resParam = none :=
            (funcOk_of_mem hok (findDef_mem hfd)).resVa.resolve_right (by rw [hpl]; simp)
          have hsl : ∀ {α : Type} (xs : List α), fn.slotArgs xs = xs := fun xs => by simp [Func.slotArgs, hrn]
          rw [hsl] at hbp hva
          have hent' : fn.blocks.lookup fn.entry = some eb := hent
          cases hst with
          | call hcall =>
            cases hcall with
            | internal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
              rw [hres] at h1; cases h1
              rw [hfd] at h2; cases h2
              rw [hfr] at h5; cases h5
              rw [hfev'] at h4; cases h4
              rw [hent'] at h10; cases h10
              rw [hsl] at h7 h8 h9
              simp only [hsl, hrn, FTemps.start_none]
              obtain ⟨-, hsim⟩ := enter_va_sim hwf hab hok hI hev hpl hrn hsig hbp hva hent hstep hfd hfr h6 hfev'
              obtain ⟨ta', hinv⟩ := hsim _ _ h8 h9 h7
              exact .inr ⟨_, .inr (.inr ⟨ta', hinv⟩), plus1 hstep⟩
            | fault h1 h2 h3 h4 h5 h6 =>
              exact .inr ⟨_, .inr (.inl rfl), plus1 hstep⟩
            | external h1 h2 h3 h4 =>
              rw [hres] at h1; cases h1
              rw [hfd] at h2; cases h2
          | callWrong hno =>
            exfalso
            by_cases hfit : FL.stackLo + fl.size ≤ frameBase fa.sp
            · obtain ⟨hex, -⟩ := enter_va_sim hwf hab hok hI hev hpl hrn hsig hbp hva hent hstep hfd hfr hfit hfev'
              by_cases hw : fvaSize fn.va (fvs.drop fn.params.length) ≤ argWindow
              · obtain ⟨f₁, f₂, hfe, hbind⟩ := hex hw
                exact hno ⟨_, _, .internal hres hfd hsig hfev' hfr hfit (by rw [hsl]; exact hw) (by rw [hsl]; exact hfe)
                  (by rw [hsl]; exact hbind) hent'⟩
              · exact hno ⟨_, _, .fault hres hfd hsig hfev' hfr (.inr (by rw [hsl]; omega))⟩
            · exact hno ⟨_, _, .fault hres hfd hsig hfev' hfr (.inl (by omega))⟩
          | instr h => simp [FAct.instr] at h
          | instrWrong h _ => exact absurd rfl (h _ _ _ _)
          | vol hv _ => cases hv
          | volWrong hv _ => cases hv
          | atomVol hh _ | atomVolWrong hh _ => simp [FAct.atomHit] at hh
          | dynFault h => simp [FAct.dynSize] at h
          | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> simp [FAct.dynSize] at h
        | none =>
        -- A plain callee: the entry is the plain one.
        rw [hpl, sigFits_none] at hsig
        rw [hpl, namedArgs_none] at hbp
        rw [hpl] at hva
        cases hva
        obtain ⟨fvs, hfev, -, -⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps args hev
        have hfev' : fa.evalList FL args = some fvs := hfev
        obtain ⟨fl, hfr, -⟩ := hwf.frame u fn (findDef_mem hfd)
        have hstep : Step instrSem gs E log (.run (.op (.call dst g sig args) :: body) term ca stk m) none
            (.run eb.body eb.term (Act.start u fn σ bs vs) (.internal dst body term ca :: stk) m') :=
          Step.call (CallStep.internal hc hev hn hb hal hk hfi' (by rw [hpl, sigFits_none]; exact hsig) hind
            (by rw [hpl, namedArgs_none]; exact hbp) (by rw [hpl]; exact .plain) hent)
        have hent' : fn.blocks.lookup fn.entry = some eb := hent
        cases hst with
        | call hcall =>
          cases hcall with
          | internal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
            rw [hres] at h1; cases h1
            rw [hfd] at h2; cases h2
            rw [hfr] at h5; cases h5
            rw [hfev'] at h4; cases h4
            rw [hent'] at h10; cases h10
            rw [hpl] at h8; cases h8
            rw [hpl, namedArgs_none] at h9
            obtain ⟨f', hbind, ta', hinv⟩ := enter_sim hwf hab hok hI hev hsig hbp hent hstep hfd hfr h6 hfev'
            rw [hbind] at h9; cases h9
            rw [show fvaSize fn.va ((fn.slotArgs fvs).drop fn.params.length) = 0 by rw [hpl]; rfl]
            exact .inr ⟨_, .inr (.inr ⟨ta', hinv⟩), plus1 hstep⟩
          | fault h1 h2 h3 h4 h5 h6 =>
            exact .inr ⟨_, .inr (.inl rfl), plus1 hstep⟩
          | external h1 h2 h3 h4 =>
            rw [hres] at h1; cases h1
            rw [hfd] at h2; cases h2
        | callWrong hno =>
          exfalso
          by_cases hfit : FL.stackLo + fl.size ≤ frameBase fa.sp
          · obtain ⟨f', hbind, -⟩ := enter_sim hwf hab hok hI hev hsig hbp hent hstep hfd hfr hfit hfev'
            exact hno ⟨_, _, .internal hres hfd (by rw [hpl, sigFits_none]; exact hsig) hfev' hfr hfit
              (by rw [hpl]; exact Nat.zero_le _) (by rw [hpl]; exact .plain) (by rw [hpl, namedArgs_none]; exact hbind)
              hent'⟩
          · exact hno ⟨_, _, .fault hres hfd (by rw [hpl, sigFits_none]; exact hsig) hfev' hfr (.inl (by omega))⟩
        | instr h => simp [FAct.instr] at h
        | instrWrong h _ => exact absurd rfl (h _ _ _ _)
        | vol hv _ => cases hv
        | volWrong hv _ => cases hv
        | atomVol hh _ | atomVolWrong hh _ => simp [FAct.atomHit] at hh
        | dynFault h => simp [FAct.dynSize] at h
        | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> simp [FAct.dynSize] at h
      | @external p vs b blk x m₁ abis m₂ m₃ _ hc hev hn hb hal hk hx hT hlen hX _ =>
        obtain ⟨sym, hres, hfd, hu, hname⟩ := callee_sym hwf hM hsr ha hI.fn hc hn hb hk
        obtain ⟨fvs, hfev, -, -⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps args hev
        have hfev' : fa.evalList FL args = some fvs := hfev
        cases hst with
        | call hcall =>
          cases hcall with
          | internal h1 h2 =>
            rw [hres] at h1; cases h1
            rw [hfd] at h2; cases h2
          | fault h1 h2 =>
            rw [hres] at h1; cases h1
            rw [hfd] at h2; cases h2
          | external h1 h2 h3 h4 h5 =>
            rw [hres] at h1; cases h1
            rw [hfev'] at h5; cases h5
            rw [hname]
            have hco := callsOut_of_ext hI.code.1 ha.unit hres hfd hu
            exact .inr (ext_sim hwf hI (room_of_ext ha hco) hc hev hn hb hal hk hx (toAbiList_shape hT) hfev')
        | callWrong hno => exact absurd ⟨_, _, .external hres hfd hu (by rw [hname]; exact hx) hfev'⟩ hno
        | instr h => simp [FAct.instr] at h
        | instrWrong h _ => exact absurd rfl (h _ _ _ _)
        | vol hv _ => cases hv
        | volWrong hv _ => cases hv
        | atomVol hh _ | atomVolWrong hh _ => simp [FAct.atomHit] at hh
        | dynFault h => simp [FAct.dynSize] at h
        | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> simp [FAct.dynSize] at h
      | placeRefused hc hev hn hb hal hk hx _ hT hlen hX _ =>
        obtain ⟨sym, hres, hfd, hu, hname⟩ := callee_sym hwf hM hsr ha hI.fn hc hn hb hk
        obtain ⟨fvs, hfev, -, -⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps args hev
        have hfev' : fa.evalList FL args = some fvs := hfev
        cases hst with
        | call hcall =>
          cases hcall with
          | internal h1 h2 =>
            rw [hres] at h1; cases h1
            rw [hfd] at h2; cases h2
          | fault h1 h2 =>
            rw [hres] at h1; cases h1
            rw [hfd] at h2; cases h2
          | external h1 h2 h3 h4 h5 =>
            rw [hres] at h1; cases h1
            rw [hfev'] at h5; cases h5
            rw [hname]
            have hco := callsOut_of_ext hI.code.1 ha.unit hres hfd hu
            exact .inr (ext_sim hwf hI (room_of_ext ha hco) hc hev hn hb hal hk hx (toAbiList_shape_withAddrs hT) hfev')
        | callWrong hno => exact absurd ⟨_, _, .external hres hfd hu (by rw [hname]; exact hx) hfev'⟩ hno
        | instr h => simp [FAct.instr] at h
        | instrWrong h _ => exact absurd rfl (h _ _ _ _)
        | vol hv _ => cases hv
        | volWrong hv _ => cases hv
        | atomVol hh _ | atomVolWrong hh _ => simp [FAct.atomHit] at hh
        | dynFault h => simp [FAct.dynSize] at h
        | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> simp [FAct.dynSize] at h
    · exact .inl ⟨_, Star.single (l := none) (cstep (Step.callUB (R := instrSem) hex)), Or.inl trivial⟩
  | _ => exact hI.rel.elim

end VerifiedCC.Bridge
