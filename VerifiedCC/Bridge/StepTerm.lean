/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.TermLemmas
import VerifiedCC.Bridge.Snap

/-!
# The memory bridge: terminators

`TermSim` (`Bridge/StepCases.lean`): the simulation of the flat
machine's jumps, branches and returns (`termSim`). A jump or branch is
matched by the source taking the same edge (or silently going wrong when
an argument or the condition does not evaluate); a return by the
source's return, its frees leaving the flat frame bytes free to change
(`ret_free`), and, to the environment, the source preparing the return
as the flat machine's ABI value asks (`retPrep_match`: the exposure of a
result returned in memory, `Cfg.RetExpose`, which always has a witness
at the target's addresses, then the conversion, `toAbiRet_match_of`). A `ret none` of a function with a result type
returns `.void` in the source and any bits of the type in the flat
machine (`retInternalMissing`, `retOutMissing`), which the temporaries'
relation allows (`tRel_void`). The flat machine goes wrong at a return
into a destination of another type, which the source does not; that
destinations are typed is a premise here (`RetDstTyped`), proved of every
reachable state in `Bridge/RetTyped.lean`.

Owner: lane C.
-/

namespace VerifiedCC.Bridge.TermStep

open C IR Flat IR.Cfg Sem
open VerifiedCC.Bridge

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

/-- The invariant at a running flat state, unfolded. -/
theorem inv_run {ta : TA} {fa : FAct} {body : List Inst} {term : Term} {fstk : List FFrame} {f : FMem}
    {s : Cfg.State} {log : List Event} (hI : Inv gs E FL m₀ ta (.run fa body term fstk f) s log) :
    ∃ a stk m, s = .run body term a stk m ∧ MemInv ta m f ∧ SymRel gs FL ta m ∧ ActRel FL ta m a fa ∧
      StackRel FL ta m stk fstk ∧ FrameInv gs FL ta m (accReserved FL fa fstk) := by
  obtain ⟨-, hr, -⟩ := hI
  cases s with
  | run body' term' a stk m =>
    obtain ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ := hr
    exact ⟨a, stk, m, rfl, h1, h2, h3, h4, h5⟩
  | _ => exact hr.elim

theorem edge_spec {fa : FAct} {e : Edge} {fa' : FAct} {blk : Cfg.Block} (h : fa.edge FL e = some (fa', blk)) :
    ∃ xs temps, fa.fn.blocks.lookup e.target = some blk ∧ fa.evalList FL e.args = some xs ∧
      fa.temps.setAll blk.params xs = some temps ∧ fa' = { fa with temps } := by
  unfold FAct.edge at h
  cases h1 : fa.fn.blocks.lookup e.target with
  | none => simp [h1] at h
  | some b =>
    cases h2 : fa.evalList FL e.args with
    | none => simp [h1, h2] at h
    | some xs =>
      cases h3 : fa.temps.setAll b.params xs with
      | none => simp [h1, h2, h3] at h
      | some temps =>
        simp [h1, h2, h3] at h
        obtain ⟨h4, h5⟩ := h
        subst h4 h5
        exact ⟨xs, temps, rfl, rfl, h3, rfl⟩

/-! ### Taking an edge -/

/-- The source takes the edge the flat machine takes, unless an argument
does not evaluate, and the invariant holds of the targets. -/
theorem take_sim {ta : TA} {fa fa' : FAct} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {e : Edge} {blk : Cfg.Block} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.run fa [] term fstk f) (.run [] term a stk m) log)
    (he : fa.edge FL e = some (fa', blk)) :
    evalList instrSem (a.ctx gs) a.temps e.args = none ∨
      ∃ a', Take instrSem gs a e blk a' ∧ ∀ lg, activeCalls lg = activeCalls log → ((∃ tr, Star (Cfg.lts gs E) (.wait [] m₀, []) tr
        (.run blk.body blk.term a' stk m, lg)) → Inv gs E FL m₀ ta (.run fa' blk.body blk.term fstk f)
          (.run blk.body blk.term a' stk m) lg) := by
  obtain ⟨a₀, stk₀, m₀', hs, hM, hsr, ha, hst, hfi⟩ := inv_run hI
  cases hs
  obtain ⟨xs, temps, hl, hxs, hset, rfl⟩ := edge_spec he
  cases hev : evalList instrSem (a.ctx gs) a.temps e.args with
  | none => exact .inl rfl
  | some vs =>
    refine .inr ?_
    obtain ⟨xs', hxs', hr⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps e.args hev
    have hxx : xs' = xs := by
      have : fa.evalList FL e.args = some xs' := hxs'
      rw [hxs] at this; cases this; rfl
    subst hxx
    obtain ⟨hlen, hρ⟩ := setAll_rel blk.params hr ha.temps hset
    have hblk : a.fn.block e.target = some blk := by
      show a.fn.blocks.lookup e.target = some blk; rw [← ha.fn]; exact hl
    refine ⟨_, ⟨hblk, vs, hev, hlen, rfl⟩, fun lg hlg hreach => ?_⟩
    obtain ⟨-, -, hgeo, hown, hfn, hcode, hmap, hheap, hcalls, hroom, hva⟩ := hI
    exact {
      reach := hreach
      rel := ⟨rfl, rfl, hM, hsr, ⟨ha.unit, ha.fn, ha.frame, hρ, ha.slots, ha.live, ha.liveNodup, ha.slotLive, ha.va, ha.slotTy, ha.vaTy, ha.tmps⟩, hst, hfi⟩
      geo := ⟨⟨hgeo.1.sp, hgeo.1.base16, hgeo.1.lo, hgeo.1.caller, hgeo.1.hi⟩, hgeo.2⟩
      own := hown
      fn := hfn
      code := ⟨⟨hcode.1.1, e.target, blk, lookup_mem hblk, List.suffix_refl _, rfl⟩, hcode.2⟩
      mapped := hmap
      heap := hheap
      calls := by show activeCalls lg = _; rw [hlg]; exact hcalls
      room := hroom
      va := ⟨VaOutAt.congr rfl rfl hva.1, hva.2⟩ }

/-- The edges of the running block's terminator go to blocks of the
function, with arguments of the parameters' types. -/
theorem edgeOk_of {ta : TA} {fa : FAct} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {log : List Event} (hok : ProgOk gs)
    (hI : Inv gs E FL m₀ ta (.run fa [] term fstk f) (.run [] term a stk m) log) {e : Edge} (he : e ∈ term.edges) :
    EdgeOk a.fn e := by
  obtain ⟨⟨hu, l, blk, hmem, -, rfl⟩, -⟩ := hI.code
  exact (funcOk_of hok hu).edges l blk hmem e he

/-- If the source evaluates an edge's arguments, the flat machine takes it. -/
theorem edge_some {ta : TA} {fa : FAct} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {log : List Event} (hok : ProgOk gs)
    (hI : Inv gs E FL m₀ ta (.run fa [] term fstk f) (.run [] term a stk m) log) {e : Edge} (he : e ∈ term.edges)
    {vs : List Val} (hev : evalList instrSem (a.ctx gs) a.temps e.args = some vs) :
    ∃ fa' blk, fa.edge FL e = some (fa', blk) := by
  obtain ⟨a₀, stk₀, m₀', hs, hM, hsr, ha, hst, hfi⟩ := inv_run hI
  cases hs
  obtain ⟨blk, hblk, hty⟩ := edgeOk_of hok hI he
  obtain ⟨xs, hxs, hr⟩ := evalList_rel (ha.addrSym hsr) ha.slots ha.temps e.args hev
  obtain ⟨temps, ht⟩ := setAll_some blk.params xs fa.temps (by rw [hty, hr.types])
  have hl : fa.fn.blocks.lookup e.target = some blk := by rw [ha.fn]; exact hblk
  refine ⟨{ fa with temps }, blk, ?_⟩
  have hxs' : fa.evalList FL e.args = some xs := hxs
  simp [FAct.edge, hl, hxs', ht]

/-! ### Jumps and branches -/

/-- The truth of a related integer condition is the flat word's. -/
theorem truth_rel {ta : TA} {m : Mem} {w : Bits} {s : Bool} {v : Val} {x : BitVec w.n} {b : Bool}
    (hr : TRel ta m (.int w s) v x) (ht : C.truth m v = some b) : b = decide (x ≠ 0) := by
  cases v with
  | int i =>
    simp only [C.truth, Option.some.injEq] at ht; subst ht
    have hi : ival s x = i := hr.2.1 i rfl
    have hx : x = BitVec.ofInt w.n i := by rw [← hi, ofInt_ival]
    by_cases h0 : x = 0
    · subst h0; simp [ival] at hi; subst hi; simp
    · have : i ≠ 0 := fun h => h0 (by rw [hx, h]; rfl)
      have hb : (i != 0) = true := by simpa using this
      rw [hb]; simpa using h0
  | ptr p => exact absurd (hr.2.2.1 p rfl) (by simp)
  | f32 _ => exact absurd hr.2.2.2 (by simp [FltOk])
  | f64 _ => exact absurd hr.2.2.2 (by simp [FltOk])
  | c32 _ _ | c64 _ _ => exact hr.2.2.2.elim
  | undef => simp [C.truth] at ht
  | mixed => simp [C.truth] at ht
  | agg => simp [C.truth] at ht
  | void => simp [C.truth] at ht

theorem jump_sim (hok : ProgOk gs) {ta : TA} {fa : FAct} {e : Edge} {fstk : List FFrame} {f : FMem}
    {s : Cfg.State} {log : List Event} {l : Option Event} {t' : FState}
    (hI : Inv gs E FL m₀ ta (.run fa [] (.jump e) fstk f) s log) (hst : FStep gs FL (.run fa [] (.jump e) fstk f) l t') :
    StepGoal gs E FL m₀ s log l t' := by
  obtain ⟨a, stk, m, rfl, -⟩ := inv_run hI
  cases hst with
  | jump he =>
    rcases take_sim hI he with hn | ⟨a', htake, hinv⟩
    · exact .inl (silentBad_one (cstep (Step.edgeUB (R := instrSem) hn)) trivial)
    · have hs : Step instrSem gs E log (.run [] (.jump e) a stk m) none _ := Step.jump (R := instrSem) htake
      exact .inr ⟨_, .inr (.inr ⟨ta, hinv _ (by simp [Option.toList]) (reach_step hI.reach hs)⟩), plus1 hs⟩
  | jumpWrong he =>
    cases hev : evalList instrSem (a.ctx gs) a.temps e.args with
    | none => exact .inl (silentBad_one (cstep (Step.edgeUB (R := instrSem) hev)) trivial)
    | some vs =>
      obtain ⟨fa', blk, h⟩ := edge_some hok hI (by simp [Term.edges]) hev
      rw [he] at h; cases h

theorem branch_sim (hok : ProgOk gs) {ta : TA} {fa : FAct} {w : Bits} {sg : Bool} {c : Expr (.int w sg)}
    {et ef : Edge} {fstk : List FFrame} {f : FMem}
    {s : Cfg.State} {log : List Event} {l : Option Event} {t' : FState}
    (hI : Inv gs E FL m₀ ta (.run fa [] (.branch c et ef) fstk f) s log)
    (hst : FStep gs FL (.run fa [] (.branch c et ef) fstk f) l t') :
    StepGoal gs E FL m₀ s log l t' := by
  obtain ⟨a, stk, m, rfl, hM, hsr, ha, -⟩ := inv_run hI
  have hub : (∀ v, (instrSem.eval (a.ctx gs) a.temps c) = some v → C.truth m v = none) →
      SilentBad (Cfg.lts gs E) (.run [] (.branch c et ef) a stk m, log) :=
    fun h => silentBad_one (cstep (Step.branchUB (R := instrSem) h)) trivial
  -- The source's condition, if it has a truth value, is the flat one's.
  have key : ∀ x, fa.eval FL c = some x → SilentBad (Cfg.lts gs E) (.run [] (.branch c et ef) a stk m, log) ∨
      ∃ v b, instrSem.eval (a.ctx gs) a.temps c = some v ∧ C.truth m v = some b ∧ b = decide (x ≠ 0) := by
    intro x hx
    cases hv : instrSem.eval (a.ctx gs) a.temps c with
    | none => exact .inl (hub fun v h => by rw [hv] at h; cases h)
    | some v =>
      cases hb : C.truth m v with
      | none => exact .inl (hub fun v' h => by rw [hv] at h; cases h; exact hb)
      | some b =>
        obtain ⟨x', hx', hr⟩ := eval_rel (ha.addrSym hsr) ha.slots ha.temps c hv
        have : fa.eval FL c = some x' := hx'
        rw [hx] at this; cases this
        exact .inr ⟨v, b, rfl, hb, truth_rel hr hb⟩
  have hif : ∀ x : BitVec w.n, ∀ b : Bool, b = decide (x ≠ 0) → (if b then et else ef) = (if x ≠ 0 then et else ef) := by
    intro x b hb; subst hb; by_cases h : x = 0 <;> simp [h]
  cases hst with
  | @branch _ _ _ _ _ _ _ _ x _ _ hx he =>
    rcases key x hx with hb | ⟨v, b, hv, htr, hbx⟩
    · exact .inl hb
    · rw [← hif x b hbx] at he
      rcases take_sim hI he with hn | ⟨a', htake, hinv⟩
      · exact .inl (silentBad_one (cstep (Step.branchEdgeUB (R := instrSem) hv htr hn)) trivial)
      · have hs : Step instrSem gs E log (.run [] (.branch c et ef) a stk m) none _ :=
          Step.branch (R := instrSem) hv htr htake
        exact .inr ⟨_, .inr (.inr ⟨ta, hinv _ (by simp [Option.toList]) (reach_step hI.reach hs)⟩), plus1 hs⟩
  | branchWrong hw =>
    rcases hw with hn | ⟨x, hx, he⟩
    · refine .inl (hub fun v hv => ?_)
      obtain ⟨x', hx', -⟩ := eval_rel (ha.addrSym hsr) ha.slots ha.temps c hv
      have : fa.eval FL c = some x' := hx'
      rw [hn] at this; cases this
    · rcases key x hx with hb | ⟨v, b, hv, htr, hbx⟩
      · exact .inl hb
      · rw [← hif x b hbx] at he
        cases hev : evalList instrSem (a.ctx gs) a.temps (if b then et else ef).args with
        | none => exact .inl (silentBad_one (cstep (Step.branchEdgeUB (R := instrSem) hv htr hev)) trivial)
        | some vs =>
          obtain ⟨fa', blk, h⟩ := edge_some hok hI (e := if b then et else ef)
            (by cases b <;> simp [Term.edges]) hev
          rw [he] at h; cases h

/-! ### Returns -/

/-- **Open gap: an internal call's destination has the callee's result
type.** The flat machine goes wrong at a return whose value does not fit
the caller's destination (`FStep.retWrong`, via `setDst`); the block
semantics stores any value. It holds in every reachable state (a call
checks the callee's signature against the call's, and `CallTyped` the
destination against the call's result type), but `Inv` does not record
it. -/
def RetDstTyped (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr r a dst body term a' stk m log, Star (Cfg.lts gs E) (.wait [] m₀, []) tr
    (.run [] (.ret r []) a (.internal dst body term a' :: stk) m, log) → ∀ x, dst = some x → some x.1 = a.fn.sig.ret

/-- The source's return value and the flat one. -/
theorem ret_rel {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} (ha : ActRel FL ta m a fa) (hsr : SymRel gs FL ta m)
    {r : Option AExpr} {res : Option FVal} {val : Val}
    (hf : (r.map fun e => (fa.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> res)
    (hs : retVal instrSem gs a r = some val) :
    (r = none ∧ res = none ∧ val = .void) ∨ ∃ t e y, r = some ⟨t, e⟩ ∧ res = some ⟨t, y⟩ ∧ TRel ta m t val y := by
  cases r with
  | none =>
    have h1 : some Val.void = some val := hs
    cases h1
    cases res with
    | none => exact .inl ⟨rfl, rfl, rfl⟩
    | some _ => simp at hf
  | some e =>
    obtain ⟨t, e⟩ := e
    have hs' : instrSem.eval (a.ctx gs) a.temps e = some val := hs
    obtain ⟨y, hy, hr⟩ := eval_rel (ha.addrSym hsr) ha.slots ha.temps e hs'
    have hy' : fa.eval FL e = some y := hy
    cases res with
    | none => simp [hy'] at hf
    | some z =>
      have h2 : (some (some (⟨t, y⟩ : FVal)) : Option (Option FVal)) = some (some z) := by
        rw [show (some (some z) : Option (Option FVal)) = some <$> some z from rfl, ← hf]; simp [hy']
      cases h2
      exact .inr ⟨t, e, y, rfl, rfl, hr⟩

/-- The flat machine evaluates every return value the source does. -/
theorem ret_some {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} (ha : ActRel FL ta m a fa) (hsr : SymRel gs FL ta m)
    {r : Option AExpr} {val : Val} (hs : retVal instrSem gs a r = some val) :
    ∃ res : Option FVal, (r.map fun e => (fa.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> res ∧
      (r = none → res = none) ∧ ∀ t e, r = some ⟨t, e⟩ → ∃ y, res = some ⟨t, y⟩ := by
  cases r with
  | none => exact ⟨none, rfl, fun _ => rfl, fun _ _ h => by cases h⟩
  | some e =>
    obtain ⟨t, e⟩ := e
    have hs' : instrSem.eval (a.ctx gs) a.temps e = some val := hs
    obtain ⟨y, hy, -⟩ := eval_rel (ha.addrSym hsr) ha.slots ha.temps e hs'
    have hy' : fa.eval FL e = some y := hy
    refine ⟨some ⟨t, y⟩, ?_, ?_, ?_⟩
    · simp [hy']
    · intro h; cases h
    · intro t' e' h; cases h; exact ⟨y, rfl⟩

theorem setDst_fields (a : Cfg.Act) (dst : Option ATemp) (v : Val) :
    (a.setDst dst v).unit = a.unit ∧ (a.setDst dst v).fn = a.fn ∧ (a.setDst dst v).live = a.live := by
  cases dst <;> exact ⟨rfl, rfl, rfl⟩

/-- Storing the returned value in the caller's destination. -/
theorem actRel_setDst {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} (h : ActRel FL ta m a fa)
    {dst : Option ATemp} {res : Option FVal} {val : Val} {temps : FTemps}
    (hset : setDst fa.temps dst res = some temps)
    (hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y) (H : Heap) (V : Nat) :
    ActRel FL ta m (a.setDst dst val) { fa with temps, heap := H, vaOut := V } := by
  cases dst with
  | none =>
    have : fa.temps = temps := by simpa [setDst] using hset
    subst this; exact ⟨h.unit, h.fn, h.frame, h.temps, h.slots, h.live, h.liveNodup, h.slotLive, h.va, h.slotTy, h.vaTy, h.tmps⟩
  | some x =>
    obtain ⟨t, x⟩ := x
    rcases hres with rfl | ⟨t', y, rfl, hr⟩
    · simp [setDst] at hset
    · simp only [setDst] at hset
      split at hset
      · rename_i heq
        subst heq
        cases hset
        exact ⟨h.unit, h.fn, h.frame, TempsRel.set h.temps x hr, h.slots, h.live, h.liveNodup, h.slotLive, h.va, h.slotTy, h.vaTy, h.tmps⟩
      · cases hset

/-- The value returned to the environment: the source can make the ABI
value the flat one, given a conversion at any memory `M` whose live
pointers are the source's (`m.withAddrs g`, or one after an exposure). -/
theorem toAbiRet_match_of {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) {ret : Option Sty} {val : Val}
    {res : Option FVal} {M : Mem} (hlive : ∀ p, M.LivePtr (M.norm p) → m.LivePtr (m.norm p))
    {m₁' : Mem} {x' : Option AbiVal} (hab : ToAbiRet M ret val m₁' x')
    (hty : res.map (·.1) = ret) (hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y) :
    ∃ m₁, ToAbiRet m ret val m₁ (res.map FVal.abi) ∧ MemInv ta m₁ f ∧ Grow m m₁ := by
  cases hab with
  | void =>
    cases res with
    | none => exact ⟨m, .void, hI, Grow.refl m⟩
    | some _ => simp at hty
  | val hta =>
    rcases hres with rfl | ⟨t', y, rfl, hr⟩
    · simp at hty
    · simp at hty; subst hty
      cases hta with
      | int =>
        have hy := intOf_int (hr.2.1 _ rfl)
        subst hy
        exact ⟨m, .val .int, hI, Grow.refl m⟩
      | ptr hl _ =>
        obtain ⟨tt, hp, hy⟩ := hr.1
        replace hl := hlive _ hl
        obtain ⟨m', hpi, hI', hg, -⟩ := MemInv.ptrToInt_exists hI hp.norm hl
        subst hy
        exact ⟨m', .val (.ptr hl hpi), hI', hg⟩
      | @f32 b =>
        have h1 := hr.1
        simp only [ValRel] at h1
        have e : FVal.abi ⟨Sty.flt .f32, y⟩ = .sse 32 b := by rw [h1]; simp [FVal.abi]
        exact ⟨m, by simp only [Option.map_some, e]; exact .val .f32, hI, Grow.refl m⟩
      | @f64 b =>
        have h1 := hr.1
        simp only [ValRel] at h1
        have e : FVal.abi ⟨Sty.flt .f64, y⟩ = .sse 64 b := by rw [h1]; simp [FVal.abi]
        exact ⟨m, by simp only [Option.map_some, e]; exact .val .f64, hI, Grow.refl m⟩
  | missing hnf =>
    rcases hres with rfl | ⟨t', y, rfl, -⟩
    · simp at hty
    · simp at hty; subst hty
      cases t' with
      | int w s => exact ⟨m, @Cfg.ToAbiRet.missing m (.int w s) y rfl, hI, Grow.refl m⟩
      | ptr => exact ⟨m, @Cfg.ToAbiRet.missing m .ptr y rfl, hI, Grow.refl m⟩
      | flt _ => cases hnf
  | missingFlt =>
    rcases hres with rfl | ⟨t', y, rfl, -⟩
    · simp at hty
    · simp at hty; subst hty
      exact ⟨m, .missingFlt, hI, Grow.refl m⟩

/-- `toAbiRet_match_of` at a choice of addresses. -/
theorem toAbiRet_match {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) {ret : Option Sty} {val : Val}
    {res : Option FVal} {g : BlockId → Option Nat} {m₁' : Mem} {x' : Option AbiVal} (hab : ToAbiRet (m.withAddrs g) ret val m₁' x')
    (hty : res.map (·.1) = ret) (hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y) :
    ∃ m₁, ToAbiRet m ret val m₁ (res.map FVal.abi) ∧ MemInv ta m₁ f ∧ Grow m m₁ :=
  toAbiRet_match_of hI (fun p hl => by simpa only [C.Mem.norm_withAddrs, C.Mem.livePtr_withAddrs] using hl) hab hty hres

/-- **The exposure moved to the return to the environment, matched**
(`Cfg.RetPrep`, Quake Q5 PR C2, #1544's F1): where the source can
prepare the return at some choice of addresses, it can at its own memory,
exposing the result object's fragments at their target addresses
(`MemInv.exposeFrags_exists`) and then making the ABI value the flat one; the flat
machine changes nothing for the exposure. -/
theorem retPrep_match {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) {rb : Option Nat} {ret : Option Sty} {val : Val}
    {res : Option FVal} {g : BlockId → Option Nat} {m₁' : Mem} {x' : Option AbiVal}
    (hab : Cfg.RetPrep rb ret (m.withAddrs g) val m₁' x')
    (hty : res.map (·.1) = ret) (hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y) :
    ∃ m₁, Cfg.RetPrep rb ret m val m₁ (res.map FVal.abi) ∧ MemInv ta m₁ f ∧ Grow m m₁ := by
  obtain ⟨mE', hE, ht⟩ := hab
  cases hE with
  | plain =>
    obtain ⟨m₁, h₁, hI₁, hg₁⟩ := toAbiRet_match hI ht hty hres
    exact ⟨m₁, ⟨m, .plain, h₁⟩, hI₁, hg₁⟩
  | missing =>
    obtain ⟨m₁, h₁, hI₁, hg₁⟩ := toAbiRet_match hI ht hty hres
    exact ⟨m₁, ⟨m, .missing, h₁⟩, hI₁, hg₁⟩
  | @expose n _ pp b off sub blk _ hn hb hal ho hsz hf =>
    simp only [C.Mem.norm_withAddrs] at hn
    simp only [C.Mem.withAddrs, Option.map_eq_some_iff] at hb
    obtain ⟨blk₀, hb₀, rfl⟩ := hb
    obtain ⟨mE, hEf, hIE, hgE, -⟩ := hI.exposeFrags_exists _ (hI.frags_tgt hb₀ hal ho hsz)
    have hg' := exposeFrags_grow hf
    have hres' : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta mE t (.ptr pp) y := by
      rcases hres with h | ⟨t, y, h, hr⟩
      · exact .inl h
      · exact .inr ⟨t, y, h, hr.ext (hgE.memExt ta)⟩
    obtain ⟨m₁, h₁, hI₁, hg₁⟩ := toAbiRet_match_of hIE (M := mE') (fun p hl => by
        rw [hg'.norm, C.Mem.norm_withAddrs] at hl
        rw [hgE.norm, hgE.livePtr_iff]
        simpa only [C.Mem.livePtr_withAddrs] using (hg'.livePtr_iff _).1 hl) ht hty hres'
    exact ⟨m₁, ⟨mE, .expose hn hb₀ hal ho hsz hEf, h₁⟩, hI₁, hgE.trans hg₁⟩

theorem heapInv_freeAll {ta : TA} {m : Mem} {H : Heap} (h : HeapInv gs FL ta m H) (bs : List BlockId) :
    HeapInv gs FL ta (m.freeAll bs) H :=
  h.step fun _ blk' hb hal => .inl ⟨blk', (freeAll_alive hb hal).2, hal, rfl, rfl, rfl, rfl, rfl, id⟩

/-- A `Keeps` change keeps every block's size. -/
theorem keeps_sizes {m m' : Mem} (h : Keeps m m') :
    ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size := fun b blk hb => by
  obtain ⟨blk', h', e, -⟩ := h.kept b blk hb
  exact ⟨blk', h', e⟩

/-- Freeing keeps every block's size. -/
theorem freeAll_sizes : ∀ (bs : List BlockId) {m : Mem} (b : BlockId) (blk : C.Block), m.blocks b = some blk →
    ∃ blk', (m.freeAll bs).blocks b = some blk' ∧ blk'.size = blk.size
  | [], _, _, blk, h => ⟨blk, h, rfl⟩
  | b' :: bs, m, b, blk, h => by
    cases hb : m.blocks b' with
    | none => simp only [Mem.freeAll, hb]; exact freeAll_sizes bs b blk h
    | some blk₀ =>
      rw [freeAll_cons_some bs hb]
      by_cases hbb : b = b'
      · subst hbb; rw [h] at hb; cases hb
        exact freeAll_sizes bs (m := m.free b blk) b { blk with alive := false, died := some m.clock }
          (by rw [free_blocks]; simp)
      · exact freeAll_sizes bs (m := m.free b' blk₀) b blk (by rw [free_blocks]; simp [hbb, h])

/-- A missing return value is `.void`, which every flat word represents. -/
theorem tRel_void {ta : TA} {m : Mem} (t : Sty) (x : BitVec t.width) : TRel ta m t .void x :=
  ⟨trivial, (fun _ h => by cases h), (fun _ h => by cases h), trivial⟩

/-- A return into a caller of the units, given how the source's value and
the flat one are related. -/
theorem retInternal_goal (hlo : FL.stackLo % 16 = 0) {ta : TA} {fa : FAct} {r : Option AExpr} {c : FAct} {dst : Option ATemp}
    {rest : List Inst} {term : Term} {fstk : List FFrame} {f f' : FMem} {s : Cfg.State} {log : List Event} {res : Option FVal}
    {temps : FTemps} (hI : Inv gs E FL m₀ ta (.run fa [] (.ret r []) (.internal c dst rest term :: fstk) f) s log)
    (hfm : FrameMem fa.sp fa.base f f') (hset : setDst c.temps dst res = some temps)
    (hval : ∀ a stk m, s = .run [] (.ret r []) a stk m → ∀ val, retVal instrSem gs a r = some val →
      res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y) :
    StepGoal gs E FL m₀ s log none (.run { c with temps, heap := fa.heap, vaOut := 0 } rest term fstk f') := by
  obtain ⟨a, stk, m, rfl, hM, hsr, ha, hsk, hfi⟩ := inv_run hI
  have bad : retVal instrSem gs a r = none → SilentBad (Cfg.lts gs E) (.run [] (.ret r []) a stk m, log) :=
    fun h => silentBad_one (cstep (Step.retUB (R := instrSem) h)) trivial
  cases hsk with
  | @internal _ _ _ a' _ stk' _ hac hsk' =>
    cases hv : retVal instrSem gs a r with
    | none => exact .inl (bad hv)
    | some val =>
      by_cases hind : val.Indet
      · exact .inl (silentBad_one (cstep (Step.retIndetUB (R := instrSem) hv hind)) trivial)
      · have hs : Step instrSem gs E log (.run [] (.ret r []) a (.internal dst rest term a' :: stk') m) none
            (.run rest term (a'.setDst dst val) stk' (m.freeAll a.live)) := by
          rw [← Act.retFrees_nil, ← Act.retAll_of_tmps ha.tmps]; exact Step.retInternal (R := instrSem) hv hind
        obtain ⟨hgf, hgn⟩ := hI.geo
        obtain ⟨hM', hsr', hsk₁, hfi', hown', hfn', -⟩ :=
          ret_free hM hsr ha (.internal hac hsk') hfi hI.own hI.fn (fun _ h1 h2 => run_frame_held hgf hgn h1 h2)
            hgf hgn hI.va.1 hfm
        cases hsk₁ with
        | internal hac' hsk'' =>
          have hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta (m.freeAll a.live) t val y := by
            obtain ⟨-, hext⟩ := MemInv.freeAll (f := f) a.live hM (fun b hb => by
              obtain ⟨blk, h3, h4, -⟩ := ha.live_obj hb; exact ⟨blk, h3, h4⟩) ha.liveNodup
            rcases hval a _ m rfl val hv with h | ⟨t, y, h, hr⟩
            · exact .inl h
            · exact .inr ⟨t, y, h, hr.ext hext⟩
          obtain ⟨hu, hfnq, hl⟩ := setDst_fields a' dst val
          obtain ⟨hgc, hgn'⟩ := hgn
          have ha' := actRel_setDst hac' hset hres fa.heap 0
          have hf' : Fits FL { c with temps, heap := fa.heap, vaOut := 0 } (stkSp FL fstk) :=
            ⟨hgc.sp, hgc.base16, hgc.lo, hgc.caller, hgc.hi⟩
          have hvaR : VaOutAt (m.freeAll a.live) (a'.setDst dst val) { c with temps, heap := fa.heap, vaOut := 0 } fstk ∧
              VaOutStk (m.freeAll a.live) stk' fstk := by
            have h2 : VaOutAt m a' c fstk ∧ VaOutStk m stk' fstk := hI.va.2
            have hsz := freeAll_sizes a.live (m := m)
            refine ⟨VaOutAt.congr ?_ rfl (VaOutAt.sized hsz h2.1), VaOutStk.sized hsz h2.2⟩
            cases dst <;> rfl
          have hownR : StackOwn FL ta (m.freeAll a.live) ((a'.setDst dst val).live ++ stkLive stk')
              (callsOf FL none c.base fstk) := by rw [hl]; exact hown'
          have hH' := heapInv_freeAll hI.heap a.live
          refine .inr ⟨_, ?_, plus1 hs⟩
          exact .inr (.inr ⟨ta, {
            reach := reach_step hI.reach hs
            rel := ⟨rfl, rfl, hM', hsr', ha', hsk'',
              ⟨reserved_run hlo hf' hgn' hownR ha' hsk'' hvaR (accReserved_heap (a := { c with temps, heap := fa.heap, vaOut := 0 }) hH' hf' hgn' hI.room),
                hfi'.readOnly, hfi'.covered, hfi'.vol, hfi'.cover⟩⟩
            geo := ⟨hf', hgn'⟩
            own := by show StackOwn _ _ _ ((a'.setDst dst val).live ++ _) _; rw [hl]; exact hown'
            fn := hfn'
            code := by
              obtain ⟨-, hc, hc'⟩ := hI.code
              exact ⟨by rw [hu, hfnq]; exact hc, hc'⟩
            mapped := StackMapped.frameMem hI.mapped hfm
            heap := hH'
            calls := by show activeCalls _ = _; simp only [Option.toList, List.append_nil]; exact hI.calls
            room := hI.room
            va := hvaR }⟩)

/-- A return to the environment, given how the source's value and the
flat one are related. -/
theorem retOut_goal (hlo : FL.stackLo % 16 = 0) {ta : TA} {fa : FAct} {r : Option AExpr} {fstk : List FFrame}
    {f f' : FMem} {s : Cfg.State} {log : List Event} {res : Option FVal} {sn : Snapshot}
    (hI : Inv gs E FL m₀ ta (.run fa [] (.ret r []) fstk f) s log) (hni : NotInternal fstk)
    (hty : res.map (·.1) = fa.fn.sig.ret) (hfm : FrameMem fa.sp fa.base f f')
    (hsn : Cfg.SnapAt FL fstk fa.callerSp fa.heap f' sn)
    (hval : ∀ a stk m, s = .run [] (.ret r []) a stk m → ∀ val, retVal instrSem gs a r = some val →
      res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y) :
    StepGoal gs E FL m₀ s log (some (.retOut (res.map FVal.abi) sn)) (.wait fstk f' fa.callerSp fa.heap) := by
  obtain ⟨a, stk, m, rfl, hM, hsr, ha, hsk, hfi⟩ := inv_run hI
  have bad : retVal instrSem gs a r = none → SilentBad (Cfg.lts gs E) (.run [] (.ret r []) a stk m, log) :=
    fun h => silentBad_one (cstep (Step.retUB (R := instrSem) h)) trivial
  have hni' : ∀ dst body term a' stk', stk ≠ .internal dst body term a' :: stk' := by
    intro dst body term a' stk' he
    subst he
    cases hsk with
    | internal _ _ => exact hni _ _ _ _ _ rfl
  cases hv : retVal instrSem gs a r with
  | none => exact .inl (bad hv)
  | some val =>
    by_cases hex : ∃ g m₁ x, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs g) val m₁ x
    · obtain ⟨g, m₁', x', hab⟩ := hex
      have hres := hval a stk m rfl val hv
      obtain ⟨m₁, hab₁, hM₁, hg₁⟩ := retPrep_match hM hab (by rw [hty, ha.fn]) hres
      have hk₁ := Keeps.ofGrow hg₁
      have he₁ := hg₁.memExt ta
      obtain ⟨hgf, hgn⟩ := hI.geo
      obtain ⟨hM₂, hsr₂, hsk₂, hfi₂, hown₂, hfn₂, -⟩ :=
        ret_free hM₁ (hsr.ext he₁) (ha.keeps he₁ hk₁) (hsk.keeps he₁ hk₁) (hfi.keeps hk₁)
          (StackOwn.keeps hI.own hk₁) (FunInv.keeps hI.fn hk₁) (fun _ h1 h2 => run_frame_held hgf hgn h1 h2)
          hgf hgn (VaOutAt.sized (keeps_sizes hk₁) hI.va.1) hfm
      have hown₂' : StackOwn FL ta (m₁.freeAll a.live) (stkLive stk) (waitCalls FL fstk) :=
        hown₂.weaken fun c' hc' x hx => ⟨c', by
          show c' ∈ callsOf FL none fa.base fstk
          rw [callsOf_none_of_notInternal hni]; exact List.mem_cons_of_mem _ hc', hx⟩
      have hH₂ := heapInv_freeAll (hI.heap.keeps hk₁) a.live
      obtain ⟨m₃, hexp, hM₃₁, hg₃₁⟩ := MemInv.exposeClosure_exists [val] hM₂
      obtain ⟨m₄, hrs, hM₃₀, hg₄⟩ := hM₃₁.revealShared_exists _ rfl
      have hg₃₀ := hg₃₁.trans hg₄
      have hva₃ : VaOutStk m₄ stk fstk :=
        VaOutStk.sized (keeps_sizes (Keeps.ofGrow hg₃₀))
          (VaOutStk.sized (freeAll_sizes a.live)
            (VaOutStk.sized (keeps_sizes hk₁) hI.va.2))
      have hsnC : m₄.SnapOK sn :=
        snapOK_of_snapAt hlo hM₃₀ (hsk₂.keeps (hg₃₀.memExt ta) (Keeps.ofGrow hg₃₀)) ⟨hgf.hi, hgn⟩ hI.room hni
          (StackOwn.keeps hown₂' (Keeps.ofGrow hg₃₀)) (hH₂.keeps (Keeps.ofGrow hg₃₀)) hva₃ hsn
      have hM₃ := hM₃₀.recordRet
      have hg₃ := hg₃₀.trans (Grow.recordRet m₄)
      have hk₃ := Keeps.ofGrow hg₃
      have he₃ := hg₃.memExt ta
      have hs : Step instrSem gs E log (.run [] (.ret r []) a stk m) (some (.retOut (res.map FVal.abi) sn))
          (.wait (Cfg.recordEv stk (.retOut (res.map FVal.abi) (C.Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet) :=
        Step.retOut (R := instrSem) hni' hv hab₁ (by rw [Act.retAll_of_tmps ha.tmps, Act.retFrees_nil]; exact hexp) hrs hsnC
      refine .inr ⟨_, ?_, plus1 hs⟩
      exact .inr (.inr ⟨ta, {
        reach := reach_step hI.reach hs
        rel := ⟨hM₃, hsr₂.ext he₃, StackRel.recordEv (hsk₂.keeps he₃ hk₃) _,
          (hfi₂.keeps hk₃).mono_reserved fun x h => by
            simp only [envReserved, Bool.and_eq_true, Bool.not_eq_true'] at h
            simp [h.1, h.2]⟩
        geo := ⟨hgf.hi, hgn⟩
        own := by
          show StackOwn _ _ _ (stkLive _) _; rw [stkLive_recordEv]; exact StackOwn.keeps hown₂' hk₃
        fn := FunInv.keeps hfn₂ hk₃
        code := StkCode.recordEv hI.code.2 _
        mapped := StackMapped.frameMem hI.mapped hfm
        heap := hH₂.keeps hk₃
        calls := by
          show activeCalls (log ++ [Event.retOut (res.map FVal.abi) sn]) = waitCalls FL fstk
          rw [activeCalls_snoc, show activeCalls log = callsOf FL none fa.base fstk from hI.calls,
            callsOf_none_of_notInternal hni]; rfl
        room := ⟨hI.room, hni⟩
        va := VaOutStk.recordEv _ (VaOutStk.sized (keeps_sizes (Keeps.ofGrow (Grow.recordRet m₄))) hva₃) }⟩)
    · exact .inl (silentBad_one (cstep (Step.retOutUB (R := instrSem) hni' hv hex)) trivial)

theorem ret_sim (hlo : FL.stackLo % 16 = 0) (hok : ProgOk gs) (hdt : RetDstTyped gs E m₀) {ta : TA} {fa : FAct}
    {r : Option AExpr} {fstk : List FFrame} {f : FMem} {s : Cfg.State} {log : List Event} {l : Option Event} {t' : FState}
    (hI : Inv gs E FL m₀ ta (.run fa [] (.ret r []) fstk f) s log) (hst : FStep gs FL (.run fa [] (.ret r []) fstk f) l t') :
    StepGoal gs E FL m₀ s log l t' := by
  obtain ⟨a, stk, m, rfl, hM, hsr, ha, hsk, hfi⟩ := inv_run hI
  have bad : retVal instrSem gs a r = none → SilentBad (Cfg.lts gs E) (.run [] (.ret r []) a stk m, log) :=
    fun h => silentBad_one (cstep (Step.retUB (R := instrSem) h)) trivial
  have hvoid : ∀ (t : Sty) (x : BitVec t.width) a₁ stk₁ m₁, Cfg.State.run [] (.ret none []) a stk m = .run [] (.ret none []) a₁ stk₁ m₁ →
      ∀ val, retVal instrSem gs a₁ none = some val →
        (some (⟨t, x⟩ : FVal)) = none ∨ ∃ t' y, (some (⟨t, x⟩ : FVal)) = some ⟨t', y⟩ ∧ TRel ta m₁ t' val y := by
    intro t x a₁ stk₁ m₁ _ val hv
    have : some Val.void = some val := hv
    cases this
    exact .inr ⟨t, x, rfl, tRel_void t x⟩
  cases hst with
  | retInternal hf hty hfm hset =>
    exact retInternal_goal hlo hI hfm hset fun a₁ stk₁ m₁ he val hv => by
      cases he
      rcases ret_rel ha hsr hf hv with ⟨-, h, -⟩ | ⟨t, e, y, -, h, hr⟩
      · exact .inl h
      · exact .inr ⟨t, y, h, hr⟩
  | retInternalMissing _ hfm hset => exact retInternal_goal hlo hI hfm hset (hvoid _ _)
  | retOut hni hf hty hfm hsn =>
    exact retOut_goal hlo hI hni hty hfm hsn fun a₁ stk₁ m₁ he val hv => by
      cases he
      rcases ret_rel ha hsr hf hv with ⟨-, h, -⟩ | ⟨t, e, y, -, h, hr⟩
      · exact .inl h
      · exact .inr ⟨t, y, h, hr⟩
  | @retOutMissing _ t x _ _ f' _ _ hni hret hfm hsn =>
    exact retOut_goal hlo (res := some ⟨t, x⟩) hI hni (by simp [hret]) hfm hsn (hvoid _ _)
  | retWrong hw hm =>
    cases hv : retVal instrSem gs a r with
    | none => exact .inl (bad hv)
    | some val =>
      exfalso
      obtain ⟨res, hf, hn, hsm⟩ := ret_some ha hsr hv
      obtain ⟨⟨hu, l, blk, hmem, -, hterm⟩, -⟩ := hI.code
      -- A destination of the caller has the callee's result type.
      have hdst : ∀ c dst rest term stk', fstk = .internal c dst rest term :: stk' →
          ∀ x, dst = some x → some x.1 = a.fn.sig.ret := by
        intro c dst rest term stk' he x hx
        subst he
        cases hsk with
        | @internal _ _ _ a' _ stk'' _ _ _ =>
          obtain ⟨tr, htr⟩ := hI.reach
          exact hdt _ _ _ _ _ _ _ _ _ _ htr x hx
      cases r with
      | none =>
        cases hret : a.fn.sig.ret with
        | none =>
          apply hw
          refine ⟨none, rfl, by rw [ha.fn, hret]; rfl, ?_⟩
          intro c dst rest term stk' he
          cases dst with
          | none => rfl
          | some x =>
            have := hdst c (some x) rest term stk' he x rfl
            rw [hret] at this; cases this
        | some t =>
          apply hm
          refine ⟨t, 0, rfl, by rw [ha.fn]; exact hret, ?_⟩
          intro c dst rest term stk' he
          cases dst with
          | none => rfl
          | some x =>
            have hx := hdst c (some x) rest term stk' he x rfl
            rw [hret] at hx
            obtain ⟨tx, x⟩ := x
            cases hx
            simp [setDst]
      | some e =>
        apply hw
        obtain ⟨t, e⟩ := e
        obtain ⟨y, hy⟩ := hsm t e rfl
        have hret : res.map (·.1) = a.fn.sig.ret := by
          have := hok.rets _ _ hu l blk hmem
          rw [← hterm] at this
          rw [hy]; exact this
        refine ⟨res, hf, by rw [hret, ha.fn], ?_⟩
        intro c dst rest term stk' he
        cases dst with
        | none => rfl
        | some x =>
          have hx := hdst c (some x) rest term stk' he x rfl
          obtain ⟨tx, x⟩ := x
          rw [hy] at hret ⊢
          rw [← hx] at hret
          cases hret
          simp [setDst]

/-- The trapped state satisfies the invariant: it has no memory, and
`fmemOf` maps every byte of it. -/
theorem trapped_inv (ta : TA) {log : List Event}
    (hr : ∃ tr, Star (Cfg.lts gs E) (.wait [] m₀, []) tr (.trapped, log)) :
    Inv gs E FL m₀ ta .trapped .trapped log where
  reach := hr
  rel := trivial
  geo := trivial
  own b blk x h := by cases h
  fn b blk uo x h := by cases h
  code := trivial
  mapped := fun _ _ _ => rfl
  heap := ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
    fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  calls := trivial
  room := trivial
  va := trivial

/-- `trap`: both trap. -/
theorem trap_sim {ta : TA} {fa : FAct} {fstk : List FFrame} {f : FMem} {s : Cfg.State} {log : List Event}
    {l : Option Event} {t' : FState}
    (hI : Inv gs E FL m₀ ta (.run fa [] .trap fstk f) s log) (hst : FStep gs FL (.run fa [] .trap fstk f) l t') :
    StepGoal gs E FL m₀ s log l t' := by
  obtain ⟨a, stk, m, rfl, -⟩ := inv_run hI
  cases hst
  have hs : Step instrSem gs E log (.run [] .trap a stk m) none .trapped := .trap
  exact .inr ⟨_, .inr (.inr ⟨ta, trapped_inv ta (reach_step hI.reach hs)⟩), plus1 hs⟩

/-- **Terminators**: the simulation of the flat machine's jumps, branches
and returns, given `RetDstTyped` (proved in `Bridge/RetTyped.lean`). -/
theorem termSim (hlo : FL.stackLo % 16 = 0) (hok : ProgOk gs) (hdt : RetDstTyped gs E m₀) :
    TermSim gs E FL m₀ := by
  intro ta fa term fstk f s log l t' hI hst
  cases term with
  | jump e => exact jump_sim hok hI hst
  | branch c et ef => exact branch_sim hok hI hst
  | ret r first =>
    cases first with
    | nil => exact ret_sim hlo hok hdt hI hst
    | cons =>
      -- `StaticTerm`: a running return's `first` is empty.
      have hr := hI.rel
      have hc := hI.code
      cases s <;> try exact hr.elim
      obtain ⟨rfl, rfl, -⟩ := hr
      exact absurd (static_of_code hok.static hc.1).2.1 (by simp [StaticTerm])
  | trap => exact trap_sim hI hst

end VerifiedCC.Bridge.TermStep
