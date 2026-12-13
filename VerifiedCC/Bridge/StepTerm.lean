/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.TermLemmas

/-!
# The memory bridge: terminators

`TermSim` (`Bridge/StepCases.lean`): the simulation of the flat
machine's jumps, branches and returns (`termSim`). A jump or branch is
matched by the source taking the same edge (or silently going wrong when
an argument or the condition does not evaluate); a return by the
source's return, its frees leaving the flat frame bytes free to change
(`ret_free`), and, to the environment, the source choosing the flat ABI
value (`toAbiRet_match`). Two places where the flat machine goes wrong and
the block semantics does not are stated as premises (`RetNoneVoid`,
`RetDstTyped`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge.TermStep

open C IR Flat IR.Cfg Sem
open VerifiedCC.Bridge

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

/-- The invariant at a running flat state, unfolded. -/
theorem inv_run {ta : TA} {fa : FAct} {body : List Inst} {term : Term} {fstk : List FFrame} {f : FMem}
    {s : Cfg.State} (hI : Inv gs E FL m₀ ta (.run fa body term fstk f) s) :
    ∃ a stk m, s = .run body term a stk m ∧ MemInv ta m f ∧ SymRel gs FL ta m ∧ ActRel FL ta m a fa ∧
      StackRel FL ta m stk fstk ∧ FrameInv gs FL ta m (runReserved fa fstk) := by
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
    {stk : List Cfg.Frame} {m : Mem} {e : Edge} {blk : Cfg.Block}
    (hI : Inv gs E FL m₀ ta (.run fa [] term fstk f) (.run [] term a stk m))
    (he : fa.edge FL e = some (fa', blk)) :
    evalList instrSem (a.ctx gs) a.temps e.args = none ∨
      ∃ a', Take instrSem gs a e blk a' ∧ ((∃ tr, Star (Cfg.lts gs E) (.wait [] m₀) tr
        (.run blk.body blk.term a' stk m)) → Inv gs E FL m₀ ta (.run fa' blk.body blk.term fstk f)
          (.run blk.body blk.term a' stk m)) := by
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
    refine ⟨_, ⟨hblk, vs, hev, hlen, rfl⟩, fun hreach => ?_⟩
    obtain ⟨-, -, hgeo, hown, hfn, hcode, hmap⟩ := hI
    exact {
      reach := hreach
      rel := ⟨rfl, rfl, hM, hsr, ⟨ha.unit, ha.fn, ha.frame, hρ, ha.slots, ha.live, ha.liveNodup⟩, hst, hfi⟩
      geo := ⟨⟨hgeo.1.base16, hgeo.1.lo, hgeo.1.caller, hgeo.1.hi⟩, hgeo.2⟩
      own := hown
      fn := hfn
      code := ⟨⟨hcode.1.1, e.target, blk, lookup_mem hblk, List.suffix_refl _, rfl⟩, hcode.2⟩
      mapped := hmap }

/-- The edges of the running block's terminator go to blocks of the
function, with arguments of the parameters' types. -/
theorem edgeOk_of {ta : TA} {fa : FAct} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} (hok : ProgOk gs)
    (hI : Inv gs E FL m₀ ta (.run fa [] term fstk f) (.run [] term a stk m)) {e : Edge} (he : e ∈ term.edges) :
    EdgeOk a.fn e := by
  obtain ⟨⟨hu, l, blk, hmem, -, rfl⟩, -⟩ := hI.code
  exact (funcOk_of hok hu).edges l blk hmem e he

/-- If the source evaluates an edge's arguments, the flat machine takes it. -/
theorem edge_some {ta : TA} {fa : FAct} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} (hok : ProgOk gs)
    (hI : Inv gs E FL m₀ ta (.run fa [] term fstk f) (.run [] term a stk m)) {e : Edge} (he : e ∈ term.edges)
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
  | ptr p => exact absurd (hr.2.2 p rfl) (by simp)
  | undef => simp [C.truth] at ht
  | mixed => simp [C.truth] at ht
  | void => simp [C.truth] at ht

theorem jump_sim (hok : ProgOk gs) {ta : TA} {fa : FAct} {e : Edge} {fstk : List FFrame} {f : FMem}
    {s : Cfg.State} {l : Option Event} {t' : FState}
    (hI : Inv gs E FL m₀ ta (.run fa [] (.jump e) fstk f) s) (hst : FStep gs FL (.run fa [] (.jump e) fstk f) l t') :
    StepGoal gs E FL m₀ s l t' := by
  obtain ⟨a, stk, m, rfl, -⟩ := inv_run hI
  cases hst with
  | jump he =>
    rcases take_sim hI he with hn | ⟨a', htake, hinv⟩
    · exact .inl (silentBad_one (Step.edgeUB (R := instrSem) hn) trivial)
    · have hs : (Cfg.lts gs E).step (.run [] (.jump e) a stk m) none _ := Step.jump (R := instrSem) htake
      exact .inr ⟨_, .inr (.inr ⟨ta, hinv (reach_step hI.reach hs)⟩), plus_one hs⟩
  | jumpWrong he =>
    cases hev : evalList instrSem (a.ctx gs) a.temps e.args with
    | none => exact .inl (silentBad_one (Step.edgeUB (R := instrSem) hev) trivial)
    | some vs =>
      obtain ⟨fa', blk, h⟩ := edge_some hok hI (by simp [Term.edges]) hev
      rw [he] at h; cases h

theorem branch_sim (hok : ProgOk gs) {ta : TA} {fa : FAct} {w : Bits} {sg : Bool} {c : Expr (.int w sg)}
    {et ef : Edge} {fstk : List FFrame} {f : FMem}
    {s : Cfg.State} {l : Option Event} {t' : FState}
    (hI : Inv gs E FL m₀ ta (.run fa [] (.branch c et ef) fstk f) s)
    (hst : FStep gs FL (.run fa [] (.branch c et ef) fstk f) l t') :
    StepGoal gs E FL m₀ s l t' := by
  obtain ⟨a, stk, m, rfl, hM, hsr, ha, -⟩ := inv_run hI
  have hub : (∀ v, (instrSem.eval (a.ctx gs) a.temps c) = some v → C.truth m v = none) →
      SilentBad (Cfg.lts gs E) (.run [] (.branch c et ef) a stk m) :=
    fun h => silentBad_one (Step.branchUB (R := instrSem) h) trivial
  -- The source's condition, if it has a truth value, is the flat one's.
  have key : ∀ x, fa.eval FL c = some x → SilentBad (Cfg.lts gs E) (.run [] (.branch c et ef) a stk m) ∨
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
      · exact .inl (silentBad_one (Step.branchEdgeUB (R := instrSem) hv htr hn) trivial)
      · have hs : (Cfg.lts gs E).step (.run [] (.branch c et ef) a stk m) none _ :=
          Step.branch (R := instrSem) hv htr htake
        exact .inr ⟨_, .inr (.inr ⟨ta, hinv (reach_step hI.reach hs)⟩), plus_one hs⟩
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
        | none => exact .inl (silentBad_one (Step.branchEdgeUB (R := instrSem) hv htr hev) trivial)
        | some vs =>
          obtain ⟨fa', blk, h⟩ := edge_some hok hI (e := if b then et else ef)
            (by cases b <;> simp [Term.edges]) hev
          rw [he] at h; cases h

/-! ### Returns -/

/-- **Open gap: returning no value from a function with a result type.**
The block semantics returns `.void` from `ret none` whatever the
function's result type (the C semantics' value of a function that ends
without a `return` value, C11 6.9.1p12: undefined only if the caller uses
it), but the flat machine goes wrong (`FStep.retWrong`: the result must
have the function's type). `Cfg.Ok` and `ProgOk` do not rule it out, so
the proof needs that no function with a result type has a `ret none`. -/
def RetNoneVoid (gs : List Cfg.Unit) : Prop :=
  ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ l blk, (l, blk) ∈ fn.blocks → blk.term = .ret none → fn.sig.ret = none

/-- **Open gap: an internal call's destination has the callee's result
type.** The flat machine goes wrong at a return whose value does not fit
the caller's destination (`FStep.retWrong`, via `setDst`); the block
semantics stores any value. It holds in every reachable state (a call
checks the callee's signature against the call's, and `CallTyped` the
destination against the call's result type), but `Inv` does not record
it. -/
def RetDstTyped (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr r a dst body term a' stk m, Star (Cfg.lts gs E) (.wait [] m₀) tr
    (.run [] (.ret r) a (.internal dst body term a' :: stk) m) → ∀ x, dst = some x → some x.1 = a.fn.sig.ret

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
    (hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y) :
    ActRel FL ta m (a.setDst dst val) { fa with temps } := by
  cases dst with
  | none =>
    have : fa.temps = temps := by simpa [setDst] using hset
    subst this; exact h
  | some x =>
    obtain ⟨t, x⟩ := x
    rcases hres with rfl | ⟨t', y, rfl, hr⟩
    · simp [setDst] at hset
    · simp only [setDst] at hset
      split at hset
      · rename_i heq
        subst heq
        cases hset
        exact ⟨h.unit, h.fn, h.frame, TempsRel.set h.temps x hr, h.slots, h.live, h.liveNodup⟩
      · cases hset

/-- The value returned to the environment: the source can make the ABI
value the flat one. -/
theorem toAbiRet_match {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) {ret : Option Sty} {val : Val}
    {res : Option FVal} {m₁' : Mem} {x' : Option AbiVal} (hab : ToAbiRet m ret val m₁' x')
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
        obtain ⟨m', hpi, hI', hg, -⟩ := MemInv.ptrToInt_exists hI hp.norm hl
        subst hy
        exact ⟨m', .val (.ptr hl hpi), hI', hg⟩
  | missing =>
    rcases hres with rfl | ⟨t', y, rfl, -⟩
    · simp at hty
    · simp at hty; subst hty
      cases t' with
      | int w s => exact ⟨m, @Cfg.ToAbiRet.missing m (.int w s) y, hI, Grow.refl m⟩
      | ptr => exact ⟨m, @Cfg.ToAbiRet.missing m .ptr y, hI, Grow.refl m⟩

theorem ret_sim (hok : ProgOk gs) (hnv : RetNoneVoid gs) (hdt : RetDstTyped gs E m₀) {ta : TA} {fa : FAct}
    {r : Option AExpr} {fstk : List FFrame} {f : FMem} {s : Cfg.State} {l : Option Event} {t' : FState}
    (hI : Inv gs E FL m₀ ta (.run fa [] (.ret r) fstk f) s) (hst : FStep gs FL (.run fa [] (.ret r) fstk f) l t') :
    StepGoal gs E FL m₀ s l t' := by
  obtain ⟨a, stk, m, rfl, hM, hsr, ha, hsk, hfi⟩ := inv_run hI
  have bad : retVal instrSem gs a r = none → SilentBad (Cfg.lts gs E) (.run [] (.ret r) a stk m) :=
    fun h => silentBad_one (Step.retUB (R := instrSem) h) trivial
  cases hst with
  | @retInternal _ _ res _ _ f' c dst rest term temps hf hty hfm hset =>
    cases hsk with
    | @internal _ _ _ a' _ stk' _ hac hsk' =>
      cases hv : retVal instrSem gs a r with
      | none => exact .inl (bad hv)
      | some val =>
        by_cases hind : val.Indet
        · exact .inl (silentBad_one (Step.retIndetUB (R := instrSem) hv hind) trivial)
        · have hs : (Cfg.lts gs E).step (.run [] (.ret r) a (.internal dst rest term a' :: stk') m) none
              (.run rest term (a'.setDst dst val) stk' (m.freeAll a.live)) := Step.retInternal (R := instrSem) hv hind
          obtain ⟨hgf, hgn⟩ := hI.geo
          obtain ⟨hM', hsr', hsk₁, hfi', hown', hfn', -⟩ :=
            ret_free hM hsr ha (.internal hac hsk') hfi hI.own hI.fn hgf hgn hfm
          cases hsk₁ with
          | internal hac' hsk'' =>
            have hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta (m.freeAll a.live) t val y := by
              obtain ⟨-, hext⟩ := MemInv.freeAll (f := f) a.live hM (fun b hb => by
                obtain ⟨_, _, blk, -, -, h3, h4, -⟩ := ha.live b hb; exact ⟨blk, h3, h4⟩) ha.liveNodup
              rcases ret_rel ha hsr hf hv with ⟨-, h, -⟩ | ⟨t, e, y, -, h, hr⟩
              · exact .inl h
              · exact .inr ⟨t, y, h, hr.ext hext⟩
            obtain ⟨hu, hfnq, hl⟩ := setDst_fields a' dst val
            obtain ⟨hgc, hgn'⟩ := hgn
            refine .inr ⟨_, .inr (.inr ⟨ta, {
              reach := reach_step hI.reach hs
              rel := ⟨rfl, rfl, hM', hsr', actRel_setDst hac' hset hres, hsk'', hfi'⟩
              geo := ⟨⟨hgc.base16, hgc.lo, hgc.caller, hgc.hi⟩, hgn'⟩
              own := by show StackOwn _ _ _ ((a'.setDst dst val).live ++ _); rw [hl]; exact hown'
              fn := hfn'
              code := by
                obtain ⟨-, hc, hc'⟩ := hI.code
                exact ⟨by rw [hu, hfnq]; exact hc, hc'⟩
              mapped := StackMapped.frameMem hI.mapped hfm }⟩), plus_one hs⟩
  | @retOut _ _ res _ _ f' hni hf hty hfm =>
    have hni' : ∀ dst body term a' stk', stk ≠ .internal dst body term a' :: stk' := by
      intro dst body term a' stk' he
      subst he
      cases hsk with
      | internal _ _ => exact hni _ _ _ _ _ rfl
    cases hv : retVal instrSem gs a r with
    | none => exact .inl (bad hv)
    | some val =>
      by_cases hex : ∃ m₁ x, ToAbiRet m a.fn.sig.ret val m₁ x
      · obtain ⟨m₁', x', hab⟩ := hex
        have hres : res = none ∨ ∃ t y, res = some ⟨t, y⟩ ∧ TRel ta m t val y := by
          rcases ret_rel ha hsr hf hv with ⟨-, h, -⟩ | ⟨t, e, y, -, h, hr⟩
          · exact .inl h
          · exact .inr ⟨t, y, h, hr⟩
        obtain ⟨m₁, hab₁, hM₁, hg₁⟩ := toAbiRet_match hM hab (by rw [hty, ha.fn]) hres
        have hk₁ := Keeps.ofGrow hg₁
        have he₁ := hg₁.memExt ta
        obtain ⟨hgf, hgn⟩ := hI.geo
        obtain ⟨hM₂, hsr₂, hsk₂, hfi₂, hown₂, hfn₂, -⟩ :=
          ret_free hM₁ (hsr.ext he₁) (ha.keeps he₁ hk₁) (hsk.keeps he₁ hk₁) (hfi.keeps hk₁)
            (StackOwn.keeps hI.own hk₁) (FunInv.keeps hI.fn hk₁) hgf hgn hfm
        obtain ⟨m₃, hexp, hM₃, hg₃⟩ := MemInv.exposeClosure_exists [val] hM₂
        have hk₃ := Keeps.ofGrow hg₃
        have he₃ := hg₃.memExt ta
        have hs : (Cfg.lts gs E).step (.run [] (.ret r) a stk m) (some (.retOut (res.map FVal.abi)))
            (.wait (Cfg.recordEv stk (.retOut (res.map FVal.abi))) m₃) :=
          Step.retOut (R := instrSem) hni' hv hab₁ hexp
        refine .inr ⟨_, .inr (.inr ⟨ta, {
          reach := reach_step hI.reach hs
          rel := ⟨hM₃, hsr₂.ext he₃, StackRel.recordEv (hsk₂.keeps he₃ hk₃) _, hfi₂.keeps hk₃⟩
          geo := ⟨hgf.hi, hgn⟩
          own := by
            show StackOwn _ _ _ (stkLive _); rw [stkLive_recordEv]; exact StackOwn.keeps hown₂ hk₃
          fn := FunInv.keeps hfn₂ hk₃
          code := StkCode.recordEv hI.code.2 _
          mapped := StackMapped.frameMem hI.mapped hfm }⟩), plus_one hs⟩
      · exact .inl (silentBad_one (Step.retOutUB (R := instrSem) hni' hv hex) trivial)
  | retWrong hw =>
    cases hv : retVal instrSem gs a r with
    | none => exact .inl (bad hv)
    | some val =>
      exfalso
      apply hw
      obtain ⟨res, hf, hn, hsm⟩ := ret_some ha hsr hv
      obtain ⟨⟨hu, l, blk, hmem, -, hterm⟩, -⟩ := hI.code
      have hret : res.map (·.1) = a.fn.sig.ret := by
        cases r with
        | none => rw [hn rfl]; exact (hnv _ _ hu l blk hmem hterm.symm).symm
        | some e =>
          obtain ⟨t, e⟩ := e
          obtain ⟨y, hy⟩ := hsm t e rfl
          have := hok.rets _ _ hu l blk hmem
          rw [← hterm] at this
          rw [hy]; exact this
      refine ⟨res, hf, by rw [hret, ha.fn], ?_⟩
      intro c dst rest term stk' he
      subst he
      cases hsk with
      | @internal _ _ _ a' _ stk'' _ _ _ =>
        cases dst with
        | none => rfl
        | some x =>
          obtain ⟨tr, htr⟩ := hI.reach
          have hx := hdt _ _ _ _ _ _ _ _ _ htr x rfl
          obtain ⟨tx, x⟩ := x
          cases r with
          | none => rw [← hx] at hret; rw [hn rfl] at hret; cases hret
          | some e =>
            obtain ⟨t, e⟩ := e
            obtain ⟨y, hy⟩ := hsm t e rfl
            rw [hy] at hret ⊢
            rw [← hx] at hret
            cases hret
            simp [setDst]

/-- **Terminators**: the simulation of the flat machine's jumps, branches
and returns, given the two open gaps of returns (`RetNoneVoid`,
`RetDstTyped`). -/
theorem termSim (hok : ProgOk gs) (hnv : RetNoneVoid gs) (hdt : RetDstTyped gs E m₀) : TermSim gs E FL m₀ := by
  intro ta fa term fstk f s l t' hI hst
  cases term with
  | jump e => exact jump_sim hok hI hst
  | branch c et ef => exact branch_sim hok hI hst
  | ret r => exact ret_sim hok hnv hdt hI hst

end VerifiedCC.Bridge.TermStep
