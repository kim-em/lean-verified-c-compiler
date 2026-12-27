/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomSim

/-!
# The atomic accesses of the lowered code that hit a volatile bit, against C's

docs/design/ATOMICS.md, PR A5-4: an atomic instruction whose access hits
a volatile bit (not `NoVolHit`) steps by `AtomVolInstrStep`, with an
event, and C's operation by `C.AtomicVolStep`'s `hit` rules, with
`C.HitEv`'s. These are the instruction-level facts, which use no typing,
as `AtomSim`'s are for the accesses that hit none:

* `aload_hit_sim`, `astore_hit_sim`, `axchg_hit_sim`, `armw_rmw_hit_sim`:
  a lowered hit is C's (`AtomicVolStep.hitLoad`, `hitStore`,
  `hitExchange`, `hitRMW`) with the same event, result and memory, or
  C's operation is undefined: its outcome has no event (`HitUBAt`, the
  premises of `C.Step.atomicHitUB`: a value read or written has no ABI
  value), or it has no step (`AtomNoStep`, as `AtomSim`'s);
* `aload_stuck`, `astore_stuck`, `axchg_stuck`, `armw_rmw_stuck`: where
  the lowered instruction has no step by either rule (`Lc.Step.instrUB`),
  C's operation is undefined: it has no step, or one that hits with no
  event (the reveal of the object, or a pointer's, finds no address).

The lowering emits no atomic access through a volatile lvalue
(`atomAcc`), so C's `AtomicVolStep.load`, `store` and `exchange` have no
lowered counterpart, and no compare-exchange.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### Hits and event values -/

theorem volHitAt_of_not {m : C.Mem} {b : C.BlockId} {off n : Nat} (h : ¬ NoVolHit m b off n) :
    m.VolHitAt b off n :=
  Classical.byContradiction fun hn => h fun blk hb hv => hn ⟨blk, hb, hv⟩

theorem not_noVolHit {m : C.Mem} {b : C.BlockId} {off n : Nat} (h : m.VolHitAt b off n) :
    ¬ NoVolHit m b off n :=
  fun hn => by obtain ⟨blk, hb, hv⟩ := h; exact hn blk hb hv

/-- **A pointer's reveal keeps `VolDef`.** -/
theorem revealPtr_volDef {m m' : C.Mem} {p : C.Ptr} (h : m.RevealPtr p m') (t : Sty) (v : C.Val) :
    VolDef m' t v ↔ VolDef m t v := by
  cases h with
  | blk hr => exact reveal_volDef hr t v
  | addr => exact Iff.rfl
  | amb hr => exact reveal_volDef hr t v

/-- **An event value keeps `VolDef`**: the memory it leaves differs by a
pointer's reveal at most. -/
theorem volVal_volDef {m m' : C.Mem} {t : Sty} {v : C.Val} {x : BitVec t.width} (h : VolVal m t v m' x)
    (t' : Sty) (v' : C.Val) : VolDef m' t' v' ↔ VolDef m t' v' := by
  cases h with
  | ptr _ h2 _ => exact revealPtr_volDef h2 t' v'
  | _ => exact Iff.rfl

/-- An integer or pointer type is a volatile type of a `plain` read. -/
theorem volOk_plain {t : Sty} (ht : t = .ptr ∨ ∃ w s, t = .int w s) : volOk t .plain = true := by
  rcases ht with rfl | ⟨w, s, rfl⟩ <;> rfl

/-- C's atomic operation `r` is undefined from `m` by a hit with no
event (`C.Step.atomicHitUB`, given the redex's shape): once more
addresses are revealed, an outcome of it hits a volatile bit and has no
`HitEv`. -/
def HitUBAt (L : C.Linked) (a : C.Act) (r : C.RExpr) (m : C.Mem) : Prop :=
  ∃ m₁ acc r' m', C.Mem.RevealMore m m₁ ∧ C.AtomicStep ⟨L, a⟩ r m₁ acc r' m' ∧ acc.VolHit m₁ ∧
    ¬ ∃ ev m'', C.HitEv L a r acc m' ev m''

section
open VerifiedCC.Proof.CStep
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {ev : C.Event} {fl : Bool}
  {obj val : Ast.Expr} {o : MemOrder} {ty : QualType} {q : C.Ptr} {pa : Expr .ptr} {al : Nat} {lk : LoadKind}

/-! ### The lowered hits -/

/-- **An atomic load that hits** is C's `AtomicVolStep.hitLoad`, with the
same event, value and memory, or C's load is undefined: its value has
no event value (`HitUBAt`), or it is a `_Bool` byte above 1
(`AtomNoStep`). -/
theorem aload_hit_sim {fp : C.Footprint} {t : Sty} {x : Temp t}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk)) (ho : o.isLoadOrder = true)
    (hw : C.MInv m) (hpos : ObjPos m) (hp : pa.eval G ρ = some (.ptr q))
    (h : AtomVolInstrStep G ρ (.aload x pa al o lk) m ev ρ' m') :
    ∃ v, ρ' = ρ.set ⟨_, x⟩ v ∧
      (C.AtomicVolStep L a (.op (.atomicLoad obj o false) ty [.loc q fp]) m ev (.val v fp.settleCall) m' ∨
        HitUBAt L a (.op (.atomicLoad obj o false) ty [.loc q fp]) m ∨
        AtomNoStep L a (.op (.atomicLoad obj o false) ty [.loc q fp]) m) := by
  obtain ⟨hv, hs, ht, c, hacc, hac, hcr, rfl⟩ := atomAcc_spec hA
  cases h with
  | @load _ _ _ _ _ _ _ q' b off m₁ v base m₂ _ bits hp' hl hhit hr hvv =>
    rw [hp] at hp'; cases hp'
    refine ⟨v, rfl, ?_⟩
    rcases load_achunk hac hcr hw hpos hl with hl' | ⟨rfl, hmore, hno⟩
    · have hst : C.AtomicStep ⟨L, a⟩ (.op (.atomicLoad obj o false) ty [.loc q fp]) m
          (.access (C.labelOrder o) b off c.size (some v) none) (.val v fp.settleCall) m₁ := .load ho hacc hl'
      have hvh : (C.AtomicAcc.access (C.labelOrder o) b off c.size (some v) none).VolHit m := by
        show m.VolHitAt b off c.size
        rw [hcr.size]; exact volHitAt_of_not hhit
      by_cases hd : VolDef m₂ t v
      · exact .inl (.hitLoad hst hvh (.load hv hr (volAbi_of_volVal hs (volOk_plain ht) hvv hd)))
      · refine .inr (.inl ⟨m, _, _, _, .refl, hst, hvh, fun ⟨_, _, he⟩ => ?_⟩)
        cases he with
        | load _ hr' ha =>
          exact hd ((reveal_volDef hr _ _).2 ((reveal_volDef hr' _ _).1 (volVal_of_volAbi hs (volOk_plain ht) ha).1))
    · refine .inr (.inr ⟨_, hmore, fun ⟨_, _, _, hs'⟩ => ?_⟩)
      cases hs' with
      | load _ hacc' hl₂ => rw [hacc] at hacc'; cases hacc'; exact hno _ _ _ _ hl₂

/-- **An atomic store that hits** is C's `AtomicVolStep.hitStore`, with
the same event and memory, or C's store is undefined: its value has no
event value (`HitUBAt`). -/
theorem astore_hit_sim {f₁ f₂ : C.Footprint} {t : Sty} {e : Expr t} {v : C.Val}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk)) (ho : o.isStoreOrder = true)
    (hnc : C.NoConflict [f₁, f₂]) (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (h : AtomVolInstrStep G ρ (.astore pa e al o) m ev ρ' m') :
    ρ' = ρ ∧
      (C.AtomicVolStep L a (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v f₂]) m ev
          (.val (C.storeResult ty.ty v) (f₁ ++ f₂).settleCall) m' ∨
        HitUBAt L a (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v f₂]) m) := by
  obtain ⟨hv, hs, ht, c, hacc, -, hcr, -⟩ := atomAcc_spec hA
  cases h with
  | @store _ _ _ _ _ _ q' v' b off m₁ base m₂ _ bits hp' he' hst hhit hr hvv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    refine ⟨rfl, ?_⟩
    have hst' : C.AtomicStep ⟨L, a⟩ (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v f₂]) m
        (.access (C.labelOrder o) b off c.size none (some v)) (.val (C.storeResult ty.ty v) (f₁ ++ f₂).settleCall) m₁ :=
      .store ho hacc hnc (hcr.store_iff.2 hst)
    have hvh : (C.AtomicAcc.access (C.labelOrder o) b off c.size none (some v)).VolHit m := by
      show m.VolHitAt b off c.size
      rw [hcr.size]; exact volHitAt_of_not hhit
    by_cases hd : VolDef m₂ t v
    · exact .inl (.hitStore hst' hvh (.store hv hr (volAbi_of_volVal hs (volOk_plain ht) hvv hd)))
    · refine .inr ⟨m, _, _, _, .refl, hst', hvh, fun ⟨_, _, he⟩ => ?_⟩
      cases he with
      | store _ hr' ha =>
        exact hd ((reveal_volDef hr _ _).2 ((reveal_volDef hr' _ _).1 (volVal_of_volAbi hs (volOk_plain ht) ha).1))

/-- **An atomic exchange that hits** is C's `AtomicVolStep.hitExchange`,
with the same event, old value and memory, or C's exchange is
undefined: a value has no event value (`HitUBAt`), or the old value is a
`_Bool` byte above 1 (`AtomNoStep`). -/
theorem axchg_hit_sim {f₁ f₂ : C.Footprint} {t : Sty} {x : Temp t} {e : Expr t} {v : C.Val}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk))
    (hnc : C.NoConflict [f₁, f₂]) (hw : C.MInv m) (hpos : ObjPos m) (hp : pa.eval G ρ = some (.ptr q))
    (he : e.eval G ρ = some v) (h : AtomVolInstrStep G ρ (.armw .xchg x pa e al o lk) m ev ρ' m') :
    ∃ v₀, ρ' = ρ.set ⟨_, x⟩ v₀ ∧
      (C.AtomicVolStep L a (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m ev
          (.val v₀ (f₁ ++ f₂).settleCall) m' ∨
        HitUBAt L a (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m ∨
        AtomNoStep L a (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m) := by
  obtain ⟨hv, hs, ht, c, hacc, hac, hcr, rfl⟩ := atomAcc_spec hA
  cases h with
  | @rmw _ _ _ _ _ _ _ _ _ q' y b off m₁ v₀ z m₂ base m₃ m₄ bits₁ _ bits₂ hp' he' hl happ hst hhit hr hv₁ hv₂ =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    simp only [ARmwOp.apply, Option.some.injEq] at happ; subst happ
    refine ⟨v₀, rfl, ?_⟩
    rcases load_achunk hac hcr hw hpos hl with hl' | ⟨rfl, hmore, hno⟩
    · have hst' : C.AtomicStep ⟨L, a⟩ (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m
          (.access (C.labelOrder o) b off c.size (some v₀) (some v)) (.val v₀ (f₁ ++ f₂).settleCall) m₂ :=
        .exchange hacc hnc ⟨hl', hcr.store_iff.2 hst⟩
      have hvh : (C.AtomicAcc.access (C.labelOrder o) b off c.size (some v₀) (some v)).VolHit m := by
        show m.VolHitAt b off c.size
        rw [hcr.size]; exact volHitAt_of_not hhit
      have hk := volOk_plain ht
      by_cases hd : VolDef m₃ t v₀ ∧ VolDef m₄ t v
      · exact .inl (.hitExchange hst' hvh
          (.exchange hv hr (volAbi_of_volVal hs hk hv₁ hd.1) (volAbi_of_volVal hs hk hv₂ hd.2)))
      · refine .inr (.inl ⟨m, _, _, _, .refl, hst', hvh, fun ⟨_, _, he⟩ => ?_⟩)
        cases he with
        | exchange _ hr' ha₁ ha₂ =>
          obtain ⟨hd₁, _, -, hvv₁⟩ := volVal_of_volAbi hs hk ha₁
          have hd₂ := (volVal_of_volAbi hs hk ha₂).1
          rw [volVal_volDef hvv₁, reveal_volDef hr'] at hd₂
          rw [reveal_volDef hr'] at hd₁
          exact hd ⟨(reveal_volDef hr _ _).2 hd₁, (volVal_volDef hv₁ _ _).2 ((reveal_volDef hr _ _).2 hd₂)⟩
    · refine .inr (.inr ⟨_, hmore, fun ⟨_, _, _, hs'⟩ => ?_⟩)
      cases hs' with
      | exchange hacc' _ har => rw [hacc] at hacc'; cases hacc'; exact hno _ _ _ _ har.1

/-- **An atomic integer read-modify-write that hits** is C's
`AtomicVolStep.hitRMW` where C's operation is defined, with the same
event, old value and memory (an integer always has an event value);
where it is undefined, so is C's step, as for `armw_rmw_sim`. -/
theorem armw_rmw_hit_sim {op : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind} {old : Bool}
    {f₁ f₂ : C.Footprint} {w wc : Bits} {s sc : Bool} {rop : ARmwOp} {x : Temp (.int w s)} {e : Expr (.int w s)}
    {yb : Int}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (.int w s, al, lk)) (hop : armwOf op = some rop)
    (hb : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false)
    (hct : styOf? (L.enums a.unit) L.target ct.ty fl = some (.int wc sc)) (hcb : ct.ty ≠ .int .bool) (hwc : w.n ≤ wc.n)
    (hk : KindR k (.int wc sc)) (htc : IntConv tc) (hfc : IntConv fc)
    (hnc : C.NoConflict [f₁, f₂]) (hw : C.MInv m) (hpos : ObjPos m) (hp : pa.eval G ρ = some (.ptr q))
    (he : e.eval G ρ = some (.int (convTo w s yb)))
    (h : AtomVolInstrStep G ρ (.armw rop x pa e al o lk) m ev ρ' m') :
    ∃ xi, ρ' = ρ.set ⟨_, x⟩ (.int xi) ∧
      (∀ zc, C.intArith op sc wc.n (convTo wc sc xi) yb = some zc →
        C.AtomicVolStep L a (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m ev
          (.val (if old then .int xi else .int (convTo w s zc)) (f₁ ++ f₂).settleCall) m') ∧
      (C.intArith op sc wc.n (convTo wc sc xi) yb = none →
        AtomNoStep L a (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m ∨
        C.AtomicUBSome ⟨L, a⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m) := by
  obtain ⟨-, hs, -, -⟩ := atomAcc_spec hA
  cases h with
  | @rmw _ _ _ _ _ _ _ _ _ q' y b off m₁ v z m₂ base m₃ m₄ bits₁ _ bits₂ hp' he' hl happ hst hhit hr hv₁ hv₂ =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    obtain ⟨xi, rfl, hdef, hund⟩ := armw_rmw_core (val := val) (old := old) (ty := ty) (k := k) (tc := tc)
      (fc := fc) (o := o) hA hop hb hct hcb hwc hk htc hfc hnc hw hpos hl happ hst
    refine ⟨xi, rfl, fun zc hz => ?_, hund⟩
    obtain ⟨rfl, hst'⟩ := hdef zc hz
    have hk' : volOk (.int w s) .plain = true := rfl
    exact .hitRMW hst' (volHitAt_of_not hhit)
      (.rmw hr (volAbi_of_volVal hs hk' hv₁ trivial) (volAbi_of_volVal hs hk' hv₂ trivial))

/-! ### The lowered instruction with no step -/

/-- **An atomic load with no lowered step** (`Lc.Step.instrUB`): C's load
has no step, or one that hits with no event. -/
theorem aload_stuck {fp : C.Footprint} {t : Sty} {x : Temp t}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk)) (hp : pa.eval G ρ = some (.ptr q))
    (hno : ¬ ∃ ρ' m', InstrStep G ρ (.aload x pa al o lk) m ρ' m')
    (hna : ¬ ∃ ev ρ' m', AtomVolInstrStep G ρ (.aload x pa al o lk) m ev ρ' m') :
    HitUBAt L a (.op (.atomicLoad obj o false) ty [.loc q fp]) m ∨
      AtomNoStep L a (.op (.atomicLoad obj o false) ty [.loc q fp]) m := by
  obtain ⟨-, hs, ht, c, hacc, hac, hcr, rfl⟩ := atomAcc_spec hA
  by_cases hc : ∃ acc r' m', C.AtomicStep ⟨L, a⟩ (.op (.atomicLoad obj o false) ty [.loc q fp]) m acc r' m'
  · obtain ⟨acc, r', m', hst⟩ := hc
    left
    cases hst with
    | @load _ _ _ _ _ _ _ _ b off _ _ ho hacc' hl =>
      rw [hacc] at hacc'; cases hacc'
      have hl' := hcr.loadAt hac hl
      by_cases hnv : NoVolHit m b off (Cfg.chunkOf t).size
      · exact absurd ⟨_, _, .aload hp hl' hnv⟩ hno
      refine ⟨m, _, _, _, .refl, .load ho hacc hl, ?_, fun ⟨_, _, he⟩ => ?_⟩
      · show m.VolHitAt _ _ c.size
        rw [hcr.size]; exact volHitAt_of_not hnv
      · cases he with
        | load _ hr ha =>
          obtain ⟨-, _, -, hvv⟩ := volVal_of_volAbi hs (volOk_plain ht) ha
          exact hna ⟨_, _, _, .load hp hl' hnv hr hvv⟩
  · exact .inr ⟨m, .refl, hc⟩

/-- **An atomic store with no lowered step**: C's store has no step, or
one that hits with no event. -/
theorem astore_stuck {f₁ f₂ : C.Footprint} {t : Sty} {e : Expr t} {v : C.Val}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk))
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (hno : ¬ ∃ ρ' m', InstrStep G ρ (.astore pa e al o) m ρ' m')
    (hna : ¬ ∃ ev ρ' m', AtomVolInstrStep G ρ (.astore pa e al o) m ev ρ' m') :
    HitUBAt L a (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v f₂]) m ∨
      AtomNoStep L a (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v f₂]) m := by
  obtain ⟨-, hs, ht, c, hacc, -, hcr, -⟩ := atomAcc_spec hA
  by_cases hc : ∃ acc r' m', C.AtomicStep ⟨L, a⟩ (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v f₂]) m acc r' m'
  · obtain ⟨acc, r', m', hst⟩ := hc
    left
    cases hst with
    | @store _ _ _ _ _ _ _ _ _ _ _ b off _ ho hacc' hnc hst =>
      rw [hacc] at hacc'; cases hacc'
      have hst' := hcr.store_iff.1 hst
      by_cases hnv : NoVolHit m b off (Cfg.chunkOf t).size
      · exact absurd ⟨_, _, .astore hp he hst' hnv⟩ hno
      refine ⟨m, _, _, _, .refl, .store ho hacc hnc hst, ?_, fun ⟨_, _, he'⟩ => ?_⟩
      · show m.VolHitAt _ _ c.size
        rw [hcr.size]; exact volHitAt_of_not hnv
      · cases he' with
        | store _ hr ha =>
          obtain ⟨-, _, -, hvv⟩ := volVal_of_volAbi hs (volOk_plain ht) ha
          exact hna ⟨_, _, _, .store hp he hst' hnv hr hvv⟩
  · exact .inr ⟨m, .refl, hc⟩

/-- **An atomic exchange with no lowered step**: C's exchange has no
step, or one that hits with no event. -/
theorem axchg_stuck {f₁ f₂ : C.Footprint} {t : Sty} {x : Temp t} {e : Expr t} {v : C.Val}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk))
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (hno : ¬ ∃ ρ' m', InstrStep G ρ (.armw .xchg x pa e al o lk) m ρ' m')
    (hna : ¬ ∃ ev ρ' m', AtomVolInstrStep G ρ (.armw .xchg x pa e al o lk) m ev ρ' m') :
    HitUBAt L a (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m ∨
      AtomNoStep L a (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m := by
  obtain ⟨-, hs, ht, c, hacc, hac, hcr, rfl⟩ := atomAcc_spec hA
  by_cases hc : ∃ acc r' m', C.AtomicStep ⟨L, a⟩ (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m acc r' m'
  · obtain ⟨acc, r', m', hst⟩ := hc
    left
    cases hst with
    | @exchange _ _ _ _ _ _ _ _ _ _ _ b off _ x₀ _ hacc' hnc har =>
      rw [hacc] at hacc'; cases hacc'
      have hl' := hcr.loadAt hac har.1
      have hst' := hcr.store_iff.1 har.2
      have happ : ARmwOp.xchg.apply t x₀ v = some v := rfl
      by_cases hnv : NoVolHit m b off (Cfg.chunkOf t).size
      · exact absurd ⟨_, _, .armw hp he hl' happ hst' hnv⟩ hno
      refine ⟨m, _, _, _, .refl, .exchange hacc hnc har, ?_, fun ⟨_, _, he'⟩ => ?_⟩
      · show m.VolHitAt _ _ c.size
        rw [hcr.size]; exact volHitAt_of_not hnv
      · cases he' with
        | exchange _ hr ha₁ ha₂ =>
          have hk := volOk_plain ht
          obtain ⟨-, _, -, hvv₁⟩ := volVal_of_volAbi hs hk ha₁
          obtain ⟨-, _, -, hvv₂⟩ := volVal_of_volAbi hs hk ha₂
          exact hna ⟨_, _, _, .rmw hp he hl' happ hst' hnv hr hvv₁ hvv₂⟩
  · exact .inr ⟨m, .refl, hc⟩

/-- **An atomic integer read-modify-write with no lowered step**: C's
operation has no step, or one that hits with no event (the reveal of
the object finds no address). -/
theorem armw_rmw_stuck {op : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind} {old : Bool}
    {f₁ f₂ : C.Footprint} {w wc : Bits} {s sc : Bool} {rop : ARmwOp} {x : Temp (.int w s)} {e : Expr (.int w s)}
    {yb : Int}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (.int w s, al, lk)) (hop : armwOf op = some rop)
    (hb : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false)
    (hct : styOf? (L.enums a.unit) L.target ct.ty fl = some (.int wc sc)) (hcb : ct.ty ≠ .int .bool) (hwc : w.n ≤ wc.n)
    (hk : KindR k (.int wc sc)) (htc : IntConv tc) (hfc : IntConv fc)
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some (.int (convTo w s yb)))
    (hno : ¬ ∃ ρ' m', InstrStep G ρ (.armw rop x pa e al o lk) m ρ' m')
    (hna : ¬ ∃ ev ρ' m', AtomVolInstrStep G ρ (.armw rop x pa e al o lk) m ev ρ' m') :
    HitUBAt L a (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty [.loc q f₁, .val (.int yb) f₂]) m ∨
      AtomNoStep L a (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
        [.loc q f₁, .val (.int yb) f₂]) m := by
  obtain ⟨-, hs, -, -⟩ := atomAcc_spec hA
  obtain ⟨kA, kc, hiA', hic', hcA, hcc, hNV, hac, rfl⟩ := armw_rmw_types hA hb hct hcb
  by_cases hc : ∃ acc r' m', C.AtomicStep ⟨L, a⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
      [.loc q f₁, .val (.int yb) f₂]) m acc r' m'
  · obtain ⟨acc, r', m', hst⟩ := hc
    left
    cases hst with
    | @rmw _ _ _ _ _ _ _ _ _ _ _ c' al' b off m₁ x₀ m₂ z m₃ hacc' hnc hnew har =>
      rw [hNV] at hacc'; cases hacc'
      have hnew' := hnew
      cases hnew with
      | arith hconv hk' hz' hback =>
        obtain ⟨xi, rfl, hm₁, he₁⟩ := conv_intKind_inv htc hiA' hic' hconv
        cases he₁
        rw [kindR_arith hk] at hk'; cases hk'
        obtain ⟨_, he₂, hm₂, rfl⟩ := conv_intKind_inv hfc hic' hiA' hback
        cases he₂
        subst hm₁ hm₂
        rw [← hcc] at hz'
        have ha : BitVec.ofInt w.n (convTo wc sc xi) = BitVec.ofInt w.n xi := by
          rw [← ofInt_setWidth_le hwc, ofInt_convTo, ofInt_setWidth_le hwc]
        have happ := armw_apply (s := s) hop hwc ha hz'
        conv at happ => rhs; rw [hcA]
        have hl' := (ChunkR.refl _).loadAt hac har.1
        by_cases hnv : NoVolHit m b off (Cfg.chunkOf (.int w s)).size
        · exact absurd ⟨_, _, .armw hp he hl' happ har.2 hnv⟩ hno
        refine ⟨m, _, _, _, .refl, .rmw hNV hnc hnew' har, volHitAt_of_not hnv, fun ⟨_, _, hev⟩ => ?_⟩
        cases hev with
        | rmw hr ha₁ ha₂ =>
          have hk₀ : volOk (.int w s) .plain = true := rfl
          obtain ⟨-, _, -, hvv₁⟩ := volVal_of_volAbi hs hk₀ ha₁
          obtain ⟨-, _, -, hvv₂⟩ := volVal_of_volAbi hs hk₀ ha₂
          exact hna ⟨_, _, _, .rmw hp he hl' happ har.2 hnv hr hvv₁ hvv₂⟩
      | farith hf => cases hk <;> simp [C.arithFltOf] at hf
  · exact .inr ⟨m, .refl, hc⟩

end

end VerifiedCC.Proof.Lower
