/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwnMore
import VerifiedCC.Proof.Lower.ExprSteps
import VerifiedCC.Proof.Lower.StepPartsProof
import VerifiedCC.Proof.Lower.VolHead
import VerifiedCC.Proof.Lower.AtomHitSim
import VerifiedCC.Proof.Lower.CallSearch

/-!
# The step of an atomic head

docs/design/ATOMICS.md, A5-4b: at a decomposition head that is an atomic
operation (`AtomHead`; `OwnAt.aload`, `astore`, `axchg`, `armwOld`,
`armwNew`, `armwOldArm`, `armwNewArm`, `afence`, `asfence`), the target's
step is matched by C's atomic transitions, which are not redex steps
(`C.Step.atomic` fills its result in by `PlugRet`, as a call's return):

* `rstar_atomic`, `rstar_atomicVol`: C, after redex steps to the
  operation, makes it silently, or with the event of a volatile hit, unless
  a state on the way has conflicting accesses;
* `rstar_atomicUB`, `rstar_atomicHitUB`, `rstar_atomicUBSome`: C's
  operation is undefined, each from its witness, which the caller
  supplies (`AtomNoStep`: once more addresses are revealed, no step;
  `HitUBAt`: an outcome hits a volatile bit and has no event; or a
  read-modify-write's result undefined after a pick);
* `lcStep_atom`: the target's step at an atomic instruction is an
  ordinary one (`InstrStep`, no volatile hit), a hit with its event
  (`AtomVolInstrStep`), or undefined with neither;
* `exprCode_atomStep`: the head's step. The instruction-level
  correspondence is `AtomSim`'s and `AtomHitSim`'s. A read-modify-write's
  operand is converted to the object's type first (a `set`), which is no
  C step: the operands are caught up (`armwOldArm`, `armwNewArm`), or,
  where the conversion has no step (the operand has no `.int` form), C's
  operation has none either (`Step.atomicUB`). An operate-then-fetch
  read-modify-write's new value is computed after its `armw` by `set`s
  (`MRAt.valSets`, `head_valSets`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend
variable {bf : Bool}

/-! ### C's atomic transitions after redex steps -/

section
variable {L : C.Linked} {a : C.Act} {E : C.EnvSpec}

/-- **An atomic operation reached by redex steps**, with no volatile
hit: C makes it (`Step.atomic`), its result filled in up to `SeqEq`
(`PlugRet`), unless a state on the way, or the one with the operation,
has conflicting accesses. -/
theorem rstar_atomic {x r r' : C.RExpr} {K : C.RExpr → C.RExpr} (hK : IsCtx K) {m m₁ m' : C.Mem} {acc : C.AtomicAcc}
    {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame} {log : List C.Event}
    (h : RStar L a x m (K r) m₁) (hnv : ¬ C.AtomicVolRedex r) (hs : C.AtomicStep ⟨L, a⟩ r m₁ acc r' m')
    (hnh : ¬ acc.VolHit m₁) (hrmw : (K r).rmwOpen = false) :
    (∃ e', SeqEq (K r') e' ∧ Plus (C.openLTS L E) (.expr x c k a stk m, log) [] (.expr e' c k a stk m', log)) ∨
      SilentBad (C.openLTS L E) (.expr x c k a stk m, log) := by
  obtain ⟨e', hp, hse⟩ := (hK r r').plugRetEq
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · by_cases hc : C.ExprConflict (K r)
    · exact .inr (silentBad_of_star h (silentBad_of_conflict hc))
    · have hst : (C.openLTS L E).step (.expr (K r) c k a stk m₁, log) none (.expr e' c k a stk m', log) :=
        ⟨C.Step.atomic hc hp hnv hs hrmw hnh, by simp⟩
      exact .inl ⟨e', hse, by simpa using Star.trans_plus h (Plus.step hst (.refl _))⟩
  · exact .inr h

/-- **A volatile atomic access reached by redex steps** (a hit): C makes
it with its event (`Step.atomicVol`), unless a state on the way has
conflicting accesses. -/
theorem rstar_atomicVol {x r r' : C.RExpr} {K : C.RExpr → C.RExpr} (hK : IsCtx K) {m m₁ m' : C.Mem} {ev : C.Event}
    {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame} {log : List C.Event}
    (h : RStar L a x m (K r) m₁) (hs : C.AtomicVolStep L a r m₁ ev r' m') (hrmw : (K r).rmwOpen = false) :
    (∃ e', SeqEq (K r') e' ∧
      Plus (C.openLTS L E) (.expr x c k a stk m, log) [ev] (.expr e' c k a (C.recordEv stk ev) m', log ++ [ev])) ∨
      SilentBad (C.openLTS L E) (.expr x c k a stk m, log) := by
  obtain ⟨e', hp, hse⟩ := (hK r r').plugRetEq
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · by_cases hc : C.ExprConflict (K r)
    · exact .inr (silentBad_of_star h (silentBad_of_conflict hc))
    · have hst : (C.openLTS L E).step (.expr (K r) c k a stk m₁, log) (some ev)
          (.expr e' c k a (C.recordEv stk ev) m', log ++ [ev]) := ⟨C.Step.atomicVol hc hp hs hrmw, by simp⟩
      exact .inl ⟨e', hse, by simpa using Star.trans_plus h (Plus.step hst (.refl _))⟩
  · exact .inr h

/-- **An atomic operation with no outcome reached by redex steps**: C
silently goes wrong (`Step.atomicUB`). The witness `hno` (`AtomNoStep`:
once more addresses are revealed, the operation has no step) is the
caller's. -/
theorem rstar_atomicUB {x r : C.RExpr} {K : C.RExpr → C.RExpr} (hK : IsCtx K) {m m₁ : C.Mem}
    {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame} {log : List C.Event}
    (h : RStar L a x m (K r) m₁) (hred : C.AtomicRedex L.target (L.enums a.unit) r) (hnv : ¬ C.AtomicVolRedex r)
    (hno : AtomNoStep L a r m₁) (hrmw : (K r).rmwOpen = false) :
    SilentBad (C.openLTS L E) (.expr x c k a stk m, log) := by
  obtain ⟨m₂, hmore, hno⟩ := hno
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · exact ⟨(.wrong, log), h.trans (Star.single (l := none) ⟨C.Step.atomicUB (hK r r) hred hnv hmore hno hrmw, by simp⟩),
      .inl trivial⟩
  · exact h

/-- **An atomic hit with no event reached by redex steps**: C silently
goes wrong (`Step.atomicHitUB`). The witness (`HitUBAt`: once more
addresses are revealed, an outcome hits a volatile bit and has no
`HitEv`) is the caller's. -/
theorem rstar_atomicHitUB {x r : C.RExpr} {K : C.RExpr → C.RExpr} (hK : IsCtx K) {m m₁ : C.Mem}
    {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame} {log : List C.Event}
    (h : RStar L a x m (K r) m₁) (hred : C.AtomicRedex L.target (L.enums a.unit) r) (hnv : ¬ C.AtomicVolRedex r)
    (hno : HitUBAt L a r m₁) (hrmw : (K r).rmwOpen = false) :
    SilentBad (C.openLTS L E) (.expr x c k a stk m, log) := by
  obtain ⟨m₂, acc, r', m', hmore, hs, hvh, hno⟩ := hno
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · exact ⟨(.wrong, log), h.trans (Star.single (l := none)
      ⟨C.Step.atomicHitUB (hK r r) hred hnv hmore hs hvh hno hrmw, by simp⟩), .inl trivial⟩
  · exact h

/-- **An atomic operation that may be undefined reached by redex steps**
(`AtomicUBSome`): C silently goes wrong (`Step.atomicUBSome`). -/
theorem rstar_atomicUBSome {x r : C.RExpr} {K : C.RExpr → C.RExpr} (hK : IsCtx K) {m m₁ : C.Mem}
    {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame} {log : List C.Event}
    (h : RStar L a x m (K r) m₁) (hu : C.AtomicUBSome ⟨L, a⟩ r m₁) (hrmw : (K r).rmwOpen = false) :
    SilentBad (C.openLTS L E) (.expr x c k a stk m, log) := by
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · exact ⟨(.wrong, log), h.trans (Star.single (l := none) ⟨C.Step.atomicUBSome (hK r r) hu hrmw, by simp⟩),
      .inl trivial⟩
  · exact h

end

/-! ### The target's step at an atomic instruction -/

theorem isVol_of_isAtomic {i : Instr} (h : i.isAtomic = true) : Cfg.isVol i = false := by
  cases i <;> simp_all [Instr.isAtomic, Cfg.isVol]

theorem isCall_of_isAtomic {i : Instr} (h : i.isAtomic = true) : Cfg.isCall i = false := by
  cases i <;> simp_all [Instr.isAtomic, Cfg.isCall]

/-- **The target's step at an atomic instruction**: an ordinary step
(`InstrStep`, whose access hits no volatile bit), a hit with its event
(`Lc.Step.atomVol`), or neither, and the target goes wrong
(`Lc.Step.instrUB`). -/
theorem lcStep_atom {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {i K a' stk' mL l t'}
    (ha : i.isAtomic = true) (hst : Lc.Step us E log (.stmt (.instr i) K a' stk' mL) l t') :
    (∃ ρ' mL', InstrStep (a'.ctx us) a'.temps i mL ρ' mL' ∧ l = none ∧
        t' = .stmt .skip K { a' with temps := ρ' } stk' mL') ∨
      (∃ ev ρ' mL', AtomVolInstrStep (a'.ctx us) a'.temps i mL ev ρ' mL' ∧ l = some ev ∧
        t' = .stmt .skip K { a' with temps := ρ' } (Lc.recordEv stk' ev) mL') ∨
      ((¬ ∃ ρ' mL', InstrStep (a'.ctx us) a'.temps i mL ρ' mL') ∧
        (¬ ∃ ev ρ' mL', AtomVolInstrStep (a'.ctx us) a'.temps i mL ev ρ' mL') ∧ l = none ∧ t' = .wrong) := by
  have hv := isVol_of_isAtomic ha
  have hc := isCall_of_isAtomic ha
  cases hst with
  | instr h => exact .inl ⟨_, _, h, rfl, rfl⟩
  | instrUB _ _ h₁ h₂ => exact .inr (.inr ⟨h₁, h₂, rfl, rfl⟩)
  | vaArgPlacedUB hva => exfalso; cases i <;> simp_all [Instr.isVaArg, Instr.isAtomic]
  | call h => cases h <;> simp [Cfg.isCall] at hc
  | callUB h => rw [hc] at h; cases h
  | vol h => have := h.isVol; rw [hv] at this; cases this
  | volUB h => rw [hv] at h; cases h
  | atomVol h => exact .inr (.inl ⟨_, _, _, h, rfl, rfl⟩)

/-- **The target's step at a `set`** (the conversion before a
read-modify-write's `armw`): an ordinary step, or none and the target
goes wrong. -/
theorem lcStep_set {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {K a' stk' mL l t'} {t : Sty}
    {x : Temp t} {e : Expr t} (hst : Lc.Step us E log (.stmt (.instr (.set x e)) K a' stk' mL) l t') :
    l = none ∧ ((∃ ρ' mL', InstrStep (a'.ctx us) a'.temps (.set x e) mL ρ' mL' ∧
        t' = .stmt .skip K { a' with temps := ρ' } stk' mL') ∨
      ((¬ ∃ ρ' mL', InstrStep (a'.ctx us) a'.temps (.set x e) mL ρ' mL') ∧ t' = .wrong)) := by
  cases hst with
  | instr h => exact ⟨rfl, .inl ⟨_, _, h, rfl⟩⟩
  | instrUB _ _ h₁ _ => exact ⟨rfl, .inr ⟨h₁, rfl⟩⟩
  | vaArgPlacedUB hva => simp [Instr.isVaArg] at hva
  | call h => cases h
  | callUB h => cases h
  | vol h => cases h
  | volUB h => cases h
  | atomVol h => cases h

/-- A value read at an atomic object's lowered type (`LoadAt`, an
integer or pointer type) has the shape of the type. -/
theorem loadAt_tyOK {lk : LoadKind} {m m' : C.Mem} {t : Sty} {al : Nat} {q : C.Ptr} {b off : Nat} {v : C.Val}
    (ht : t = .ptr ∨ ∃ w s, t = .int w s) (h : LoadAt lk m (Cfg.chunkOf t) al q b off m' v) : TyOK t v := by
  cases lk with
  | char => exact loadV_tyOK h
  | entry => exact loadV_tyOK h
  | plain => exact load_tyOK h
  | fnPtr =>
    rcases ht with rfl | ⟨w, s, rfl⟩
    · exact loadV_fn_tyOK h
    · exact load_tyOK h


/-! ### Helpers -/

section

/-- **An atomic access that hits, with other external definitions**, with
the same event. -/
theorem _root_.VerifiedCC.IR.AtomVolInstrStep.ext {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : C.Mem}
    {ev : C.Event} (d) (h : AtomVolInstrStep G ρ i m ev ρ' m') :
    AtomVolInstrStep G ρ i (m.withExt d) ev ρ' (m'.withExt d) := by
  cases h with
  | load h0 h1 h2 h3 h4 => exact .load h0 (h1.ext d) h2 (h3.ext d) (h4.ext d)
  | store h0 h1 h2 h3 h4 h5 => exact .store h0 h1 (h2.ext d) h3 (h4.ext d) (h5.ext d)
  | rmw h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .rmw h0 h1 (h2.ext d) h3 (h4.ext d) h5 (h6.ext d) (h7.ext d) (h8.ext d)

/-- The lowered memory's atomic access that hits, from the C memory equal
to it but for `extCalls`, with the same event. -/
theorem _root_.VerifiedCC.IR.AtomVolInstrStep.memEq {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {mC mL mL' : C.Mem}
    {ev : C.Event} (hm : MemEq mC mL) (h : AtomVolInstrStep G ρ i mL ev ρ' mL') :
    AtomVolInstrStep G ρ i mC ev ρ' (mL'.withExt mC.extCalls) ∧ MemEq (mL'.withExt mC.extCalls) mL' := by
  refine ⟨?_, MemEq.of_withExt _ _ _⟩
  have := h.ext mC.extCalls
  rwa [← hm.eq_withExt] at this

theorem atomVolStuck_memEq {G : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {mC mL : C.Mem} (hm : MemEq mC mL)
    (h : ¬ ∃ ev ρ' m', AtomVolInstrStep G ρ i mL ev ρ' m') : ¬ ∃ ev ρ' m', AtomVolInstrStep G ρ i mC ev ρ' m' := by
  rintro ⟨ev, ρ', m', hs⟩
  have := hs.ext mL.extCalls
  rw [hm] at this
  exact h ⟨_, _, _, this⟩

/-- An atomic head of `GR` with its operands evaluated is an
`AtomicRedex`. -/
theorem gr_atomRedex {L : C.Linked} {a : C.Act} {n ty kids kids'} (hg : GRAt L a bf (.op n ty kids))
    (hat : AtomHead (.op n ty kids)) (hall : ∀ k ∈ kids', k.done.isSome) :
    C.AtomicRedex L.target (L.enums a.unit) (.op n ty kids') := by
  cases hg with
  | op hn _ _ _ _ hak =>
    have ha : AtomOK L.target (L.enums a.unit) n := by
      rcases hn with hn | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, rfl⟩ | hn | hn | hn
      all_goals first | exact hn | (simp [AtomHead] at hat; done) | (cases n <;> simp_all [AtomHead, C.NodeInSlice, AggOK, VolOK])
    exact ⟨hall, ha.nodeIn⟩
  | bfd => simp [AtomHead] at hat

/-- The typing of an integer read-modify-write: integer conversions, and
a computation type other than `_Bool`. -/
theorem srcT_atomRMW {Y : Typed.Ctx} {F : Progress.Flags} {op k ct tc fc obj val old o ty c lc}
    (h : SrcTAt Y F (.mk (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty c lc) bf) :
    IntConv tc ∧ IntConv fc ∧ ct.ty ≠ .int .bool := by
  obtain ⟨fl, vo, va, am, mem⟩ := F
  rcases h.nbf rfl with h | h | h | h
  · have h' : Typed.node' Y ty (.atomicRMW (.arith op k ct tc fc false) obj val old o) fl va vo am bf = true := by
      cases fl
      · simpa [Typed.expr] using h
      · simp only [Typed.expr] at h
        split at h
        · simp [Typed.nodeF] at h
        · exact h
    clear h
    cases bf <;> cases am <;> simp only [Typed.node', Bool.and_eq_true, reduceCtorEq] at h'
    all_goals
      simp only [and_assoc, Bool.not_eq_true'] at h'
      obtain ⟨-, -, -, -, -, -, hci, hcb, hce, -, -, hconv, -⟩ := h'
      have hce' : ∀ e, ct.ty ≠ .enum e := fun e he => by simp [he] at hce
      obtain ⟨kc, -, hct, hkb, -⟩ := qIsIntTy_int hci hcb hce'
      refine ⟨?_, ?_, by rw [hct]; intro he; cases he; exact hkb rfl⟩ <;>
        unfold IntConv <;> revert hconv <;> cases tc <;> cases fc <;> decide
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h

/-- A store's result matches the lowered result `storeRes`. -/
theorem valR_storeRes {G : Cfg.Ctx} {ρ : Cfg.Temps} {ty : QualType} {t : Sty} {v : Expr t} {x : C.Val}
    (h : ValR G ρ x (some ⟨t, v⟩)) : ValR G ρ (C.storeResult ty.ty x) (storeRes ty ⟨t, v⟩) := by
  cases hty : ty.ty <;> simp only [storeRes, C.storeResult, hty] <;> first | exact Or.inl rfl | exact h


/-- The value an atomic load leaves in its temporary has the shape of
its type. -/
theorem aloadI_tyOK {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {t : Sty} {x : Temp t} {pa : Expr .ptr} {al : Nat} {o : MemOrder}
    {lk : LoadKind} {m m' : C.Mem} {v : C.Val} (ht : t = .ptr ∨ ∃ w s, t = .int w s)
    (h : InstrStep G ρ (.aload x pa al o lk) m ρ' m') (hρ : ρ' = ρ.set ⟨_, x⟩ v) : TyOK t v := by
  cases h with
  | aload _ hl _ =>
    have := congrArg (fun ρ => ρ ⟨t, x⟩) hρ
    simp [Cfg.Temps.set] at this; subst this; exact loadAt_tyOK ht hl

theorem aloadV_tyOK {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {t : Sty} {x : Temp t} {pa : Expr .ptr} {al : Nat} {o : MemOrder}
    {lk : LoadKind} {m m' : C.Mem} {ev : C.Event} {v : C.Val} (ht : t = .ptr ∨ ∃ w s, t = .int w s)
    (h : AtomVolInstrStep G ρ (.aload x pa al o lk) m ev ρ' m') (hρ : ρ' = ρ.set ⟨_, x⟩ v) : TyOK t v := by
  cases h with
  | load _ hl =>
    have := congrArg (fun ρ => ρ ⟨t, x⟩) hρ
    simp [Cfg.Temps.set] at this; subst this; exact loadAt_tyOK ht hl

theorem axchg_tyOK {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {t : Sty} {x : Temp t} {pa : Expr .ptr} {e : Expr t} {al : Nat}
    {o : MemOrder} {lk : LoadKind} {m m' : C.Mem} {v : C.Val} (ht : t = .ptr ∨ ∃ w s, t = .int w s)
    (h : InstrStep G ρ (.armw .xchg x pa e al o lk) m ρ' m') (hρ : ρ' = ρ.set ⟨_, x⟩ v) : TyOK t v := by
  cases h with
  | armw _ _ hl =>
    have := congrArg (fun ρ => ρ ⟨t, x⟩) hρ
    simp [Cfg.Temps.set] at this; subst this; exact loadAt_tyOK ht hl

theorem axchgV_tyOK {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {t : Sty} {x : Temp t} {pa : Expr .ptr} {e : Expr t} {al : Nat}
    {o : MemOrder} {lk : LoadKind} {m m' : C.Mem} {ev : C.Event} {v : C.Val} (ht : t = .ptr ∨ ∃ w s, t = .int w s)
    (h : AtomVolInstrStep G ρ (.armw .xchg x pa e al o lk) m ev ρ' m') (hρ : ρ' = ρ.set ⟨_, x⟩ v) : TyOK t v := by
  cases h with
  | rmw _ _ hl =>
    have := congrArg (fun ρ => ρ ⟨t, x⟩) hρ
    simp [Cfg.Temps.set] at this; subst this; exact loadAt_tyOK ht hl

/-- The integer an integer read-modify-write leaves fits its type. -/
theorem armw_fits {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {w : Bits} {s : Bool} {op : ARmwOp} {x : Temp (.int w s)}
    {pa : Expr .ptr} {e : Expr (.int w s)} {al : Nat} {o : MemOrder} {lk : LoadKind} {m m' : C.Mem} {xi : Int}
    (h : InstrStep G ρ (.armw op x pa e al o lk) m ρ' m') (hρ : ρ' = ρ.set ⟨_, x⟩ (.int xi)) :
    TyOK (.int w s) (.int xi) := by
  cases h with
  | armw _ _ hl =>
    have := congrArg (fun ρ => ρ ⟨.int w s, x⟩) hρ
    simp [Cfg.Temps.set] at this; subst this; exact loadAt_tyOK (.inr ⟨_, _, rfl⟩) hl

theorem armwV_fits {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {w : Bits} {s : Bool} {op : ARmwOp} {x : Temp (.int w s)}
    {pa : Expr .ptr} {e : Expr (.int w s)} {al : Nat} {o : MemOrder} {lk : LoadKind} {m m' : C.Mem} {ev : C.Event}
    {xi : Int} (h : AtomVolInstrStep G ρ (.armw op x pa e al o lk) m ev ρ' m') (hρ : ρ' = ρ.set ⟨_, x⟩ (.int xi)) :
    TyOK (.int w s) (.int xi) := by
  cases h with
  | rmw _ _ hl =>
    have := congrArg (fun ρ => ρ ⟨.int w s, x⟩) hρ
    simp [Cfg.Temps.set] at this; subst this; exact loadAt_tyOK (.inr ⟨_, _, rfl⟩) hl

/-- **The new value's `set`s** (`armwNew_sets`), as `SetsTo`: from the
old value `xi` in `n₂ + 1`, they compute the new value in `n₂ + 4`. -/
theorem armwNew_setsTo {G : Cfg.Ctx} {ρ₁ : Cfg.Temps} {n₂ : Nat} {w wc wv : Bits} {s sc sv : Bool}
    {op : ArithOp} {ev : Expr (.int wv sv)} {er : Expr (.int wc sc)} {xi yb zc : Int}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩)
    (hx : (Expr.temp (⟨n₂ + 1⟩ : Temp (.int w s))).eval G ρ₁ = some (.int xi))
    (hy : ev.eval G (ρ₁.set ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))) = some (.int yb))
    (hz : C.intArith op sc wc.n (convTo wc sc xi) yb = some zc) :
    SetsTo G ρ₁
      [.instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er),
        .instr (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc)))))]
      (.int w s) (n₂ + 4) (.int (convTo w s zc)) := by
  refine .cons (u := .int (convTo wc sc xi)) ?_ (.cons (u := .int zc) ?_ (.last ?_))
  · simp only [Expr.eval] at hx ⊢; simp [hx, IR.asInt]
  · obtain ⟨w', s', h₁, -, h₃⟩ := arithR_eval har eval_temp_set hy
    cases h₁
    rw [h₃, hz]; rfl
  · simp [Expr.eval, Cfg.Temps.set, IR.asInt]

end

/-! ### The head's step -/

section
variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- A silent step of an atomic head, matched. -/
theorem atom_reach {i S K a' stk' m' e c k a stk m P X n code r n' tail ρ' mL' e' mC'}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hnc : NotCall S) {iv : Instr} (hSi : S = .instr iv)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') none (.stmt .skip K { a' with temps := ρ' } stk' mL'))
    (hK₁ : (cfg .skip K).1 = code ++ tail)
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg .skip K).2)
    (hme : MRAt X.E (a'.ctx us) ρ' mC' fl e' n code r n') (hmem' : MemEq mC' mL')
    (hC : Plus (C.openLTS (srcL ps) E) (.expr e c k a stk m, log) [] (.expr e' c k a stk mC', log) ∨
      (Star (C.openLTS (srcL ps) E) (.expr e c k a stk m, log) [] (.expr e' c k a stk mC', log) ∧ meas .skip K < i)) :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' none (.stmt .skip K { a' with temps := ρ' } stk' mL') :=
  by
  subst hSi
  refine .inl (.inr ⟨meas .skip K, _, hC, .inl ?_⟩)
  exact .expr (hx.stepActNC hnc hst) hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, hK₁, hf⟩, hmem'⟩)
    (Nat.le_refl _) hx.stk hx.dst hx.retRes

/-- A step of an atomic head with an event, matched. -/
theorem atom_reachVol {i S K a' stk' m' e c k a stk m P X n code r n' tail ρ' mL' e' mC' ev}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hnc : NotCall S) {iv : Instr} (hSi : S = .instr iv)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') (some ev)
      (.stmt .skip K { a' with temps := ρ' } (Lc.recordEv stk' ev) mL'))
    (hK₁ : (cfg .skip K).1 = code ++ tail)
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg .skip K).2)
    (hme : MRAt X.E (a'.ctx us) ρ' mC' fl e' n code r n') (hmem' : MemEq mC' mL')
    (hC : Plus (C.openLTS (srcL ps) E) (.expr e c k a stk m, log) [ev]
      (.expr e' c k a (C.recordEv stk ev) mC', log ++ [ev])) :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' (some ev)
      (.stmt .skip K { a' with temps := ρ' } (Lc.recordEv stk' ev) mL') :=
  by
  subst hSi
  refine .inl (.inr ⟨meas .skip K, _, .inl hC, .inl ?_⟩)
  exact .expr (hx.stepActNC hnc hst) hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, hK₁, hf⟩, hmem'⟩)
    (Nat.le_refl _) (hx.stk.recordEv _) (hx.dst.recordEv _) hx.retRes

end


section
variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- **The step of an atomic head** (`AtomHead`): the target's step at
the head's own code is matched by C's atomic transition, silent or with
the event of a volatile hit, or C goes wrong silently (its operation
undefined, in the catch-up, or on conflicting accesses). Before a
read-modify-write's `armw`, the conversion of its operand (a `set`) is a
stutter: C catches its operands up (`armwOldArm`, `armwNewArm`), or, if
the conversion has no step (an operand that is no integer), C's
operation has none (`Step.atomicUB`). -/
theorem exprCode_atomStep {am mem : Bool} {vo : Bool}
    {i S K a' stk' m' e c k a stk m l t' P X n r n' tail Kx h n₀ c₀ r₀ n₀' tail₀}
    (hAt : AtomR X.E (a'.ctx us) (srcL ps) a)
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m) bf)
    (hnc : NotCall S) (hns : NoStutter S K) (hcode : (cfg S K).1 = c₀ ++ tail₀ ++ tail)
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2)
    (hK : IsCtx Kx) (hrs : RStar (srcL ps) a e m (Kx h) m)
    (ho : OwnAt X.E (a'.ctx us) a'.temps m fl h n₀ c₀ r₀ n₀') (hat : AtomHead h)
    (hgh : GRAt (srcL ps) a bf h) (hth : TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ h bf)
    (hmc : MCtxAt X.E (a'.ctx us) a'.temps fl Kx n₀ r₀ n₀'
      (fun ρ' m' e c => MRPAt X.E (a'.ctx us) fl n r n' ρ' m' e (c ++ tail₀)))
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t' := by
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hx.ctx]; rfl
  have hmi : C.MInv m := hinv.sinv.1.1
  have hTL : X.E.T = (srcL ps).target := hAt.T.trans hAt.LT.symm
  have hpos := hinv.pos m rfl
  have hrm : ∀ {k' c'}, MRAt X.E (a'.ctx us) a'.temps m fl k' n₀ c' r₀ n₀' → (Kx k').rmwOpen = false :=
    fun hk => (MRAt.good (hmc _ _ _ _ hk (AgreeBelow.refl _))).1.1.2
  cases ho with
  | @aload _ obj o ty k₁ _ pa n₁ t al lk hl hA hord =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have bl := MLAt.bounds hl
    have hA₀ := hA
    rw [hTL, ← hAt.enums] at hA
    obtain ⟨hvol, -, hts, -⟩ := atomAcc_spec hA
    rcases MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨q, fp, hsk, hpq⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_one _ _)).ctx hK).pre hrs).bad)
    have hrs₁ := hrs.trans ((hsk.ctx (isCtx_one _ _)).ctx hK)
    have hrmw := hrm (MRAt.aload (ty := ty) (MLAt.loc (fp := fp) hpq bl.2.2 bl.1) hA₀ hord)
    have hred : C.AtomicRedex (srcL ps).target ((srcL ps).enums a.unit)
        (.op (.atomicLoad obj o false) ty [.loc q fp]) := gr_atomRedex hgh trivial (by simp [C.RExpr.done])
    have hnv : ¬ C.AtomicVolRedex (.op (.atomicLoad obj o false) ty [.loc q fp]) := by
      simp [C.AtomicVolRedex, hvol]
    rcases lcStep_atom rfl hst with ⟨ρ', mL', hi, rfl, rfl⟩ | ⟨ev, ρ', mL', hi, rfl, rfl⟩ | ⟨hno, hna, rfl, rfl⟩
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨v, rfl, hs⟩ := aload_sim (L := srcL ps) (a := a) (fp := fp) (ty := ty) hA hord hmi hpos hpq hi'
      rcases hs with ⟨acc, hs, hnh⟩ | hno
      · have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨t, ⟨n₁⟩⟩ v) (mL'.withExt m.extCalls) fl (.val v fp.settleCall)
            n₀ [] (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1) := .val (valR_set (aloadI_tyOK hts hi' rfl)) (rb_temp (by omega)) (by omega)
        rcases rstar_atomic (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hnv hs hnh hrmw with
          ⟨e', hse, hp⟩ | hb
        · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf ((hmc _ _ _ [] hval (agree_set bl.1 v)).seqEq hse)
            hmem' (.inl hp)
        · exact .inl (.inl hb)
      · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv hno hrmw))
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨v, rfl, hs⟩ := aload_hit_sim (L := srcL ps) (a := a) (fp := fp) (ty := ty) hA hord hmi hpos hpq hi'
      rcases hs with hs | hub | hno
      · have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨t, ⟨n₁⟩⟩ v) (mL'.withExt m.extCalls) fl (.val v fp.settleCall)
            n₀ [] (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1) := .val (valR_set (aloadV_tyOK hts hi' rfl)) (rb_temp (by omega)) (by omega)
        rcases rstar_atomicVol (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hs hrmw with
          ⟨e', hse, hp⟩ | hb
        · exact atom_reachVol hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ [] hval (agree_set bl.1 v)).seqEq hse) hmem' hp
        · exact .inl (.inl hb)
      · exact .inl (.inl (rstar_atomicHitUB hK hrs₁ hred hnv hub hrmw))
      · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv hno hrmw))
    · rcases aload_stuck (L := srcL ps) (a := a) (fp := fp) (ty := ty) hA hpq (instrStuck_memEq hx.mem hno)
        (atomVolStuck_memEq hx.mem hna) with hub | hno
      · exact .inl (.inl (rstar_atomicHitUB hK hrs₁ hred hnv hub hrmw))
      · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv hno hrmw))
  | @afence _ o ty _ =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have hrmw := hrm (MRAt.afence (o := o) (ty := ty))
    rcases lcStep_atom rfl hst with ⟨ρ', mL', hi, rfl, rfl⟩ | ⟨ev, ρ', mL', hi, rfl, rfl⟩ | ⟨hno, hna, rfl, rfl⟩
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨rfl, hm', acc, hs⟩ := afence_sim (L := srcL ps) (a := a) (ty := ty) hi'
      rw [hm'] at hmem'
      have hnh : ¬ acc.VolHit m := by cases hs; simp [C.AtomicAcc.VolHit]
      have hval : MRAt X.E (a'.ctx us) a'.temps m fl (.val .void []) n₀ [] none n₀ := .val (.inl rfl) .none (Nat.le_refl _)
      rcases rstar_atomic (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs (by simp [C.AtomicVolRedex]) hs hnh
          hrmw with ⟨e', hse, hp⟩ | hb
      · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf ((hmc _ _ _ [] hval (AgreeBelow.refl _)).seqEq hse)
          hmem' (.inl hp)
      · exact .inl (.inl hb)
    · exact absurd hi (by intro h; cases h)
    · exact absurd ⟨_, _, .afence⟩ hno
  | @asfence _ o ty _ =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have hrmw := hrm (MRAt.asfence (o := o) (ty := ty))
    rcases lcStep_atom rfl hst with ⟨ρ', mL', hi, rfl, rfl⟩ | ⟨ev, ρ', mL', hi, rfl, rfl⟩ | ⟨hno, hna, rfl, rfl⟩
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨rfl, hm', acc, hs⟩ := asfence_sim (L := srcL ps) (a := a) (ty := ty) hi'
      rw [hm'] at hmem'
      have hnh : ¬ acc.VolHit m := by cases hs; simp [C.AtomicAcc.VolHit]
      have hval : MRAt X.E (a'.ctx us) a'.temps m fl (.val .void []) n₀ [] none n₀ := .val (.inl rfl) .none (Nat.le_refl _)
      rcases rstar_atomic (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs (by simp [C.AtomicVolRedex]) hs hnh
          hrmw with ⟨e', hse, hp⟩ | hb
      · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf ((hmc _ _ _ [] hval (AgreeBelow.refl _)).seqEq hse)
          hmem' (.inl hp)
      · exact .inl (.inl hb)
    · exact absurd hi (by intro h; cases h)
    · exact absurd ⟨_, _, .asfence⟩ hno
  | @astore _ obj val o ty kl kr _ pa n₁ t al lk v n₂ hl hA hord hr =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hA₀ := hA
    rw [hTL, ← hAt.enums] at hA
    obtain ⟨hvol, -, hts, -⟩ := atomAcc_spec hA
    rcases MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨q, f₁, hskl, hpq⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_left _ _ _)).ctx hK).pre hrs).bad)
    have hrsl := hrs.trans ((hskl.ctx (isCtx_two_left _ _ _)).ctx hK)
    rcases MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨v₀, f₂, hskr, hvr⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_right _ _ _)).ctx hK).pre hrsl).bad)
    have hrs₁ := hrsl.trans ((hskr.ctx (isCtx_two_right _ _ (.loc q f₁))).ctx hK)
    have hrmw := hrm (MRAt.astore (ty := ty) (val := val) (MLAt.loc (fp := f₁) hpq bl.2.2 bl.1) hA₀ hord
      (MRAt.val (fp := f₂) hvr br.2.2 br.1) (.inl rfl))
    have hred : C.AtomicRedex (srcL ps).target ((srcL ps).enums a.unit)
        (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v₀ f₂]) :=
      gr_atomRedex hgh trivial (by simp [C.RExpr.done])
    have hnv : ¬ C.AtomicVolRedex (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v₀ f₂]) := by
      simp [C.AtomicVolRedex, hvol]
    by_cases hncf : C.NoConflict [f₁, f₂]
    rotate_left
    · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv ⟨m, .refl, fun ⟨_, _, _, hs⟩ => by
        cases hs; contradiction⟩ hrmw))
    have hrb : RB n₀' (storeRes ty ⟨t, v⟩) := by
      unfold storeRes; split
      · exact .none
      · exact br.2.2
    rcases lcStep_atom rfl hst with ⟨ρ', mL', hi, rfl, rfl⟩ | ⟨ev, ρ', mL', hi, rfl, rfl⟩ | ⟨hno, hna, rfl, rfl⟩
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨rfl, acc, hs, hnh⟩ := astore_sim (L := srcL ps) (a := a) (val := val) (ty := ty) hA hord hncf hpq hvr.1 hi'
      have hval : MRAt X.E (a'.ctx us) a'.temps (mL'.withExt m.extCalls) fl
          (.val (C.storeResult ty.ty v₀) (f₁ ++ f₂).settleCall) n₀ [] (storeRes ty ⟨t, v⟩) n₀' :=
        .val (valR_storeRes hvr) hrb (by omega)
      rcases rstar_atomic (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hnv hs hnh hrmw with
        ⟨e', hse, hp⟩ | hb
      · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
          ((hmc _ _ _ [] hval (AgreeBelow.refl _)).seqEq hse) hmem' (.inl hp)
      · exact .inl (.inl hb)
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨rfl, hs⟩ := astore_hit_sim (L := srcL ps) (a := a) (val := val) (ty := ty) hA hord hncf hpq hvr.1 hi'
      rcases hs with hs | hub
      · have hval : MRAt X.E (a'.ctx us) a'.temps (mL'.withExt m.extCalls) fl
            (.val (C.storeResult ty.ty v₀) (f₁ ++ f₂).settleCall) n₀ [] (storeRes ty ⟨t, v⟩) n₀' :=
          .val (valR_storeRes hvr) hrb (by omega)
        rcases rstar_atomicVol (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hs hrmw with
          ⟨e', hse, hp⟩ | hb
        · exact atom_reachVol hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ [] hval (AgreeBelow.refl _)).seqEq hse) hmem' hp
        · exact .inl (.inl hb)
      · exact .inl (.inl (rstar_atomicHitUB hK hrs₁ hred hnv hub hrmw))
    · rcases astore_stuck (L := srcL ps) (a := a) (val := val) (ty := ty) (f₁ := f₁) (f₂ := f₂) hA hpq hvr.1
        (instrStuck_memEq hx.mem hno) (atomVolStuck_memEq hx.mem hna) with hub | hno
      · exact .inl (.inl (rstar_atomicHitUB hK hrs₁ hred hnv hub hrmw))
      · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv hno hrmw))
  | @axchg _ obj val o ty kl kr _ pa n₁ t al lk v n₂ hl hA hr =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hA₀ := hA
    rw [hTL, ← hAt.enums] at hA
    obtain ⟨hvol, -, hts, -⟩ := atomAcc_spec hA
    rcases MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨q, f₁, hskl, hpq⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_left _ _ _)).ctx hK).pre hrs).bad)
    have hrsl := hrs.trans ((hskl.ctx (isCtx_two_left _ _ _)).ctx hK)
    rcases MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨v₀, f₂, hskr, hvr⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_right _ _ _)).ctx hK).pre hrsl).bad)
    have hrs₁ := hrsl.trans ((hskr.ctx (isCtx_two_right _ _ (.loc q f₁))).ctx hK)
    have hrmw := hrm (MRAt.axchg (ty := ty) (val := val) (o := o) (MLAt.loc (fp := f₁) hpq bl.2.2 bl.1) hA₀
      (MRAt.val (fp := f₂) hvr br.2.2 br.1) (.inl rfl))
    have hred : C.AtomicRedex (srcL ps).target ((srcL ps).enums a.unit)
        (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v₀ f₂]) :=
      gr_atomRedex hgh trivial (by simp [C.RExpr.done])
    have hnv : ¬ C.AtomicVolRedex (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v₀ f₂]) := by
      simp [C.AtomicVolRedex, hvol]
    by_cases hncf : C.NoConflict [f₁, f₂]
    rotate_left
    · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv ⟨m, .refl, fun ⟨_, _, _, hs⟩ => by
        cases hs; contradiction⟩ hrmw))
    rcases lcStep_atom rfl hst with ⟨ρ', mL', hi, rfl, rfl⟩ | ⟨ev, ρ', mL', hi, rfl, rfl⟩ | ⟨hno, hna, rfl, rfl⟩
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨x₀, rfl, hs⟩ := axchg_sim (L := srcL ps) (a := a) (val := val) (ty := ty) (f₁ := f₁) (f₂ := f₂)
        hA hncf hmi hpos hpq hvr.1 hi'
      rcases hs with ⟨acc, hs, hnh⟩ | hno
      · have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨t, ⟨n₂⟩⟩ x₀) (mL'.withExt m.extCalls) fl
            (.val x₀ (f₁ ++ f₂).settleCall) n₀ [] (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1) :=
          .val (valR_set (axchg_tyOK hts hi' rfl)) (rb_temp (by omega)) (by omega)
        rcases rstar_atomic (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hnv hs hnh hrmw with
          ⟨e', hse, hp⟩ | hb
        · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ [] hval (agree_set (by omega) x₀)).seqEq hse) hmem' (.inl hp)
        · exact .inl (.inl hb)
      · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv hno hrmw))
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨x₀, rfl, hs⟩ := axchg_hit_sim (L := srcL ps) (a := a) (val := val) (ty := ty) (f₁ := f₁) (f₂ := f₂)
        hA hncf hmi hpos hpq hvr.1 hi'
      rcases hs with hs | hub | hno
      · have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨t, ⟨n₂⟩⟩ x₀) (mL'.withExt m.extCalls) fl
            (.val x₀ (f₁ ++ f₂).settleCall) n₀ [] (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1) :=
          .val (valR_set (axchgV_tyOK hts hi' rfl)) (rb_temp (by omega)) (by omega)
        rcases rstar_atomicVol (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs₁ hs hrmw with
          ⟨e', hse, hp⟩ | hb
        · exact atom_reachVol hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ [] hval (agree_set (by omega) x₀)).seqEq hse) hmem' hp
        · exact .inl (.inl hb)
      · exact .inl (.inl (rstar_atomicHitUB hK hrs₁ hred hnv hub hrmw))
      · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv hno hrmw))
    · rcases axchg_stuck (L := srcL ps) (a := a) (val := val) (ty := ty) (f₁ := f₁) (f₂ := f₂) hA hpq hvr.1
        (instrStuck_memEq hx.mem hno) (atomVolStuck_memEq hx.mem hna) with hub | hno
      · exact .inl (.inl (rstar_atomicHitUB hK hrs₁ hred hnv hub hrmw))
      · exact .inl (.inl (rstar_atomicUB hK hrs₁ hred hnv hno hrmw))
  | @armwOld _ op ak ct tc fc obj val o ty kl kr _ pa n₁ wv sv ev n₂ w s al lk rop wc sc hA hop hct hb hwc hk hl hr =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    rcases MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨q, f₁, hskl, hpq⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_left _ _ _)).ctx hK).pre hrs).bad)
    have hrsl := hrs.trans ((hskl.ctx (isCtx_two_left _ _ _)).ctx hK)
    rcases MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨v₀, f₂, hskr, hvr⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_right _ _ _)).ctx hK).pre hrsl).bad)
    have hrs₁ := hrsl.trans ((hskr.ctx (isCtx_two_right _ _ (.loc q f₁))).ctx hK)
    have hrmw := hrm (MRAt.armwOld (ty := ty) (val := val) (o := o) (tc := tc) (fc := fc) hA hop hct hb hwc hk
      (MLAt.loc (fp := f₁) hpq bl.2.2 bl.1) (MRAt.val (fp := f₂) hvr br.2.2 br.1) (.inl rfl))
    have hred : C.AtomicRedex (srcL ps).target ((srcL ps).enums a.unit)
        (.op (.atomicRMW (.arith op ak ct tc fc false) obj val true o) ty [.loc q f₁, .val v₀ f₂]) :=
      gr_atomRedex hgh trivial (by simp [C.RExpr.done])
    have hrbe : ReadsBelow n₂ ev := br.2.2 _ rfl
    have hrbp : ReadsBelow n₂ pa := bl.2.2.mono br.1
    obtain ⟨rfl, ⟨ρ', mL', hi, rfl⟩ | ⟨hno, rfl⟩⟩ := lcStep_set hst
    · cases hi with
      | @set _ _ _ u _ hev =>
        obtain ⟨yb, rfl, rfl⟩ : ∃ yb, v₀ = .int yb ∧ u = .int (convTo w s yb) := by
          simp only [Expr.eval, hvr.1] at hev
          cases v₀ <;> simp [IR.asInt] at hev
          exact ⟨_, rfl, hev.symm⟩
        have hag : AgreeBelow n₂ a'.temps (a'.temps.set ⟨.int w s, ⟨n₂⟩⟩ (.int (convTo w s yb))) :=
          agree_set (Nat.le_refl _) _
        have harm := MRAt.armwOldArm (ty := ty) (val := val) (o := o) (tc := tc) (fc := fc) (f₁ := f₁) (f₂ := f₂)
          (n := n₀) (m := m) hA hop hct hb hwc hk ((eval_agree hag pa hrbp).symm.trans hpq) hrbp (by omega) eval_temp_set
        have hme := hmc _ m _ _ harm (agree_set (by omega) _)
        rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) hrs₁ with hstar | hbad
        · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf hme hx.mem
            (.inr ⟨hstar, by have := hx.meas; simp only [meas, stSize] at *; omega⟩)
        · exact .inl (.inl hbad)
    · have hni : ∀ yb, v₀ ≠ .int yb := by
        rintro yb rfl
        exact hno ⟨_, _, .set (v := .int (convTo w s yb)) (by simp [Expr.eval, hvr.1, IR.asInt])⟩
      refine .inl (.inl (rstar_atomicUB hK hrs₁ hred (by simp [C.AtomicVolRedex]) ⟨m, .refl, ?_⟩ hrmw))
      rintro ⟨_, _, _, hs⟩
      cases hs with
      | rmw _ _ hnew _ =>
        cases hnew with
        | arith => exact hni _ rfl
        | farith hf => cases hk <;> simp [C.arithFltOf] at hf
  | @armwNew _ op ak ct tc fc obj val o ty kl kr _ pa n₁ wv sv ev n₂ w s al lk rop wc sc er hA hop hct hb hwc hk hl hr har =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    rcases MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨q, f₁, hskl, hpq⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_left _ _ _)).ctx hK).pre hrs).bad)
    have hrsl := hrs.trans ((hskl.ctx (isCtx_two_left _ _ _)).ctx hK)
    rcases MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hgh (by simp)) (tr_kid hth (by simp)) with
      ⟨v₀, f₂, hskr, hvr⟩ | hw
    rotate_left
    · exact .inl (.inl (((hw.ctx (isCtx_two_right _ _ _)).ctx hK).pre hrsl).bad)
    have hrs₁ := hrsl.trans ((hskr.ctx (isCtx_two_right _ _ (.loc q f₁))).ctx hK)
    have hrmw := hrm (MRAt.armwNew (ty := ty) (val := val) (o := o) (tc := tc) (fc := fc) hA hop hct hb hwc hk
      (MLAt.loc (fp := f₁) hpq bl.2.2 bl.1) (MRAt.val (fp := f₂) hvr br.2.2 br.1) (.inl rfl) har)
    have hred : C.AtomicRedex (srcL ps).target ((srcL ps).enums a.unit)
        (.op (.atomicRMW (.arith op ak ct tc fc false) obj val false o) ty [.loc q f₁, .val v₀ f₂]) :=
      gr_atomRedex hgh trivial (by simp [C.RExpr.done])
    have hrbe : ReadsBelow n₂ ev := br.2.2 _ rfl
    have hrbp : ReadsBelow n₂ pa := bl.2.2.mono br.1
    obtain ⟨rfl, ⟨ρ', mL', hi, rfl⟩ | ⟨hno, rfl⟩⟩ := lcStep_set hst
    · cases hi with
      | @set _ _ _ u _ hev =>
        obtain ⟨yb, rfl, rfl⟩ : ∃ yb, v₀ = .int yb ∧ u = .int (convTo w s yb) := by
          simp only [Expr.eval, hvr.1] at hev
          cases v₀ <;> simp [IR.asInt] at hev
          exact ⟨_, rfl, hev.symm⟩
        have hag : AgreeBelow n₂ a'.temps (a'.temps.set ⟨.int w s, ⟨n₂⟩⟩ (.int (convTo w s yb))) :=
          agree_set (Nat.le_refl _) _
        have harm := MRAt.armwNewArm (ty := ty) (val := val) (o := o) (tc := tc) (fc := fc) (f₁ := f₁) (f₂ := f₂)
          (n := n₀) (m := m) hA hop hct hb hwc hk ((eval_agree hag pa hrbp).symm.trans hpq) hrbp (by omega) eval_temp_set ((eval_agree hag ev hrbe).symm.trans hvr.1) hrbe har
        have hme := hmc _ m _ _ harm (agree_set (by omega) _)
        rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) hrs₁ with hstar | hbad
        · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf hme hx.mem
            (.inr ⟨hstar, by have := hx.meas; simp only [meas, stSize] at *; omega⟩)
        · exact .inl (.inl hbad)
    · have hni : ∀ yb, v₀ ≠ .int yb := by
        rintro yb rfl
        exact hno ⟨_, _, .set (v := .int (convTo w s yb)) (by simp [Expr.eval, hvr.1, IR.asInt])⟩
      refine .inl (.inl (rstar_atomicUB hK hrs₁ hred (by simp [C.AtomicVolRedex]) ⟨m, .refl, ?_⟩ hrmw))
      rintro ⟨_, _, _, hs⟩
      cases hs with
      | rmw _ _ hnew _ =>
        cases hnew with
        | arith => exact hni _ rfl
        | farith hf => cases hk <;> simp [C.arithFltOf] at hf
  | @armwOldArm _ op ak ct tc fc obj val o ty q f₁ yb f₂ _ pa n₂ w s al lk rop wc sc hA hop hct hb hwc hk hpa hrb hle htm =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have hrmw := hrm (MRAt.armwOldArm (ty := ty) (val := val) (o := o) (tc := tc) (fc := fc) (f₁ := f₁) (f₂ := f₂)
      hA hop hct hb hwc hk hpa hrb hle htm)
    have hred : C.AtomicRedex (srcL ps).target ((srcL ps).enums a.unit)
        (.op (.atomicRMW (.arith op ak ct tc fc false) obj val true o) ty [.loc q f₁, .val (.int yb) f₂]) :=
      gr_atomRedex hgh trivial (by simp [C.RExpr.done])
    obtain ⟨_, _, hsrc⟩ := (tr_op hth).1
    obtain ⟨htc, hfc, hcb⟩ := srcT_atomRMW hsrc
    rw [hTL, ← hAt.enums] at hA hct
    by_cases hncf : C.NoConflict [f₁, f₂]
    rotate_left
    · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) ⟨m, .refl, fun ⟨_, _, _, hs⟩ => by
        cases hs; contradiction⟩ hrmw))
    rcases lcStep_atom rfl hst with ⟨ρ', mL', hi, rfl, rfl⟩ | ⟨ev', ρ', mL', hi, rfl, rfl⟩ | ⟨hno, hna, rfl, rfl⟩
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨xi, rfl, hdef, hund⟩ := armw_rmw_sim (L := srcL ps) (a := a) (val := val) (ty := ty) (old := true)
        (f₁ := f₁) (f₂ := f₂) hA hop hb hct hcb hwc hk htc hfc hncf hmi hpos hpa htm hi'
      cases hz : C.intArith op sc wc.n (convTo wc sc xi) yb with
      | none =>
        rcases hund hz with hno | hu
        · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) hno hrmw))
        · exact .inl (.inl (rstar_atomicUBSome hK hrs hu hrmw))
      | some zc =>
        obtain ⟨acc, hs, hnh⟩ := hdef zc hz
        simp only [↓reduceIte] at hs
        have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨.int w s, ⟨n₂ + 1⟩⟩ (.int xi)) (mL'.withExt m.extCalls) fl
            (.val (.int xi) (f₁ ++ f₂).settleCall) n₀ [] (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2) :=
          .val (valR_set (armw_fits hi' rfl)) (rb_temp (by omega)) (by omega)
        rcases rstar_atomic (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs (by simp [C.AtomicVolRedex]) hs hnh hrmw with ⟨e', hse, hp⟩ | hb
        · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ _ hval (agree_set (by omega) _)).seqEq hse) hmem' (.inl hp)
        · exact .inl (.inl hb)
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨xi, rfl, hdef, hund⟩ := armw_rmw_hit_sim (L := srcL ps) (a := a) (val := val) (ty := ty) (old := true)
        (f₁ := f₁) (f₂ := f₂) hA hop hb hct hcb hwc hk htc hfc hncf hmi hpos hpa htm hi'
      cases hz : C.intArith op sc wc.n (convTo wc sc xi) yb with
      | none =>
        rcases hund hz with hno | hu
        · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) hno hrmw))
        · exact .inl (.inl (rstar_atomicUBSome hK hrs hu hrmw))
      | some zc =>
        have hs := hdef zc hz
        simp only [↓reduceIte] at hs
        have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨.int w s, ⟨n₂ + 1⟩⟩ (.int xi)) (mL'.withExt m.extCalls) fl
            (.val (.int xi) (f₁ ++ f₂).settleCall) n₀ [] (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2) :=
          .val (valR_set (armwV_fits hi' rfl)) (rb_temp (by omega)) (by omega)
        rcases rstar_atomicVol (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs hs hrmw with ⟨e', hse, hp⟩ | hb
        · exact atom_reachVol hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ _ hval (agree_set (by omega) _)).seqEq hse) hmem' hp
        · exact .inl (.inl hb)
    · rcases armw_rmw_stuck (L := srcL ps) (a := a) (val := val) (ty := ty) (old := true) (f₁ := f₁) (f₂ := f₂)
        hA hop hb hct hcb hwc hk htc hfc hpa htm (instrStuck_memEq hx.mem hno) (atomVolStuck_memEq hx.mem hna) with
        hub | hno
      · exact .inl (.inl (rstar_atomicHitUB hK hrs hred (by simp [C.AtomicVolRedex]) hub hrmw))
      · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) hno hrmw))
  | @armwNewArm _ op ak ct tc fc obj val o ty q f₁ yb f₂ _ pa n₂ w s al lk rop wc sc wv sv ev er hA hop hct hb hwc hk hpa hrb hle htm hev hrbev har =>
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
    have hrmw := hrm (MRAt.armwNewArm (ty := ty) (val := val) (o := o) (tc := tc) (fc := fc) (f₁ := f₁) (f₂ := f₂)
      hA hop hct hb hwc hk hpa hrb hle htm hev hrbev har)
    have hred : C.AtomicRedex (srcL ps).target ((srcL ps).enums a.unit)
        (.op (.atomicRMW (.arith op ak ct tc fc false) obj val false o) ty [.loc q f₁, .val (.int yb) f₂]) :=
      gr_atomRedex hgh trivial (by simp [C.RExpr.done])
    obtain ⟨_, _, hsrc⟩ := (tr_op hth).1
    obtain ⟨htc, hfc, hcb⟩ := srcT_atomRMW hsrc
    rw [hTL, ← hAt.enums] at hA hct
    by_cases hncf : C.NoConflict [f₁, f₂]
    rotate_left
    · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) ⟨m, .refl, fun ⟨_, _, _, hs⟩ => by
        cases hs; contradiction⟩ hrmw))
    rcases lcStep_atom rfl hst with ⟨ρ', mL', hi, rfl, rfl⟩ | ⟨ev', ρ', mL', hi, rfl, rfl⟩ | ⟨hno, hna, rfl, rfl⟩
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨xi, rfl, hdef, hund⟩ := armw_rmw_sim (L := srcL ps) (a := a) (val := val) (ty := ty) (old := false)
        (f₁ := f₁) (f₂ := f₂) hA hop hb hct hcb hwc hk htc hfc hncf hmi hpos hpa htm hi'
      cases hz : C.intArith op sc wc.n (convTo wc sc xi) yb with
      | none =>
        rcases hund hz with hno | hu
        · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) hno hrmw))
        · exact .inl (.inl (rstar_atomicUBSome hK hrs hu hrmw))
      | some zc =>
        obtain ⟨acc, hs, hnh⟩ := hdef zc hz
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        have hag2 : AgreeBelow n₂ a'.temps ((a'.temps.set ⟨.int w s, ⟨n₂ + 1⟩⟩ (.int xi)).set
            ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))) :=
          fun x hx => (agree_set (by omega) _ x hx).trans (agree_set (by omega) _ x hx)
        have hsets := armwNew_setsTo (G := a'.ctx us) har eval_temp_set ((eval_agree hag2 ev hrbev).symm.trans hev) hz
        have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨.int w s, ⟨n₂ + 1⟩⟩ (.int xi)) (mL'.withExt m.extCalls) fl
            (.val (.int (convTo w s zc)) (f₁ ++ f₂).settleCall) n₀ _ (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5) :=
          .valSets hsets (TyOK.int (intFits_convTo _ _ _))
            (fun c hc i hi => by simp at hc; rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega)
            (by omega) (by omega)
        rcases rstar_atomic (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs (by simp [C.AtomicVolRedex]) hs hnh hrmw with ⟨e', hse, hp⟩ | hb
        · exact atom_reach hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ _ hval (agree_set (by omega) _)).seqEq hse) hmem' (.inl hp)
        · exact .inl (.inl hb)
    · obtain ⟨hi', hmem'⟩ := hi.memEq hx.mem
      obtain ⟨xi, rfl, hdef, hund⟩ := armw_rmw_hit_sim (L := srcL ps) (a := a) (val := val) (ty := ty) (old := false)
        (f₁ := f₁) (f₂ := f₂) hA hop hb hct hcb hwc hk htc hfc hncf hmi hpos hpa htm hi'
      cases hz : C.intArith op sc wc.n (convTo wc sc xi) yb with
      | none =>
        rcases hund hz with hno | hu
        · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) hno hrmw))
        · exact .inl (.inl (rstar_atomicUBSome hK hrs hu hrmw))
      | some zc =>
        have hs := hdef zc hz
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        have hag2 : AgreeBelow n₂ a'.temps ((a'.temps.set ⟨.int w s, ⟨n₂ + 1⟩⟩ (.int xi)).set
            ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))) :=
          fun x hx => (agree_set (by omega) _ x hx).trans (agree_set (by omega) _ x hx)
        have hsets := armwNew_setsTo (G := a'.ctx us) har eval_temp_set ((eval_agree hag2 ev hrbev).symm.trans hev) hz
        have hval : MRAt X.E (a'.ctx us) (a'.temps.set ⟨.int w s, ⟨n₂ + 1⟩⟩ (.int xi)) (mL'.withExt m.extCalls) fl
            (.val (.int (convTo w s zc)) (f₁ ++ f₂).settleCall) n₀ _ (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5) :=
          .valSets hsets (TyOK.int (intFits_convTo _ _ _))
            (fun c hc i hi => by simp at hc; rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega)
            (by omega) (by omega)
        rcases rstar_atomicVol (E := E) (c := c) (k := k) (stk := stk) (log := log) hK hrs hs hrmw with ⟨e', hse, hp⟩ | hb
        · exact atom_reachVol hx hnc rfl hst (by simp [cfg, flatS, hK₁]) hf
            ((hmc _ _ _ _ hval (agree_set (by omega) _)).seqEq hse) hmem' hp
        · exact .inl (.inl hb)
    · rcases armw_rmw_stuck (L := srcL ps) (a := a) (val := val) (ty := ty) (old := false) (f₁ := f₁) (f₂ := f₂)
        hA hop hb hct hcb hwc hk htc hfc hpa htm (instrStuck_memEq hx.mem hno) (atomVolStuck_memEq hx.mem hna) with
        hub | hno
      · exact .inl (.inl (rstar_atomicHitUB hK hrs hred (by simp [C.AtomicVolRedex]) hub hrmw))
      · exact .inl (.inl (rstar_atomicUB hK hrs hred (by simp [C.AtomicVolRedex]) hno hrmw))
  | _ =>
    exfalso
    first
      | (simp [AtomHead] at hat; done)
      | (rename_i hh; cases hh <;> simp [AtomHead] at hat)

end

end VerifiedCC.Proof.Lower
