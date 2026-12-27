/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteMatch
import VerifiedCC.Proof.Opt.BSim
import VerifiedCC.Proof.Opt.CmpBranch
import VerifiedCC.C.VolFacts

/-!
# Slot promotion's simulation (M3-c-2b-ii-2)

docs/design/OPT.md, section 3.3 (M3). The raw program (`RawRel`: the
input with the chosen functions' raw rewrites, `rwFunc`) refines the
input with no escape (`Promote.sim`, an `Opt.MxBSim`; `Promote.refines`
from every start memory meeting `Start`, under `RawRel`, `SymBelow gs
m₀.next` and `hEn`). The relation is `Match` (from
`Proof/Opt/PromoteMatch.lean`) with slot promotion's invariant of the
records (`Promote.Inv`) and the input's own invariants (`Prune.Inv`,
`Bridge.LiveOwner.LO`) (`R0`), or one step past a certified write,
before its added `set` (`R1`, the lookahead state, whose one raw step
no source step matches).

* Each raw step from a matched state (`R0`) gives the source's
  (`sim_back`, `BackOut`); the lookahead's one step (`R1`) is matched
  by no source step. Among the steps from a matched state, an
  instruction the rewrite keeps (`inst_back`), a terminator
  (`term_back`), a call (`call_back`) and an environment step
  (`wait_back`) are the source's own, the activations and frames
  matching after them; a replaced load's `set` is the source's load,
  which reads the value the candidate's temporary holds
  (`load_back`); a certified write's first raw step is the source's
  write: if it fails, both executions end at the same terminal state;
  if it succeeds, its added `set` takes exactly one silent step
  (`write_back`).
* Every source step from a matched state has a raw step (`sim_fwd`),
  for progress.
* After the step, the records read off the raw state match the source's
  (`Post`, `Post.match`), and `inv_target` gives `Promote.Inv` of them
  (`r0_after`).
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem
open VerifiedCC.Compile.Opt (selection Sel Cand candTab stepC claimed promT detE Claims rwBodyP rwInstP rwWrite
  rwFunc roundExpr replaceable St)
open VerifiedCC.Proof.Opt (proj SState Determ)
open VerifiedCC.Proof.Opt.Priv (selection_cands SymBelow)
open VerifiedCC.Proof.Ssa (eval_congr step_ren step_ren' vstep_ren vstep_ren' avstep_ren avstep_ren' WRel rmap)
open VerifiedCC.Proof.Opt.CmpBr (idR renI_idR evalList_congr calleeVal_congr evalDims_agree setAll_congr)

/-! ### The raw functions' headers -/

@[simp] theorem rawFn_false (f : Func) : rawFn false f = f := rfl
@[simp] theorem rawFn_true (f : Func) : rawFn true f = rwFunc f := rfl

@[simp] theorem rawFn_entry (rw : Bool) (f : Func) : (rawFn rw f).entry = f.entry := by cases rw <;> rfl
@[simp] theorem rawFn_resParam (rw : Bool) (f : Func) : (rawFn rw f).resParam = f.resParam := by cases rw <;> rfl
@[simp] theorem rawFn_va (rw : Bool) (f : Func) : (rawFn rw f).va = f.va := by cases rw <;> rfl
@[simp] theorem rawFn_params' (rw : Bool) (f : Func) : (rawFn rw f).params = f.params := by cases rw <;> rfl
@[simp] theorem rawFn_name (rw : Bool) (f : Func) : (rawFn rw f).name = f.name := by cases rw <;> rfl

theorem rawFn_block (rw : Bool) (f : Func) (l : IR.Label) :
    (rawFn rw f).block l = (f.block l).map fun blk => { blk with body := rawBody rw f l 0 blk.body } := by
  cases rw with
  | false =>
    cases h : f.block l <;> simp [rawFn, rawBody, h]
  | true =>
    simp only [rawFn_true, rwFunc, Proof.Opt.block_rwFuncWith]
    cases h : f.block l with
    | none => rfl
    | some blk => simp [Proof.Opt.rwBlk, rawBody, h, stAt, prologueAt_nil]

theorem allocSlots_rawFn {rw : Bool} {f : Func} {u σ m ss σ' m' bs} :
    AllocSlots (rawFn rw f) u σ m ss σ' m' bs ↔ AllocSlots f u σ m ss σ' m' bs := by
  cases rw
  · exact Iff.rfl
  · constructor <;> intro h <;> induction h with
    | nil => exact .nil
    | cons h₁ h₂ _ ih => exact .cons h₁ h₂ ih

theorem bindParams_rawFn {rw : Bool} {f : Func} {u σ m ps vs σ' m' bs} :
    BindParams (rawFn rw f) u σ m ps vs σ' m' bs ↔ BindParams f u σ m ps vs σ' m' bs := by
  cases rw
  · exact Iff.rfl
  · constructor <;> intro h <;> induction h with
    | nil => exact .nil
    | cons h₁ h₂ h₃ _ ih => exact .cons h₁ h₂ h₃ ih

/-! ### The stacks -/

/-- **A raw frame matches a source one** at record `t`: the same kind
(an external call's with the same callee, arguments, history and result
type), destination and terminator, the activations matching, and the raw
code the rewrite of the source's after the call. -/
inductive FrM : Trk → Cfg.Frame → Cfg.Frame → Prop
  | internal {t dst body term a bodyR aR} : ActM t.rw a aR →
      bodyR = rawBody t.rw a.fn t.pt.1 (t.pt.2 + 1) body →
      FrM t (.internal dst body term a) (.internal dst bodyR term aR)
  | pending {t f args hist rt dst body term a bodyR aR} : ActM t.rw a aR →
      bodyR = rawBody t.rw a.fn t.pt.1 (t.pt.2 + 1) body →
      FrM t (.pending f args hist rt dst body term a) (.pending f args hist rt dst bodyR term aR)

/-- The frames match, record by record. -/
inductive StkM : List Trk → List Cfg.Frame → List Cfg.Frame → Prop
  | nil : StkM [] [] []
  | cons {t ts fr stk frR stkR} : FrM t fr frR → StkM ts stk stkR → StkM (t :: ts) (fr :: stk) (frR :: stkR)

theorem stkM_iff : ∀ {ts : List Trk} {stk stkR : List Cfg.Frame},
    StkM ts stk stkR ↔ F2 FrameK stk stkR ∧ CodesM (stk.map codesOf.frameCode) ts (stkR.map codesOf.frameCode)
  | [], [], [] => ⟨fun _ => ⟨.nil, trivial⟩, fun _ => .nil⟩
  | t :: ts, fr :: stk, frR :: stkR => by
    constructor
    · rintro (_ | ⟨hf, hs⟩)
      obtain ⟨hK, hC⟩ := stkM_iff.mp hs
      cases hf with
      | internal hA hb =>
        exact ⟨.cons trivial hK, ⟨hA, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode, hb]⟩, hC⟩
      | pending hA hb =>
        exact ⟨.cons ⟨rfl, rfl, rfl, rfl⟩ hK, ⟨hA, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode, hb]⟩, hC⟩
    · rintro ⟨hK, ⟨hA, hT, hD, hB⟩, hC⟩
      cases hK with
      | cons hk hK =>
        refine .cons ?_ (stkM_iff.mpr ⟨hK, hC⟩)
        cases fr <;> cases frR <;> simp only [FrameK] at hk
        · simp only [codesOf.frameCode, Option.some.injEq] at hT hD hB hA
          subst hT hD
          exact .internal hA (by simpa [Code.flowPos] using hB)
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
          simp only [codesOf.frameCode, Option.some.injEq] at hT hD hB hA
          subst hT hD
          exact .pending hA (by simpa [Code.flowPos] using hB)
  | [], _ :: _, _ => by
    constructor
    · rintro ⟨⟩
    · rintro ⟨-, h⟩; cases ‹List Cfg.Frame› <;> exact h.elim
  | [], [], _ :: _ => by
    constructor
    · rintro ⟨⟩
    · rintro ⟨h, -⟩; cases h
  | _ :: _, [], _ => by
    constructor
    · rintro ⟨⟩
    · rintro ⟨h, h'⟩; cases h; exact h'.elim
  | _ :: _, _ :: _, [] => by
    constructor
    · rintro ⟨⟩
    · rintro ⟨h, -⟩; cases h

theorem StkM.length {ts : List Trk} {stk stkR : List Cfg.Frame} (h : StkM ts stk stkR) :
    stkR.length = stk.length ∧ ts.length = stk.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-- **The match of running states**, unpacked. -/
theorem match_run_iff {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem}
    {t : Trk} {tr : List Trk} {sR : Cfg.State} :
    (ShapeM (.run body term a stk m) sR ∧ CodesM (codesOf (.run body term a stk m)) (t :: tr) (codesOf sR)) ↔
    ∃ aR stkR, sR = .run (rawBody t.rw a.fn t.pt.1 t.pt.2 body) term aR stkR m ∧ ActM t.rw a aR ∧ StkM tr stk stkR := by
  constructor
  · rintro ⟨hS, hC⟩
    obtain ⟨bodyR, termR, aR, stkR, rfl, hK⟩ := shapeM_run hS
    obtain ⟨⟨hA, hT, -, hB⟩, hC⟩ := hC
    simp only at hT hB hA hC
    subst hT hB
    exact ⟨aR, stkR, by simp [Code.flowPos], hA, stkM_iff.mpr ⟨hK, hC⟩⟩
  · rintro ⟨aR, stkR, rfl, hA, hK⟩
    obtain ⟨hK, hC⟩ := stkM_iff.mp hK
    exact ⟨⟨rfl, hK⟩, ⟨hA, rfl, rfl, by simp [Code.flowPos]⟩, hC⟩

/-- **The match of waiting states**, unpacked. -/
theorem match_wait_iff {stk : List Cfg.Frame} {m : Mem} {ts : List Trk} {sR : Cfg.State} :
    (ShapeM (.wait stk m) sR ∧ CodesM (codesOf (.wait stk m)) ts (codesOf sR)) ↔
    ∃ stkR, sR = .wait stkR m ∧ StkM ts stk stkR := by
  constructor
  · rintro ⟨hS, hC⟩
    obtain ⟨stkR, rfl, hK⟩ := shapeM_wait hS
    exact ⟨stkR, rfl, stkM_iff.mpr ⟨hK, by simpa using hC⟩⟩
  · rintro ⟨stkR, rfl, hK⟩
    obtain ⟨hK, hC⟩ := stkM_iff.mp hK
    exact ⟨⟨rfl, hK⟩, by simpa using hC⟩

/-- The match of the same terminal state. -/
theorem match_fin {s : Cfg.State} (h : Fin s) : ShapeM s s ∧ CodesM (codesOf s) [] (codesOf s) := by
  cases s <;> simp_all [Fin, ShapeM, codesOf, CodesM]

theorem recordEv_stkM {ts : List Trk} {stk stkR : List Cfg.Frame} (h : StkM ts stk stkR) (ev : Event) :
    StkM ts (recordEv stk ev) (recordEv stkR ev) := by
  induction h with
  | nil => exact .nil
  | cons hf hs ih =>
    cases hf with
    | internal h₁ h₂ => exact .cons (.internal h₁ h₂) ih
    | pending h₁ h₂ => exact .cons (.pending h₁ h₂) hs

theorem contractOK_stkM {E : EnvSpec} {log : List Event} {V : Mem} {ts : List Trk} {stk stkR : List Cfg.Frame}
    (h : StkM ts stk stkR) (ev : Event) : ContractOK E log V stkR ev ↔ ContractOK E log V stk ev := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ => cases hf <;> exact Iff.rfl

theorem notInternal_stkM {ts : List Trk} {stk stkR : List Cfg.Frame} (h : StkM ts stk stkR) :
    (∀ dst body term a stk'', stkR ≠ .internal dst body term a :: stk'') ↔
      (∀ dst body term a stk'', stk ≠ .internal dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ _ => exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
    | pending _ _ => simp

theorem notPending_stkM {ts : List Trk} {stk stkR : List Cfg.Frame} (h : StkM ts stk stkR) :
    (∀ f args hist rt dst body term a stk'', stkR ≠ .pending f args hist rt dst body term a :: stk'') ↔
      (∀ f args hist rt dst body term a stk'', stk ≠ .pending f args hist rt dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ _ => simp
    | pending _ _ => exact ⟨fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim⟩

theorem pendingRt_stkM {ts : List Trk} {stk stkR : List Cfg.Frame} (h : StkM ts stk stkR) (P : Option AbiTy → Prop) :
    (∃ f args hist rt dst body term a stk'', stkR = .pending f args hist rt dst body term a :: stk'' ∧ P rt) ↔
      (∃ f args hist rt dst body term a stk'', stk = .pending f args hist rt dst body term a :: stk'' ∧ P rt) := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ _ => simp
    | pending _ _ => simp

theorem retShape_stkM {ts : List Trk} {stk stkR : List Cfg.Frame} (h : StkM ts stk stkR) (r : Option AbiVal) :
    Cfg.RetShape stkR r ↔ Cfg.RetShape stk r := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ =>
    cases hf <;> rcases r with _ | ((_ | _) | (_ | _) | _ | _) <;> simp [Cfg.RetShape]

@[simp] theorem rawFn_slotDecl (rw : Bool) (f : Func) : (rawFn rw f).slotDecl = f.slotDecl := by cases rw <;> rfl
@[simp] theorem rawFn_dynDecl (rw : Bool) (f : Func) : (rawFn rw f).dynDecl = f.dynDecl := by cases rw <;> rfl
@[simp] theorem rawFn_tables (rw : Bool) (f : Func) : (rawFn rw f).tables = f.tables := by cases rw <;> rfl
@[simp] theorem rawFn_paramTys (rw : Bool) (f : Func) : (rawFn rw f).paramTys = f.paramTys := by cases rw <;> rfl
@[simp] theorem rawFn_resBytes (rw : Bool) (f : Func) : (rawFn rw f).resBytes = f.resBytes := by cases rw <;> rfl
@[simp] theorem rawFn_sig (rw : Bool) (f : Func) : (rawFn rw f).sig = f.sig := by cases rw <;> rfl
@[simp] theorem rawFn_slotArgs {α : Type} (rw : Bool) (f : Func) (vs : List α) :
    (rawFn rw f).slotArgs vs = f.slotArgs vs := by cases rw <;> rfl
@[simp] theorem rawFn_abiParams (rw : Bool) (f : Func) : (rawFn rw f).abiParams = f.abiParams := by cases rw <;> rfl

/-! ### Matching activations -/

/-- Matching activations agree on the function's own temporaries. -/
theorem ActM.vars {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) {y : ATemp}
    (hy : y ∈ a.fn.vars ∨ a.fn.resParam = some y) : aR.temps y = a.temps y :=
  h.temps y fun _ c _ => Proof.Opt.promT_ne hy c c.ty

theorem ActM.withTemps {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) {ρ ρR : Cfg.Temps}
    (ht : ∀ x, (rw = true → ∀ c ∈ (selection a.fn).cands, x ≠ pT a.fn c) → ρR x = ρ x) :
    ActM rw { a with temps := ρ } { aR with temps := ρR } :=
  ⟨h.unit, h.fn, h.slots, h.live, h.va, ht, h.tmps⟩

theorem ActM.set {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) (x : ATemp) (v : Val) :
    ActM rw { a with temps := a.temps.set x v } { aR with temps := aR.temps.set x v } :=
  h.withTemps fun y hy => by
    simp only [Temps.set]
    split
    · rfl
    · exact h.temps y hy

theorem ActM.wrel {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) {i : IR.Instr} {ρR' ρ' : Cfg.Temps}
    (hw : WRel idR i aR.temps ρR' a.temps ρ') : ActM rw { a with temps := ρ' } { aR with temps := ρR' } := by
  unfold WRel at hw
  split at hw
  · obtain ⟨v, rfl, rfl⟩ := hw
    exact h.set _ v
  · obtain ⟨rfl, rfl⟩ := hw
    exact h.withTemps h.temps

theorem ActM.enter {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) (blk blkR : Cfg.Block)
    (hp : blkR.params = blk.params) (vs : List Val) : ActM rw (a.enter blk vs) (aR.enter blkR vs) := by
  refine h.withTemps fun y hy => ?_
  simp only [hp]
  exact setAll_congr (P := fun y => rw = true → ∀ c ∈ (selection a.fn).cands, y ≠ pT a.fn c) _ h.temps y hy

theorem ActM.setDst {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) (dst : Option ATemp) (v : Val) :
    ActM rw (a.setDst dst v) (aR.setDst dst v) := by
  cases dst with
  | none => exact h
  | some x => exact h.set x v

theorem ActM.instances {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) (ss : List SlotId) :
    aR.instances ss = a.instances ss := by
  simp only [Act.instances, h.slots, h.live]

theorem ActM.retFrees {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) (first : List SlotId) :
    aR.retFrees first = a.retFrees first := by
  simp only [Act.retFrees, h.instances, h.live]

theorem ActM.withRes {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) (x : Temp .ptr) (bt : BlockId) :
    ActM rw (a.withRes x bt) (aR.withRes x bt) :=
  ⟨h.unit, h.fn, h.slots, h.live, h.va, (h.set _ _).temps, by simp [Act.withRes, h.tmps]⟩

theorem ActM.retAll {rw : Bool} {a aR : Cfg.Act} (h : ActM rw a aR) (first : List SlotId) :
    aR.retAll first = a.retAll first := by
  simp only [Act.retAll, h.retFrees, h.tmps]

theorem actM_start (rw : Bool) (u : Nat) (fn : Func) (σ : SlotId → Option BlockId) (bs : List BlockId) (vs : List Val)
    (va : Option VaFrame) :
    ActM rw { Cfg.Act.start u fn σ bs vs with va } { Cfg.Act.start u (rawFn rw fn) σ bs vs with va } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => by simp [Cfg.Act.start], rfl⟩

/-! ### The units -/

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

theorem RawRel.callInTarget {m : Mem} {fa u : Nat} {fn' : Func} :
    Cfg.CallInTarget gsR m fa u fn' ↔ ∃ fn, Cfg.CallInTarget gs m fa u fn ∧ fn' = rawFn (En u fn) fn := by
  simp only [Cfg.CallInTarget, hG.funcIn]
  constructor
  · rintro ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨fn, hf, rfl⟩ := Option.map_eq_some_iff.mp h6
    exact ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, hf, by simpa using h7⟩, rfl⟩
  · rintro ⟨fn, ⟨b, blk, f, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    exact ⟨b, blk, f, h1, h2, h3, h4, h5, by rw [h6]; rfl, by simpa using h7⟩

theorem RawRel.callInTarget_ex {m : Mem} {fa : Nat} :
    (∃ u fn, Cfg.CallInTarget gsR m fa u fn) ↔ ∃ u fn, Cfg.CallInTarget gs m fa u fn := by
  constructor
  · rintro ⟨u, fn', h⟩
    obtain ⟨fn, h, _⟩ := hG.callInTarget.mp h
    exact ⟨u, fn, h⟩
  · rintro ⟨u, fn, h⟩
    exact ⟨u, _, hG.callInTarget.mpr ⟨fn, h, rfl⟩⟩

theorem RawRel.callInShape {m : Mem} {fa : Nat} {args : List AbiVal} :
    Cfg.CallInShape gsR m fa args ↔ Cfg.CallInShape gs m fa args := by
  unfold Cfg.CallInShape
  rw [hG.callInTarget_ex]
  constructor
  · rintro (h | ⟨u, fn', h1, h2⟩)
    · exact .inl h
    · obtain ⟨fn, h4, rfl⟩ := hG.callInTarget.mp h1
      exact .inr ⟨u, fn, h4, by simpa using h2⟩
  · rintro (h | ⟨u, fn, h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨u, _, hG.callInTarget.mpr ⟨fn, h1, rfl⟩, by simpa using h2⟩

theorem RawRel.envViolation {E : EnvSpec} {log : List Event} {ts : List Trk} {stk stkR : List Cfg.Frame}
    (h : StkM ts stk stkR) (m : Mem) (ev : Event) :
    Cfg.EnvViolation gsR E log stkR m ev ↔ Cfg.EnvViolation gs E log stk m ev := by
  cases ev with
  | extRet r ops =>
    simp only [Cfg.EnvViolation]
    refine and_congr (retShape_stkM h r) (or_congr Iff.rfl (exists_congr fun m₁ => and_congr Iff.rfl ?_))
    exact or_congr (notPending_stkM h) (or_congr (not_congr (contractOK_stkM h _))
      (or_congr (pendingRt_stkM h _) Iff.rfl))
  | callIn f args ops =>
    simp only [Cfg.EnvViolation, hG.callInShape, contractOK_stkM h, hG.callInTarget_ex]
    refine or_congr Iff.rfl (exists_congr fun m₁ => and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl
      (or_congr Iff.rfl (or_congr ?_ Iff.rfl)))))
    constructor
    · rintro ⟨u, fn', h2, h3⟩
      obtain ⟨fn, h4, rfl⟩ := hG.callInTarget.mp h2
      exact ⟨u, fn, h4, by simpa using h3⟩
    · rintro ⟨u, fn, h2, h3⟩
      exact ⟨u, _, hG.callInTarget.mpr ⟨fn, h2, rfl⟩, by simpa using h3⟩
  | exit s ops => simp only [Cfg.EnvViolation]; rw [contractOK_stkM h]
  | abort ops => simp only [Cfg.EnvViolation]; rw [contractOK_stkM h]
  | envStep ops =>
    simp only [Cfg.EnvViolation]
    rw [notPending_stkM h, contractOK_stkM h]
  | _ => simp [Cfg.EnvViolation]

theorem RawRel.evalE {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {t : Sty} (e : Expr t)
    (h : ∀ y ∈ exprVars e, aR.temps y = a.temps y) :
    instrSem.eval (aR.ctx gsR) aR.temps e = instrSem.eval (a.ctx gs) a.temps e := by
  rw [hA.ctx hG]; exact eval_congr _ e h

theorem RawRel.evalArgs {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) (args : List AExpr)
    (h : ∀ y ∈ args.flatMap (fun a => exprVars a.2), aR.temps y = a.temps y) :
    evalList instrSem (aR.ctx gsR) aR.temps args = evalList instrSem (a.ctx gs) a.temps args := by
  rw [hA.ctx hG]; exact evalList_congr h

theorem RawRel.callee {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {f : Callee}
    (h : ∀ y ∈ calleeVars f, aR.temps y = a.temps y) :
    calleeVal instrSem (aR.ctx gsR) aR.temps f = calleeVal instrSem (a.ctx gs) a.temps f := by
  rw [hA.ctx hG]; exact calleeVal_congr h

theorem RawRel.retVal {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {r : Option AExpr} {first : List SlotId}
    (h : ∀ y ∈ (Term.ret r first).uses, aR.temps y = a.temps y) :
    Cfg.retVal instrSem gsR aR r = Cfg.retVal instrSem gs a r := by
  cases r with
  | none => rfl
  | some x => exact hG.evalE hA x.2 (by simpa [Term.uses] using h)

end

/-! ### An instruction the rewrite keeps -/


/-- **After a step of an instruction**: the same terminal state, or the
rest of the block running in both, the activations and frames matching
(the unit and function kept). -/
def InstPost (rw : Bool) (tr : List Trk) (a : Cfg.Act) (stk : List Cfg.Frame) (rest restR : List Inst) (term : Term)
    (s' sR' : Cfg.State) : Prop :=
  (Fin s' ∧ sR' = s') ∨ ∃ a' aR' stk' stkR' m', s' = .run rest term a' stk' m' ∧ sR' = .run restR term aR' stkR' m' ∧
    ActM rw a' aR' ∧ StkM tr stk' stkR' ∧ a'.unit = a.unit ∧ a'.fn = a.fn ∧
    stk'.map codesOf.frameCode = stk.map codesOf.frameCode

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

/-- **A raw step of an instruction the rewrite keeps, other than a call,
is the source's.** -/
theorem inst_back {E : EnvSpec} {log : List Event} {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {i : Inst}
    (hnc : ∀ dst f sig args, i ≠ .op (.call dst f sig args))
    (hnm : ∀ x f sig n al args, i ≠ .callMem x f sig n al args) (hu : ∀ y ∈ i.uses, aR.temps y = a.temps y)
    {rest restR : List Inst} {term : Term} {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    {l : Option Event} {sR' : Cfg.State} (hS : StkM tr stk stkR)
    (h : Cfg.Step instrSem gsR E log (.run (i :: restR) term aR stkR m) l sR') :
    ∃ s', Cfg.Step instrSem gs E log (.run (i :: rest) term a stk m) l s' ∧ InstPost rw tr a stk rest restR term s' sR' := by
  cases i with
  | op ins =>
    have hu' : ∀ x ∈ instrUses ins, aR.temps (rmap idR x) = a.temps x := hu
    cases h with
    | op hc hv he =>
      rw [hA.ctx hG] at he
      obtain ⟨ρs', he', hw⟩ := step_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact he)
      exact ⟨_, .op hc hv he', .inr ⟨_, _, _, _, _, rfl, rfl, hA.wrel hw, hS, rfl, rfl, rfl⟩⟩
    | opUB hc hv hn ha =>
      refine ⟨_, .opUB hc hv ?_ ?_, .inl ⟨trivial, rfl⟩⟩
      · rintro ⟨ρs', m', he⟩
        obtain ⟨ρ', he', -⟩ := step_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' he
        rw [renI_idR] at he'
        exact hn ⟨ρ', m', by rw [hA.ctx hG]; exact he'⟩
      · rintro ⟨ev, ρs', m', he, hx⟩
        obtain ⟨ρ', hx', -⟩ := avstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
        rw [renI_idR] at hx'
        exact ha ⟨ev, ρ', m', he, by rw [hA.ctx hG]; exact hx'⟩
    | vaArgPlacedUB hva hrm hn =>
      refine ⟨_, .vaArgPlacedUB hva hrm ?_, .inl ⟨trivial, rfl⟩⟩
      rintro ⟨ρs', m', he⟩
      obtain ⟨ρ', he', -⟩ := step_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' he
      rw [renI_idR] at he'
      exact hn ⟨ρ', m', by rw [hA.ctx hG]; exact he'⟩
    | vol hv he hx =>
      rw [hA.ctx hG] at hx
      obtain ⟨ρs', hx', hw⟩ := vstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
      exact ⟨_, .vol hv he hx', .inr ⟨_, _, _, _, _, rfl, rfl, hA.wrel hw, recordEv_stkM hS _, rfl, rfl, frameCode_recordEv _ _⟩⟩
    | atomVol hv he hx =>
      rw [hA.ctx hG] at hx
      obtain ⟨ρs', hx', hw⟩ := avstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
      exact ⟨_, .atomVol hv he hx', .inr ⟨_, _, _, _, _, rfl, rfl, hA.wrel hw, recordEv_stkM hS _, rfl, rfl, frameCode_recordEv _ _⟩⟩
    | volUB hv hn =>
      refine ⟨_, .volUB hv ?_, .inl ⟨trivial, rfl⟩⟩
      rintro ⟨ev, ρs', m', he, hx⟩
      obtain ⟨ρ', hx', -⟩ := vstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
      rw [renI_idR] at hx'
      exact hn ⟨ev, ρ', m', he, by rw [hA.ctx hG]; exact hx'⟩
    | call => exact absurd rfl (hnc _ _ _ _)
    | callUB => exact absurd rfl (hnc _ _ _ _)
  | alloc ss =>
    cases h with
    | alloc hA' =>
      rw [hA.fn, allocSlots_rawFn, hA.unit, hA.slots] at hA'
      refine ⟨_, .alloc hA', .inr ⟨_, _, _, _, _, rfl, rfl, ?_, hS, rfl, rfl, rfl⟩⟩
      exact ⟨hA.unit, hA.fn, rfl, by simp [hA.live], hA.va, hA.temps, hA.tmps⟩
    | allocUB hs hn =>
      rw [hA.fn] at hs hn
      simp only [rawFn_slotDecl, allocSlots_rawFn, hA.unit, hA.slots] at hs hn
      exact ⟨_, .allocUB hs hn, .inl ⟨trivial, rfl⟩⟩
  | free ss =>
    cases h with
    | free =>
      refine ⟨_, .free, .inr ⟨_, _, _, _, _, rfl, by rw [hA.instances], ?_, hS, rfl, rfl, rfl⟩⟩
      exact ⟨hA.unit, hA.fn, hA.slots, by simp [hA.live], hA.va, hA.temps, hA.tmps⟩
  | dynAlloc s n dims =>
    have hn : ∀ y ∈ exprVars n, aR.temps y = a.temps y := fun y hy => hu y (by simp [Inst.uses, hy])
    have hd : ∀ y ∈ dims.flatMap exprVars, aR.temps y = a.temps y := fun y hy => hu y (by simp_all [Inst.uses])
    have hD : evalDims (instrSem.eval (aR.ctx gsR) aR.temps) dims = evalDims (instrSem.eval (a.ctx gs) a.temps) dims := by
      rw [hA.ctx hG]; exact evalDims_agree hd
    cases h with
    | dynAlloc h1 h2 h3 h4 h5 =>
      rw [hG.evalE hA n hn] at h1; rw [hD] at h3
      rw [hA.fn, rawFn_dynDecl] at h2
      have et : aR.fn.tables = a.fn.tables := by rw [hA.fn, rawFn_tables]
      simp only [et, hA.unit] at h4 h5 ⊢
      refine ⟨_, .dynAlloc h1 h2 h3 h4 h5, .inr ⟨_, _, _, _, _, rfl, rfl, ?_, hS, rfl, rfl, rfl⟩⟩
      exact ⟨rfl, hA.fn, by simp [hA.slots], by simp [hA.live], hA.va, hA.temps, hA.tmps⟩
    | dynAllocUB h1 h2 =>
      rw [hG.evalE hA n hn, hD] at h2
      rw [hA.fn, rawFn_dynDecl] at h1
      simp only [hA.fn, rawFn_tables, hA.unit] at h2
      exact ⟨_, .dynAllocUB h1 h2, .inl ⟨trivial, rfl⟩⟩
  | alloca x n =>
    have hn : ∀ y ∈ exprVars n, aR.temps y = a.temps y := hu
    cases h with
    | alloca h1 h2 =>
      rw [hG.evalE hA n hn] at h1
      refine ⟨_, .alloca h1 h2, .inr ⟨_, _, _, _, _, rfl, rfl, ?_, hS, rfl, rfl, rfl⟩⟩
      exact ⟨hA.unit, hA.fn, hA.slots, by simp [hA.live], hA.va, (hA.set _ _).temps, hA.tmps⟩
    | allocaUB h1 =>
      rw [hG.evalE hA n hn] at h1
      exact ⟨_, .allocaUB h1, .inl ⟨trivial, rfl⟩⟩
  | callMem => exact absurd rfl (hnm _ _ _ _ _ _)
  | endFull =>
    cases h with
    | endFull =>
      refine ⟨_, .endFull, .inr ⟨_, _, _, _, _, rfl, by rw [hA.tmps], ?_, hS, rfl, rfl, rfl⟩⟩
      exact ⟨hA.unit, hA.fn, hA.slots, hA.live, hA.va, hA.temps, rfl⟩


/-- **A source step of an instruction the rewrite keeps, other than a
call, has a raw step.** -/
theorem inst_fwd {E : EnvSpec} {log : List Event} {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {i : Inst}
    (hnc : ∀ dst f sig args, i ≠ .op (.call dst f sig args))
    (hnm : ∀ x f sig n al args, i ≠ .callMem x f sig n al args) (hu : ∀ y ∈ i.uses, aR.temps y = a.temps y)
    {rest restR : List Inst} {term : Term} {stk stkR : List Cfg.Frame} {m : Mem}
    {l : Option Event} {s' : Cfg.State}
    (h : Cfg.Step instrSem gs E log (.run (i :: rest) term a stk m) l s') :
    ∃ l' sR', Cfg.Step instrSem gsR E log (.run (i :: restR) term aR stkR m) l' sR' := by
  cases i with
  | op ins =>
    have hu' : ∀ x ∈ instrUses ins, aR.temps (rmap idR x) = a.temps x := hu
    cases h with
    | op hc hv he =>
      obtain ⟨ρ', he', -⟩ := step_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' he
      rw [renI_idR] at he'
      exact ⟨_, _, .op hc hv (by rw [hA.ctx hG]; exact he')⟩
    | opUB hc hv hn ha =>
      refine ⟨_, _, .opUB hc hv ?_ ?_⟩
      · rintro ⟨ρ', m', he⟩
        rw [hA.ctx hG] at he
        obtain ⟨ρs', he', -⟩ := step_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact he)
        exact hn ⟨ρs', m', he'⟩
      · rintro ⟨ev, ρ', m', he, hx⟩
        rw [hA.ctx hG] at hx
        obtain ⟨ρs', hx', -⟩ := avstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
        exact ha ⟨ev, ρs', m', he, hx'⟩
    | vaArgPlacedUB hva hrm hn =>
      refine ⟨_, _, .vaArgPlacedUB hva hrm ?_⟩
      rintro ⟨ρ', m', he⟩
      rw [hA.ctx hG] at he
      obtain ⟨ρs', he', -⟩ := step_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact he)
      exact hn ⟨ρs', m', he'⟩
    | vol hv he hx =>
      obtain ⟨ρ', hx', -⟩ := vstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
      rw [renI_idR] at hx'
      exact ⟨_, _, .vol hv he (by rw [hA.ctx hG]; exact hx')⟩
    | atomVol hv he hx =>
      obtain ⟨ρ', hx', -⟩ := avstep_ren' (u := idR) (d := idR) (X := a.ctx gs) hu' hx
      rw [renI_idR] at hx'
      exact ⟨_, _, .atomVol hv he (by rw [hA.ctx hG]; exact hx')⟩
    | volUB hv hn =>
      refine ⟨_, _, .volUB hv ?_⟩
      rintro ⟨ev, ρ', m', he, hx⟩
      rw [hA.ctx hG] at hx
      obtain ⟨ρs', hx', -⟩ := vstep_ren (u := idR) (d := idR) hu' (by rw [renI_idR]; exact hx)
      exact hn ⟨ev, ρs', m', he, hx'⟩
    | call => exact absurd rfl (hnc _ _ _ _)
    | callUB => exact absurd rfl (hnc _ _ _ _)
  | alloc ss =>
    cases h with
    | alloc hA' =>
      refine ⟨_, _, .alloc (by rw [hA.fn, allocSlots_rawFn, hA.unit, hA.slots]; exact hA')⟩
    | allocUB hs hn =>
      refine ⟨_, _, .allocUB (by rw [hA.fn]; simpa using hs) ?_⟩
      rw [hA.fn, hA.unit, hA.slots]
      simpa only [allocSlots_rawFn] using hn
  | free ss => cases h with | free => exact ⟨_, _, .free⟩
  | dynAlloc s n dims =>
    have hn : ∀ y ∈ exprVars n, aR.temps y = a.temps y := fun y hy => hu y (by simp [Inst.uses, hy])
    have hd : ∀ y ∈ dims.flatMap exprVars, aR.temps y = a.temps y := fun y hy => hu y (by simp_all [Inst.uses])
    have hD : evalDims (instrSem.eval (aR.ctx gsR) aR.temps) dims = evalDims (instrSem.eval (a.ctx gs) a.temps) dims := by
      rw [hA.ctx hG]; exact evalDims_agree hd
    have et : aR.fn.tables = a.fn.tables := by rw [hA.fn, rawFn_tables]
    cases h with
    | dynAlloc h1 h2 h3 h4 h5 =>
      refine ⟨_, _, .dynAlloc (by rw [hG.evalE hA n hn]; exact h1) (by rw [hA.fn, rawFn_dynDecl]; exact h2)
        (by rw [hD]; exact h3) (by simp only [et]; exact h4) (by simp only [et, hA.unit]; exact h5)⟩
    | dynAllocUB h1 h2 =>
      refine ⟨_, _, .dynAllocUB (by rw [hA.fn, rawFn_dynDecl]; exact h1) ?_⟩
      rw [hG.evalE hA n hn, hD]; simp only [et, hA.unit]; exact h2
  | alloca x n =>
    have hn : ∀ y ∈ exprVars n, aR.temps y = a.temps y := hu
    cases h with
    | alloca h1 h2 => exact ⟨_, _, .alloca (by rw [hG.evalE hA n hn]; exact h1) h2⟩
    | allocaUB h1 => exact ⟨_, _, .allocaUB (by rw [hG.evalE hA n hn]; exact h1)⟩
  | callMem => exact absurd rfl (hnm _ _ _ _ _ _)
  | endFull => cases h with | endFull => exact ⟨_, _, .endFull⟩
end

/-! ### After a step -/

/-- Each record's flag is its activation's (`En` of its unit and
function), as `FlowSound` says. -/
def Flags (En : Nat → Func → Bool) (cs : List Code) (ts : List Trk) : Prop :=
  F2 (fun (x : Code) (t : Trk) => t.rw = En x.act.unit x.act.fn) cs ts

theorem flags_of_flowSound {En : Nat → Func → Bool} {s : Cfg.State} {ts : List Trk} (h : FlowSound En s ts) :
    Flags En (codesOf s) ts := by
  have h' := flowSound_iff.mp h
  clear h
  unfold Flags
  generalize codesOf s = cs at h'
  induction h' with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ha.2.1 ih

/-- **After a step from `s` with records `ts`**, the states `s'` and
`sR'` match with some records at the points `Ssa.adv` gives, of the
flags `FlowSound` asks. -/
def Post (En : Nat → Func → Bool) (gs : List Cfg.Unit) (s : Cfg.State) (ts : List Trk) (s' sR' : Cfg.State) : Prop :=
  ∃ ts', ts'.map (·.pt) = Ssa.adv gs s (ts.map (·.pt)) s' ∧ Flags En (codesOf s') ts' ∧ ShapeM s' sR' ∧
    CodesM (codesOf s') ts' (codesOf sR')

theorem codesM_recsL {En : Nat → Func → Bool} : ∀ {cs : List Code} {ts : List Trk} {csR : List Code},
    Flags En cs ts → CodesM cs ts csR → CodesM cs (recsL En (ts.map (·.pt)) cs csR) csR
  | [], [], [], _, _ => trivial
  | x :: cs, t :: ts, xR :: csR, .cons hf hF, ⟨hc, hC⟩ => by
    simp only [List.map_cons, recsL_cons]
    exact ⟨by rw [← hf]; exact hc, codesM_recsL hF hC⟩
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => h.elim

/-- **`Post` gives the match** of the records read off the raw state. -/
theorem Post.match {En : Nat → Func → Bool} {gs : List Cfg.Unit} {s : Cfg.State} {ts : List Trk}
    {s' sR' : Cfg.State} (h : Post En gs s ts s' sR') :
    Match En s' (recsOf En (Ssa.adv gs s (ts.map (·.pt)) s') s' sR') sR' := by
  obtain ⟨ts', hp, hF, hS, hC⟩ := h
  refine ⟨hS, by simp only [recsL_pt, recsOf], ?_⟩
  rw [← hp]
  exact codesM_recsL hF hC

/-- `Post` into the same terminal state. -/
theorem post_fin {En : Nat → Func → Bool} {gs : List Cfg.Unit} {s s' : Cfg.State} {ts : List Trk} (h : Fin s') :
    Post En gs s ts s' s' := by
  refine ⟨[], ?_, ?_, (match_fin h).1, (match_fin h).2⟩
  · cases s' <;> simp_all [Fin, Ssa.adv]
  · rw [Fin.codes h]; exact .nil

/-! ### Terminators -/

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

theorem RawRel.take_back {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {e : Edge}
    (hu : ∀ y ∈ e.uses, aR.temps y = a.temps y) {blkR : Cfg.Block} {aR' : Cfg.Act}
    (h : Take instrSem gsR aR e blkR aR') :
    ∃ blk vs, Take instrSem gs a e blk (a.enter blk vs) ∧
      blkR = { blk with body := rawBody rw a.fn e.target 0 blk.body } ∧ aR' = aR.enter blkR vs := by
  obtain ⟨hb, vs, hv, hl, rfl⟩ := h
  rw [hA.fn, rawFn_block] at hb
  obtain ⟨blk, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [hG.evalArgs hA _ hu] at hv
  exact ⟨blk, vs, ⟨hb', vs, hv, hl, rfl⟩, rfl, rfl⟩

theorem RawRel.take_fwd {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {e : Edge}
    (hu : ∀ y ∈ e.uses, aR.temps y = a.temps y) {blk : Cfg.Block} {a' : Cfg.Act}
    (h : Take instrSem gs a e blk a') :
    ∃ blkR aR', Take instrSem gsR aR e blkR aR' := by
  obtain ⟨hb, vs, hv, hl, rfl⟩ := h
  refine ⟨{ blk with body := rawBody rw a.fn e.target 0 blk.body }, _, ?_, vs, ?_, hl, rfl⟩
  · rw [hA.fn, rawFn_block, hb]; rfl
  · rw [hG.evalArgs hA _ hu]; exact hv

omit hG in
/-- The match after entering a block. -/
theorem post_enter {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {l : IR.Label} {blk : Cfg.Block} (vs : List Val)
    {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem} (hS : StkM tr stk stkR)
    (hFl : Flags En (stk.map codesOf.frameCode) tr) (hrw : rw = En a.unit a.fn) (ρt : Cfg.Temps) :
    Flags En (codesOf (.run blk.body blk.term (a.enter blk vs) stk m)) (⟨(l, 0), rw, ρt⟩ :: tr) ∧
    ShapeM (.run blk.body blk.term (a.enter blk vs) stk m)
      (.run (rawBody rw a.fn l 0 blk.body) blk.term (aR.enter { blk with body := rawBody rw a.fn l 0 blk.body } vs) stkR m) ∧
    CodesM (codesOf (.run blk.body blk.term (a.enter blk vs) stk m)) (⟨(l, 0), rw, ρt⟩ :: tr)
      (codesOf (.run (rawBody rw a.fn l 0 blk.body) blk.term
        (aR.enter { blk with body := rawBody rw a.fn l 0 blk.body } vs) stkR m)) := by
  obtain ⟨hK, hC⟩ := stkM_iff.mp hS
  exact ⟨.cons hrw hFl, ⟨rfl, hK⟩, ⟨hA.enter _ _ rfl vs, rfl, rfl, by simp [Code.flowPos, Act.enter]⟩, hC⟩

/-- **A raw terminator's step is the source's.** -/
theorem term_back {E : EnvSpec} {log : List Event} {a aR : Cfg.Act} {t : Trk} (hA : ActM t.rw a aR) {term : Term}
    (hu : ∀ y ∈ term.uses, aR.temps y = a.temps y) {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    (hS : StkM tr stk stkR) (hFl : Flags En (codesOf (.run [] term a stk m)) (t :: tr))
    {l : Option Event} {sR' : Cfg.State}
    (h : Cfg.Step instrSem gsR E log (.run [] term aR stkR m) l sR') :
    ∃ s', Cfg.Step instrSem gs E log (.run [] term a stk m) l s' ∧ Post En gs (.run [] term a stk m) (t :: tr) s' sR' := by
  obtain ⟨hrw, hFt⟩ : t.rw = En a.unit a.fn ∧ Flags En (stk.map codesOf.frameCode) tr := by
    cases hFl with | cons h1 h2 => exact ⟨h1, h2⟩
  clear hFl
  cases term with
  | jump e =>
    cases h with
    | jump ht =>
      obtain ⟨blk, vs, ht', rfl, rfl⟩ := hG.take_back hA hu ht
      refine ⟨_, .jump ht', ⟨(e.target, 0), t.rw, t.temps⟩ :: tr, by simp [Ssa.adv], ?_⟩
      exact post_enter hA vs hS hFt hrw _
    | edgeUB he =>
      rw [hG.evalArgs hA _ hu] at he
      exact ⟨_, .edgeUB he, post_fin trivial⟩
  | branch c tE fE =>
    have hc : ∀ y ∈ exprVars c, aR.temps y = a.temps y := fun y hy => hu y (by simp [Term.uses, hy])
    have he : ∀ b : Bool, ∀ y ∈ (if b then tE else fE).uses, aR.temps y = a.temps y := fun b y hy =>
      hu y (CmpBr.edge_uses_branch (c := c) b y hy)
    cases h with
    | branch hv ht hT =>
      rw [hG.evalE hA c hc] at hv
      obtain ⟨blk, vs, ht', rfl, rfl⟩ := hG.take_back hA (he _) hT
      refine ⟨_, .branch hv ht ht', ⟨(_, 0), t.rw, t.temps⟩ :: tr, ?_, post_enter hA vs hS hFt hrw _⟩
      have hv' : instrSem.eval (a.ctx gs) a.temps c = some _ := hv
      simp only [List.map_cons, Ssa.adv, hv', Option.bind_some, ht]
    | branchUB hn => exact ⟨_, .branchUB fun v hv => hn v (by rw [hG.evalE hA c hc]; exact hv), post_fin trivial⟩
    | branchEdgeUB hv ht hE =>
      rw [hG.evalE hA c hc] at hv
      rw [hG.evalArgs hA _ (he _)] at hE
      exact ⟨_, .branchEdgeUB hv ht hE, post_fin trivial⟩
  | ret r first =>
    have hr := hG.retVal hA hu
    cases h with
    | @retInternal _ _ _ dst _ _ _ _ _ v hv hi =>
      cases tr with
      | nil => cases hS
      | cons t₁ tr₁ =>
      cases hS with
      | cons hf hS =>
        cases hf with
        | @internal _ body₀ _ a₀ _ _ hA₀ hb₀ =>
          rw [hr] at hv
          subst hb₀
          cases hFt with | cons hrw₁ hFl₁ =>
          rw [hA.retAll]
          refine ⟨_, .retInternal hv hi, ⟨(t₁.pt.1, t₁.pt.2 + 1), t₁.rw, Temps.init⟩ :: tr₁, by simp [Ssa.adv], ?_, ?_, ?_⟩
          · exact .cons (by simp only [setDst_unit, setDst_fn]; exact hrw₁) hFl₁
          · exact ⟨rfl, (stkM_iff.mp hS).1⟩
          · exact ⟨⟨by simpa using hA₀.setDst dst v, rfl, rfl, by simp [Code.flowPos]⟩, (stkM_iff.mp hS).2⟩
    | retIndetUB hv hi =>
      cases hS with
      | cons hf hS =>
        cases hf with
        | internal hA₀ hb₀ =>
          rw [hr] at hv
          exact ⟨_, .retIndetUB hv hi, post_fin trivial⟩
    | retOut hn hv ha hx hrs hsn =>
      rw [hr] at hv
      rw [hA.fn, rawFn_resBytes, rawFn_sig] at ha
      rw [hA.retAll] at hx
      refine ⟨_, .retOut ((notInternal_stkM hS).mp hn) hv ha hx hrs hsn, tr, by simp [Ssa.adv], ?_, ?_, ?_⟩
      · simpa [codesOf, frameCode_recordEv] using hFt
      · exact ⟨rfl, (stkM_iff.mp (recordEv_stkM hS _)).1⟩
      · exact (stkM_iff.mp (recordEv_stkM hS _)).2
    | retOutRefused hn hv ha hx hno =>
      rw [hr] at hv
      rw [hA.fn, rawFn_resBytes, rawFn_sig] at ha hno
      rw [hA.retAll] at hx hno
      exact ⟨_, .retOutRefused ((notInternal_stkM hS).mp hn) hv ha hx hno, post_fin trivial⟩
    | retOutUB hn hv ha =>
      rw [hr] at hv
      rw [hA.fn, rawFn_resBytes, rawFn_sig] at ha
      exact ⟨_, .retOutUB ((notInternal_stkM hS).mp hn) hv ha, post_fin trivial⟩
    | retUB hv =>
      rw [hr] at hv
      exact ⟨_, .retUB hv, post_fin trivial⟩
  | trap =>
    cases h with
    | trap => exact ⟨_, .trap, post_fin trivial⟩

/-- **A source terminator's step has a raw one.** -/
theorem term_fwd {E : EnvSpec} {log : List Event} {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR) {term : Term}
    (hu : ∀ y ∈ term.uses, aR.temps y = a.temps y) {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    (hS : StkM tr stk stkR) {l : Option Event} {s' : Cfg.State}
    (h : Cfg.Step instrSem gs E log (.run [] term a stk m) l s') :
    ∃ l' sR', Cfg.Step instrSem gsR E log (.run [] term aR stkR m) l' sR' := by
  cases term with
  | jump e =>
    cases h with
    | jump ht =>
      obtain ⟨_, _, ht'⟩ := hG.take_fwd hA hu ht
      exact ⟨_, _, .jump ht'⟩
    | edgeUB he => exact ⟨_, _, .edgeUB (by rw [hG.evalArgs hA _ hu]; exact he)⟩
  | branch c tE fE =>
    have hc : ∀ y ∈ exprVars c, aR.temps y = a.temps y := fun y hy => hu y (by simp [Term.uses, hy])
    have he : ∀ b : Bool, ∀ y ∈ (if b then tE else fE).uses, aR.temps y = a.temps y := fun b y hy =>
      hu y (CmpBr.edge_uses_branch (c := c) b y hy)
    cases h with
    | branch hv ht hT =>
      obtain ⟨_, _, hT'⟩ := hG.take_fwd hA (he _) hT
      exact ⟨_, _, .branch (by rw [hG.evalE hA c hc]; exact hv) ht hT'⟩
    | branchUB hn => exact ⟨_, _, .branchUB fun v hv => hn v (by rw [hG.evalE hA c hc] at hv; exact hv)⟩
    | branchEdgeUB hv ht hE =>
      exact ⟨_, _, .branchEdgeUB (by rw [hG.evalE hA c hc]; exact hv) ht (by rw [hG.evalArgs hA _ (he _)]; exact hE)⟩
  | ret r first =>
    have hr := hG.retVal hA hu
    cases h with
    | retInternal hv hi =>
      cases hS with
      | cons hf _ =>
        cases hf with
        | internal _ _ => exact ⟨_, _, .retInternal (by rw [hr]; exact hv) hi⟩
    | retIndetUB hv hi =>
      cases hS with
      | cons hf _ =>
        cases hf with
        | internal _ _ => exact ⟨_, _, .retIndetUB (by rw [hr]; exact hv) hi⟩
    | retOut hn hv ha hx hrs hsn =>
      exact ⟨_, _, .retOut ((notInternal_stkM hS).mpr hn) (by rw [hr]; exact hv)
        (by rw [hA.fn, rawFn_resBytes, rawFn_sig]; exact ha) (by rw [hA.retAll]; exact hx) hrs hsn⟩
    | retOutRefused hn hv ha hx hno =>
      exact ⟨_, _, .retOutRefused ((notInternal_stkM hS).mpr hn) (by rw [hr]; exact hv)
        (by rw [hA.fn, rawFn_resBytes, rawFn_sig]; exact ha) (by rw [hA.retAll]; exact hx)
        (by rw [hA.fn, rawFn_resBytes, rawFn_sig, hA.retAll]; exact hno)⟩
    | retOutUB hn hv ha =>
      exact ⟨_, _, .retOutUB ((notInternal_stkM hS).mpr hn) (by rw [hr]; exact hv)
        (by rw [hA.fn, rawFn_resBytes, rawFn_sig]; exact ha)⟩
    | retUB hv => exact ⟨_, _, .retUB (by rw [hr]; exact hv)⟩
  | trap =>
    cases h with
    | trap => exact ⟨_, _, .trap⟩

end

/-! ### Calls -/

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

/-- **A raw call is the source's**, the callee's raw function the raw
program's. -/
theorem call_back {log : List Event} {a aR : Cfg.Act} {t : Trk} (hA : ActM t.rw a aR)
    {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr} {rest : List Inst} {term : Term}
    {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem} {l : Option Event} {sR' : Cfg.State}
    (hu : ∀ y ∈ instrUses (.call dst f sig args), aR.temps y = a.temps y) (hS : StkM tr stk stkR)
    (hFl : Flags En (codesOf (.run (.op (.call dst f sig args) :: rest) term a stk m)) (t :: tr))
    (h : CallStep instrSem gsR log aR dst f sig args (rawBody t.rw a.fn t.pt.1 (t.pt.2 + 1) rest) term stkR m l sR') :
    ∃ s', CallStep instrSem gs log a dst f sig args rest term stk m l s' ∧
      Post En gs (.run (.op (.call dst f sig args) :: rest) term a stk m) (t :: tr) s' sR' := by
  simp only [instrUses, List.mem_append] at hu
  have hf := hG.callee hA (fun y hy => hu y (.inl hy))
  have hv := hG.evalArgs hA args (fun y hy => hu y (.inr hy))
  obtain ⟨hrw, hFt⟩ : t.rw = En a.unit a.fn ∧ Flags En (stk.map codesOf.frameCode) tr := by
    cases hFl with | cons h1 h2 => exact ⟨h1, h2⟩
  obtain ⟨hK, hC⟩ := stkM_iff.mp hS
  cases h with
  | @internal p vs b blk u sym fn' σ m' bs ebR va bva m'' hp hvs hn hb ha hkd hfn hs hi hbp hva he =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hG.funcIn] at hfn
    obtain ⟨fn, hfn', rfl⟩ := Option.map_eq_some_iff.mp hfn
    rw [rawFn_entry, rawFn_block] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [rawFn_va, rawFn_sig, rawFn_params', rawFn_slotArgs, bindParams_rawFn] at hs hbp hva
    rw [hA.unit] at hva
    refine ⟨_, .internal hp hvs hn hb ha hkd hfn' hs hi hbp hva he',
      ⟨(fn.entry, 0), En u fn, Temps.init⟩ :: ⟨t.pt, t.rw, t.temps⟩ :: tr, ?_, ?_, ?_, ?_⟩
    · simp [Ssa.adv, Cfg.Act.start]
    · exact .cons rfl (.cons hrw hFt)
    · exact ⟨rfl, .cons trivial hK⟩
    · refine ⟨⟨actM_start _ u fn σ bva vs va, rfl, rfl, by simp [Code.flowPos, Cfg.Act.start]⟩,
        ⟨hA, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode]⟩, hC⟩
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hG.decls] at hsig
    refine ⟨_, .external hp hvs hn hb ha hkd hsig habi hl hx hrs, ⟨t.pt, t.rw, t.temps⟩ :: tr, by simp [Ssa.adv], ?_, ?_, ?_⟩
    · exact .cons hrw hFt
    · exact ⟨rfl, .cons ⟨rfl, rfl, rfl, rfl⟩ hK⟩
    · exact ⟨⟨hA, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode]⟩, hC⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hG.decls] at hsig
    exact ⟨_, .placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno, post_fin trivial⟩

/-- **A source call has a raw one.** -/
theorem call_fwd {log : List Event} {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR)
    {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr} {rest restR : List Inst} {term : Term}
    {stk stkR : List Cfg.Frame} {m : Mem} {l : Option Event} {s' : Cfg.State}
    (hu : ∀ y ∈ instrUses (.call dst f sig args), aR.temps y = a.temps y)
    (h : CallStep instrSem gs log a dst f sig args rest term stk m l s') :
    ∃ sR', CallStep instrSem gsR log aR dst f sig args restR term stkR m l sR' := by
  simp only [instrUses, List.mem_append] at hu
  have hf := hG.callee hA (fun y hy => hu y (.inl hy))
  have hv := hG.evalArgs hA args (fun y hy => hu y (.inr hy))
  cases h with
  | @internal p vs b blk u sym fn σ m' bs eb va bva m'' hp hvs hn hb ha hkd hfn hs hi hbp hva he =>
    exact ⟨_, .internal (u := u) (fn := rawFn (En u fn) fn) (eb := { eb with body := rawBody (En u fn) fn fn.entry 0 eb.body })
      (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hG.funcIn, hfn]; rfl)
      (by simpa using hs) hi (by simpa [bindParams_rawFn] using hbp) (by simpa [hA.unit] using hva)
      (by rw [rawFn_entry, rawFn_block, he]; rfl)⟩
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs =>
    exact ⟨_, .external (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hG.decls]; exact hsig)
      habi hl hx hrs⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    exact ⟨_, .placeRefused (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd
      (by rw [hG.decls]; exact hsig) hsa habi hl hx hno⟩

/-- **A raw `callMem` is the source's**, as a call. -/
theorem callMem_back {log : List Event} {a aR : Cfg.Act} {t : Trk} (hA : ActM t.rw a aR)
    {x : Temp .ptr} {f : Callee} {sig : Sig} {n al : Nat} {args : List AExpr} {rest : List Inst} {term : Term}
    {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem} {l : Option Event} {sR' : Cfg.State}
    (hu : ∀ y ∈ (Inst.callMem x f sig n al args).uses, aR.temps y = a.temps y) (hS : StkM tr stk stkR)
    (hFl : Flags En (codesOf (.run (.callMem x f sig n al args :: rest) term a stk m)) (t :: tr))
    (h : CallMemStep instrSem gsR log aR x f sig n al args (rawBody t.rw a.fn t.pt.1 (t.pt.2 + 1) rest) term stkR m
      l sR') :
    ∃ s', CallMemStep instrSem gs log a x f sig n al args rest term stk m l s' ∧
      Post En gs (.run (.callMem x f sig n al args :: rest) term a stk m) (t :: tr) s' sR' := by
  simp only [Inst.uses, List.mem_append] at hu
  have hf := hG.callee hA (fun y hy => hu y (.inl hy))
  have hv := hG.evalArgs hA args (fun y hy => hu y (.inr hy))
  obtain ⟨hrw, hFt⟩ : t.rw = En a.unit a.fn ∧ Flags En (stk.map codesOf.frameCode) tr := by
    cases hFl with | cons h1 h2 => exact ⟨h1, h2⟩
  obtain ⟨hK, hC⟩ := stkM_iff.mp hS
  cases h with
  | @internal p vs b blk u sym fn' m₀ bt σ m' bs ebR hp hvs hn hb ha hkd hfn hva hs hi hal hcons hbp he =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hG.funcIn] at hfn
    obtain ⟨fn, hfn', rfl⟩ := Option.map_eq_some_iff.mp hfn
    rw [rawFn_entry, rawFn_block] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [rawFn_va, rawFn_sig, rawFn_params', rawFn_slotArgs, bindParams_rawFn] at hs hbp hva
    refine ⟨_, .internal hp hvs hn hb ha hkd hfn' hva hs hi hal hcons hbp he',
      ⟨(fn.entry, 0), En u fn, Temps.init⟩ :: ⟨t.pt, t.rw, t.temps⟩ :: tr, ?_, ?_, ?_, ?_⟩
    · simp [Ssa.adv, Cfg.Act.start]
    · exact .cons rfl (.cons hrw hFt)
    · exact ⟨rfl, .cons trivial hK⟩
    · refine ⟨⟨actM_start _ u fn σ bs _ none, rfl, rfl, by simp [Code.flowPos, Cfg.Act.start]⟩,
        ⟨hA.withRes x bt, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode, Act.withRes]⟩, hC⟩
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hG.decls] at hsig
    refine ⟨_, .external hp hvs hn hb ha hkd hsig habi hl hx hrs hal hrv hbt, ⟨t.pt, t.rw, t.temps⟩ :: tr,
      by simp [Ssa.adv], ?_, ?_, ?_⟩
    · exact .cons hrw hFt
    · exact ⟨rfl, .cons ⟨rfl, rfl, rfl, rfl⟩ hK⟩
    · exact ⟨⟨hA.withRes x _, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode, Act.withRes]⟩, hC⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hG.decls] at hsig
    exact ⟨_, .placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno, post_fin trivial⟩
  | placeMemRefused hp hvs hn hb ha hkd hsig habi hl hx hrs hal hno =>
    rw [hf] at hp; rw [hv] at hvs
    rw [hG.decls] at hsig
    exact ⟨_, .placeMemRefused hp hvs hn hb ha hkd hsig habi hl hx hrs hal hno, post_fin trivial⟩

/-- **A source `callMem` has a raw one.** -/
theorem callMem_fwd {log : List Event} {rw : Bool} {a aR : Cfg.Act} (hA : ActM rw a aR)
    {x : Temp .ptr} {f : Callee} {sig : Sig} {n al : Nat} {args : List AExpr} {rest restR : List Inst}
    {term : Term} {stk stkR : List Cfg.Frame} {m : Mem} {l : Option Event} {s' : Cfg.State}
    (hu : ∀ y ∈ (Inst.callMem x f sig n al args).uses, aR.temps y = a.temps y)
    (h : CallMemStep instrSem gs log a x f sig n al args rest term stk m l s') :
    ∃ sR', CallMemStep instrSem gsR log aR x f sig n al args restR term stkR m l sR' := by
  simp only [Inst.uses, List.mem_append] at hu
  have hf := hG.callee hA (fun y hy => hu y (.inl hy))
  have hv := hG.evalArgs hA args (fun y hy => hu y (.inr hy))
  cases h with
  | @internal p vs b blk u sym fn m₀ bt σ m' bs eb hp hvs hn hb ha hkd hfn hva hs hi hal hcons hbp he =>
    exact ⟨_, .internal (u := u) (fn := rawFn (En u fn) fn) (eb := { eb with body := rawBody (En u fn) fn fn.entry 0 eb.body })
      (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hG.funcIn, hfn]; rfl)
      (by simpa using hva) (by simpa using hs) hi hal hcons (by simpa [bindParams_rawFn] using hbp)
      (by rw [rawFn_entry, rawFn_block, he]; rfl)⟩
  | external hp hvs hn hb ha hkd hsig habi hl hx hrs hal hrv hbt =>
    exact ⟨_, .external (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd (by rw [hG.decls]; exact hsig)
      habi hl hx hrs hal hrv hbt⟩
  | placeRefused hp hvs hn hb ha hkd hsig hsa habi hl hx hno =>
    exact ⟨_, .placeRefused (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd
      (by rw [hG.decls]; exact hsig) hsa habi hl hx hno⟩
  | placeMemRefused hp hvs hn hb ha hkd hsig habi hl hx hrs hal hno =>
    exact ⟨_, .placeMemRefused (by rw [hf]; exact hp) (by rw [hv]; exact hvs) hn hb ha hkd
      (by rw [hG.decls]; exact hsig) habi hl hx hrs hal hno⟩

/-! ### The environment -/

/-- **A raw step of the environment is the source's.** -/
theorem wait_back {E : EnvSpec} {log : List Event} {ts : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    (hS : StkM ts stk stkR) (hFl : Flags En (codesOf (.wait stk m)) ts) {l : Option Event} {sR' : Cfg.State}
    (h : Cfg.Step instrSem gsR E log (.wait stkR m) l sR') :
    ∃ s', Cfg.Step instrSem gs E log (.wait stk m) l s' ∧ Post En gs (.wait stk m) ts s' sR' := by
  simp only [codesOf_wait] at hFl
  cases h with
  | @extRet _ _ _ _ dst _ _ _ _ _ _ _ _ _ v hops habi hbr =>
    cases hS with
    | @cons t tr _ _ _ _ hf hS =>
      cases hf with
      | @pending _ _ _ _ _ body _ a _ _ hA hb =>
        subst hb
        cases hFl with | cons hrw hFt =>
        obtain ⟨hK, hC⟩ := stkM_iff.mp hS
        refine ⟨_, .extRet hops habi hbr, ⟨(t.pt.1, t.pt.2 + 1), t.rw, Temps.init⟩ :: tr, ?_, ?_, ?_, ?_⟩
        · simp only [Ssa.adv, List.length_cons, List.map_cons]
          simp
        · exact .cons (by simp only [setDst_unit, setDst_fn]; exact hrw) hFt
        · exact ⟨rfl, hK⟩
        · exact ⟨⟨hA.setDst dst v, rfl, rfl, by simp [Code.flowPos]⟩, hC⟩
  | @callIn _ _ f args ops lo w' u fn' m₁ m₂ vs σ m₃ bs ebR hc ht hops hof hbp he hmt =>
    obtain ⟨fn, ht', rfl⟩ := hG.callInTarget.mp ht
    rw [rawFn_entry, rawFn_block] at he
    obtain ⟨eb, he', rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [rawFn_abiParams, rawFn_params', rawFn_slotArgs, bindParams_rawFn] at hof hbp
    obtain ⟨hK, hC⟩ := stkM_iff.mp (recordEv_stkM hS (.callIn f args ops lo w'))
    refine ⟨_, .callIn ((contractOK_stkM hS _).mp hc) ht' hops hof hbp he' hmt,
      ⟨(fn.entry, 0), En u fn, Temps.init⟩ :: ts, ?_, ?_, ?_, ?_⟩
    · simp [Ssa.adv, Proof.Ssa.length_recordEv, Cfg.Act.start]
    · exact .cons rfl (by simpa [Flags, frameCode_recordEv] using hFl)
    · exact ⟨rfl, hK⟩
    · exact ⟨⟨actM_start (En u fn) u fn σ bs vs none, rfl, rfl, by simp [Code.flowPos, Cfg.Act.start]⟩, hC⟩
  | callInUB hc ht hops hof hn hmt =>
    obtain ⟨fn, ht', rfl⟩ := hG.callInTarget.mp ht
    simp only [rawFn_abiParams] at hof
    exact ⟨_, .callInUB ((contractOK_stkM hS _).mp hc) ht' hops hof
      (fun ⟨σ, m₃, bs, hbp⟩ => hn ⟨σ, m₃, bs, by simpa [bindParams_rawFn] using hbp⟩) hmt, post_fin trivial⟩
  | exit hc hops => exact ⟨_, .exit ((contractOK_stkM hS _).mp hc) hops, post_fin trivial⟩
  | abort hc hops => exact ⟨_, .abort ((contractOK_stkM hS _).mp hc) hops, post_fin trivial⟩
  | envIdle =>
    cases hS with
    | @cons t tr _ _ _ _ hf hS' =>
      cases hf with
      | pending hA hb =>
        obtain ⟨hK, hC⟩ := stkM_iff.mp hS'
        exact ⟨_, .envIdle, t :: tr, by simp [Ssa.adv], by simpa using hFl, ⟨rfl, .cons ⟨rfl, rfl, rfl, rfl⟩ hK⟩,
          ⟨⟨hA, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode, hb]⟩, hC⟩⟩
  | envStep hops =>
    cases hS with
    | @cons t tr _ _ _ _ hf hS' =>
      cases hf with
      | pending hA hb =>
        obtain ⟨hK, hC⟩ := stkM_iff.mp hS'
        exact ⟨_, .envStep hops, t :: tr, by simp [Ssa.adv], by simpa [codesOf.frameCode] using hFl,
          ⟨rfl, .cons ⟨rfl, rfl, rfl, rfl⟩ hK⟩, ⟨⟨hA, rfl, rfl, by simp [Code.flowPos, codesOf.frameCode, hb]⟩, hC⟩⟩
  | envBad hv =>
    exact ⟨_, .envBad ((hG.envViolation hS _ _).mp hv), post_fin trivial⟩

/-- **A source step of the environment has a raw one.** -/
theorem wait_fwd {E : EnvSpec} {log : List Event} {ts : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    (hS : StkM ts stk stkR) {l : Option Event} {s' : Cfg.State}
    (h : Cfg.Step instrSem gs E log (.wait stk m) l s') :
    ∃ l' sR', Cfg.Step instrSem gsR E log (.wait stkR m) l' sR' := by
  cases h with
  | extRet hops habi hbr =>
    cases hS with
    | cons hf _ =>
      cases hf with
      | pending _ _ => exact ⟨_, _, .extRet hops habi hbr⟩
  | @callIn _ _ f args ops lo w' u fn m₁ m₂ vs σ m₃ bs eb hc ht hops hof hbp he hmt =>
    exact ⟨_, _, .callIn (fn := rawFn (En u fn) fn) (eb := { eb with body := rawBody (En u fn) fn fn.entry 0 eb.body })
      ((contractOK_stkM hS _).mpr hc) (hG.callInTarget.mpr ⟨fn, ht, rfl⟩) hops (by simpa using hof)
      (by simpa [bindParams_rawFn] using hbp) (by rw [rawFn_entry, rawFn_block, he]; rfl) hmt⟩
  | @callInUB _ _ f args ops lo w' u fn m₁ m₂ vs hc ht hops hof hn hmt =>
    exact ⟨_, _, .callInUB (fn := rawFn (En u fn) fn) ((contractOK_stkM hS _).mpr hc)
      (hG.callInTarget.mpr ⟨fn, ht, rfl⟩) hops (by simpa using hof)
      (fun h => hn (by obtain ⟨σ, m₃, bs, hbp⟩ := h; exact ⟨σ, m₃, bs, by simpa [bindParams_rawFn] using hbp⟩)) hmt⟩
  | exit hc hops => exact ⟨_, _, .exit ((contractOK_stkM hS _).mpr hc) hops⟩
  | abort hc hops => exact ⟨_, _, .abort ((contractOK_stkM hS _).mpr hc) hops⟩
  | envIdle =>
    cases hS with
    | cons hf _ =>
      cases hf with
      | pending _ _ => exact ⟨_, _, .envIdle⟩
  | envStep hops =>
    cases hS with
    | cons hf _ =>
      cases hf with
      | pending _ _ => exact ⟨_, _, .envStep hops⟩
  | envBad hv => exact ⟨_, _, .envBad ((hG.envViolation hS _ _).mpr hv)⟩

end


/-! ### A replaced load -/

theorem exposeFrags_intsOf (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeFrags_intsOf m l)

/-- The bytes of a determinate value's store decode, without changing the
memory. -/
theorem decode_ex {m : Mem} {t : Sty} {v : Val} {bs : List AByte} (ht : t.isFlt = false) (hd : Determ v)
    (he : Mem.encode (Cfg.chunkOf t) v = some bs) : ∃ v', Mem.Decode m (Cfg.chunkOf t) bs m v' := by
  rcases Proof.Opt.encode_determ ht hd he with ⟨w, s, z, rfl, rfl, rfl⟩ | ⟨p, rfl, rfl, rfl⟩
  · exact ⟨_, .int (exposeFrags_intsOf m _) (Proof.Opt.intBytes_ints m _)⟩
  · exact ⟨_, .ptrWhole (Proof.Opt.wholePtr_frags p)⟩

/-- An access of a block at offset 0 is aligned at a divisor of the
block's alignment. -/
theorem aligned_zero {m : Mem} {b : BlockId} {blk : C.Block} {al : Nat} (hb : m.blocks b = some blk)
    (h : al ∣ blk.align) : Mem.Aligned m (.blk b 0 .whole) al := by
  intro pl hc
  have h' := (hc.1.1 b blk hb).1
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h (Nat.dvd_of_mod_eq_zero h')) (Nat.dvd_zero _))

/-- **A plain or `char` load of a slot holding a determinate value's
bytes** steps, reading that value rounded and keeping the memory, given
that the slot's instance is a live object, the access's bounds and
alignment, and the block's lack of volatile bits. -/
theorem load_slot_step {m : Mem} {X : Cfg.Ctx} {ρ : Cfg.Temps} {t : Sty} {x : Temp t} {s : SlotId} {al : Nat}
    {k : LoadKind} (hk : k = .plain ∨ k = .char) {b : BlockId} {blk : C.Block} {v : Val} {bs : List AByte}
    (hs : X.slot s = some b) (hb : m.blocks b = some blk) (hal : blk.alive = true) (hob : blk.isObject = true)
    (hsz : (Cfg.chunkOf t).size ≤ blk.size) (hdv : al ∣ blk.align) (hnv : ∀ j k, ¬ blk.VolatileAt j k)
    (ht : t.isFlt = false) (hd : Determ v) (he : Mem.encode (Cfg.chunkOf t) v = some bs)
    (hbs : Mem.getBytes blk 0 (Cfg.chunkOf t).size = bs) :
    InstrStep X ρ (.load x (.slot s) al k) m (ρ.set ⟨t, x⟩ (Proof.Opt.roundVal t v)) m := by
  have hev : (Expr.slot s).eval X ρ = some (.ptr (.blk b 0 .whole)) := by simp [Expr.eval, hs]
  have hR : Mem.Resolve m (m.norm (.blk b 0 .whole)) (Cfg.chunkOf t).size al b 0 :=
    .blk hb hal hob (by omega) (aligned_zero hb hdv)
  obtain ⟨v', hdec⟩ := decode_ex (m := m) ht hd he
  have hq : ∀ b₁ b₂ i s', (Ptr.blk b 0 .whole) ≠ .amb b₁ b₂ i s' := fun _ _ _ _ h => by cases h
  have hl : Mem.Load m (Cfg.chunkOf t) al (.blk b 0 .whole) b 0 m v' := .mk hR hb (by rw [hbs]; exact hdec)
  obtain ⟨-, rfl⟩ := Proof.Opt.load_roundTrip ht hd he hq hb hbs hl
  have hok : LoadOk X.slot k m b 0 (Cfg.chunkOf t).size :=
    LoadOk.of_noVolHit (by rcases hk with rfl | rfl <;> simp) (NoVolHit.of_none fun blk' hb' => by
      rw [hb] at hb'; cases hb'; exact hnv)
  have hrv : Proof.Opt.roundVal t v ≠ .undef ∧ ∀ bs', Proof.Opt.roundVal t v ≠ .mixed bs' := by
    rcases Proof.Opt.encode_determ ht hd he with ⟨w, s, z, rfl, rfl, -⟩ | ⟨p, rfl, rfl, -⟩ <;>
      simp [Proof.Opt.roundVal]
  rcases hk with rfl | rfl
  · exact .load hev hl hok
  · exact .load hev (Mem.LoadV.ofLoad hl hrv.1 hrv.2) hok


theorem promotable_noVol {t : LeanCFrontend.Ast.QualType} (h : Compile.Opt.promotableType t = true) :
    hasVolatile t = false ∧ topComps t = [] := by
  obtain ⟨ty, q, w⟩ := t
  simp only [Compile.Opt.promotableType, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨-, hv⟩, h⟩ := h
  cases ty <;> simp_all [hasVolatile, topComps]

theorem accessTy_size {d : SlotDecl} {t : Sty} (h : Compile.Opt.accessTy d t = true) : (Cfg.chunkOf t).size = d.size := by
  cases t with
  | flt => simp [Compile.Opt.accessTy] at h
  | _ => simp only [Compile.Opt.accessTy, beq_iff_eq] at h; exact h

/-- **A replaced load**: the raw `set` of the load's destination from the
candidate's temporary is the source's load of the slot, which reads the
value the temporary holds (the `det` bit `replaceable` checks, with the
slot instance's attributes and the candidate's access facts). -/
theorem load_back {gs gsR : List Cfg.Unit} {E : EnvSpec} {log : List Event} {a aR : Cfg.Act} (hA : ActM true a aR) {l : IR.Label}
    {blk : Cfg.Block} (hb : a.fn.block l = some blk) {k : Nat} {ty : Sty} {x : Temp ty} {s : SlotId} {al : Nat}
    {ld : LoadKind} (hi : blk.body[k]? = some (.op (.load x (.slot s) al ld))) {c : Cand}
    (hCs : (candTab (selection a.fn).cands)[s]? = some c) (hty : c.ty = ty) (hk : ld = .plain ∨ ld = .char)
    (hrep : replaceable (candTab (selection a.fn).cands) (stAt a.fn l blk k) s = true)
    {m : Mem} (hF : FlowAt m a aR.temps l k)
    (hSI : ∀ s ∈ Priv.candSlots a.fn, ∀ b, a.slots s = some b → SlotInst m a s b)
    {rest restR : List Inst} {term : Term} {tr : List Trk} {stk stkR : List Cfg.Frame}
    {lb : Option Event} {sR' : Cfg.State} (hS : StkM tr stk stkR)
    (h : Cfg.Step instrSem gsR E log
      (.run (.op (.set x (.temp (promT (Compile.Ssa.modulus a.fn) c ty))) :: restR) term aR stkR m) lb sR') :
    ∃ s', Cfg.Step instrSem gs E log (.run (.op (.load x (.slot s) al ld) :: rest) term a stk m) lb s' ∧
      InstPost true tr a stk rest restR term s' sR' := by
  obtain ⟨hmem, rfl⟩ := Proof.Opt.candTab_get hCs
  subst hty
  have hsel := selection_cands hmem
  obtain ⟨hdet, -⟩ := Proof.Opt.replaceable_det (cand_inj hmem) hrep
  obtain ⟨blk', hb', hFc⟩ := hF
  rw [hb] at hb'; cases hb'
  obtain ⟨b, v, hbs, ⟨bk, hbk, hal, hob⟩, ⟨hdv, bk', bs, hbk', he, hg⟩, hρ⟩ := (hFc c hmem).det hdet
  rw [hbk] at hbk'; cases hbk'
  obtain ⟨d, bk', hd, hbk', hsz, hali, hbty, -, -, -⟩ :=
    hSI c.slot (List.mem_map_of_mem hmem) b hbs
  rw [hbk] at hbk'; cases hbk'
  obtain ⟨-, hd', -, -, -, hpt, hacc⟩ := Proof.Opt.cand_specP hsel hCs
  rw [hd] at hd'; cases hd'
  have hin : Inst.op (.load x (.slot c.slot) al ld) ∈ blk.body := List.mem_of_getElem? hi
  obtain ⟨hal0, hdal⟩ : al ≠ 0 ∧ c.decl.align % al = 0 := by
    rcases (Proof.Opt.occ_spec hsel hCs (l, blk) (Func.block_mem hb)).2 _ hin with h0 | ⟨ins', al', he', hac, h1, h2⟩
    · simp [Compile.Opt.instCount, Compile.Opt.instrCount, Compile.Opt.slotCount] at h0
    · cases he'
      simp only [Compile.Opt.access, true_and] at hac
      split at hac
      · simp only [Option.some.injEq, Prod.mk.injEq] at hac
        obtain ⟨-, rfl⟩ := hac
        exact ⟨h1, h2⟩
      · exact absurd hk ‹_›
  have hnf := accessTy_nf hacc
  obtain ⟨hnv, htc⟩ := promotable_noVol hpt
  have hstep := load_slot_step (X := a.ctx gs) (ρ := a.temps) (x := x) (al := al) hk hbs hbk hal hob
    (by rw [hsz, accessTy_size hacc]; exact Nat.le_refl _) (by rw [hali]; exact Nat.dvd_of_mod_eq_zero hdal)
    (C.TyNoVol.block (C.VolFree.tyNoVol_noComp hnv htc) hbty) hnf hdv he hg
  cases h with
  | op hc hv hI =>
    cases hI with
    | set hev =>
      simp only [Expr.eval, Option.some.injEq] at hev
      subst hev
      refine ⟨_, .op rfl rfl hstep, .inr ⟨_, _, _, _, _, rfl, rfl, ?_, hS, rfl, rfl, rfl⟩⟩
      rw [hρ]
      exact hA.set ⟨c.ty, x⟩ (Proof.Opt.roundVal c.ty v)
  | opUB hc hv hn _ =>
    exact (hn ⟨_, _, InstrStep.set (m := m) rfl⟩).elim
  | vaArgPlacedUB hva => cases hva
  | vol hv => cases hv
  | atomVol hv => simp [Instr.isAtomic] at hv
  | volUB hv => cases hv


/-! ### A certified write -/

/-- A running state. -/
def IsRun : Cfg.State → Prop
  | .run .. => True
  | _ => False

/-- The added `set`'s expression evaluates to the written value rounded. -/
theorem round_eval {ty : Sty} {e : Expr ty} {X : Cfg.Ctx} {ρ : Cfg.Temps} {v : Val} {bs : List AByte}
    (ht : ty.isFlt = false) (hd : Determ v) (hen : Mem.encode (Cfg.chunkOf ty) v = some bs)
    (hv : e.eval X ρ = some v) : (roundExpr ty e).eval X ρ = some (Proof.Opt.roundVal ty v) := by
  rcases Proof.Opt.encode_determ ht hd hen with ⟨w, sg, z, rfl, rfl, -⟩ | ⟨p, rfl, rfl, -⟩
  · simp only [roundExpr, Expr.eval, hv, asInt]; rfl
  · simpa [roundExpr, Proof.Opt.roundVal] using hv

/-- A write's step keeps the temporaries, and its operand has a value
that encodes. -/
theorem write_inst {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : Mem} {ty : Sty} {s : SlotId} {e : Expr ty} {al : Nat}
    {ins : IR.Instr} (hw : ins = .store (.slot s) e al ∨ ins = .init (.slot s) e al) (h : InstrStep X ρ ins m ρ' m') :
    ρ' = ρ ∧ ∃ v bs, e.eval X ρ = some v ∧ Mem.encode (Cfg.chunkOf ty) v = some bs := by
  rcases hw with rfl | rfl
  · cases h with
    | store _ hv hst _ => cases hst with | mk _ _ _ hen => exact ⟨rfl, _, _, hv, hen⟩
  · cases h with
    | init _ hv hst _ _ => cases hst with | mk _ _ hen => exact ⟨rfl, _, _, hv, hen⟩

/-- **A source write's step to a running state** is silent and keeps the
temporaries, its operand's value encoding. -/
theorem write_src {gs : List Cfg.Unit} {E : EnvSpec} {log : List Event} {ty : Sty} {s : SlotId} {e : Expr ty}
    {al : Nat} {ins : IR.Instr} (hw : ins = .store (.slot s) e al ∨ ins = .init (.slot s) e al)
    {rest : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {l : Option Event}
    {body' : List Inst} {term' : Term} {a' : Cfg.Act} {stk' : List Cfg.Frame} {m' : Mem}
    (h : Cfg.Step instrSem gs E log (.run (.op ins :: rest) term a stk m) l (.run body' term' a' stk' m')) :
    l = none ∧ a' = a ∧ ∃ v bs, e.eval (a.ctx gs) a.temps = some v ∧ Mem.encode (Cfg.chunkOf ty) v = some bs := by
  have hnv : isVol ins = false := by rcases hw with rfl | rfl <;> rfl
  have hna : ins.isAtomic = false := by rcases hw with rfl | rfl <;> rfl
  cases h with
  | op _ _ he =>
    obtain ⟨rfl, hv⟩ := write_inst hw he
    exact ⟨rfl, rfl, hv⟩
  | vol hv => rw [hnv] at hv; cases hv
  | atomVol hv => rw [hna] at hv; cases hv
  | call => simp at hw

/-- **The added `set` after a write**: from the raw state after the
write, exactly one step, silent, to the `set`'s value, the written value
rounded. -/
theorem set_step {gsR : List Cfg.Unit} {E : EnvSpec} {log : List Event} {ty : Sty} {x : Temp ty} {e : Expr ty}
    {restR : List Inst} {term : Term} {aR : Cfg.Act} {stkR : List Cfg.Frame} {m : Mem} {w : Val}
    (hev : (roundExpr ty e).eval (aR.ctx gsR) aR.temps = some w) :
    Cfg.Step instrSem gsR E log (.run (.op (.set x (roundExpr ty e)) :: restR) term aR stkR m) none
        (.run restR term { aR with temps := aR.temps.set ⟨ty, x⟩ w } stkR m) ∧
      ∀ l sR', Cfg.Step instrSem gsR E log (.run (.op (.set x (roundExpr ty e)) :: restR) term aR stkR m) l sR' →
        l = none ∧ sR' = .run restR term { aR with temps := aR.temps.set ⟨ty, x⟩ w } stkR m := by
  refine ⟨.op rfl rfl (InstrStep.set hev), fun l sR' h => ?_⟩
  cases h with
  | op _ _ hI =>
    cases hI with
    | set hev' =>
      rw [hev] at hev'; cases hev'
      exact ⟨rfl, rfl⟩
  | opUB _ _ hn _ => exact (hn ⟨_, _, InstrStep.set hev⟩).elim
  | vaArgPlacedUB hva => cases hva
  | vol hv => cases hv
  | atomVol hv => cases hv
  | volUB hv => cases hv


section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

/-- **A certified write's raw steps**: the write's raw step is the
source's; to a terminal state, the same one, and otherwise silent, then
followed by exactly one raw step (the added `set`, silent, of the written
value rounded) to a state matching the source's after the write. -/
theorem write_back {E : EnvSpec} {log : List Event} {a aR : Cfg.Act} (hA : ActM true a aR) {c : Cand}
    (hc : c ∈ (selection a.fn).cands) {s : SlotId} {e : Expr c.ty} {al : Nat} {ins : IR.Instr}
    (hw : ins = .store (.slot s) e al ∨ ins = .init (.slot s) e al) (hnf : c.ty.isFlt = false)
    (hdet : ∀ v, e.eval (a.ctx gs) a.temps = some v → Determ v)
    (hvar : ∀ y ∈ (Inst.op ins).uses, y ∈ a.fn.vars)
    {rest restR : List Inst} {term : Term} {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    {l : Option Event} {sR₁ : Cfg.State} (hS : StkM tr stk stkR)
    (h : Cfg.Step instrSem gsR E log
      (.run (.op ins :: .op (.set (promT (Compile.Ssa.modulus a.fn) c c.ty) (roundExpr c.ty e)) :: restR) term aR stkR m)
      l sR₁) (log' : List Event) :
    ∃ s', Cfg.Step instrSem gs E log (.run (.op ins :: rest) term a stk m) l s' ∧
      ((Fin s' ∧ sR₁ = s') ∨ (l = none ∧ IsRun sR₁ ∧ ∃ sR₂, Cfg.Step instrSem gsR E log' sR₁ none sR₂ ∧
        (∀ l₂ sR₂', Cfg.Step instrSem gsR E log' sR₁ l₂ sR₂' → l₂ = none ∧ sR₂' = sR₂) ∧
        InstPost true tr a stk rest restR term s' sR₂)) := by
  have hnc : ∀ dst f sig args, Inst.op ins ≠ .op (.call dst f sig args) := by
    rcases hw with rfl | rfl <;> simp
  have hu : ∀ y ∈ (Inst.op ins).uses, aR.temps y = a.temps y := fun y hy => hA.vars (.inl (hvar y hy))
  have hnm : ∀ x f sig n al args, Inst.op ins ≠ .callMem x f sig n al args := fun _ _ _ _ _ _ h => by cases h
  obtain ⟨s', hs, hP⟩ := inst_back hG hA hnc hnm hu hS h
  refine ⟨s', hs, ?_⟩
  rcases hP with hF | ⟨a', aR', stk', stkR', m', rfl, rfl, hA', hS', -, -, hfc⟩
  · exact .inl hF
  · obtain ⟨rfl, rfl, v, bs, hv, hen⟩ := write_src hw hs
    have hev : (roundExpr c.ty e).eval (aR'.ctx gsR) aR'.temps = some (Proof.Opt.roundVal c.ty v) := by
      rw [hA'.ctx hG]
      refine round_eval hnf (hdet v hv) hen ?_
      rw [← hv]
      refine eval_congr _ e fun y hy => hA'.vars (.inl (hvar y ?_))
      rcases hw with rfl | rfl <;> simp [Inst.uses, instrUses, hy]
    obtain ⟨h1, h2⟩ := set_step (E := E) (log := log') (restR := restR) (term := term) (stkR := stkR') (m := m')
      (x := promT (Compile.Ssa.modulus a'.fn) c c.ty) hev
    refine .inr ⟨rfl, trivial, _, h1, h2, .inr ⟨_, _, _, _, _, rfl, rfl, ?_, hS', rfl, rfl, hfc⟩⟩
    refine hA'.withTemps fun y hy => ?_
    simp only [Temps.set]
    split
    · next heq => exact absurd heq (hy rfl c hc)
    · exact hA'.temps y hy

end


/-! ### An instruction's step, assembled -/

/-- **`InstPost` gives `Post`** for an instruction's step, the record
advancing past it. -/
theorem instPost_post {En : Nat → Func → Bool} {gs : List Cfg.Unit} {t : Trk} {tr : List Trk} {a : Cfg.Act}
    {ins : Inst} {rest restR : List Inst} {term : Term} {stk stkR : List Cfg.Frame} {m : Mem} {s' sR' : Cfg.State}
    (hrw : t.rw = En a.unit a.fn) (hFt : Flags En (stk.map codesOf.frameCode) tr) (hS : StkM tr stk stkR)
    (hbody : restR = rawBody t.rw a.fn t.pt.1 (t.pt.2 + 1) rest)
    (h : InstPost t.rw tr a stk rest restR term s' sR') :
    Post En gs (.run (ins :: rest) term a stk m) (t :: tr) s' sR' := by
  rcases h with ⟨hf, rfl⟩ | ⟨a', aR', stk', stkR', m', rfl, rfl, hA', hS', hu, hfn, hfc⟩
  · exact post_fin hf
  · obtain ⟨⟨l, k⟩, rw, ρ⟩ := t
    simp only at hrw hbody
    refine ⟨⟨(l, k + 1), rw, aR'.temps⟩ :: tr, ?_, ?_, ?_, ?_⟩
    · have h1 := hS.length.2; have h2 := hS'.length.2
      simp only [Ssa.adv, List.map_cons, show stk'.length = stk.length by omega, ite_true]
    · refine .cons (by rw [hu, hfn]; exact hrw) ?_
      rw [hfc]; exact hFt
    · exact ⟨rfl, (stkM_iff.mp hS').1⟩
    · refine ⟨⟨hA', rfl, rfl, by simp [Code.flowPos, hfn, hbody]⟩, (stkM_iff.mp hS').2⟩

/-- **A load's rewrite**: itself, or, for a plain or `char` load of a
candidate's slot at its type that `replaceable` accepts, the `set` of its
destination from the candidate's temporary. -/
theorem rwInstP_load (C : Std.HashMap SlotId Cand) (D : Claims) (N : Nat) (st : St) {ty : Sty} (x : Temp ty)
    (p : Expr .ptr) (al : Nat) (k : LoadKind) :
    rwInstP C D N st (.op (.load x p al k)) = [.op (.load x p al k)] ∨
    ∃ s c, p = .slot s ∧ C[s]? = some c ∧ c.ty = ty ∧ (k = .plain ∨ k = .char) ∧ replaceable C st s = true ∧
      rwInstP C D N st (.op (.load x p al k)) = [.op (.set x (.temp (promT N c ty)))] := by
  cases p with
  | slot s =>
    cases hc : C[s]? with
    | none => left; simp [rwInstP, hc]
    | some c =>
      by_cases hok : c.ty = ty ∧ (k = .plain ∨ k = .char) ∧ replaceable C st s = true
      · right
        refine ⟨s, c, rfl, hc, hok.1, hok.2.1, hok.2.2, ?_⟩
        simp [rwInstP, hc, hok]
      · left
        simp only [rwInstP, hc]
        exact ite_eq_right_iff.mpr fun h => absurd h hok
  | _ => left; rfl


/-- **What a raw step gives** of the source step it matches: for a step
with one raw instruction, the match after both (`Post`); for a certified
write's first raw step, the same terminal state, or a silent step
followed by exactly one raw step (the added `set`, silent) to a state
matching the source's after the write. -/
def BackOut (En : Nat → Func → Bool) (gs gsR : List Cfg.Unit) (E : EnvSpec) (log : List Event) (s : Cfg.State)
    (ts : List Trk) (l : Option Event) (s' sR₁ : Cfg.State) : Prop :=
  (rawN s ts = 1 ∧ Post En gs s ts s' sR₁) ∨ (rawN s ts = 2 ∧ Fin s' ∧ sR₁ = s') ∨
    (rawN s ts = 2 ∧ l = none ∧ IsRun sR₁ ∧ ∃ sR₂, Cfg.Step instrSem gsR E log sR₁ none sR₂ ∧
      (∀ l₂ sR₂', Cfg.Step instrSem gsR E log sR₁ l₂ sR₂' → l₂ = none ∧ sR₂' = sR₂) ∧ Post En gs s ts s' sR₂)

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

/-- **A raw step of an instruction from a matched state is matched by
the source's.** -/
theorem instr_back {n₀ : Nat} {E : EnvSpec} {log : List Event} {ins : Inst} {body : List Inst} {term : Term}
    {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {t : Trk} {tr : List Trk} {sR sR₁ : Cfg.State}
    {l : Option Event} (hM : Match En (.run (ins :: body) term a stk m) (t :: tr) sR)
    (hI : Inv En n₀ (.run (ins :: body) term a stk m) (t :: tr))
    (h : Cfg.Step instrSem gsR E log sR l sR₁) :
    ∃ s', Cfg.Step instrSem gs E log (.run (ins :: body) term a stk m) l s' ∧
      BackOut En gs gsR E log (.run (ins :: body) term a stk m) (t :: tr) l s' sR₁ := by
  obtain ⟨hSh, hrec, hC⟩ := hM
  obtain ⟨aR, stkR, rfl, hA, hS⟩ := match_run_iff.mp ⟨hSh, hC⟩
  have hTe : t.temps = aR.temps := by
    have := congrArg List.head? hrec
    simp only [recsOf, codesOf_run, List.map_cons, recsL_cons, List.head?_cons, Option.some.injEq] at this
    rw [this]
  obtain ⟨hrw, hFt⟩ : t.rw = En a.unit a.fn ∧ Flags En (stk.map codesOf.frameCode) tr := by
    have hFl := flags_of_flowSound hI.flow_sound
    simp only [codesOf_run] at hFl
    cases hFl with | cons h1 h2 => exact ⟨h1, h2⟩
  have hAF : ActFlow En m ⟨a, ins :: body, term, none⟩ t := by
    have hF := flowSound_iff.mp hI.flow_sound
    simp only [codesOf_run] at hF
    cases hF with | cons h1 _ => exact h1
  obtain ⟨⟨hreach, blk, hb, -, -, hd⟩, -, hfl⟩ := hAF
  simp only at hb hd
  obtain ⟨hi, -⟩ := Proof.Ssa.drop_eq_cons hd.symm
  have hmem : ins ∈ blk.body := List.mem_of_getElem? hi
  have hvar : ∀ y ∈ ins.uses, y ∈ a.fn.vars := fun y hy => mem_vars hb hmem (.inl hy)
  have hu : ∀ y ∈ ins.uses, aR.temps y = a.temps y := fun y hy => hA.vars (.inl (hvar y hy))
  rw [rawBody_cons hb hd.symm] at h
  have hkept : rawIns t.rw a.fn t.pt.1 t.pt.2 ins = [ins] →
      ∃ s', Cfg.Step instrSem gs E log (.run (ins :: body) term a stk m) l s' ∧
        BackOut En gs gsR E log (.run (ins :: body) term a stk m) (t :: tr) l s' sR₁ := by
    intro hr
    rw [hr, List.singleton_append] at h
    by_cases hc : ∃ dst g sig args, ins = .op (.call dst g sig args)
    · obtain ⟨dst, g, sig, args, rfl⟩ := hc
      have hu' : ∀ y ∈ instrUses (.call dst g sig args), aR.temps y = a.temps y := hu
      have hFl : Flags En (codesOf (.run (.op (.call dst g sig args) :: body) term a stk m)) (t :: tr) :=
        .cons hrw hFt
      cases h with
      | call hcs =>
        obtain ⟨s', hs', hP⟩ := call_back hG hA hu' hS hFl hcs
        exact ⟨s', .call hs', .inl ⟨by simp [rawN, hr], hP⟩⟩
      | callUB hn =>
        refine ⟨_, .callUB fun ⟨l', s', hcs⟩ => hn ?_, .inl ⟨by simp [rawN, hr], post_fin trivial⟩⟩
        exact ⟨l', call_fwd hG hA hu' hcs⟩
      | op hc => simp [isCall] at hc
      | opUB hc => simp [isCall] at hc
      | vaArgPlacedUB hva => simp [Instr.isVaArg] at hva
      | vol hv => simp [isVol] at hv
      | atomVol hv => simp [Instr.isAtomic] at hv
      | volUB hv => simp [isVol] at hv
    · by_cases hcm : ∃ x g sig n al args, ins = .callMem x g sig n al args
      · obtain ⟨x, g, sig, n, al, args, rfl⟩ := hcm
        have hFl : Flags En (codesOf (.run (.callMem x g sig n al args :: body) term a stk m)) (t :: tr) :=
          .cons hrw hFt
        cases h with
        | callMem hcs =>
          obtain ⟨s', hs', hP⟩ := callMem_back hG hA hu hS hFl hcs
          exact ⟨s', .callMem hs', .inl ⟨by simp [rawN, hr], hP⟩⟩
        | callMemUB hn =>
          refine ⟨_, .callMemUB fun ⟨l', s', hcs⟩ => hn ?_, .inl ⟨by simp [rawN, hr], post_fin trivial⟩⟩
          exact ⟨l', callMem_fwd hG hA hu hcs⟩
      · have hnc : ∀ dst g sig args, ins ≠ .op (.call dst g sig args) := fun dst g sig args e => hc ⟨dst, g, sig, args, e⟩
        have hnm : ∀ x g sig n al args, ins ≠ .callMem x g sig n al args :=
          fun x g sig n al args e => hcm ⟨x, g, sig, n, al, args, e⟩
        obtain ⟨s', hs, hP⟩ := inst_back hG hA hnc hnm hu hS h
        exact ⟨s', hs, .inl ⟨by simp [rawN, hr], instPost_post hrw hFt hS rfl hP⟩⟩
  cases hrwv : t.rw with
  | false => exact hkept (by simp [rawIns, hrwv])
  | true =>
    have hraw : rawIns t.rw a.fn t.pt.1 t.pt.2 ins = rwInstP (candTab (selection a.fn).cands) (selection a.fn).claims
        (Compile.Ssa.modulus a.fn) (stAt a.fn t.pt.1 blk t.pt.2) ins := by simp [rawIns, hrwv, hb]
    rw [hrwv] at hA
    obtain ⟨hss, hFA, hCl⟩ := hfl hrwv
    simp only [Code.flowPos, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hFA
    rw [hTe] at hFA
    rcases rwInstP_cases (candTab (selection a.fn).cands) (selection a.fn).claims (Compile.Ssa.modulus a.fn)
      (stAt a.fn t.pt.1 blk t.pt.2) ins with he | ⟨ty, x, p, al, ld, c₀, rfl, he⟩ |
        ⟨ty, sl, e, al, c, hw, hCs, hty, hde, he⟩
    · exact hkept (hraw.trans he)
    · rcases rwInstP_load (candTab (selection a.fn).cands) (selection a.fn).claims (Compile.Ssa.modulus a.fn)
        (stAt a.fn t.pt.1 blk t.pt.2) x p al ld with he' | ⟨sl, c, rfl, hCs, hty, hk, hrep, he'⟩
      · exact hkept (hraw.trans he')
      · rw [hraw, he', List.singleton_append] at h
        subst hty
        obtain ⟨s', hs, hP⟩ := load_back hA hb hi hCs rfl hk hrep hFA
          (fun s hs b hb => hI.slot_inst a (by simp [Priv.actsOf]) s hs b hb) hS h
        refine ⟨s', hs, .inl ⟨by simp [rawN, hraw, he'], instPost_post hrw hFt hS rfl ?_⟩⟩
        rw [hrwv] at hP ⊢; exact hP
    · obtain ⟨hcm, rfl⟩ := Proof.Opt.candTab_get hCs
      subst hty
      rw [hraw, he] at h
      simp only [List.cons_append, List.nil_append] at h
      have hnf := cand_nf hcm
      have hdet : ∀ v, e.eval (a.ctx gs) a.temps = some v → Determ v := fun v hv =>
        certV_determ (gs := gs) hss hreach hb hi hCl (c := c) (by rcases hw with rfl | rfl <;> simp [certV, hde, hv])
      rcases hw with rfl | rfl
      all_goals
        obtain ⟨s', hs, hO⟩ := write_back hG hA hcm (by first | exact .inl rfl | exact .inr rfl) hnf hdet hvar hS h log
        refine ⟨s', hs, .inr ?_⟩
        rcases hO with ⟨hF, rfl⟩ | ⟨rfl, hR, sR₂, h1, h2, hP⟩
        · exact .inl ⟨by simp [rawN, hraw, he], hF, rfl⟩
        · refine .inr ⟨by simp [rawN, hraw, he], rfl, hR, sR₂, h1, h2, instPost_post hrw hFt hS rfl ?_⟩
          rw [hrwv] at hP ⊢; exact hP

end


/-- A temporary a block's terminator reads is one of the function's. -/
theorem term_vars {f : Func} {l : IR.Label} {blk : Cfg.Block} (hb : f.block l = some blk) {y : ATemp}
    (hy : y ∈ blk.term.uses) : y ∈ f.vars := by
  simp only [Func.vars, Block.vars, List.mem_flatMap, List.mem_append]
  exact ⟨(l, blk), Func.block_mem hb, .inr hy⟩

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

/-- **Every raw step from a matched state** (`Match`, with `Inv` of the
records) **is matched by a source step** (`BackOut`). -/
theorem sim_back {n₀ : Nat} {E : EnvSpec} {log : List Event} {s sR sR₁ : Cfg.State} {ts : List Trk}
    {l : Option Event} (hM : Match En s ts sR) (hI : Inv En n₀ s ts)
    (h : Cfg.Step instrSem gsR E log sR l sR₁) :
    ∃ s', Cfg.Step instrSem gs E log s l s' ∧ BackOut En gs gsR E log s ts l s' sR₁ := by
  cases s with
  | run body term a stk m =>
    cases ts with
    | nil => have := hI.flow_sound.1; simp [codesOf] at this
    | cons t tr =>
      cases body with
      | nil =>
        obtain ⟨aR, stkR, rfl, hA, hS⟩ := match_run_iff.mp ⟨hM.shape, hM.codes⟩
        have hAF : ActFlow En m ⟨a, [], term, none⟩ t := by
          have hF := flowSound_iff.mp hI.flow_sound
          simp only [codesOf_run] at hF
          cases hF with | cons h1 _ => exact h1
        obtain ⟨-, blk, hb, ht, -⟩ := hAF.1
        simp only at hb ht
        have hu : ∀ y ∈ term.uses, aR.temps y = a.temps y := fun y hy =>
          hA.vars (.inl (term_vars hb (ht ▸ hy)))
        rw [rawBody_nil] at h
        obtain ⟨s', hs, hP⟩ := term_back hG hA hu hS (flags_of_flowSound hI.flow_sound) h
        exact ⟨s', hs, .inl ⟨by simp [rawN], hP⟩⟩
      | cons ins body => exact instr_back hG hM hI h
  | wait stk m =>
    obtain ⟨stkR, rfl, hS⟩ := match_wait_iff.mp ⟨hM.shape, hM.codes⟩
    obtain ⟨s', hs, hP⟩ := wait_back hG hS (flags_of_flowSound hI.flow_sound) h
    exact ⟨s', hs, .inl ⟨by simp [rawN], hP⟩⟩
  | _ => exact absurd h (Fin.noStep (shapeM_fin hM.shape trivial))


/-- **Every source step has a raw step** from a matching state. -/
theorem sim_fwd {n₀ : Nat} {E : EnvSpec} {log : List Event} {s sR s' : Cfg.State} {ts : List Trk}
    {l : Option Event} (hM : Match En s ts sR) (hI : Inv En n₀ s ts)
    (h : Cfg.Step instrSem gs E log s l s') :
    ∃ l' sR', Cfg.Step instrSem gsR E log sR l' sR' := by
  cases s with
  | run body term a stk m =>
    cases ts with
    | nil => have := hI.flow_sound.1; simp [codesOf] at this
    | cons t tr =>
      obtain ⟨aR, stkR, rfl, hA, hS⟩ := match_run_iff.mp ⟨hM.shape, hM.codes⟩
      have hAF : ActFlow En m ⟨a, body, term, none⟩ t := by
        have hF := flowSound_iff.mp hI.flow_sound
        simp only [codesOf_run] at hF
        cases hF with | cons h1 _ => exact h1
      obtain ⟨-, blk, hb, ht, -, hd⟩ := hAF.1
      simp only at hb ht hd
      cases body with
      | nil =>
        have hu : ∀ y ∈ term.uses, aR.temps y = a.temps y := fun y hy =>
          hA.vars (.inl (term_vars hb (ht ▸ hy)))
        rw [rawBody_nil]
        exact term_fwd hG hA hu hS h
      | cons ins body =>
        obtain ⟨hi, -⟩ := Proof.Ssa.drop_eq_cons hd.symm
        have hmem : ins ∈ blk.body := List.mem_of_getElem? hi
        have hu : ∀ y ∈ ins.uses, aR.temps y = a.temps y := fun y hy => hA.vars (.inl (mem_vars hb hmem (.inl hy)))
        rw [rawBody_cons hb hd.symm]
        by_cases hc : ∃ dst g sig args, ins = .op (.call dst g sig args)
        · obtain ⟨dst, g, sig, args, rfl⟩ := hc
          have hu' : ∀ y ∈ instrUses (.call dst g sig args), aR.temps y = a.temps y := hu
          rw [rawIns_call, List.singleton_append]
          cases h with
          | call hcs =>
            obtain ⟨sR', h'⟩ := call_fwd hG hA hu' hcs
            exact ⟨_, _, .call h'⟩
          | callUB hn =>
            refine ⟨_, _, .callUB fun ⟨l', sR', hcs⟩ => hn ?_⟩
            obtain ⟨s', hs', -⟩ := call_back hG hA hu' hS (flags_of_flowSound hI.flow_sound) hcs
            exact ⟨l', s', hs'⟩
          | op hc => simp [isCall] at hc
          | opUB hc => simp [isCall] at hc
          | vaArgPlacedUB hva => simp [Instr.isVaArg] at hva
          | vol hv => simp [isVol] at hv
          | atomVol hv => simp [Instr.isAtomic] at hv
          | volUB hv => simp [isVol] at hv
        · by_cases hcm : ∃ x g sig n al args, ins = .callMem x g sig n al args
          · obtain ⟨x, g, sig, n, al, args, rfl⟩ := hcm
            rw [rawIns_callMem, List.singleton_append]
            cases h with
            | callMem hcs =>
              obtain ⟨sR', h'⟩ := callMem_fwd hG hA hu hcs
              exact ⟨_, _, .callMem h'⟩
            | callMemUB hn =>
              refine ⟨_, _, .callMemUB fun ⟨l', sR', hcs⟩ => hn ?_⟩
              obtain ⟨s', hs', -⟩ := callMem_back hG hA hu hS (flags_of_flowSound hI.flow_sound) hcs
              exact ⟨l', s', hs'⟩
          · have hnc : ∀ dst g sig args, ins ≠ .op (.call dst g sig args) := fun dst g sig args e => hc ⟨dst, g, sig, args, e⟩
            have hnm : ∀ x g sig n al args, ins ≠ .callMem x g sig n al args :=
              fun x g sig n al args e => hcm ⟨x, g, sig, n, al, args, e⟩
            have hkept : ∀ rest, ∃ l' sR', Cfg.Step instrSem gsR E log (.run (ins :: rest) term aR stkR m) l' sR' :=
              fun _ => inst_fwd hG hA hnc hnm hu h
            cases hrwv : t.rw with
            | false => simp only [rawIns, List.singleton_append]; exact hkept _
            | true =>
              simp only [rawIns, hb]
              rcases rwInstP_cases (candTab (selection a.fn).cands) (selection a.fn).claims (Compile.Ssa.modulus a.fn)
                (stAt a.fn t.pt.1 blk t.pt.2) ins with he | ⟨ty, x, p, al, ld, c₀, rfl, he⟩ |
                  ⟨ty, sl, e, al, c, hw, hCs, hty, hde, he⟩
              · rw [he, List.singleton_append]; exact hkept _
              · rw [he, List.singleton_append]
                exact ⟨_, _, .op rfl rfl (InstrStep.set (m := m) rfl)⟩
              · rw [he, List.cons_append]; exact hkept _
  | wait stk m =>
    obtain ⟨stkR, rfl, hS⟩ := match_wait_iff.mp ⟨hM.shape, hM.codes⟩
    exact wait_fwd hG hS h
  | _ => exact absurd h (Fin.noStep trivial)

end


/-! ### The simulation -/

/-- **The relation at a matched state**: the source state with some
records matching the raw state, slot promotion's invariant of them, and
the source's own invariants. -/
def R0 (En : Nat → Func → Bool) (n₀ : Nat) (sR s : Cfg.State) : Prop :=
  ∃ ts, Match En s ts sR ∧ Inv En n₀ s ts ∧ Prune.Inv s ∧ Bridge.LiveOwner.LO s

/-- **The lookahead relation**, after a certified write's raw step: a
running raw state whose only step, silent, is to a state matched with the
source's after the write. -/
def R1 (gsR : List Cfg.Unit) (E : EnvSpec) (En : Nat → Func → Bool) (n₀ : Nat) (log : List Event)
    (sR₁ s : Cfg.State) : Prop :=
  IsRun sR₁ ∧ ∃ sR₂, Cfg.Step instrSem gsR E log sR₁ none sR₂ ∧
    (∀ l sR', Cfg.Step instrSem gsR E log sR₁ l sR' → l = none ∧ sR' = sR₂) ∧ R0 En n₀ sR₂ s

/-- The simulation's relation, with the same trace: matched at index 0,
in the lookahead at any other. -/
def SimR (gsR : List Cfg.Unit) (E : EnvSpec) (En : Nat → Func → Bool) (n₀ : Nat) :
    Nat → Cfg.State × List Event → Cfg.State × List Event → Prop
  | 0, t, s => t.2 = s.2 ∧ R0 En n₀ t.1 s.1
  | _ + 1, t, s => t.2 = s.2 ∧ R1 gsR E En n₀ t.2 t.1 s.1

/-- States of the same shape have the same observations. -/
theorem shapeM_obs {gs gsR : List Cfg.Unit} {E : EnvSpec} {s sR : Cfg.State} (h : ShapeM s sR) (l lR : List Event) :
    ((Cfg.lts gs E).final (s, l) ↔ (Cfg.lts gsR E).final (sR, lR)) ∧
    ((Cfg.lts gs E).ub (s, l) ↔ (Cfg.lts gsR E).ub (sR, lR)) ∧
    ((Cfg.lts gs E).envBad (s, l) ↔ (Cfg.lts gsR E).envBad (sR, lR)) ∧
    ((Cfg.lts gs E).trap (s, l) ↔ (Cfg.lts gsR E).trap (sR, lR)) ∧
    ((Cfg.lts gs E).fault (s, l) ↔ (Cfg.lts gsR E).fault (sR, lR)) := by
  cases s <;> cases sR <;> simp only [ShapeM] at h <;> try exact h.elim
  all_goals try (simp [Cfg.lts, ltsWith]; done)
  obtain ⟨-, hF⟩ := h
  cases hF <;> simp [Cfg.lts, ltsWith]

theorem isRun_obs {gs : List Cfg.Unit} {E : EnvSpec} {s : Cfg.State} (h : IsRun s) (l : List Event) :
    ¬ (Cfg.lts gs E).final (s, l) ∧ ¬ (Cfg.lts gs E).ub (s, l) ∧ ¬ (Cfg.lts gs E).envBad (s, l) ∧
      ¬ (Cfg.lts gs E).trap (s, l) := by
  cases s <;> simp_all [IsRun, Cfg.lts, ltsWith]

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR) {n₀ : Nat}
  (hSB : SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) (E : EnvSpec)
include hG hSB hEn

/-- The relation after a source step and its raw steps. -/
theorem r0_after {log logR : List Event} {s sR s' sR' : Cfg.State} {ts : List Trk} {l lR : Option Event}
    (hM : Match En s ts sR) (hI : Inv En n₀ s ts) (hc : Prune.Inv s) (hL : Bridge.LiveOwner.LO s)
    (hs : Cfg.Step instrSem gs E log s l s') (hR : RawSteps gsR E logR (rawN s ts) sR lR sR')
    (hP : Post En gs s ts s' sR') : R0 En n₀ sR' s' := by
  have hL' := Bridge.LiveOwner.lo_step hs hL
  have hSh : ShapeM s' sR' := by obtain ⟨_, _, _, h, _⟩ := hP; exact h
  exact ⟨_, hP.match, inv_target hSB hEn hG hc hL' hI hM hs hR hSh, Prune.step_inv hc hs, hL'⟩

/-- **Slot promotion's simulation**: the raw program by the input, with
no escape. -/
def sim : MxBSim (Cfg.lts gsR E) (Cfg.lts gs E) where
  R := SimR gsR E En n₀
  final := by
    rintro (_ | i) ⟨t, tl⟩ ⟨s, sl⟩ ⟨-, hr⟩ hf
    · obtain ⟨ts, hM, -⟩ := hr
      exact ⟨(s, sl), Star.refl _, ((shapeM_obs hM.shape sl tl).1).mpr hf⟩
    · exact ((isRun_obs hr.1 tl).1 hf).elim
  ub := by
    rintro (_ | i) ⟨t, tl⟩ ⟨s, sl⟩ ⟨-, hr⟩ hu
    · obtain ⟨ts, hM, -⟩ := hr
      exact ⟨(s, sl), Star.refl _, ((shapeM_obs hM.shape sl tl).2.1).mpr hu⟩
    · exact ((isRun_obs hr.1 tl).2.1 hu).elim
  envBad := by
    rintro (_ | i) ⟨t, tl⟩ ⟨s, sl⟩ ⟨-, hr⟩ hu
    · obtain ⟨ts, hM, -⟩ := hr
      exact ⟨(s, sl), Star.refl _, ((shapeM_obs hM.shape sl tl).2.2.1).mpr hu⟩
    · exact ((isRun_obs hr.1 tl).2.2.1 hu).elim
  trap := by
    rintro (_ | i) ⟨t, tl⟩ ⟨s, sl⟩ ⟨-, hr⟩ hu
    · obtain ⟨ts, hM, -⟩ := hr
      exact ⟨(s, sl), Star.refl _, ((shapeM_obs hM.shape sl tl).2.2.2.1).mpr hu⟩
    · exact ((isRun_obs hr.1 tl).2.2.2 hu).elim
  progress := by
    rintro (_ | i) ⟨t, tl⟩ ⟨s, sl⟩ ⟨rfl, hr⟩ hnf hnu hne
    · by_cases hT : ∃ l t₁, Cfg.Step instrSem gsR E tl t l t₁
      · obtain ⟨l, t₁, ht⟩ := hT
        exact .inr (.inr (.inr ⟨l, (t₁, tl ++ l.toList), ht, rfl⟩))
      obtain ⟨ts, hM, hI, -⟩ := hr
      have ho := shapeM_obs (gs := gs) (gsR := gsR) (E := E) hM.shape tl tl
      by_cases htr : (Cfg.lts gsR E).trap (t, tl)
      · exact .inr (.inr (.inl htr))
      by_cases hfl : (Cfg.lts gsR E).fault (t, tl)
      · exact .inr (.inl hfl)
      refine .inl ⟨(s, tl), Star.refl _, fun h => hnf (ho.1.mp h), fun h => hnu (ho.2.1.mp h),
        fun h => hfl (ho.2.2.2.2.mp h), fun h => hne (ho.2.2.1.mp h), fun h => htr (ho.2.2.2.1.mp h),
        fun l s' h => hT ?_⟩
      exact sim_fwd hG hM hI h.1
    · obtain ⟨-, sR₂, h1, -, -⟩ := hr
      exact .inr (.inr (.inr ⟨none, (sR₂, tl), h1, by simp⟩))
  step := by
    rintro (_ | i) ⟨t, tl⟩ ⟨s, sl⟩ l ⟨t', tl'⟩ ⟨rfl, hr⟩ ⟨ht, rfl⟩
    · obtain ⟨ts, hM, hI, hc, hL⟩ := hr
      obtain ⟨s', hs, hO⟩ := sim_back hG hM hI ht
      have hplus : Plus (Cfg.lts gs E) (s, tl) l.toList (s', tl ++ l.toList) := by
        simpa using Plus.step (L := Cfg.lts gs E) (s' := (s', tl ++ l.toList)) ⟨hs, rfl⟩ (Star.refl _)
      rcases hO with ⟨hn, hP⟩ | ⟨hn, hF, rfl⟩ | ⟨hn, rfl, hRun, sR₂, h1, h2, hP⟩
      · refine ⟨0, (s', tl ++ l.toList), ⟨rfl, ?_⟩, .inl hplus⟩
        exact r0_after hG hSB hEn E hM hI hc hL hs (by rw [hn]; exact ht) hP
      · refine ⟨0, (_, tl ++ l.toList), ⟨rfl, ?_⟩, .inl hplus⟩
        exact r0_after hG hSB hEn E hM hI hc hL hs (by rw [hn]; exact rawSteps_two_fin ht hF) (post_fin hF)
      · refine ⟨1, (s', tl ++ (none : Option Event).toList), ⟨rfl, hRun, sR₂, by simpa using h1,
          by simpa using h2, ?_⟩, .inl hplus⟩
        exact r0_after hG hSB hEn E hM hI hc hL hs (by rw [hn]; exact ⟨_, ht, .inl (by simpa using h1)⟩) hP
    · obtain ⟨-, sR₂, -, h2, hR0⟩ := hr
      obtain ⟨rfl, rfl⟩ := h2 _ _ ht
      exact ⟨0, (s, tl), ⟨by simp, hR0⟩, .inr ⟨by simpa using Star.refl (L := Cfg.lts gs E) (s, tl), by omega⟩⟩

end


/-- **The raw program refines its input**, from every start, with no
escape: `Opt.Refines MO` for every marking, given the symbols' blocks
below the start memory's next block (`SymBelow`) and the chosen
functions in SSA form of their non-floating temporaries (`SsaIntF`). -/
theorem refines {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR) {m₀ : Mem}
    (hst : Proof.Opt.Start gs m₀) (hSB : SymBelow gs m₀.next)
    (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f) (E : EnvSpec)
    (MO : Cfg.State × List Event → Prop) :
    Opt.Refines MO (Cfg.lts gsR E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  (sim hG hSB hEn E).refines_all (i := 0) (t := (.wait [] m₀, [])) (s := (.wait [] m₀, []))
    ⟨rfl, [], ⟨⟨rfl, .nil⟩, rfl, trivial⟩, inv_start hst, by simp [Prune.Inv],
      fun _ hb => by simp [Bridge.liveOf, Bridge.stkLive] at hb⟩ MO


/-! ### Regressions -/

/-- Regression: the raw program's lookups are by the lookup's own unit.
Two units each with a function `f`, only unit 1's chosen: unit 0's
lookup is its `f` unchanged, unit 1's the raw rewrite of its `f`. -/
theorem rawRel_two_units (g₀ g₁ : Cfg.Unit) {f₀ f₁ : Func} (h₀ : f₀.name.name = "f") (h₁ : f₁.name.name = "f")
    {gsR : List Cfg.Unit}
    (h : RawRel (fun u _ => u == 1) [{ g₀ with funcs := [f₀] }, { g₁ with funcs := [f₁] }] gsR) :
    Cfg.funcIn gsR 0 "f" = some f₀ ∧ Cfg.funcIn gsR 1 "f" = some (rwFunc f₁) := by
  rw [h.funcIn, h.funcIn]
  simp [Cfg.funcIn, h₀, h₁, rawFn]

/-- Regression: a suspended caller's raw code is the rewrite of the code
after its call, from the position after it, a call with no destination
included; resumed, at the next position, it is that same code. -/
theorem codeM_resume {rw : Bool} {x xR : Code} {l : IR.Label} {k : Nat} (hd : x.dst = some none)
    (h : CodeM rw x xR (l, k)) {a aR : Cfg.Act} (hA : ActM rw a aR) (hf : a.fn = x.act.fn) :
    xR.body = rawBody rw x.act.fn l (k + 1) x.body ∧
      CodeM rw ⟨a, x.body, x.term, none⟩ ⟨aR, xR.body, xR.term, none⟩ (l, k + 1) := by
  have hb : xR.body = rawBody rw x.act.fn l (k + 1) x.body := by
    simpa [Code.flowPos, hd] using h.body
  exact ⟨hb, hA, h.term, rfl, by simp [Code.flowPos, hf, hb]⟩

end VerifiedCC.Proof.Opt.Promote
