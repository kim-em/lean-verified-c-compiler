/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Static
import VerifiedCC.Proof.Lower.Pre
import VerifiedCC.IR.Cfg.Lts

/-!
# Linearisation: the `Cfg` and `Lc` rules that do not depend on the code

For `Linearise.correct`: the linearised units have the same symbols,
the same functions (linearised), and allocate and bind slots, call and
are called by the same rules as the `Lc` units.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C

variable {us : List Lc.Unit}

/-- **Linearisation preserves well-formedness**: `Lc.Ok q → Cfg.Ok
(linearise q)` (lane A's `Lc.Ok q → Linearise.Pre q` with
`Linearise.ok_of_pre`). -/
theorem ok {q : Lc.Unit} (h : Lc.Ok q) : Cfg.Ok (linearise q) :=
  ok_of_pre q (Proof.Lower.pre_of_ok h)

/-! ### Symbols and functions -/

/-- **The linearised units have the `Lc` units' symbols, in the same
order.** -/
theorem syms_linearise (us : List Lc.Unit) : Cfg.syms (us.map linearise) = Lc.syms us := by
  simp only [Cfg.syms, Lc.syms, List.zipIdx_map, List.flatMap_map]
  rfl

theorem resolve_linearise (us : List Lc.Unit) : Cfg.resolve (us.map linearise) = Lc.resolve us := by
  funext u r
  simp only [Cfg.resolve, Lc.resolve, syms_linearise]
  rfl

/-- Linearisation keeps the units' declarations. -/
theorem decls_linearise (us : List Lc.Unit) : (us.map linearise).map (·.decls) = us.map (·.decls) := by
  simp [linearise, Function.comp_def]

theorem funcIn_linearise (us : List Lc.Unit) (u : Nat) (sym : String) :
    Cfg.funcIn (us.map linearise) u sym = (Lc.funcIn us u sym).map lineariseFunc := by
  simp only [Cfg.funcIn, Lc.funcIn, List.getElem?_map]
  cases us[u]? with
  | none => rfl
  | some U => simp [linearise, List.find?_map, Function.comp_def, lineariseFunc]

/-- Milestone 9's interim: every function body of the unit is static
(`Lc.Stmt.isStatic`). The slot discipline of the linearised code
(`linearise_slotDisc`) and `Linearise.noParams` cover such units only,
until they cover the dynamic statements. -/
def StaticU (U : Lc.Unit) : Prop := ∀ f ∈ U.funcs, f.body.isStatic = true

/-- The premise of `Linearise.correct`'s lemmas: the unit is well formed
and keeps the dynamic stack discipline (`Lc.Unit.DynScoped`). -/
def OkD (U : Lc.Unit) : Prop := Lc.Ok U ∧ U.DynScoped

theorem mem_of_funcIn {u : Nat} {sym : String} {f : Lc.Func} (h : Lc.funcIn us u sym = some f) :
    ∃ U ∈ us, f ∈ U.funcs := by
  unfold Lc.funcIn at h
  cases hu : us[u]? with
  | none => rw [hu] at h; cases h
  | some U =>
    rw [hu] at h
    exact ⟨U, List.mem_of_getElem? hu, List.mem_of_find?_eq_some h⟩

/-- The functions the units define are well formed. -/
theorem check_of_funcIn (hok : ∀ U ∈ us, OkD U) {u : Nat} {sym : String} {f : Lc.Func}
    (h : Lc.funcIn us u sym = some f) : f.check = true := by
  obtain ⟨U, hU, hf⟩ := mem_of_funcIn h
  have hU := (hok U hU).1
  simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hU
  exact hU.2 f hf

/-- And dynamically scoped. -/
theorem dynScoped_of_funcIn (hok : ∀ U ∈ us, OkD U) {u : Nat} {sym : String} {f : Lc.Func}
    (h : Lc.funcIn us u sym = some f) : f.DynScoped := by
  obtain ⟨U, hU, hf⟩ := mem_of_funcIn h
  exact (hok U hU).2 f hf

/-- A well-formed static unit is dynamically scoped. -/
theorem dynScoped_of_static {U : Lc.Unit} (hok : Lc.Ok U) (hst : StaticU U) : U.DynScoped := by
  intro f hf
  have hck : f.check = true := by
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 f hf
  simp only [Lc.Func.check, Bool.and_eq_true] at hck
  exact Lc.Func.dynScoped_static hck.1.1.1.1.2 (hst f hf)

/-! ### The code of a function -/

/-- The function's code: its labels are distinct, and its entry block is
the code of its body. -/
theorem lineariseFunc_spec {f : Lc.Func} (h : f.check = true) :
    Labels (lineariseFunc f) ∧ Cfg.FuncOk (lineariseFunc f) ∧
      (lineariseFunc f).block (lineariseFunc f).entry =
        some (blkOf (go f.body [] ([], .ret none []) ⟨firstLabel f.body, []⟩).1) ∧
      Built (lineariseFunc f) (go f.body [] ([], .ret none []) ⟨firstLabel f.body, []⟩).2 := by
  have hp := Proof.Lower.funcPre_of_check h
  obtain ⟨hi, hm⟩ := body_spec (D := f.dyns.map (·.id)) _ f.body hp.scopes hp.gotos hp.labels hp.labelsLt
    hp.labelsAll hp.dynSlots
  refine ⟨hi.nodup, lineariseFunc_ok f hp, lookup_of_mem hi.nodup hm, fun lb hlb => ?_⟩
  show lb ∈ (body f.body).2.blocks
  simp only [body, emit]
  exact List.mem_append_left _ (by simpa [fresh] using hlb)

theorem body_binders {f : Lc.Func} (h : f.check = true) :
    f.body.binders.Nodup ∧ ∀ x ∈ f.body.binders, x ∉ (lineariseFunc f).params.map (·.1) := by
  simp only [Lc.Func.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hnd⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨(List.nodup_append.mp hnd).2.1, fun x hx hp => (List.nodup_append.mp hnd).2.2 x hp x hx rfl⟩

theorem stmtOK_body {f : Lc.Func} (h : f.check = true) : StmtOK f.body (lineariseFunc f) [] f.body := by
  have hb := body_binders h
  have hy := Lc.Func.scope_not_dyn h
  simp only [Lc.Func.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hc⟩, -⟩, -⟩, -⟩, hg⟩ := h
  exact ⟨hc, hb.1, by simp [scopeSlots], hb.2, fun x hx => hy x (List.mem_append_right _ hx), hg⟩

/-- The parameters are not dynamic slots. -/
theorem params_not_dyn {f : Lc.Func} (h : f.check = true) :
    ∀ x ∈ (lineariseFunc f).params.map (·.1), x ∉ (lineariseFunc f).dyns.map (·.id) :=
  fun x hx => Lc.Func.scope_not_dyn h x (List.mem_append_left _ hx)

/-! ### Slots -/

theorem slotDecl_linearise (f : Lc.Func) (s : SlotId) : (lineariseFunc f).slotDecl s = slotDecl f.slots s := rfl

theorem allocSlots_iff {f : Lc.Func} {u σ m ss σ' m' bs} :
    Cfg.AllocSlots (lineariseFunc f) u σ m ss σ' m' bs ↔ IR.AllocSlots f.slots (f.tables.declTy u) σ m ss σ' m' bs := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons hd hp _ ih => exact .cons hd hp ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons hd hp _ ih => exact .cons hd hp ih

theorem bindParams_iff {f : Lc.Func} {u σ m ps vs σ' m' bs} :
    Cfg.BindParams (lineariseFunc f) u σ m ps vs σ' m' bs ↔ IR.BindParams f.slots (f.tables.declTy u) σ m ps vs σ' m' bs := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons hd hp hs _ ih => exact .cons hd hp hs ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons hd hp hs _ ih => exact .cons hd hp hs ih

/-- Allocating distinct slots makes each slot's instance its new block,
and leaves the other slots alone. -/
theorem allocSlots_slots {decls dt σ m ss σ' m' bs} (h : IR.AllocSlots decls dt σ m ss σ' m' bs) :
    ss.Nodup → ss.map σ' = bs.map some ∧ ∀ x, x ∉ ss → σ' x = σ x := by
  induction h with
  | nil => exact fun _ => ⟨rfl, fun _ _ => rfl⟩
  | @cons σ₀ m₀ s ss₀ d σ₁ m₁ bs₀ _ _ _ ih =>
    intro hn
    obtain ⟨hn₁, hn₂⟩ := List.nodup_cons.1 hn
    obtain ⟨h1, h2⟩ := ih hn₂
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [List.map_cons, h1]
      rw [h2 s hn₁]; simp [Slots.bind]
    · rw [h2 x (fun h => hx (List.mem_cons_of_mem _ h))]
      have : x ≠ s := fun e => hx (e ▸ List.mem_cons_self ..)
      simp [Slots.bind, this]

theorem bindParams_other {decls dt σ m ps vs σ' m' bs} (h : IR.BindParams decls dt σ m ps vs σ' m' bs) :
    ∀ x, x ∉ ps.map (·.1) → σ' x = σ x := by
  induction h with
  | nil => exact fun _ _ => rfl
  | @cons σ₀ m₀ s t ps₀ v vs₀ d m₂ σ₁ m₁ bs₀ _ _ _ _ ih =>
    intro x hx
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [ih x hx.2]
    simp [Slots.bind, hx.1]

/-- Binding distinct parameters makes each parameter's instance its new
block. -/
theorem bindParams_slots {decls dt σ m ps vs σ' m' bs} (h : IR.BindParams decls dt σ m ps vs σ' m' bs) :
    (ps.map (·.1)).Nodup → (ps.map (·.1)).map σ' = bs.map some := by
  induction h with
  | nil => exact fun _ => rfl
  | @cons σ₀ m₀ s t ps₀ v vs₀ d m₂ σ₁ m₁ bs₀ _ _ _ hb ih =>
    intro hn
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, ih hn.2, List.cons.injEq, and_true]
    rw [bindParams_other hb s hn.1]; simp [Slots.bind]

/-- The parameters of a well-formed function are distinct. -/
theorem params_nodup {f : Lc.Func} (h : f.check = true) : (f.params.map (·.1)).Nodup := by
  simp only [Lc.Func.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hnd⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact (List.nodup_append.mp hnd).1

theorem filterMap_of_map {σ : Slots} : ∀ {ss : List SlotId} {bs : List BlockId}, ss.map σ = bs.map some →
    ss.filterMap σ = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [h.1, filterMap_of_map h.2]

theorem eraseEach_append : ∀ (bs r : List BlockId), Cfg.eraseEach (bs ++ r) bs = r
  | [], r => rfl
  | b :: bs, r => by simp only [Cfg.eraseEach, List.cons_append, List.erase_cons_head]; exact eraseEach_append bs r

/-- The live instances of slots whose instances are live. -/
theorem instances_eq {a : Cfg.Act} {ss : List SlotId} {bs : List BlockId} (hm : ss.map a.slots = bs.map some)
    (hl : ∀ b ∈ bs, b ∈ a.live) : a.instances ss = bs := by
  simp only [Cfg.Act.instances, filterMap_of_map hm]
  exact List.filter_eq_self.2 fun b hb => by simp [hl b hb]

/-! ### Evaluation contexts -/

/-- The `Cfg` activation of an `Lc` activation. -/
def cact (a : Lc.Act) (live : List BlockId) : Cfg.Act :=
  { unit := a.unit, fn := lineariseFunc a.fn, slots := a.slots, live, temps := a.temps }

theorem ctx_cact (us : List Lc.Unit) (a : Lc.Act) (live : List BlockId) :
    (cact a live).ctx (us.map linearise) = a.ctx us := by
  simp only [Cfg.Act.ctx, Lc.Act.ctx, cact, resolve_linearise]

/-! ### Steps of the pair semantics -/

/-- A step of `Lc` after the trace `lg`, as a step of `Lc.lts`. -/
theorem lcStep {E : EnvSpec} {lg : List Event} {s s' : Lc.State} {l : Option Event} (h : Lc.Step us E lg s l s') :
    (Lc.lts us E).step (s, lg) l (s', lg ++ l.toList) := ⟨h, rfl⟩

/-- A silent step of `Lc` keeps the trace. -/
theorem lcSilent {E : EnvSpec} {lg : List Event} {s s' : Lc.State} (h : Lc.Step us E lg s none s') :
    (Lc.lts us E).step (s, lg) none (s', lg) := ⟨h, by simp⟩

/-! ### Calls -/

theorem callInTarget_iff {m : Mem} {fa : Nat} {u : Nat} {fn : Cfg.Func} :
    Cfg.CallInTarget (us.map linearise) m fa u fn ↔ ∃ lf, fn = lineariseFunc lf ∧ Lc.CallInTarget us m fa u lf := by
  simp only [Cfg.CallInTarget, Lc.CallInTarget, funcIn_linearise, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, blk, f, h1, h2, h3, h4, h5, lf, h6, rfl⟩; exact ⟨lf, rfl, b, blk, f, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨lf, rfl, b, blk, f, h1, h2, h3, h4, h5, h6⟩; exact ⟨b, blk, f, h1, h2, h3, h4, h5, lf, h6, rfl⟩

end VerifiedCC.Compile.Linearise
