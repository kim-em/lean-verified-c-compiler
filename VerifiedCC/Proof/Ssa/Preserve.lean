/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Correct
import VerifiedCC.Compile.X64

/-!
# What SSA construction preserves

Construction keeps a unit well formed (`Cfg.Ok`), and keeps the checks the
pipeline runs after it (`ShapeExtra` in its strict form `ShapeExtraI`,
and `progExtra`): renaming changes no
type, slot, symbol or operation, the new block parameters are distinct
and not floating, and each new edge argument is a temporary of its
parameter's type.
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Ssa
open VerifiedCC.Backend.X64.Select

/-! ### Renaming keeps what the checks read -/

theorem exprSlots_renE (r : ATemp → Nat) : ∀ {t : Sty} (e : Expr t), exprSlots (renE r e) = exprSlots e
  | _, .temp _ | _, .const _ | _, .sym _ | _, .slot _ | _, .null | _, .fconst _ => rfl
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => by
      simp only [renE, exprSlots, exprSlots_renE r a, exprSlots_renE r b]
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => by
      simp only [renE, exprSlots, exprSlots_renE r a]

theorem argsSlots_renA (r : ATemp → Nat) : ∀ args : List AExpr, argsSlots (args.map (renA r)) = argsSlots args
  | [] => rfl
  | ⟨_, e⟩ :: es => by simp only [List.map_cons, renA, argsSlots, exprSlots_renE, argsSlots_renA r es]

theorem argsSlots_append : ∀ a b : List AExpr, argsSlots (a ++ b) = argsSlots a ++ argsSlots b
  | [], _ => rfl
  | ⟨_, _⟩ :: es, b => by simp only [List.cons_append, argsSlots, argsSlots_append es b, List.append_assoc]

theorem argsSlots_temps (N : Nat) (σ : Env) : ∀ xs : List ATemp,
    argsSlots (xs.map fun x => (⟨x.1, .temp ⟨ver N x (σ.get x)⟩⟩ : AExpr)) = []
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, argsSlots, exprSlots, argsSlots_temps N σ xs, List.append_nil]

theorem instrSlots_renI (u d : ATemp → Nat) (i : IR.Instr) : instrSlots (renI u d i) = instrSlots i := by
  cases i with
  | call dst fc sig args =>
      cases fc <;> simp only [renI, renCallee, instrSlots, argsSlots_renA, exprSlots_renE]
  | _ => simp only [renI, instrSlots, exprSlots_renE]

theorem scaleOkI_renI (u d : ATemp → Nat) (i : IR.Instr) : scaleOkI (renI u d i) = scaleOkI i := by
  cases i <;> rfl

theorem map_fst_renA (r : ATemp → Nat) (args : List AExpr) : (args.map (renA r)).map (·.1) = args.map (·.1) := by
  simp [renA, Function.comp_def]

theorem sigOk_renI (u d : ATemp → Nat) (i : IR.Instr) : (renI u d i).sigOk = i.sigOk := by
  cases i with
  | call dst fc sig args =>
      simp only [renI, Instr.sigOk, map_fst_renA]
      cases dst <;> rfl
  | _ => rfl

theorem isTempArg_renA (r : ATemp → Nat) (a : AExpr) : isTempArg (renA r a) = isTempArg a := by
  obtain ⟨_, e⟩ := a
  cases e <;> rfl

theorem mem_rwBody {N : Nat} {i' : Inst} : ∀ {σ : Env} {n : Nat} {is : List Inst}, i' ∈ rwBody N σ n is →
    ∃ i ∈ is, ∃ σ n, i' = rwInst N σ n i
  | _, _, [], h => by simp [rwBody] at h
  | σ, n, i :: is, h => by
      simp only [rwBody, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨i, List.mem_cons_self, σ, n, rfl⟩
      · obtain ⟨j, hj, σ', n', rfl⟩ := mem_rwBody h
        exact ⟨j, List.mem_cons_of_mem _ hj, σ', n', rfl⟩

theorem slots_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) : (rwInst N σ n i).slots = i.slots := by
  cases i <;> rfl

theorem allocSlots_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) : (rwInst N σ n i).allocSlots = i.allocSlots := by
  cases i <;> rfl

theorem dynSlots_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) : (rwInst N σ n i).dynSlots = i.dynSlots := by
  cases i <;> rfl

theorem first_rwTerm (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (t : Term) :
    (rwTerm N phi σ t).first = t.first := by
  cases t <;> rfl

theorem instSlots_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) : instSlots (rwInst N σ n i) = instSlots i := by
  cases i with
  | callMem dst f sig sz al args =>
    cases f <;> simp only [rwInst, instSlots, renCallee, instrSlots, argsSlots_renA, exprSlots_renE]
  | _ => simp [rwInst, instSlots, instrSlots_renI, exprSlots_renE, List.flatMap_map]

theorem instExtraI_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) : instExtraI (rwInst N σ n i) = instExtraI i := by
  cases i <;> simp [rwInst, instExtraI, scaleOkI_renI, sigOk_renI]

theorem callTypedB_rwInst (N : Nat) (σ : Env) (n : Nat) (i : Inst) : callTypedB (rwInst N σ n i) = callTypedB i := by
  cases i <;> simp [rwInst, callTypedB, sigOk_renI]

theorem flatMap_rwBody {N : Nat} {β : Type} (g : Inst → List β) (hg : ∀ σ n i, g (rwInst N σ n i) = g i) :
    ∀ {σ : Env} {n : Nat} (is : List Inst), (rwBody N σ n is).flatMap g = is.flatMap g
  | _, _, [] => rfl
  | σ, n, i :: is => by simp only [rwBody, List.flatMap_cons, hg, flatMap_rwBody g hg is]

theorem edges_rwTerm (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (t : Term) :
    (rwTerm N phi σ t).edges = t.edges.map (rwEdge N phi σ) := by
  cases t <;> rfl

theorem termSlots_rwTerm (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (t : Term) :
    termSlots (rwTerm N phi σ t) = termSlots t := by
  cases t with
  | jump e => simp [rwTerm, rwEdge, termSlots, argsSlots_append, argsSlots_renA, argsSlots_temps]
  | branch c a b =>
      simp [rwTerm, rwEdge, termSlots, argsSlots_append, argsSlots_renA, argsSlots_temps, exprSlots_renE]
  | ret v =>
      rcases v with _ | ⟨_, e⟩
      · rfl
      · simp [rwTerm, renA, termSlots, exprSlots_renE]
  | trap => rfl

theorem all_isTempArg_rwEdge (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (e : Edge) :
    (rwEdge N phi σ e).args.all isTempArg = e.args.all isTempArg := by
  simp only [rwEdge, List.all_append, List.all_map, Function.comp_def, isTempArg_renA]
  have : ((phi e.target).all fun x => isTempArg ⟨x.1, .temp ⟨ver N x (σ.get x)⟩⟩) = true :=
    List.all_eq_true.mpr fun _ _ => rfl
  rw [this, Bool.and_true]

theorem termExtra_rwTerm (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (t : Term) :
    termExtra (rwTerm N phi σ t) = termExtra t := by
  cases t with
  | branch c a b => simp only [rwTerm, termExtra, all_isTempArg_rwEdge]
  | _ => rfl

theorem retTypedB_rwTerm (fn : Func) (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (t : Term) :
    retTypedB fn (rwTerm N phi σ t) = retTypedB fn t := by
  cases t with
  | ret v _ => rcases v with _ | _ <;> rfl
  | _ => rfl

/-! ### `Ssa.pre` -/

theorem func_not_ok {f : Func} (h : ok f = false) : func f = f := by
  simp [func, body, h]

theorem labels_pre {f : Func} (hl : (f.blocks.map (·.1)).Nodup) : ((pre f).blocks.map (·.1)).Nodup := by
  unfold pre
  split
  · simp only [addEntry, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨hl, by simp, ?_⟩
    simp only [List.mem_map, List.mem_singleton]
    rintro _ ⟨⟨l, blk⟩, hm, rfl⟩ _ rfl
    have := le_maxLabel hm
    simp only at this ⊢
    exact fun e => Nat.not_succ_le_self _ (e ▸ this)
  · exact hl

theorem pre_ok {f : Func} (hf : FuncOk f) : FuncOk (pre f) := by
  obtain ⟨eb, heb, hebp⟩ := hf.entry
  have hpre : ∀ l b, (l, b) ∈ (pre f).blocks → (l, b) ∈ f.blocks ∨ b = entryBlock f :=
    fun _ _ h => mem_pre_blocks h
  have hedge : ∀ e, EdgeOk f e → EdgeOk (pre f) e := by
    rintro e ⟨blk, hb, hp⟩; exact ⟨blk, pre_block hb, hp⟩
  have hds : (pre f).dynIds = f.dynIds := by unfold pre; split <;> rfl
  have hsl : (pre f).slotIds = f.slotIds := by unfold pre; split <;> rfl
  refine ⟨labels_pre hf.labels, ?_, ?_, ?_, by rw [hds]; exact hf.dynIds, by rw [hds, hsl]; exact hf.disjoint,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases pre_entry heb with he | ⟨_, hb, _⟩
    · exact ⟨eb, he ▸ pre_block heb, hebp⟩
    · exact ⟨_, hb, rfl⟩
  · intro l b hb e he
    rcases hpre l b hb with hb | rfl
    · exact hedge e (hf.edges l b hb e he)
    · simp only [entryBlock, Term.edges, List.mem_singleton] at he
      subst he
      exact ⟨eb, pre_block heb, by simp [hebp]⟩
  · have : (pre f).slotIds = f.slotIds := by unfold pre; split <;> rfl
    rw [this]; exact hf.slotIds
  · intro l b hb i hi s hs
    have : (pre f).slotIds = f.slotIds := by unfold pre; split <;> rfl
    rw [this]
    rcases hpre l b hb with hb | rfl
    · rw [hds]; exact hf.slots l b hb i hi s hs
    · simp [entryBlock] at hi
  · intro l b hb i hi s hs
    rw [hds]
    rcases hpre l b hb with hb | rfl
    · exact hf.allocs l b hb i hi s hs
    · simp [entryBlock] at hi
  · intro l b hb i hi s hs
    rw [hds]
    rcases hpre l b hb with hb | rfl
    · exact hf.dynAllocs l b hb i hi s hs
    · simp [entryBlock] at hi
  · intro l b hb s hs
    rw [hds]
    rcases hpre l b hb with hb | rfl
    · exact hf.firsts l b hb s hs
    · simp [entryBlock] at hs
  · have : (pre f).params = f.params := by unfold pre; split <;> rfl
    have h2 : (pre f).slotIds = f.slotIds := by unfold pre; split <;> rfl
    rw [this, h2]; exact hf.params
  · have : (pre f).params = f.params := by unfold pre; split <;> rfl
    rw [this]; exact hf.paramsNodup
  · have : (pre f).paramTys = f.paramTys := by unfold pre; split <;> rfl
    have h2 : (pre f).sig = f.sig := by unfold pre; split <;> rfl
    rw [this, h2]; exact hf.sig
  · have : (pre f).resParam = f.resParam ∧ (pre f).va = f.va := by unfold pre; split <;> exact ⟨rfl, rfl⟩
    rw [this.1, this.2]; exact hf.resVa

/-! ### `Ssa.func` -/

theorem mem_func_blocks {f : Func} (h : ok f = true) {lb : IR.Label × Block} (hm : lb ∈ (func f).blocks) :
    ∃ b, (lb.1, b) ∈ (pre f).blocks ∧ lb.2 = rwBlock (cf f) lb.1 b := by
  simp only [func, body_ok h, rwBlocks, List.mem_map] at hm
  obtain ⟨⟨l, b⟩, hb, rfl⟩ := hm
  exact ⟨b, hb, rfl⟩

theorem mem_func_blocks' {f : Func} (h : ok f = true) {l : IR.Label} {blk : Block}
    (hm : (l, blk) ∈ (func f).blocks) : ∃ b, (l, b) ∈ (pre f).blocks ∧ blk = rwBlock (cf f) l b :=
  mem_func_blocks h hm

theorem phi_noflt {f : Func} (h : ok f = true) : ∀ l, ∀ x ∈ (cf f).phiOf l, x.1.isFlt = false := by
  intro l x hx
  have hc := cf_ok h
  cases hb : (pre f).block l with
  | none => rw [hc.nophi l hb] at hx; cases hx
  | some b => exact ((hc.params l b hb).2 x hx).2

theorem func_labels (f : Func) (h : ok f = true) : (func f).blocks.map (·.1) = (pre f).blocks.map (·.1) := by
  simp [func, body_ok h, rwBlocks, Function.comp_def]

/-- **Construction keeps a function well formed.** -/
theorem func_ok {f : Func} (hf : FuncOk f) : FuncOk (func f) := by
  cases h : ok f with
  | false => rw [func_not_ok h]; exact hf
  | true =>
    have hp := pre_ok hf
    have hc := cf_ok h
    have hsl : (func f).slotIds = f.slotIds := rfl
    have hpsl : (pre f).slotIds = f.slotIds := by unfold pre; split <;> rfl
    have hds : (func f).dynIds = (pre f).dynIds := by
      rw [show (func f).dynIds = f.dynIds from rfl]; unfold pre; split <;> rfl
    refine ⟨?_, ?_, ?_, ?_, by rw [hds]; exact hp.dynIds, by rw [hds, hsl, ← hpsl]; exact hp.disjoint, ?_, ?_, ?_, ?_,
      hf.params, hf.paramsNodup, hf.sig, hf.resVa⟩
    · rw [func_labels f h]; exact hp.labels
    · obtain ⟨eb, heb, hebp⟩ := hp.entry
      refine ⟨_, by rw [func_entry h, func_block h, heb]; rfl, ?_⟩
      simp [rwBlock, hebp, hc.entry]
    · intro l blk hb e he
      obtain ⟨b, hb', rfl⟩ := mem_func_blocks' h hb
      simp only [rwBlock, edges_rwTerm, List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      obtain ⟨cb, hcb, hcp⟩ := hp.edges _ b hb' e he
      refine ⟨rwBlock (cf f) e.target cb, by rw [func_block h]; simp only [rwEdge]; rw [hcb]; rfl, ?_⟩
      simp only [rwBlock, rwEdge, List.map_map, List.map_append, Function.comp_def, verT]
      simp only [← hcp, renA]
    · exact hf.slotIds
    · intro l blk hb i hi s hs
      obtain ⟨b, hb', rfl⟩ := mem_func_blocks' h hb
      obtain ⟨i, hi', σ, n, rfl⟩ := mem_rwBody hi
      rw [slots_rwInst] at hs
      rw [hsl, ← hpsl, hds]
      exact hp.slots _ b hb' i hi' s hs
    · intro l blk hb i hi s hs
      obtain ⟨b, hb', rfl⟩ := mem_func_blocks' h hb
      obtain ⟨i, hi', σ, n, rfl⟩ := mem_rwBody hi
      rw [allocSlots_rwInst] at hs
      rw [hds]
      exact hp.allocs _ b hb' i hi' s hs
    · intro l blk hb i hi s hs
      obtain ⟨b, hb', rfl⟩ := mem_func_blocks' h hb
      obtain ⟨i, hi', σ, n, rfl⟩ := mem_rwBody hi
      rw [dynSlots_rwInst] at hs
      rw [hds]
      exact hp.dynAllocs _ b hb' i hi' s hs
    · intro l blk hb s hs
      obtain ⟨b, hb', rfl⟩ := mem_func_blocks' h hb
      simp only [rwBlock, first_rwTerm] at hs
      rw [hds]
      exact hp.firsts _ b hb' s hs

/-- **Construction keeps a unit well formed.** -/
theorem ssa_ok {g : Cfg.Unit} (h : Cfg.Ok g) : Cfg.Ok (ssa g) := by
  intro f hf
  simp only [ssa, List.mem_map] at hf
  obtain ⟨f, hf, rfl⟩ := hf
  exact func_ok (h f hf)

/-- The blocks of `pre f` are `f`'s and possibly the added entry. -/
theorem pre_blocks_cases {f : Func} {P : IR.Label × Block → Prop} (h : ∀ lb ∈ f.blocks, P lb)
    (he : ∀ l, P (l, entryBlock f)) : ∀ lb ∈ (pre f).blocks, P lb := by
  rintro ⟨l, b⟩ hb
  rcases mem_pre_blocks hb with hb | rfl
  · exact h _ hb
  · exact he l

/-- **A property of blocks that renaming keeps holds of every block of
`func f`** when it holds of `f`'s and of an added entry. -/
theorem func_blocks {f : Func} {P : Block → Prop} (hf : ∀ lb ∈ f.blocks, P lb.2) (he : P (entryBlock f))
    (hr : ∀ c l b, P b → P (rwBlock c l b)) : ∀ lb ∈ (func f).blocks, P lb.2 := by
  intro lb hlb
  cases hk : ok f with
  | false => rw [func_not_ok hk] at hlb; exact hf lb hlb
  | true =>
    obtain ⟨b, hb, e⟩ := mem_func_blocks hk hlb
    rw [e]
    exact hr _ _ b (pre_blocks_cases (P := fun lb => P lb.2) hf (fun _ => he) _ hb)

theorem pre_params (f : Func) : (pre f).params = f.params := by unfold pre; split <;> rfl

theorem rwBlock_params_nodup {f : Func} (h : ok f = true) {l : IR.Label} {b : Block}
    (hb : (l, b) ∈ (pre f).blocks) : (rwBlock (cf f) l b).params.Nodup := by
  have hc := good f h
  have hpb := Func.block_of_mem (pre_ok (okFunc h)).labels hb
  have hbv : ∀ x ∈ b.params ++ (cf f).phiOf l, x.2.idx < (cf f).N := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hc.bound x (List.mem_flatMap.mpr ⟨(l, b), hb, mem_vars_of_param hx⟩)
    · exact hc.phiBound l x hx
  exact nodup_map_on (fun x hx y hy e => (verT_inj (hbv x hx) (hbv y hy) e).1) (hc.nodup l b hpb)

/-- **Construction keeps `ShapeExtraI`.** -/
theorem ssa_shapeExtra {g : Cfg.Unit} (h : ShapeExtraI g) : ShapeExtraI (ssa g) := by
  have key : ∀ f ∈ g.funcs, ok f = true → ∀ lb ∈ (pre f).blocks,
      (∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)) ∧
      (lb.2.body.all instExtraI && termExtra lb.2.term) = true := by
    intro f hf _
    apply pre_blocks_cases
    · intro lb hlb
      refine ⟨h.slotRefs f hf lb hlb, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨(h.funcs f hf).insts lb hlb, (h.funcs f hf).terms lb hlb⟩
    · intro l
      simp [entryBlock, blockSlots, termSlots, argsSlots, termExtra]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf lb hlb
    simp only [ssa, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    cases hk : ok f with
    | false => rw [func_not_ok hk] at hlb; exact h.blockParams f hf lb hlb
    | true =>
      obtain ⟨b, hb, e⟩ := mem_func_blocks hk hlb
      rw [e]; exact rwBlock_params_nodup hk hb
  · intro f hf lb hlb
    simp only [ssa, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    cases hk : ok f with
    | false => rw [func_not_ok hk] at hlb; exact h.slotRefs f hf lb hlb
    | true =>
      obtain ⟨b, hb, e⟩ := mem_func_blocks hk hlb
      rw [e]
      intro s hs
      simp only [blockSlots, rwBlock, termSlots_rwTerm, flatMap_rwBody instSlots (instSlots_rwInst _)] at hs
      exact (key f hf hk _ hb).1 s hs
  · simpa [ssa, List.map_map, Function.comp_def] using h.names
  · intro f hf
    simp only [ssa, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    cases hk : ok f with
    | false => rw [func_not_ok hk]; exact h.funcs f hf
    | true =>
      have hfx := h.funcs f hf
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro lb hlb i hi
        obtain ⟨b, hb, e⟩ := mem_func_blocks hk hlb
        rw [e] at hi
        obtain ⟨i, hi', σ, n, rfl⟩ := mem_rwBody hi
        rw [instExtraI_rwInst]
        have := (key f hf hk _ hb).2
        simp only [Bool.and_eq_true, List.all_eq_true] at this
        exact this.1 i hi'
      · intro lb hlb
        obtain ⟨b, hb, e⟩ := mem_func_blocks hk hlb
        rw [e]
        simp only [rwBlock, termExtra_rwTerm]
        have := (key f hf hk _ hb).2
        simp only [Bool.and_eq_true] at this
        exact this.2
      · exact hfx.params
      · exact hfx.dyns

/-- **Construction keeps `progExtra`.** -/
theorem ssa_progExtra {g : Cfg.Unit} (h : progExtra g = true) : progExtra (ssa g) = true := by
  simp only [progExtra, List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro fn hfn
  simp only [ssa, List.mem_map] at hfn
  obtain ⟨f, hf, rfl⟩ := hfn
  obtain ⟨hs, hb⟩ := h f hf
  refine ⟨hs, ?_⟩
  cases hk : ok f with
  | false => rw [func_not_ok hk] at *; exact hb
  | true =>
    have key : ∀ lb ∈ (pre f).blocks, (∀ i ∈ lb.2.body, callTypedB i = true) ∧ retTypedB f lb.2.term = true :=
      pre_blocks_cases hb (fun _ => ⟨by simp [entryBlock], rfl⟩)
    intro lb hlb
    obtain ⟨b, hb', e⟩ := mem_func_blocks hk hlb
    rw [e]
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨i, hi', σ, n, rfl⟩ := mem_rwBody hi
      rw [callTypedB_rwInst]; exact (key _ hb').1 i hi'
    · simp only [rwBlock]
      rw [retTypedB_rwTerm]; exact (key _ hb').2

end VerifiedCC.Proof.Ssa
