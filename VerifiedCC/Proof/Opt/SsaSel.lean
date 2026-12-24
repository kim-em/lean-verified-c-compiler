/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Fresh
import VerifiedCC.Proof.Ssa.Form
import VerifiedCC.Proof.Opt.Middle
import VerifiedCC.Proof.Opt.SlotsSsa

/-!
# SSA construction of selected functions, for passes

A pass whose rewriting breaks SSA form (slot promotion, docs/design/OPT.md
section 8) rebuilds it for the functions it rewrote (`Compile.ssaSel`),
leaving the others as they are. Units so related (`SelRel`) are a `Mix`
(`mix_sel`), so the output refines the input with no escape, for every
marking of model-only failures (`correct_sel`, from `Ssa.correct_mixOpt`),
the form a pass's contract asks (`Opt.Pass.Correct.correct`). The output
keeps `Pre` (`pre_ssaSel`) and every function's header (`header_swF`),
and, for a well-formed unit with distinct block parameters, is in SSA
form of its non-floating temporaries where the functions left as they
are already were (`ssaInt_ssaSel`).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Ssa VerifiedCC.Proof.Ssa

theorem ite_swF (q : Func → Bool) (f : Func) : (if q f then Ssa.func f else f) = swF (q f) f := by
  cases q f <;> rfl

theorem ssaSel_funcs (q : Func → Bool) (g : Cfg.Unit) :
    (ssaSel q g).funcs = g.funcs.map fun f => swF (q f) f := by
  simp only [ssaSel, ite_swF]

@[simp] theorem swF_name (p : Bool) (f : Func) : (swF p f).name = f.name := by cases p <;> rfl

theorem header_swF (p : Bool) (f : Func) : Header (swF p f) = Header f := by cases p <;> rfl

/-! ### The units related -/

/-- Units each of which is its counterpart with selected functions
constructed. -/
inductive SelRel : List Cfg.Unit → List Cfg.Unit → Prop
  | nil : SelRel [] []
  | cons {g gs gs'} (q : Func → Bool) : SelRel gs gs' → SelRel (g :: gs) (ssaSel q g :: gs')

/-- The symbols of a list of units, read from their symbols and strings. -/
def symsOf (ks : List (List SymRef × List String)) : List C.Sym :=
  C.dedup (ks.zipIdx.flatMap (fun (k, u) => k.1.map (symOfRef u)) ++
    ks.zipIdx.flatMap fun (k, u) => k.2.map fun s => ⟨some u, s⟩)

theorem syms_eq (gs : List Cfg.Unit) : syms gs = symsOf (gs.map fun g => (g.syms, g.strs)) := by
  simp only [syms, symsOf, List.zipIdx_map, List.flatMap_map]; rfl

theorem SelRel.keys {gs gs' : List Cfg.Unit} (h : SelRel gs gs') :
    gs'.map (fun g => (g.syms, g.strs)) = gs.map (fun g => (g.syms, g.strs)) := by
  induction h with
  | nil => rfl
  | cons q _ ih => simp only [List.map_cons, ih]; rfl

theorem SelRel.decls {gs gs' : List Cfg.Unit} (h : SelRel gs gs') : gs'.map (·.decls) = gs.map (·.decls) := by
  induction h with
  | nil => rfl
  | cons q _ ih => simp only [List.map_cons, ih]; rfl

theorem find_swF (q : Func → Bool) (l : List Func) (sym : String) :
    (l.map fun f => swF (q f) f).find? (·.name.name == sym) = (l.find? (·.name.name == sym)).map fun f => swF (q f) f := by
  rw [List.find?_map]; simp [Function.comp_def]

theorem SelRel.funcIn {gs gs' : List Cfg.Unit} (h : SelRel gs gs') :
    ∃ En : Nat → Func → Bool, ∀ u sym, funcIn gs' u sym = (funcIn gs u sym).map fun fn => swF (En u fn) fn := by
  induction h with
  | nil => exact ⟨fun _ _ => false, fun u sym => by simp [Cfg.funcIn]⟩
  | cons q _ ih =>
    obtain ⟨En, hEn⟩ := ih
    refine ⟨fun u => match u with | 0 => q | u + 1 => En u, fun u sym => ?_⟩
    cases u with
    | zero => simp only [Cfg.funcIn, List.getElem?_cons_zero, ssaSel_funcs, find_swF]
    | succ u => simpa only [Cfg.funcIn, List.getElem?_cons_succ] using hEn u sym

/-- **Selected construction is a `Mix`.** -/
theorem mix_sel {gs gs' : List Cfg.Unit} (h : SelRel gs gs') : ∃ En, Mix En gs gs' := by
  obtain ⟨En, hEn⟩ := h.funcIn
  exact ⟨En, ⟨by rw [syms_eq, syms_eq, h.keys], h.decls, hEn⟩⟩

/-- **Selected construction refines with no escape**, for every marking
of model-only failures, from every startup memory, for well-formed units
with distinct block parameters. -/
theorem correct_sel {gs gs' : List Cfg.Unit} (hok : ∀ g ∈ gs, Cfg.Ok g)
    (hnd : ∀ g ∈ gs, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) (h : SelRel gs gs')
    (E : C.EnvSpec) (m₀ : C.Mem) (MO : Cfg.State × List C.Event → Prop) :
    Opt.Refines MO (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) := by
  obtain ⟨En, hK⟩ := mix_sel h
  exact correct_mixOpt E hK good (allOk hok hnd) m₀ MO

/-- Selected construction keeps the bridge's fresh allocations. -/
theorem freshAllocs_sel {gs gs' : List Cfg.Unit} (hok : ∀ g ∈ gs, Cfg.Ok g)
    (hnd : ∀ g ∈ gs, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) (h : SelRel gs gs')
    {E : C.EnvSpec} {m₀ : C.Mem} (hf : Bridge.FreshAllocs' gs E m₀) : Bridge.FreshAllocs' gs' E m₀ := by
  obtain ⟨En, hK⟩ := mix_sel h
  exact freshAllocs_mix hK (allOk hok hnd) hf

/-! ### What the output keeps -/

theorem callTyped_rwInst {N : Nat} {σ : Env} {n : Nat} {i : Inst} (h : Bridge.CallTyped i) :
    Bridge.CallTyped (rwInst N σ n i) := by
  cases i with
  | op i =>
    cases i with
    | call dst f sig args =>
      simp only [rwInst, renI, Bridge.CallTyped] at h ⊢
      refine ⟨by rw [renA_fst]; exact h.1, fun x hx => ?_⟩
      cases dst with
      | none => cases hx
      | some y => simp only [Option.map_some, Option.some.injEq] at hx; subst hx; exact h.2 y rfl
    | _ => trivial
  | _ => trivial

theorem retTyped_rwTerm {fn : Func} {N : Nat} {phi : IR.Label → List ATemp} {σ : Env} {t : Term}
    (h : Bridge.RetTyped fn t) : Bridge.RetTyped fn (rwTerm N phi σ t) := by
  cases t with
  | ret v _ => rcases v with _ | _ <;> exact h
  | _ => trivial

theorem func_nodup {f : Func} (h : ∀ lb ∈ f.blocks, lb.2.params.Nodup) :
    ∀ lb ∈ (Ssa.func f).blocks, lb.2.params.Nodup := by
  intro lb hlb
  cases hk : Ssa.ok f with
  | false => rw [func_not_ok hk] at hlb; exact h lb hlb
  | true =>
    obtain ⟨b, hb, e⟩ := mem_func_blocks hk hlb
    rw [e]
    exact rwBlock_params_nodup hk hb

theorem func_calls {f : Func} (h : ∀ l blk, (l, blk) ∈ f.blocks → ∀ i ∈ blk.body, Bridge.CallTyped i) :
    ∀ l blk, (l, blk) ∈ (Ssa.func f).blocks → ∀ i ∈ blk.body, Bridge.CallTyped i := by
  intro l blk hlb i hi
  cases hk : Ssa.ok f with
  | false => rw [func_not_ok hk] at hlb; exact h l blk hlb i hi
  | true =>
    obtain ⟨b, hb, rfl⟩ := mem_func_blocks' hk hlb
    obtain ⟨i, hi', σ, n, rfl⟩ := mem_rwBody hi
    have key := pre_blocks_cases (P := fun lb => ∀ i ∈ lb.2.body, Bridge.CallTyped i)
      (fun lb hlb => h lb.1 lb.2 hlb) (fun _ => by simp [entryBlock]) _ hb
    exact callTyped_rwInst (key i hi')

theorem func_rets {f : Func} (h : ∀ l blk, (l, blk) ∈ f.blocks → Bridge.RetTyped f blk.term) :
    ∀ l blk, (l, blk) ∈ (Ssa.func f).blocks → Bridge.RetTyped (Ssa.func f) blk.term := by
  intro l blk hlb
  cases hk : Ssa.ok f with
  | false => rw [func_not_ok hk] at hlb ⊢; exact h l blk hlb
  | true =>
    obtain ⟨b, hb, rfl⟩ := mem_func_blocks' hk hlb
    have key := pre_blocks_cases (P := fun lb => Bridge.RetTyped f lb.2.term)
      (fun lb hlb => h lb.1 lb.2 hlb) (fun _ => trivial) _ hb
    exact retTyped_rwTerm (fn := Ssa.func f) key

/-- **Selected construction keeps `Pre`.** -/
theorem pre_ssaSel {g : Cfg.Unit} (q : Func → Bool) (h : Pre g) : Pre (ssaSel q g) := by
  have hmem : ∀ {P : Func → Prop}, (∀ f ∈ g.funcs, P f → P (Ssa.func f)) → (∀ f ∈ g.funcs, P f) →
      ∀ f ∈ (ssaSel q g).funcs, P f := by
    intro P hk hf F hF
    rw [ssaSel_funcs, List.mem_map] at hF
    obtain ⟨f, hf', rfl⟩ := hF
    cases q f
    · exact hf f hf'
    · exact hk f hf' (hf f hf')
  refine ⟨hmem (fun _ _ => func_ok) h.ok, hmem (fun _ _ => func_nodup) h.nodup,
    ⟨hmem (fun _ _ hs => hs) h.prog.slotPos, hmem (fun _ _ => func_calls) h.prog.calls,
      hmem (fun _ _ => func_rets) h.prog.rets⟩, ?_⟩
  intro F hF
  rw [ssaSel_funcs, List.mem_map] at hF
  obtain ⟨f, hf', rfl⟩ := hF
  cases q f
  · exact h.slots f hf'
  · exact funcDisc_func (h.ok f hf') (h.slots f hf')

/-- **Selected construction's output is in SSA form of its non-floating
temporaries**, for a well-formed unit with distinct block parameters,
where the functions it leaves as they are already are. -/
theorem ssaInt_ssaSel {g : Cfg.Unit} {q : Func → Bool} (hok : Cfg.Ok g)
    (hnd : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup)
    (hkeep : ∀ f ∈ g.funcs, q f = false → Cfg.SsaIntF f) : Cfg.SsaInt (ssaSel q g) := by
  intro F hF
  rw [ssaSel_funcs, List.mem_map] at hF
  obtain ⟨f, hf, rfl⟩ := hF
  cases hq : q f
  · exact hkeep f hf hq
  · exact func_ssaInt (hok f hf) (hnd f hf)

end VerifiedCC.Proof.Opt
