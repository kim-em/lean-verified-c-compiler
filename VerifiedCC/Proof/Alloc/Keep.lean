/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Alloc.Lookup
import VerifiedCC.Backend.X64.Emit

/-!
# What the register allocator keeps

`Regalloc.unit` renames the registers of every function of a unit and
changes nothing else: the globals, declarations, the functions' names,
signatures, slots, entries, labels and parameter widths are the
original's. So the allocated unit is well formed (`unit_ok`, from the
colouring's `Respects`: block and function parameters stay distinct),
passes emission's checks exactly when the original does
(`unitChecks_unit`), and has the original's symbols (`symsOf_unit`).
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx

@[simp] theorem unit_globals (m : Mx.Unit) : (Regalloc.unit m).globals = m.globals := rfl
@[simp] theorem unit_decls (m : Mx.Unit) : (Regalloc.unit m).decls = m.decls := rfl
@[simp] theorem unit_target (m : Mx.Unit) : (Regalloc.unit m).target = m.target := rfl
@[simp] theorem unit_funcs (m : Mx.Unit) : (Regalloc.unit m).funcs = m.funcs.map Regalloc.func := rfl

@[simp] theorem func_name (f : Func) : (Regalloc.func f).name = f.name := rfl
@[simp] theorem func_sig (f : Func) : (Regalloc.func f).sig = f.sig := rfl
@[simp] theorem func_va (f : Func) : (Regalloc.func f).va = f.va := rfl
@[simp] theorem func_slots (f : Func) : (Regalloc.func f).slots = f.slots := rfl
@[simp] theorem func_entry (f : Func) : (Regalloc.func f).entry = f.entry := rfl
@[simp] theorem func_params_fst (f : Func) : (Regalloc.func f).params.map (·.1) = f.params.map (·.1) := by
  rw [Regalloc.func_eq, Func.rename_params, List.map_map]; rfl
@[simp] theorem func_params_length (f : Func) : (Regalloc.func f).params.length = f.params.length := by
  rw [Regalloc.func_eq, Func.rename_params, List.length_map]

/-- Unit `u` of the allocated units. -/
theorem getElem?_unit {P : List Mx.Unit} {u : Nat} {un : Mx.Unit} (h : (P.map Regalloc.unit)[u]? = some un) :
    ∃ m, P[u]? = some m ∧ un = Regalloc.unit m := by
  rw [List.getElem?_map] at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨m, hm, rfl⟩

theorem symsOf_unit (P : List Mx.Unit) : symsOf (P.map Regalloc.unit) = symsOf P := by
  rw [unit_eq]; exact symsOf_renU _ P

theorem findDef_unit (P : List Mx.Unit) (s : C.Sym) :
    findDef (P.map Regalloc.unit) s = (findDef P s).map fun p => (p.1, Regalloc.func p.2) := by
  rw [unit_eq]; exact findDef_renU _ P s

theorem findDef_unit_none {P : List Mx.Unit} {s : C.Sym} :
    findDef (P.map Regalloc.unit) s = none ↔ findDef P s = none := by
  rw [findDef_unit]; cases findDef P s <;> simp

/-! ## Well-formedness -/

theorem block_of_mem : ∀ {bl : List (IR.Label × Mx.Block)}, (bl.map (·.1)).Nodup → ∀ {lb : IR.Label × Mx.Block}, lb ∈ bl →
    (bl.find? (·.1 == lb.1)).map (·.2) = some lb.2
  | [], _, _, h => nomatch h
  | x :: bl, hnd, lb, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : x.1 ≠ lb.1 := fun he =>
        (List.nodup_cons.mp hnd).1 (by show x.1 ∈ _; rw [he]; exact List.mem_map_of_mem (f := (·.1)) h)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact block_of_mem (List.nodup_cons.mp hnd).2 h

theorem nodup_map_of {σ : VReg → VReg} {l : List VReg} (hnd : l.Nodup)
    (h : ∀ p ∈ l, ∀ v ∈ l, v ≠ p → σ p ≠ σ v) : (l.map σ).Nodup := by
  unfold List.Nodup at hnd ⊢
  rw [List.pairwise_map]
  exact hnd.imp_of_mem fun ha hb hne => h _ ha _ hb (Ne.symm hne)

/-- **The allocated function is well formed.** -/
theorem func_ok {f : Func} (h : f.Ok) : (Regalloc.func f).Ok := by
  have hr := Regalloc.respects f
  rw [Regalloc.func_eq]
  refine Func.Ok.rename h (fun lb hlb => ?_) (nodup_map_of h.params hr.fparams)
  have hb : f.block lb.1 = some lb.2 := block_of_mem h.labels hlb
  exact nodup_map_of (h.blockParams lb hlb) fun p hp v hv hne =>
    hr.params lb.1 lb.2 hb p hp v (List.mem_append_left _ hv) hne

/-- **The allocated unit is well formed.** -/
theorem unit_ok {m : Mx.Unit} (h : m.Ok) : (Regalloc.unit m).Ok where
  funcs := by
    intro f hf
    simp only [unit_funcs, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact func_ok (h.funcs f hf)
  names := by simpa [List.map_map, Function.comp_def] using h.names

/-! ## Emission's checks -/

theorem any_name_unit (m : Mx.Unit) (f : SymRef) :
    (Regalloc.unit m).funcs.any (·.name == f) = m.funcs.any (·.name == f) := by
  simp [List.any_map, Function.comp_def]

theorem callResolved_rename (m : Mx.Unit) (σ : VReg → VReg) (i : Mx.Instr) :
    callResolved (Regalloc.unit m) (i.rename σ) = callResolved m i := by
  cases i <;> simp only [Instr.rename, callResolved, any_name_unit]

theorem callDeclared_rename (m : Mx.Unit) (σ : VReg → VReg) (i : Mx.Instr) :
    callDeclared (Regalloc.unit m) (i.rename σ) = callDeclared m i := by
  cases i <;> simp only [Instr.rename, callDeclared, any_name_unit, unit_decls]
  simp [List.map_map, Function.comp_def, Arg.rename, show argKey = fun x => (x.w.n, x.flt) from rfl,
    show retKey = fun x : Bits × Bool × Option VReg => (x.1.n, x.2.1) from rfl]

theorem intArgs_rename (σ : VReg → VReg) (args : List Arg) :
    intArgs (args.map (Arg.rename σ)) = (intArgs args).map (Arg.rename σ) := by
  simp [intArgs, List.filter_map, Function.comp_def, Arg.rename]

theorem sseArgs_rename (σ : VReg → VReg) (args : List Arg) :
    sseArgs (args.map (Arg.rename σ)) = (sseArgs args).map (Arg.rename σ) := by
  simp [sseArgs, List.filter_map, Function.comp_def, Arg.rename]

theorem callArgsOk_rename (σ : VReg → VReg) (i : Mx.Instr) : callArgsOk (i.rename σ) = callArgsOk i := by
  cases i with
  | call _ _ ret | callInd _ _ ret =>
    cases ret <;> simp [Instr.rename, callArgsOk, intArgs_rename, sseArgs_rename, Function.comp_def, Arg.rename]
  | _ => simp [Instr.rename, callArgsOk]

theorem retWidthOk_rename (f : Func) (σ : VReg → VReg) (t : Mx.Term) :
    retWidthOk (Regalloc.func f) (t.rename σ) = retWidthOk f t := by
  cases t with
  | ret v => cases v <;> simp [Term.rename, retWidthOk]
  | _ => simp [Term.rename, retWidthOk]

theorem isRelease_rename (σ : VReg → VReg) (i : Mx.Instr) : (i.rename σ).isRelease = i.isRelease := by
  cases i <;> rfl

theorem isDynAlloc_rename (σ : VReg → VReg) (i : Mx.Instr) : (i.rename σ).isDynAlloc = i.isDynAlloc := by
  cases i <;> rfl

theorem releaseOk_func (f : Func) : releaseOk (Regalloc.func f) = releaseOk f := by
  have hf : (Regalloc.func f).blocks = f.blocks.map fun lb => (lb.1, lb.2.rename (Regalloc.colour f)) := rfl
  simp only [releaseOk, Func.releases, Func.dynamic, hf, List.any_map, Function.comp_def, Block.rename,
    isRelease_rename, isDynAlloc_rename]

/-- **Emission's checks see no register**: against the same sections
`secs`, the allocated unit passes them exactly when the original does.
This does not carry the sections' own check (`dirPlaceable`) from the
original unit's emission to the allocated one's, whose homes and so
instructions differ; `Main.total_intake` gets that for the allocated unit's sections
directly, from `emitUnit_placeable'`. -/
theorem unitChecks_unit (m : Mx.Unit) (secs : List ObjSection) :
    unitChecks (Regalloc.unit m) secs = unitChecks m secs := by
  unfold unitChecks
  have hf : ∀ f : Func, (Regalloc.func f).blocks = f.blocks.map fun lb => (lb.1, lb.2.rename (Regalloc.colour f)) :=
    fun _ => rfl
  simp only [unit_funcs, unit_decls, unit_globals, List.all_map, Function.comp_def, hf, func_params_length,
    Block.rename, callResolved_rename, callDeclared_rename, callArgsOk_rename, retWidthOk_rename, func_sig,
    Func.pflt, vaFixedOk, func_va, releaseOk_func]

end VerifiedCC.Proof.Alloc
