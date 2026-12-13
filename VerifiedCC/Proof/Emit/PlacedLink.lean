/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv
import VerifiedCC.Proof.Emit.DataLink

/-!
# Where the link puts the emitted code (`placed_ctxOf`)

From the premises of `Emit.correct` (every unit emits, the objects link
into `L`, the image is loaded), a placement of the emitted code
(`placementOf`) and the facts about it the simulation proofs assume.

* **The units' objects** (`objs_get`): the `u`-th object is the emission
  of the `u`-th unit with its options.
* **A function's code in its object** (`section_of_func`): the `.text`
  section holds `sized (emitFunc …)` contiguously.
* **In the linked program** (`linked_func`): our pieces are not erased
  (every definition of an emitted unit is strong, so never preempted),
  so the linked `.text` piece holds the function's code; in the
  executable it sits after the pieces before it (`exe_split`).
* **The placement** (`placementOf`): a function's entry is the index of
  its label in the executable; body and continuation positions are the
  offsets of `instrOff` and `callPre`.

What is not derived from the link is gathered in `LinkGaps`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## The units' objects -/

theorem objs_get {f : Opts × Mx.Unit → Except CompileError Obj} :
    ∀ (os : List Opts) (ms : List Mx.Unit) (objs : List Obj), (os.zip ms).mapM f = .ok objs →
      os.length = ms.length → ∀ (u : Nat) (un : Mx.Unit), ms[u]? = some un →
      ∃ o, objs[u]? = some o ∧ f (optsOf os u, un) = .ok o
  | [], ms, objs, _, hl, u, un, hu => by
    cases ms with
    | nil => simp at hu
    | cons => simp at hl
  | o :: os, [], objs, _, hl, u, un, hu => by simp at hl
  | o :: os, m :: ms, objs, h, hl, u, un, hu => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    cases hf : f (o, m) with
    | error e => rw [hf] at h; cases h
    | ok x =>
      rw [hf] at h
      cases hr : (os.zip ms).mapM f with
      | error e => simp [hr, bind, Except.bind] at h
      | ok xs =>
        simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases u with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          subst hu
          exact ⟨x, rfl, by simpa [optsOf] using hf⟩
        | succ u =>
          obtain ⟨o', h1, h2⟩ := objs_get os ms xs hr (by simpa using hl) u un (by simpa using hu)
          exact ⟨o', by simpa using h1, by simpa [optsOf] using h2⟩

theorem objs_length {f : Opts × Mx.Unit → Except CompileError Obj} :
    ∀ (os : List Opts) (ms : List Mx.Unit) (objs : List Obj), (os.zip ms).mapM f = .ok objs →
      os.length = ms.length → objs.length = ms.length
  | [], ms, objs, h, hl => by
    cases ms with
    | nil => simp [pure, Except.pure] at h; subst h; rfl
    | cons => simp at hl
  | o :: os, [], objs, _, hl => by simp at hl
  | o :: os, m :: ms, objs, h, hl => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    cases hf : f (o, m) with
    | error e => rw [hf] at h; cases h
    | ok x =>
      rw [hf] at h
      cases hr : (os.zip ms).mapM f with
      | error e => simp [hr, bind, Except.bind] at h
      | ok xs =>
        simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [objs_length os ms xs hr (by simpa using hl)]

theorem emit_tag {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : obj.tag = o.unitTag := by
  unfold emit at h
  simp only [] at h
  split at h
  · cases h; rfl
  · cases h

/-- Every definition of an emitted unit is strong. -/
theorem emit_defs_strong {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : ∀ d ∈ obj.defs, d.weak = false := by
  rw [(emit_ok_eq h).2.2.1]
  intro d hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter] at hd
  rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-! ## A function's code in its object -/

theorem lower_ofCode : ∀ (pos : Nat) (c : Code), (EItem.lower pos (EItem.ofCode c)).2 = sized c
  | _, [] => rfl
  | pos, d :: c => by
    simp only [EItem.ofCode, List.map_cons, EItem.lower, sized] at *
    rw [show (EItem.lower (pos + dirSize d) (c.map EItem.dir)).2 = sized c from lower_ofCode _ c]
    rfl

/-- **The function's code in the `.text` section** of its object. -/
theorem section_of_func (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) {fi : Nat} {f : Mx.Func}
    (hf : u.funcs[fi]? = some f) :
    ∃ s ∈ (emitUnit o u alloc).sections, s.kind = .text ∧ s.start = startLabel o .text ∧
      ∃ pre post, s.dirs = ⟨.label (startLabel o .text), 0⟩ :: pre ++ sized (emitFunc o fi f (alloc f)) ++ post := by
  let codes := u.funcs.zipIdx.map fun (x : Mx.Func × Nat) => (x.1, emitFunc o x.2 x.1 (alloc x.1))
  have hmem : (f, emitFunc o fi f (alloc f)) ∈ codes := by
    refine List.mem_map.mpr ⟨(f, fi), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hf
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
  let text : List EItem := codes.flatMap fun (x : Mx.Func × Code) => EItem.ofCode x.2
  have htext : text = EItem.ofCode (A.flatMap fun (x : Mx.Func × Code) => x.2) ++
      EItem.ofCode (emitFunc o fi f (alloc f)) ++ EItem.ofCode (B.flatMap fun (x : Mx.Func × Code) => x.2) := by
    simp only [text, hAB, List.flatMap_append, List.flatMap_cons, EItem.ofCode, List.map_append, List.map_flatMap,
      List.append_assoc]
  have hne : text ≠ [] := by
    rw [htext]; unfold emitFunc; simp [EItem.ofCode]
  have hdirs : (EItem.lower 0 (.dir (.label (startLabel o .text)) :: text)).2 =
      ⟨.label (startLabel o .text), 0⟩ :: sized (A.flatMap fun (x : Mx.Func × Code) => x.2) ++
        sized (emitFunc o fi f (alloc f)) ++ sized (B.flatMap fun (x : Mx.Func × Code) => x.2) := by
    rw [show (EItem.dir (.label (startLabel o .text)) :: text) =
      EItem.ofCode ([.label (startLabel o .text)] ++ (A.flatMap fun (x : Mx.Func × Code) => x.2) ++
        emitFunc o fi f (alloc f) ++ (B.flatMap fun (x : Mx.Func × Code) => x.2)) by
      rw [htext]; simp [EItem.ofCode]]
    rw [lower_ofCode]
    simp [sized, dirSize]
  refine ⟨{ kind := .text, start := startLabel o .text, dirs := (EItem.lower 0 (.dir (.label (startLabel o .text)) :: text)).2 },
    ?_, rfl, rfl, _, _, hdirs⟩
  simp only [emitUnit, List.mem_map, List.mem_filter]
  refine ⟨(.text, EItem.lower 0 (.dir (.label (startLabel o .text)) :: text)), ⟨(.text, text), ⟨?_, ?_⟩, rfl⟩, rfl⟩
  · simp [text, codes]
  · cases h : text with
    | nil => exact absurd h hne
    | cons _ _ => rfl

end VerifiedCC.Proof.Emit
