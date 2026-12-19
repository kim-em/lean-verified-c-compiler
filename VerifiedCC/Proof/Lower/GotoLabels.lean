/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SwitchSeek
import VerifiedCCSpec.Frontend.Typed

/-!
# The labels of a function body, in C and in the lowering

The lowering numbers the labels of a function body (`label`, `case`,
`default`) in source order (`SCtx.lb`), and a label's name by its place
among them (`SCtx.lab`, from `labs`). This file relates the two
numberings, and shows that a `goto`'s label, which `Typed.labelsOk`
asks the body to define, is found by C's jump (`C.seek`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

mutual
theorem nlabels_eq : ∀ s : Stmt, nlabels s = (labs s).length
  | .label _ s | .case _ _ s | .default s => by simp [nlabels, labs, nlabels_eq s]
  | .block _ body => by simp only [nlabels, labs]; exact nlabelsArr_eq body
  | .ite _ t e => by simp [nlabels, labs, nlabels_eq t, nlabels_eq e]
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => by simp [nlabels, labs, nlabels_eq b]
  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null => rfl
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ | .computedGoto _ => rfl

theorem nlabelsArr_eq : ∀ ss : Array Stmt, nlabelsArr ss = (labsArr ss).length
  | ⟨ss⟩ => by simp only [nlabelsArr, labsArr]; exact nlabelsList_eq ss

theorem nlabelsList_eq : ∀ ss : List Stmt, nlabelsList ss = (labsList ss).length
  | [] => rfl
  | s :: ss => by simp [nlabelsList, labsList, nlabels_eq s, nlabelsList_eq ss]
end

mutual
theorem labelNames_eq : ∀ s : Stmt, Frontend.Typed.labelNames s = (labs s).filterMap id
  | .label _ s => by simp [Frontend.Typed.labelNames, labs, labelNames_eq s]
  | .case _ _ s | .default s => by simp [Frontend.Typed.labelNames, labs, labelNames_eq s]
  | .block _ body => by simp only [Frontend.Typed.labelNames, labs]; exact labelNamesArr_eq body
  | .ite _ t e => by simp [Frontend.Typed.labelNames, labs, labelNames_eq t, labelNames_eq e]
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => by
    simp [Frontend.Typed.labelNames, labs, labelNames_eq b]
  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null => rfl
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ | .computedGoto _ => rfl

theorem labelNamesArr_eq : ∀ ss : Array Stmt, Frontend.Typed.labelNamesArr ss = (labsArr ss).filterMap id
  | ⟨ss⟩ => by simp only [Frontend.Typed.labelNamesArr, labsArr]; exact labelNamesList_eq ss

theorem labelNamesList_eq : ∀ ss : List Stmt, Frontend.Typed.labelNamesList ss = (labsList ss).filterMap id
  | [] => rfl
  | s :: ss => by simp [Frontend.Typed.labelNamesList, labsList, labelNames_eq s, labelNamesList_eq ss]
end

/-- In a list of labels whose names are distinct, a name's first place
is its place. -/
theorem idxOf?_of_getElem? : ∀ {L : List (Option String)} {i : Nat} {x : String},
    (L.filterMap id).Nodup → L[i]? = some (some x) → L.idxOf? (some x) = some i
  | [], _, _, _, h => by simp at h
  | a :: L, 0, x, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [List.idxOf?_cons]
  | a :: L, i + 1, x, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    have hx : x ∈ L.filterMap id := List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? h, rfl⟩
    rw [List.idxOf?_cons]
    by_cases ha : a = some x
    · subst ha
      simp only [List.filterMap_cons, id] at hnd
      exact absurd hx (List.nodup_cons.1 hnd).1
    · have hnd' : (L.filterMap id).Nodup := by
        cases a with
        | none => simpa using hnd
        | some y => simp only [List.filterMap_cons, id] at hnd; exact (List.nodup_cons.1 hnd).2
      have : (a == some x) = false := by simpa using ha
      rw [this]; simp [idxOf?_of_getElem? hnd' h]

/-- The names a place of the list holds: one place each. -/
theorem idxOf?_inj {L : List (Option String)} {x y : String} {i : Nat}
    (hx : L.idxOf? (some x) = some i) (hy : L.idxOf? (some y) = some i) : y = x := by
  obtain ⟨h₁, e₁, -⟩ := List.idxOf?_eq_some_iff.1 hx
  obtain ⟨_, e₂, -⟩ := List.idxOf?_eq_some_iff.1 hy
  rw [e₁] at e₂; exact (Option.some.inj e₂).symm

/-- `LabAt X ls`: the names among the labels `ls` (those of a statement
lowered in `X`) are numbered from `X.lb` on, by `X.lab`. -/
def LabAt (X : SCtx) (ls : List (Option String)) : Prop :=
  ∀ i x, ls[i]? = some (some x) → X.lab x = some (X.lb + i)

@[simp] theorem lab_loopBody (X : SCtx) : X.loopBody.lab = X.lab := rfl
@[simp] theorem lab_switchBody (X : SCtx) : X.switchBody.lab = X.lab := rfl
@[simp] theorem lab_shift (X : SCtx) (k : Nat) : (X.shift k).lab = X.lab := rfl
@[simp] theorem labAt_loopBody {X : SCtx} {ls : List (Option String)} : LabAt X.loopBody ls ↔ LabAt X ls := Iff.rfl
@[simp] theorem labAt_switchBody {X : SCtx} {ls : List (Option String)} : LabAt X.switchBody ls ↔ LabAt X ls :=
  Iff.rfl

theorem LabAt.append_left {X : SCtx} {a b : List (Option String)} (h : LabAt X (a ++ b)) : LabAt X a :=
  fun i x hi => h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi)

theorem LabAt.append_right {X : SCtx} {a b : List (Option String)} (h : LabAt X (a ++ b)) :
    LabAt (X.shift a.length) b := fun i x hi => by
  have := h (a.length + i) x (by rw [List.getElem?_append_right (Nat.le_add_right _ _)]; simpa using hi)
  simpa [SCtx.shift, Nat.add_assoc] using this

theorem LabAt.cons {X : SCtx} {a : Option String} {b : List (Option String)} (h : LabAt X (a :: b)) :
    LabAt (X.shift 1) b := by
  have := LabAt.append_right (a := [a]) h; simpa using this

theorem LabAt.head {X : SCtx} {x : String} {b : List (Option String)} (h : LabAt X (some x :: b)) :
    X.lab x = some X.lb := by
  simpa using h 0 x rfl

/-- The function's numbering is `LabAt` for its body. -/
theorem labAt_func {X : SCtx} {L : List (Option String)} (hl : X.lab = fun x => L.idxOf? (some x))
    (hb : X.lb = 0) (hnd : (L.filterMap id).Nodup) : LabAt X L := fun i x hi => by
  rw [hl, hb, Nat.zero_add]; exact idxOf?_of_getElem? hnd hi

/-- The jump of `goto x`, in C and in `Lc`, in a function numbered by
places in `L`. -/
theorem swJ_label {X : SCtx} {L : List (Option String)} (hl : X.lab = fun x => L.idxOf? (some x))
    {x : String} {l : Nat} (hx : X.lab x = some l) : SwJ X.lab (.label x) (.label l) :=
  .label hx fun y hy => by
    rw [hl] at hx hy; exact idxOf?_inj hx hy

/-! ### C's jump finds a label of the body -/

theorem c_seekList_isSome_of {J : C.JumpTo} {s : Stmt} {ss : List Stmt} (h : (C.seek J s).isSome) :
    (C.seekList J (s :: ss)).isSome := by
  simp only [C.seekList]; split <;> simp_all

theorem c_seekList_isSome_tail {J : C.JumpTo} {s : Stmt} {ss : List Stmt} (h : (C.seekList J ss).isSome) :
    (C.seekList J (s :: ss)).isSome := by
  simp only [C.seekList]; split <;> simp_all

mutual
/-- A label of a statement is found by a `goto`'s jump to it. -/
theorem c_seek_label : ∀ {x : String} (s : Stmt), x ∈ Frontend.Typed.labelNames s → (C.seek (.label x) s).isSome
  | x, .label y t, h => by
    simp only [Frontend.Typed.labelNames, List.mem_cons] at h
    show (if (C.JumpTo.label x).hits (.label y t) = true then some ([], Stmt.label y t)
      else C.seek (.label x) t).isSome = true
    cases hh : (C.JumpTo.label x).hits (.label y t)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases h with rfl | h
      · simp [C.JumpTo.hits] at hh
      · exact c_seek_label t h
    · rfl
  | x, .case lo hi t, h | x, .default t, h => by
    simp only [Frontend.Typed.labelNames] at h
    simp only [C.seek, C.JumpTo.hits]
    exact c_seek_label t h
  | x, .block xs body, h => by
    simp only [Frontend.Typed.labelNames] at h
    simp only [C.seek, c_seekArr, Option.isSome_map]
    cases body with | mk ss => exact c_seekList_label ss h
  | x, .ite _ t e, h => by
    simp only [Frontend.Typed.labelNames, List.mem_append] at h
    simp only [C.seek]
    rcases h with h | h
    · have := c_seek_label t h; cases hs : C.seek (.label x) t <;> simp_all
    · have := c_seek_label e h; cases hs : C.seek (.label x) t <;> simp_all
  | x, .while _ b, h | x, .doWhile b _, h | x, .for _ _ b _, h | x, .switch _ b, h => by
    simp only [Frontend.Typed.labelNames] at h
    simp only [C.seek, Option.isSome_map]
    exact c_seek_label b h
  | _, .expr _, h | _, .init _ _, h | _, .goto _, h | _, .break, h | _, .continue, h | _, .ret _, h | _, .null, h => by
    simp [Frontend.Typed.labelNames] at h
  | _, .vlaBound .., h | _, .vlaAlloc .., h | _, .vlaFree _, h | _, .vlaExit .., h | _, .vmDecl _, h
  | _, .vmStatic .., h | _, .asm .., h | _, .pragma _, h | _, .computedGoto _, h => by
    simp [Frontend.Typed.labelNames] at h

theorem c_seekList_label : ∀ {x : String} (ss : List Stmt), x ∈ Frontend.Typed.labelNamesArr ⟨ss⟩ →
    (C.seekList (.label x) ss).isSome
  | _, [], h => by simp [Frontend.Typed.labelNamesArr, Frontend.Typed.labelNamesList] at h
  | x, s :: ss, h => by
    simp only [Frontend.Typed.labelNamesArr, Frontend.Typed.labelNamesList, List.mem_append] at h
    rcases h with h | h
    · exact c_seekList_isSome_of (c_seek_label s h)
    · exact c_seekList_isSome_tail (c_seekList_label ss (by simpa [Frontend.Typed.labelNamesArr] using h))
end

end VerifiedCC.Proof.Lower
