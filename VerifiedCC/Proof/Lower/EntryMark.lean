/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCCSpec.Frontend.Typed

/-!
# The entry of a function with volatile parameters

The lowering enters a function with a volatile parameter by lowering
`C.volEntry` (`Lower.entryStmt`): the volatile parameters'
initialisations from their bindings, then the body. Their reads
(`C.paramRead`) are `entry` reads by their marker and shape (`Lower.convKind`).
`C.volEntry`'s initialisations declare, label, jump to and select
nothing: its labels, block variables, `goto` targets, `case` ranges and
jumps are the body's: the lowering's labels here (`labs_volEntry`,
`nlabels_volEntry`), the typing's in `Proof/Progress/VolEntry.lean`
(`Progress.blockVars_volEntry` and the rest).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### `C.volEntry`'s initialisations add no labels

The statements before the body are initialisations (`entryInits_init`):
they add no label of the lowering (`labs`, `nlabels`), so `C.volEntry`
has the body's. (A successful `Step.initVol` writes memory and emits a
volatile event.) The typing's labels, block variables and jumps are
`Progress.labelNames_volEntry` and the rest. -/

/-- The statements of `C.volEntry` before the body are initialisations. -/
theorem entryInits_init {body : FunctionBody} {x : Ast.Stmt} (h : x ∈ entryInits body) : ∃ n st, x = .init n st := by
  simp only [entryInits, List.mem_filterMap] at h
  obtain ⟨p, -, hp⟩ := h
  split at hp <;> cases hp
  exact ⟨_, _, rfl⟩

theorem volEntry_stmts (body : FunctionBody) :
    C.volEntry body = .block #[] ⟨entryInits body ++ [body.body]⟩ := by
  rw [volEntry_eq]; simp

section
variable (s : Ast.Stmt)

theorem labsList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) → labsList (xs ++ [s]) = labs s
  | [], _ => by simp [labsList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, labsList, labs, labsList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem nlabelsList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) → nlabelsList (xs ++ [s]) = nlabels s
  | [], _ => by simp [nlabelsList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, nlabelsList, nlabels, nlabelsList_inits xs (fun y hy => h y (by simp [hy])), Nat.zero_add]

end

variable (body : FunctionBody)

theorem labs_volEntry : labs (C.volEntry body) = labs body.body := by
  rw [volEntry_stmts]; exact labsList_inits _ _ fun _ => entryInits_init

theorem nlabels_volEntry : nlabels (C.volEntry body) = nlabels body.body := by
  rw [volEntry_stmts]; exact nlabelsList_inits _ _ fun _ => entryInits_init

end VerifiedCC.Proof.Lower
