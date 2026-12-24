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
initialisations from their bindings, then the body, with the reads of
the initialisations marked `entry` reads (`Lower.markInits`).

- The marking changes only the kinds of loads, so every function of a
  statement that does not look at a load's kind, and is computed from a
  `seq`'s or a `scope`'s parts, takes the same value on the marked
  statement (`markInits_congr`).
- `C.volEntry`'s initialisations declare, label, jump to and select
  nothing: its labels, block variables, `goto` targets, `case` ranges
  and jumps are the body's (`labs_volEntry` and the rest).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### The marking changes only load kinds -/

section
universe u
variable {β : Sort u} (f : Lc.Stmt → β)

theorem markEntry_congr
    (hld : ∀ {t : Sty} (x : Temp t) (a : Expr .ptr) (al : Nat) (k : LoadKind),
      f (.instr (.load x a al .entry)) = f (.instr (.load x a al k)))
    (hseq : ∀ a b a' b', f a = f a' → f b = f b' → f (.seq a b) = f (.seq a' b')) :
    ∀ s, f (markEntry s) = f s
  | .seq a b => hseq _ _ _ _ (markEntry_congr hld hseq a) (markEntry_congr hld hseq b)
  | .instr i => by cases i <;> first | rfl | exact hld ..
  | .goto _ _ | .label _ _ | .case _ _ _ _ | .dflt _ _ | .block _ | .loop _ | .scope _ _ | .switch _ _
  | .ite _ _ _ | .skip | .exit _ | .ret _ | .trap | .dynExit _ _ | .dynAlloc _ _ _ | .dynFree _ | .alloca _ _ => rfl

theorem markSeq_congr
    (hld : ∀ {t : Sty} (x : Temp t) (a : Expr .ptr) (al : Nat) (k : LoadKind),
      f (.instr (.load x a al .entry)) = f (.instr (.load x a al k)))
    (hseq : ∀ a b a' b', f a = f a' → f b = f b' → f (.seq a b) = f (.seq a' b')) :
    ∀ k s, f (markSeq k s) = f s
  | 0, _ => rfl
  | k + 1, .seq a b => hseq _ _ _ _ (markEntry_congr f hld hseq a) (markSeq_congr hld hseq k b)
  | _ + 1, .instr _ | _ + 1, .goto _ _ | _ + 1, .label _ _ | _ + 1, .case _ _ _ _ | _ + 1, .dflt _ _
  | _ + 1, .block _ | _ + 1, .loop _ | _ + 1, .scope _ _ | _ + 1, .switch _ _ | _ + 1, .ite _ _ _ | _ + 1, .skip
  | _ + 1, .exit _ | _ + 1, .ret _ | _ + 1, .trap | _ + 1, .dynExit _ _ | _ + 1, .dynAlloc _ _ _
  | _ + 1, .dynFree _ | _ + 1, .alloca _ _ => markEntry_congr f hld hseq _

/-- **The marking keeps every function blind to load kinds**: one
computed from the parts of a `seq` and of a `scope`, and taking the same
value on loads of every kind, takes the same value on `markInits k s`
as on `s`. -/
theorem markInits_congr
    (hld : ∀ {t : Sty} (x : Temp t) (a : Expr .ptr) (al : Nat) (k : LoadKind),
      f (.instr (.load x a al .entry)) = f (.instr (.load x a al k)))
    (hseq : ∀ a b a' b', f a = f a' → f b = f b' → f (.seq a b) = f (.seq a' b'))
    (hsc : ∀ ss t t', f t = f t' → f (.scope ss t) = f (.scope ss t')) (k : Nat) :
    ∀ s, f (markInits k s) = f s
  | .scope _ t => hsc _ _ _ (markSeq_congr f hld hseq k t)
  | .seq _ _ | .instr _ | .goto _ _ | .label _ _ | .case _ _ _ _ | .dflt _ _ | .block _ | .loop _ | .switch _ _
  | .ite _ _ _ | .skip | .exit _ | .ret _ | .trap | .dynExit _ _ | .dynAlloc _ _ _ | .dynFree _ | .alloca _ _ => rfl

end

/-! ### `C.volEntry`'s initialisations add no labels, block variables or jumps

The structural facts the lowering's analyses need of the statements
before the body, which are initialisations (`entryInits_init`): they
add no label (`labs`, `nlabels`, `labelNames`, `caseRanges`), no block
variable (`blockVars`) and nothing the jump analysis sees (`gotoNames`,
`jumps`), so `C.volEntry` has the body's. (When executed they do write
memory and make volatile events.) -/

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

theorem blockVarsList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Frontend.Typed.blockVarsList (xs ++ [s]) = Frontend.Typed.blockVars s
  | [], _ => by simp [Frontend.Typed.blockVarsList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Frontend.Typed.blockVarsList, Frontend.Typed.blockVars,
      blockVarsList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem gotoNamesList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Frontend.Typed.gotoNamesList (xs ++ [s]) = Frontend.Typed.gotoNames s
  | [], _ => by simp [Frontend.Typed.gotoNamesList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Frontend.Typed.gotoNamesList, Frontend.Typed.gotoNames,
      gotoNamesList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem labelNamesList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Frontend.Typed.labelNamesList (xs ++ [s]) = Frontend.Typed.labelNames s
  | [], _ => by simp [Frontend.Typed.labelNamesList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Frontend.Typed.labelNamesList, Frontend.Typed.labelNames,
      labelNamesList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem caseRangesList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Frontend.Typed.caseRangesList (xs ++ [s]) = Frontend.Typed.caseRanges s
  | [], _ => by simp [Frontend.Typed.caseRangesList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Frontend.Typed.caseRangesList, Frontend.Typed.caseRanges,
      caseRangesList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem jumpsList_inits (brk cont : Bool) : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Frontend.Typed.jumpsList brk cont (xs ++ [s]) = Frontend.Typed.jumps brk cont s
  | [], _ => by simp [Frontend.Typed.jumpsList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Frontend.Typed.jumpsList, Frontend.Typed.jumps,
      jumpsList_inits brk cont xs (fun y hy => h y (by simp [hy])), Bool.true_and]
end

variable (body : FunctionBody)

theorem labs_volEntry : labs (C.volEntry body) = labs body.body := by
  rw [volEntry_stmts]; exact labsList_inits _ _ fun _ => entryInits_init

theorem nlabels_volEntry : nlabels (C.volEntry body) = nlabels body.body := by
  rw [volEntry_stmts]; exact nlabelsList_inits _ _ fun _ => entryInits_init

theorem blockVars_volEntry : Frontend.Typed.blockVars (C.volEntry body) = Frontend.Typed.blockVars body.body := by
  rw [volEntry_stmts]; exact blockVarsList_inits _ _ fun _ => entryInits_init

theorem gotoNames_volEntry : Frontend.Typed.gotoNames (C.volEntry body) = Frontend.Typed.gotoNames body.body := by
  rw [volEntry_stmts]; exact gotoNamesList_inits _ _ fun _ => entryInits_init

theorem labelNames_volEntry : Frontend.Typed.labelNames (C.volEntry body) = Frontend.Typed.labelNames body.body := by
  rw [volEntry_stmts]; exact labelNamesList_inits _ _ fun _ => entryInits_init

theorem caseRanges_volEntry : Frontend.Typed.caseRanges (C.volEntry body) = Frontend.Typed.caseRanges body.body := by
  rw [volEntry_stmts]; exact caseRangesList_inits _ _ fun _ => entryInits_init

theorem jumps_volEntry (brk cont : Bool) :
    Frontend.Typed.jumps brk cont (C.volEntry body) = Frontend.Typed.jumps brk cont body.body := by
  rw [volEntry_stmts]; exact jumpsList_inits _ brk cont _ fun _ => entryInits_init

end VerifiedCC.Proof.Lower
