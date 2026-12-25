/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Steps that keep an activation's result object

Allocating a block's objects (`AllocLocals`), entering the blocks on a
jump's path (`Enter`) and binding parameters (`BindParams`) keep the
activation's result object (`Act.resDest`), unit and function. These facts are about the
step relation's activation updates only; they use no result-in-memory
or ABI fact, so a test of those (`SemTestsRetMem`) can import them
without depending on such proofs (`CStep.RetMem`).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- Allocating a block's objects keeps the activation's result object. -/
theorem allocLocals_resDest {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : AllocLocals L a m xs a' m' bs) : a'.resDest = a.resDest := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

/-- So does entering the blocks on a jump's path. -/
theorem enter_resDest {L : Linked} {a : Act} {m : Mem} {fs : List PathFrame} {k : Cont} {a' : Act}
    {m' : Mem} {k' : Cont} (h : Enter L a m fs k a' m' k') : a'.resDest = a.resDest := by
  induction h with
  | nil => rfl
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block ha _ ih => exact ih.trans (allocLocals_resDest ha)

/-- So does binding parameters. -/
theorem bindParams_resDest {L : Linked} {a : Act} {m : Mem} {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : BindParams L a m ps vs a' m' bs) : a'.resDest = a.resDest := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih | consFlt _ _ _ _ _ _ _ _ _ _ _ ih | consAgg _ _ _ _ _ _ _ _ ih => exact ih

/-- Allocating a block's objects keeps the activation's unit and function. -/
theorem allocLocals_key {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : AllocLocals L a m xs a' m' bs) : a'.unit = a.unit ∧ a'.fn = a.fn := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

/-- So does entering the blocks on a jump's path. -/
theorem enter_key {L : Linked} {a : Act} {m : Mem} {fs : List PathFrame} {k : Cont} {a' : Act}
    {m' : Mem} {k' : Cont} (h : Enter L a m fs k a' m' k') : a'.unit = a.unit ∧ a'.fn = a.fn := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block ha _ ih => exact ⟨ih.1.trans (allocLocals_key ha).1, ih.2.trans (allocLocals_key ha).2⟩

/-- So does binding parameters. -/
theorem bindParams_key {L : Linked} {a : Act} {m : Mem} {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : BindParams L a m ps vs a' m' bs) : a'.unit = a.unit ∧ a'.fn = a.fn := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ ih | consFlt _ _ _ _ _ _ _ _ _ _ _ ih | consAgg _ _ _ _ _ _ _ _ ih => exact ih

end VerifiedCC.C
