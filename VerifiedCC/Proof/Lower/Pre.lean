/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc
import VerifiedCC.Proof.Linearise.Ok

/-!
# `Lc.Ok` gives linearisation's precondition

`Lc.Ok q → Linearise.Pre q`, so that, with lane B's
`Linearise.ok_of_pre`, `Lc.Ok q → Cfg.Ok (linearise q)`.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.IR VerifiedCC.Compile

theorem scopesIn_of_binders {S : List SlotId} :
    ∀ s : Lc.Stmt, (∀ x ∈ s.binders, x ∈ S) → Linearise.ScopesIn S s
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ => trivial
  | .seq a b, h | .ite _ a b, h =>
    ⟨scopesIn_of_binders a fun x hx => h x (by simp [Lc.Stmt.binders, hx]),
     scopesIn_of_binders b fun x hx => h x (by simp [Lc.Stmt.binders, hx])⟩
  | .block b, h | .loop b, h => scopesIn_of_binders b fun x hx => h x (by simpa [Lc.Stmt.binders] using hx)
  | .scope ss b, h =>
    ⟨fun x hx => h x (by simp [Lc.Stmt.binders, hx]),
     scopesIn_of_binders b fun x hx => h x (by simp [Lc.Stmt.binders, hx])⟩

theorem funcPre_of_check {f : Lc.Func} (h : f.check = true) : Linearise.FuncPre f := by
  simp only [Lc.Func.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hids, -⟩, hnd⟩, hbound⟩, -⟩, hsig⟩, -⟩, -⟩ := h
  refine ⟨hids, fun p hp => hbound _ (by simp; exact .inl ⟨p.2, hp⟩), ?_, hsig,
    scopesIn_of_binders _ fun x hx => hbound _ (by simp [hx])⟩
  exact (List.nodup_append.mp hnd).1

/-- **`Lc.Ok q → Linearise.Pre q`.** -/
theorem pre_of_ok {u : Lc.Unit} (h : Lc.Ok u) : Linearise.Pre u := by
  simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at h
  exact fun f hf => funcPre_of_check (h.2 f hf)

/-- Linearisation of a well-formed `Lc` unit is well formed. -/
theorem cfgOk_of_ok {u : Lc.Unit} (h : Lc.Ok u) : Cfg.Ok (linearise u) :=
  Linearise.ok_of_pre u (pre_of_ok h)

end VerifiedCC.Proof.Lower
