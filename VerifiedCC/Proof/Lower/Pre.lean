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

/-- The scopes of a checked statement name only bound slots, and a
`dynExit`'s jump (`Lc.Stmt.isJump`) has no label. -/
theorem scopesIn_of_check {S : List SlotId} {ret : Option Sty} :
    ∀ (s : Lc.Stmt) {d : Nat}, s.check ret d = true → (∀ x ∈ s.binders, x ∈ S) → Linearise.ScopesIn S s
  | .skip, _, _, _ | .instr _, _, _, _ | .exit _, _, _, _ | .ret _, _, _, _ | .trap, _, _, _ => trivial
  | .seq a b, _, hc, h | .ite _ a b, _, hc, h => by
    simp only [Lc.Stmt.check, Bool.and_eq_true] at hc
    exact ⟨scopesIn_of_check a hc.1 fun x hx => h x (by simp [Lc.Stmt.binders, hx]),
     scopesIn_of_check b hc.2 fun x hx => h x (by simp [Lc.Stmt.binders, hx])⟩
  | .block b, _, hc, h | .loop b, _, hc, h => by
    simp only [Lc.Stmt.check] at hc
    exact scopesIn_of_check b hc fun x hx => h x (by simpa [Lc.Stmt.binders] using hx)
  | .scope ss b, _, hc, h => by
    simp only [Lc.Stmt.check] at hc
    exact ⟨fun x hx => h x (by simp [Lc.Stmt.binders, hx]),
     scopesIn_of_check b hc fun x hx => h x (by simp [Lc.Stmt.binders, hx])⟩
  | .label _ b, _, hc, h | .case _ _ _ b, _, hc, h | .dflt _ b, _, hc, h => by
    simp only [Lc.Stmt.check] at hc
    exact scopesIn_of_check b hc fun x hx => h x (by simpa [Lc.Stmt.binders] using hx)
  | .switch _ b, _, hc, h => by
    simp only [Lc.Stmt.check, Bool.and_eq_true] at hc
    exact scopesIn_of_check b hc.1 fun x hx => h x (by simpa [Lc.Stmt.binders] using hx)
  | .goto _ _, _, _, _ | .dynAlloc .., _, _, _ | .dynFree _, _, _, _ | .alloca .., _, _, _ => trivial
  | .dynExit _ j, _, hc, h => by
    simp only [Lc.Stmt.check, Bool.and_eq_true] at hc
    refine ⟨?_, scopesIn_of_check j hc.2 fun x hx => h x (by simpa [Lc.Stmt.binders] using hx)⟩
    cases j <;> simp_all [Lc.Stmt.isJump, Lc.Stmt.labels]

/-- The scopes of a static statement (`Lc.Stmt.isStatic`), checked or
not, name only bound slots. -/
theorem scopesIn_of_binders {S : List SlotId} :
    ∀ (s : Lc.Stmt), s.isStatic = true → (∀ x ∈ s.binders, x ∈ S) → Linearise.ScopesIn S s
  | .skip, _, _ | .instr _, _, _ | .exit _, _, _ | .ret _, _, _ | .trap, _, _ => trivial
  | .seq a b, hc, h | .ite _ a b, hc, h => by
    simp only [Lc.Stmt.isStatic, Bool.and_eq_true] at hc
    exact ⟨scopesIn_of_binders a hc.1 fun x hx => h x (by simp [Lc.Stmt.binders, hx]),
     scopesIn_of_binders b hc.2 fun x hx => h x (by simp [Lc.Stmt.binders, hx])⟩
  | .block b, hc, h | .loop b, hc, h => by
    simp only [Lc.Stmt.isStatic] at hc
    exact scopesIn_of_binders b hc fun x hx => h x (by simpa [Lc.Stmt.binders] using hx)
  | .scope ss b, hc, h => by
    simp only [Lc.Stmt.isStatic] at hc
    exact ⟨fun x hx => h x (by simp [Lc.Stmt.binders, hx]),
     scopesIn_of_binders b hc fun x hx => h x (by simp [Lc.Stmt.binders, hx])⟩
  | .label _ b, hc, h | .case _ _ _ b, hc, h | .dflt _ b, hc, h | .switch _ b, hc, h => by
    simp only [Lc.Stmt.isStatic] at hc
    exact scopesIn_of_binders b hc fun x hx => h x (by simpa [Lc.Stmt.binders] using hx)
  | .goto _ _, _, _ => trivial
  | .dynAlloc .., hc, _ | .dynFree _, hc, _ | .dynExit .., hc, _ | .alloca .., hc, _ => by
    simp [Lc.Stmt.isStatic] at hc
  | .callMem .., _, _ | .endFull, _, _ => trivial

theorem gotosIn_of_ok {B : Lc.Stmt} {S : List SlotId} {N : Nat} (hl : ∀ l ∈ B.labels, l < N)
    (hb : ∀ x ∈ B.binders, x ∈ S) : ∀ {s : Lc.Stmt} {S' : List SlotId}, Lc.Stmt.gotosOk B S' s = true →
    Linearise.GotosIn S N s
  | .skip, _, _ | .instr _, _, _ | .exit _, _, _ | .ret _, _, _ | .trap, _, _ => trivial
  | .seq a b, _, h | .ite _ a b, _, h => by
    simp only [Lc.Stmt.gotosOk, Bool.and_eq_true] at h
    exact ⟨gotosIn_of_ok hl hb h.1, gotosIn_of_ok hl hb h.2⟩
  | .block b, _, h | .loop b, _, h | .scope _ b, _, h | .label _ b, _, h | .case _ _ _ b, _, h | .dflt _ b, _, h
  | .switch _ b, _, h => by
    simp only [Lc.Stmt.gotosOk] at h; exact gotosIn_of_ok (s := b) hl hb h
  | .dynAlloc .., _, _ | .dynFree _, _, _ | .alloca .., _, _  | .callMem .., _, _  | .endFull, _, _ => trivial
  | .dynExit _ b, _, h => by
    simp only [Lc.Stmt.gotosOk] at h; exact gotosIn_of_ok (s := b) hl hb h
  | .goto l path, _, h => by
    simp only [Lc.Stmt.gotosOk] at h
    split at h
    · rename_i fs t hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := Lc.seek_label hs
      rw [← h.1.1]
      exact ⟨hl l h1, fun ss hss x hx => hb x (h2 ss hss x hx)⟩
    · cases h

theorem funcPre_of_check {f : Lc.Func} (h : f.check = true) : Linearise.FuncPre f := by
  simp only [Lc.Func.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdd, -⟩, hnd⟩, hbound⟩, hsig⟩, hck⟩, hln⟩, hlt⟩, hall⟩, hgo⟩, hrv⟩ := h
  simp only [Lc.Func.dynDeclsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdd
  refine ⟨fun p hp => hbound _ (by simp; exact .inl ⟨p.2, hp⟩), ?_, hsig,
    scopesIn_of_check _ hck fun x hx => hbound _ (by simp [hx]), hln, hlt, fun l hl => hall l (List.mem_range.2 hl),
    gotosIn_of_ok hlt (fun x hx => hbound _ (by simp [hx])) hgo, hdd.1, hdd.2, ?_⟩
  · exact (List.nodup_append.mp hnd).1
  · simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at hrv
    exact hrv

/-- **`Lc.Ok q → Linearise.Pre q`.** -/
theorem pre_of_ok {u : Lc.Unit} (h : Lc.Ok u) : Linearise.Pre u := by
  simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at h
  exact fun f hf => funcPre_of_check (h.2 f hf)

/-- Linearisation of a well-formed `Lc` unit is well formed. -/
theorem cfgOk_of_ok {u : Lc.Unit} (h : Lc.Ok u) : Cfg.Ok (linearise u) :=
  Linearise.ok_of_pre u (pre_of_ok h)

end VerifiedCC.Proof.Lower
