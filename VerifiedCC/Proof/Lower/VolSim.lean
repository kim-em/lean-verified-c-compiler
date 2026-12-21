/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprExt

/-!
# The volatile accesses of the lowered code, against C's

Volatile part (c), c-2a-iii-2: a volatile load or store of the lowered
code (`VolInstrStep.load`, `.store`) is matched by C's `VolStep.load`,
`.store`, with the same event. This file has the instruction-level
facts, which use no typing:

* `VolInstrStep.ext`, `VolInstrStep.memEq`: no volatile access reads the
  memory's `extDefs`, so the lowered memory's step is one from the C
  memory equal to it but for them (`MemEq`), with the same event;
* `volVal_volAbi`: the event value of `VolVal` (Lc) is `C.VolAbi`'s, at
  the types the lowering admits (`volOk`), and a value with no event
  value in C has `VolVal`'s `indet` case only.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.Mem

theorem volDef_ext (m : C.Mem) (d) (t : Sty) (v : C.Val) : VolDef (m.withExt d) t v ↔ VolDef m t v := by
  cases t <;> cases v <;> (try rename_i f; cases f) <;> rfl

/-- **A volatile event value with other external definitions.** -/
theorem _root_.VerifiedCC.IR.VolVal.ext {m m' : C.Mem} {t : Sty} {v : C.Val} {x : BitVec t.width} (d)
    (h : VolVal m t v m' x) : VolVal (m.withExt d) t v (m'.withExt d) x := by
  cases h with
  | int => exact .int
  | ptr h1 h2 h3 => exact .ptr h1 (h2.ext d) h3
  | f32 => exact .f32
  | f64 => exact .f64
  | indet h => exact .indet (by rwa [volDef_ext])

/-- **A volatile access's step with other external definitions**, with
the same event. -/
theorem _root_.VerifiedCC.IR.VolInstrStep.ext {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : C.Mem}
    {ev : C.Event} (d) (h : VolInstrStep G ρ i m ev ρ' m') :
    VolInstrStep G ρ i (m.withExt d) ev ρ' (m'.withExt d) := by
  cases h with
  | load h1 h2 h3 h4 => exact .load h1 (h2.ext d) (h3.ext d) (h4.ext d)
  | store h1 h2 h3 h4 h5 => exact .store h1 h2 (h3.ext d) (h4.ext d) (h5.ext d)

/-- The lowered memory's volatile access, from the C memory equal to it
but for `extDefs`, with the same event. -/
theorem _root_.VerifiedCC.IR.VolInstrStep.memEq {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {mC mL mL' : C.Mem}
    {ev : C.Event} (hm : MemEq mC mL) (h : VolInstrStep G ρ i mL ev ρ' mL') :
    VolInstrStep G ρ i mC ev ρ' (mL'.withExt mC.extDefs) ∧ MemEq (mL'.withExt mC.extDefs) mL' := by
  refine ⟨?_, MemEq.of_withExt _ _ _⟩
  have := h.ext mC.extDefs
  rwa [← hm.eq_withExt] at this

/-! ### The event's value -/

/-- `styOf?` of an integer or pointer type is the same at either flag. -/
theorem styOf?_scalar_fl {T : Target} {τ : CType} {fl : Bool} {t : Sty} (h : styOf? T τ fl = some t)
    (hf : ∀ f, t ≠ .flt f) : styOf? T τ = some t := by
  cases fl
  · exact h
  · cases τ <;> simp only [styOf?] at h ⊢ <;> try exact h
    all_goals first
      | (rename_i k; cases k <;> exact h)
      | (exfalso; rename_i k; cases hk : C.fltFmt T k <;> simp [hk] at h; exact hf _ h.symm)
      | skip

/-- The C type of a volatile access the lowering admits (`volOk`): an
integer type of the lowering's (`_Bool` included) or a pointer type. -/
theorem volOk_cases {T : Target} {τ : CType} {fl : Bool} {t : Sty} {k : LoadKind} (hs : styOf? T τ fl = some t)
    (hk : volOk t k = true) :
    (∃ ik w s, τ = .int ik ∧ t = .int w s ∧ C.scalarSize T (.int ik) = some (T.intLayout ik).size ∧
      w.n = 8 * (T.intLayout ik).size) ∨ (∃ q, τ = .pointer q ∧ t = .ptr) := by
  have hf : ∀ f, t ≠ .flt f := by rintro f rfl; simp [volOk] at hk
  have hs' := styOf?_scalar_fl hs hf
  cases τ with
  | int ik =>
    cases t with
    | int w s => obtain ⟨h1, h2, -⟩ := styOf_int_size hs'; exact .inl ⟨ik, w, s, rfl, rfl, h1, h2⟩
    | ptr => exfalso; cases ik <;> simp [styOf?] at hs' <;> (try split at hs') <;> simp_all [Option.map_eq_some_iff]
    | flt f => exact absurd rfl (hf f)
  | pointer q => simp only [styOf?] at hs'; cases hs'; exact .inr ⟨q, rfl, rfl⟩
  | _ => simp [styOf?] at hs'

/-- **An Lc event value of a defined value is C's** (`C.VolAbi`), at the
types the lowering admits. -/
theorem volAbi_of_volVal {T : Target} {τ : CType} {fl : Bool} {t : Sty} {k : LoadKind} {m m' : C.Mem} {v : C.Val}
    {x : BitVec t.width} (hs : styOf? T τ fl = some t) (hk : volOk t k = true) (hv : VolVal m t v m' x)
    (hd : VolDef m t v) : C.VolAbi T m τ v m' (.mk t.width x) := by
  rcases volOk_cases hs hk with ⟨ik, w, s, rfl, rfl, hsz, hw⟩ | ⟨q, rfl, rfl⟩
  · cases hv with
    | int => simp only [Sty.width]; rw [hw]; exact .int hsz
    | indet h => exact absurd hd h
  · cases hv with
    | ptr h1 h2 h3 => exact .ptr h1 h2 h3
    | indet h => exact absurd hd h

/-- **A C event value is an Lc one**, of a defined value, with the same
bits, at the types the lowering admits. -/
theorem volVal_of_volAbi {T : Target} {τ : CType} {fl : Bool} {t : Sty} {k : LoadKind} {m m' : C.Mem} {v : C.Val}
    {av : C.AbiVal} (hs : styOf? T τ fl = some t) (hk : volOk t k = true) (h : C.VolAbi T m τ v m' av) :
    VolDef m t v ∧ ∃ x : BitVec t.width, av = .mk t.width x ∧ VolVal m t v m' x := by
  rcases volOk_cases hs hk with ⟨ik, w, s, rfl, rfl, hsz, hw⟩ | ⟨q, rfl, rfl⟩
  · cases h with
    | int hn =>
      rw [hsz] at hn; cases hn
      refine ⟨trivial, BitVec.ofInt w.n _, ?_, .int⟩
      simp only [Sty.width]; rw [hw]
  · cases h with
    | ptr h1 h2 h3 => exact ⟨h1, _, rfl, .ptr h1 h2 h3⟩

end VerifiedCC.Proof.Lower
