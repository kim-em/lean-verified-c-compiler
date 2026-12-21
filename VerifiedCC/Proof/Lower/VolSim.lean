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

/-! ### The accesses

An Lc volatile access from memory `m` is a C one from `m` with the same
event, given C's own side conditions (no unsettled side effect on the
object, `WriteClash`; for a store, `NoConflict`), when its value has an
event value (`VolDef`); otherwise the Lc step's value has none
(`VolVal.indet`), which the callers show undefined in C. Only the chunk
of the lowered type (`Cfg.chunkOf`), not `_Bool`'s, whose decoding a byte
load does not check. -/

section
variable {L : C.Linked} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {ev : C.Event}

/-- **A volatile load of the lowered code is C's `VolStep.load`**, with
the same event, the temporary set to C's value and the same memory, or
its value has no event value. -/
theorem vload_volStep {fl : Bool} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {q : C.Ptr} {fp : C.Footprint}
    {t : Sty} {x : Temp t} {pa : Expr .ptr} {al : Nat}
    (hv : e.ty.quals.volatile = true) (hacc : C.accessOf L.target e.ty = some (Cfg.chunkOf t, al))
    (hs : styOf? L.target e.ty.ty fl = some t) (hk : volOk t (readKind L.target e.ty) = true)
    (hp : pa.eval G ρ = some (.ptr q))
    (h : VolInstrStep G ρ (.vload x pa al (readKind L.target e.ty)) m ev ρ' m') :
    ∃ b off m₁ v base m₂ bits, m.LoadV (Cfg.chunkOf t) al q b off m₁ v ∧ m₁.Reveal b m₂ base ∧
      VolVal m₂ t v m' bits ∧ ev = .vol false (base + off) (.mk t.width bits) ∧ ρ' = ρ.set ⟨_, x⟩ v ∧
      (VolDef m₂ t v →
        ¬ C.WriteClash fp ⟨false, b, off, (Cfg.chunkOf t).size, false, false, C.MemberRepr m b off e,
            C.touchKind (Cfg.chunkOf t) e⟩ →
        C.VolStep L (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m ev
          (.val v (fp ++ [⟨false, b, off, (Cfg.chunkOf t).size, false, false, C.MemberRepr m b off e,
            C.touchKind (Cfg.chunkOf t) e⟩])) m') := by
  cases h with
  | @load _ _ _ _ _ _ q' b off m₁ v base m₂ _ bits hp' hl hr hvv =>
    rw [hp] at hp'; cases hp'
    have hlv : m.LoadV (Cfg.chunkOf t) al q b off m₁ v := by
      cases t with
      | flt f => simp [volOk] at hk
      | ptr =>
        simp only [readKind, hacc, Cfg.chunkOf] at hl
        exact .other (fun s h => by cases h) hl
      | int w s =>
        simp only [Cfg.chunkOf] at hl hacc ⊢
        by_cases hw : w.bytes = 1
        · simp only [readKind, hacc, hw] at hl ⊢; exact hl
        · have hc : ∀ s', C.Chunk.int w.bytes s ≠ .int 1 s' := fun s' h => hw (by injection h)
          have hpl : readKind L.target e.ty = .plain := by
            simp only [readKind, hacc]
            split
            · rename_i sg _ h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact absurd h.1 (hc sg)
            · rename_i h; simp at h
            · rfl
          rw [hpl] at hl
          exact .other hc hl
    refine ⟨b, off, m₁, v, base, m₂, bits, hlv, hr, hvv, rfl, rfl, fun hd hwc => ?_⟩
    exact .load hv hacc hlv hwc hr (volAbi_of_volVal hs hk hvv hd)

/-- **A volatile store of the lowered code is C's `VolStep.store`**, with
the same event and memory, or its value has no event value. -/
theorem vstore_volStep {fl : Bool} {l r : Ast.Expr} {ty : QualType} {q : C.Ptr} {v : C.Val} {f₁ f₂ : C.Footprint}
    {t : Sty} {pa : Expr .ptr} {e : Expr t} {al : Nat} {c : C.Chunk}
    (hv : l.ty.quals.volatile = true) (hacc : C.accessOf L.target l.ty = some (c, al)) (hcr : ChunkR c t)
    (hs : styOf? L.target l.ty.ty fl = some t) (hk : volOk t (readKind L.target l.ty) = true)
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (h : VolInstrStep G ρ (.vstore pa e al) m ev ρ' m') :
    ρ' = ρ ∧ ∃ b off m₁ base m₂ bits, m.Store c al q v b off m₁ ∧ m₁.Reveal b m₂ base ∧
      VolVal m₂ t v m' bits ∧ ev = .vol true (base + off) (.mk t.width bits) ∧
      (VolDef m₂ t v → C.NoConflict [f₁, f₂] →
        ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKind c l⟩ →
        C.VolStep L (.op (.assign l r) ty [.loc q f₁, .val v f₂]) m ev
          (.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKind c l⟩])) m') := by
  cases h with
  | @store _ _ _ _ _ q' v' b off m₁ base m₂ _ bits hp' he' hst hr hvv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    have hst' := hcr.store_iff.2 hst
    exact ⟨rfl, b, off, m₁, base, m₂, bits, hst', hr, hvv, rfl, fun hd hnc hwc =>
      .store hv hacc hnc hst' hwc hr (volAbi_of_volVal hs hk hvv hd)⟩

end

end VerifiedCC.Proof.Lower
