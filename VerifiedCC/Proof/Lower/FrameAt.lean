/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Frame
import VerifiedCC.Proof.Lower.Expr

/-!
# ABI values at the flag

The ABI values `Lc` and C read at a boundary, at the flag `fl` of the
lowering (`AbiTyRAt fl`, `RetTyRAt fl`). A type the lowering gives an
ABI type at `fl` is either one it gives one without the floats slice
(`AbiTyR`) or, at `true`, a `float` or `double` with an ABI format
(`abiTyRAt_cases`). For such a type, both sides read an SSE value of the
format as the same floating value (`Cfg.OfAbi.f32`, `f64`, `C.OfAbi.f32`,
`f64`). So `ofAbi_lc`, `ofAbi_c` and their lists and results hold at the
flag (`ofAbiAt_lc`, `ofAbiAt_c`, ...).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

variable {tb : Array LeanCFrontend.Ast.Composite} {te : Array LeanCFrontend.Ast.EnumInfo}

/-- **A type the lowering gives an ABI type at the flag**: one it gives
one without the floats slice, or, at `true`, a `float` or `double` with
an ABI format, lowered to its floating type. -/
theorem abiTyRAt_cases {es : Array EnumInfo} {fl : Bool} {T : Target} {c : CType} {t : Sty} (h : AbiTyRAt es fl T c t) :
    AbiTyR es T c t ∨ ∃ k f, c = .float k ∧ t = .flt f ∧ C.abiFmt T k = some f := by
  cases fl with
  | false => exact .inl h
  | true =>
    obtain ⟨hs, hn⟩ := h
    by_cases hc : ∃ k, c = .float k
    · obtain ⟨k, rfl⟩ := hc
      simp only [styOf?, Option.map_eq_some_iff] at hs
      obtain ⟨f, hff, rfl⟩ := hs
      refine .inr ⟨k, f, rfl, rfl, ?_⟩
      cases k with
      | longDouble => simp [C.noAbiTy, C.abiFmt] at hn
      | _ => simpa [C.abiFmt] using hff
    · exact .inl ⟨by rw [← styOf?_true (fun k hk => hc ⟨k, hk⟩)]; exact hs, hn⟩

/-- `ofAbi_lc` at the flag. -/
theorem ofAbiAt_lc {es : Array EnumInfo} {fl : Bool} {T : Target} {c : CType} {t : Sty} (ht : AbiTyRAt es fl T c t) {m m' : C.Mem} {a v}
    (h : Cfg.OfAbi m (abiOf c t) a m' v) : C.OfAbi T tb te m c a m' v ∨ NoRead c a := by
  rcases abiTyRAt_cases ht with ht | ⟨k, f, rfl, rfl, hk⟩
  · exact ofAbi_lc ht h
  · cases h with
    | f32 => exact .inl (.f32 hk)
    | f64 => exact .inl (.f64 hk)

/-- `ofAbi_c` at the flag. -/
theorem ofAbiAt_c {es : Array EnumInfo} {fl : Bool} {T : Target} {c : CType} {t : Sty} (ht : AbiTyRAt es fl T c t) {m m' : C.Mem} {a v}
    (h : C.OfAbi T tb te m c a m' v) : Cfg.OfAbi m (abiOf c t) a m' v := by
  rcases abiTyRAt_cases ht with ht | ⟨k, f, rfl, rfl, hk⟩
  · exact ofAbi_c ht h
  · cases h with
    | f32 h => rw [hk] at h; cases h; exact .f32
    | f64 h => rw [hk] at h; cases h; exact .f64

theorem ofAbiListAt_lc {es : Array EnumInfo} {fl : Bool} {T : Target} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt es fl T) cs ts → ∀ {m m' : C.Mem} {as vs},
      Cfg.OfAbiList m (abiOfs cs ts) as m' vs → C.OfAbiList T tb te m cs as m' vs ∨ NoReadList cs as
  | [], [], .nil, _, _, _, _, h => by cases h; exact .inl .nil
  | _ :: _, _ :: _, .cons ht hts, _, _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      rcases ofAbiAt_lc ht h1 with h1' | h1'
      · rcases ofAbiListAt_lc hts h2 with h2' | h2'
        · exact .inl (.cons h1' h2')
        · exact .inr (.inr h2')
      · exact .inr (.inl h1')

theorem ofAbiListAt_c {es : Array EnumInfo} {fl : Bool} {T : Target} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt es fl T) cs ts → ∀ {m m' : C.Mem} {as vs},
      C.OfAbiList T tb te m cs as m' vs → Cfg.OfAbiList m (abiOfs cs ts) as m' vs
  | [], [], .nil, _, _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons ht hts, _, _, _, _, h => by
    cases h with
    | cons h1 h2 => exact .cons (ofAbiAt_c ht h1) (ofAbiListAt_c hts h2)

/-- `ofAbiRet_lc` at the flag. -/
theorem ofAbiRetAt_lc {es : Array EnumInfo} {fl : Bool} {T : Target} {ps} {pf : Nat → C.Profile} {R : Nat → List String} {rt : QualType} {rt' : Option Sty}
    (ht : RetTyRAt es fl T rt rt') {m m' : C.Mem} {r v} (h : Cfg.OfAbiRet m (rt'.map (abiOf rt.ty)) r m' v) :
    C.OfAbiRet { target := T, units := ps, profile := pf, retained := R } tb te m rt.ty r m' v ∨ ∀ m₀ m'' v', ¬ C.OfAbiRet { target := T, units := ps, profile := pf, retained := R } tb te m₀ rt.ty r m'' v' := by
  obtain ⟨t₀, q, wr⟩ := rt
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · cases h; simp only [QualType.ty] at h1 ⊢; subst h1; exact .inl .void
  · cases h with
    | val h =>
      rcases ofAbiAt_lc ht h with h' | h'
      · exact .inl (.val h')
      · refine .inr fun m₀ m'' v' h'' => ?_
        cases h'' with
        | val h₂ => exact h' _ _ _ _ _ _ h₂

/-- `ofAbiRet_c` at the flag. -/
theorem ofAbiRetAt_c {es : Array EnumInfo} {fl : Bool} {T : Target} {ps} {pf : Nat → C.Profile} {R : Nat → List String} {rt : QualType} {rt' : Option Sty}
    (ht : RetTyRAt es fl T rt rt') {m m' : C.Mem} {r v}
    (h : C.OfAbiRet { target := T, units := ps, profile := pf, retained := R } tb te m rt.ty r m' v) : Cfg.OfAbiRet m (rt'.map (abiOf rt.ty)) r m' v := by
  obtain ⟨t₀, q, wr⟩ := rt
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · simp only [QualType.ty] at h1 h; subst h1
    cases h with
    | void => exact .void
    | val h => cases h
  · cases h with
    | void => cases fl <;> simp [AbiTyRAt, styOf?, QualType.ty] at ht
    | val h => exact .val (ofAbiAt_c ht h)

/-- `toAbi_lc` at the flag. -/
theorem toAbiAt_lc {es : Array EnumInfo} {fl : Bool} {T : Target} {tb : Array Composite} {c : CType} {t : Sty} (ht : AbiTyRAt es fl T c t)
    {m m' : C.Mem} {v a} (h : Cfg.ToAbi m t v m' a) : C.ToAbi T tb te m c v m' a := by
  rcases abiTyRAt_cases ht with ht | ⟨k, f, rfl, rfl, hk⟩
  · exact toAbi_lc ht h
  · cases h with
    | f32 => exact .f32 hk
    | f64 => exact .f64 hk

/-- `toAbi_c` at the flag. -/
theorem toAbiAt_c {es : Array EnumInfo} {fl : Bool} {T : Target} {tb : Array Composite} {c : CType} {t : Sty} (ht : AbiTyRAt es fl T c t)
    {m m' : C.Mem} {v a} (h : C.ToAbi T tb te m c v m' a) : Cfg.ToAbi m t v m' a := by
  rcases abiTyRAt_cases ht with ht | ⟨k, f, rfl, rfl, hk⟩
  · exact toAbi_c ht h
  · cases h with
    | f32 h => rw [hk] at h; cases h; exact .f32
    | f64 h => rw [hk] at h; cases h; exact .f64

theorem fFmt_bits_bytes (f : C.FFmt) : f.bits = 8 * f.bytes := by cases f <;> rfl

/-- `toAbiRet_lc` at the flag: at `true`, a floating function's missing
value is any bit pattern of its result format's width (an SSE value of
that width, `missingFlt`) on both sides; a caller's use of the missing
value is undefined (C17 6.9.1p12). -/
theorem toAbiRetAt_lc {es : Array EnumInfo} {fl : Bool} {ps} [Profiles ps] {rt : QualType} {rt' : Option Sty}
    (ht : RetTyRAt es fl Target.x86_64_linux rt rt') {m m' : C.Mem} {v r} (h : Cfg.ToAbiRet m rt' v m' r) :
    C.ToAbiRet (srcL ps) tb te m rt.ty v m' r := by
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · exact toAbiRet_lc (Or.inl ⟨h1, rfl⟩) h
  rcases abiTyRAt_cases ht with ht' | ⟨k, f, hk, rfl, hf⟩
  · exact toAbiRet_lc (Or.inr ⟨t, rfl, ht'⟩) h
  · rw [hk]
    cases h with
    | val h => exact .val (toAbiAt_lc (by rw [← hk]; exact ht) h)
    | missing h => simp [Sty.isFlt] at h
    | missingFlt =>
      rename_i a
      have e := fFmt_bits_bytes f
      revert a; rw [e]; intro a
      exact .missingFlt hf

/-- `toAbiRet_c` at the flag. -/
theorem toAbiRetAt_c {es : Array EnumInfo} {fl : Bool} {ps} [Profiles ps] {rt : QualType} {rt' : Option Sty}
    (ht : RetTyRAt es fl Target.x86_64_linux rt rt') {m m' : C.Mem} {v r} (h : C.ToAbiRet (srcL ps) tb te m rt.ty v m' r) :
    Cfg.ToAbiRet m rt' v m' r := by
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · exact toAbiRet_c (Or.inl ⟨h1, rfl⟩) h
  rcases abiTyRAt_cases ht with ht' | ⟨k, f, hk, rfl, hf⟩
  · exact toAbiRet_c (Or.inr ⟨t, rfl, ht'⟩) h
  · rw [hk] at h
    cases h with
    | val h => exact .val (toAbiAt_c (by rw [← hk]; exact ht) h)
    | missing _ hw => simp [C.abiWidth] at hw
    | missingFlt hf' =>
      rename_i a
      rw [hf] at hf'; cases hf'
      have e := fFmt_bits_bytes f
      revert a; rw [← e]; intro a
      exact .missingFlt

end VerifiedCC.Proof.Lower
