/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprAggCopy

/-!
# The own code of `__builtin_memcpy`

`StepPartsAt.copy`, at either flag, as `copy_headsAt`. The operands'
code has run (`CopyHeadAt.start`): C catches up on the operands
(`MArgsAt.catchUp`). If the first two are not pointers, `Red.memcpy` has
no rule and C goes wrong. Otherwise the lowered `copy` of the constant
size `v` is C's `Red.memcpy` (`InstrStep.copy`, more than 0 bytes) or
`Red.memcpyZero` (`InstrStep.copyZero`), on the same pointer checks and
picks; operands whose accesses conflict (a check the IR, with no
footprints, does not make), or a `copy` with no step, make C go wrong.
The `copy` also runs on the same range, for a structure assignment
`s = s`, where `Red.memcpy` has no rule and C goes wrong. The `copy` of a
structure assignment (`CopyHeadAt.agg`, `CopyHeadAt.aggOp`) is
`ExprAggCopy.lean`'s.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-- The lowered size of a `copy` is the C size. -/
theorem copyLen_eq {v : Int} (h0 : 0 ≤ v) (h1 : v ≤ 4096) : (BitVec.ofInt 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 (by omega)]

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {bf : Bool}

/-- **The `copy` of `__builtin_memcpy`** on its operands' values. -/
theorem copy_vals {fl : Bool} {nm : String} {fe : Bool} {d s k : Ast.Expr} {ty : QualType} {pd ps : Expr .ptr} {v : Int} {qd qs : C.Ptr}
    {g₁ g₂ g₃ : C.Footprint} {n n₁ : Nat} (hd : pd.eval G ρ = some (.ptr qd)) (hs : ps.eval G ρ = some (.ptr qs))
    (hrd : ReadsBelow n₁ pd) (hn : n ≤ n₁) (h0 : 0 ≤ v) (h1 : v ≤ 4096)
    (hva : VolAccAt L a (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂, .val (.int v) g₃]) m) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂, .val (.int v) g₃])
      n (.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])) [] (some ⟨.ptr, pd⟩) n₁ := by
  have hN := copyLen_eq h0 h1
  generalize (BitVec.ofInt 64 v).toNat = N at hN ⊢
  have hin : C.RedInSlice L.target (L.enums a.unit)
      (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂, .val (.int v) g₃]) :=
    ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> rfl,
      trivial⟩
  have hvr : ValR G ρ (.ptr qd) (some ⟨.ptr, pd⟩) := valR_ptr hd
  refine HeadOKAt.instr rfl (fun ρ' m' h => ?_) (fun _ hp => by cases hp; exact hrd) hn fun h => ?_
  · cases h with
    | @copy _ _ _ _ _ bd od bs os _ _ _ _ hpos _ hd' hs' hRd hRs hbd hwr hbs hdisj =>
      subst hN
      rw [zeroPad_nil]
      rw [hd] at hd'; cases hd'
      rw [hs] at hs'; cases hs'
      -- The `copy` also runs on the same range (a structure assignment
      -- `s = s`), which `__builtin_memcpy` leaves undefined.
      by_cases hdj : ¬ (bd ≠ bs ∨ od + v.toNat ≤ os ∨ os + v.toNat ≤ od)
      · refine CUm.wrong hin ?_
        rintro ⟨r', m'', hr⟩
        cases hr with
        | memcpy _ _ hRd' hRs' _ _ _ hdisj' =>
          obtain ⟨rfl, rfl⟩ := resolve_det hRd hRd'
          obtain ⟨rfl, rfl⟩ := resolve_det hRs hRs'
          exact hdj hdisj'
        | memcpyZero _ hz => omega
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | _ => simp_all
      rw [Classical.not_not] at hdj
      by_cases hnc : C.NoConflict [g₁, g₂, g₃]
      · exact CUm.red (.memcpy hnc hpos hRd hRs hbd hwr hbs hdj) hvr
      · refine CUm.wrong hin ?_
        rintro ⟨r', m'', hr⟩
        cases hr with
        | memcpy hnc' => exact hnc hnc'
        | memcpyZero hnc' => exact hnc hnc'
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | _ => simp_all
    | copyZero hd' hs' hZd hZs =>
      rw [hd] at hd'; cases hd'
      rw [hs] at hs'; cases hs'
      by_cases hnc : C.NoConflict [g₁, g₂, g₃]
      · exact CUm.red (.memcpyZero hnc hN.symm hZd hZs) hvr
      · refine CUm.wrong hin ?_
        rintro ⟨r', m'', hr⟩
        cases hr with
        | memcpy hnc' => exact hnc hnc'
        | memcpyZero hnc' => exact hnc hnc'
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | _ => simp_all
  · by_cases hu : C.RedUB ⟨L, a⟩
        (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂, .val (.int v) g₃]) m
    · exact Wrongs.of_ub hu
    refine Wrongs.of_nored hin ?_
    rintro ⟨r', m'', hr⟩
    cases hr with
    | memcpy _ hpos hRd hRs hbd hwr hbs hdisj =>
      subst hN
      exact h ⟨_, _, .copy hpos (by simp) hd hs hRd hRs hbd hwr hbs (hdisj.imp_right (fun h => h.imp_right .inl))
        (hva.here (.copy rfl hpos (.inl rfl) hRd) hu) (hva.here (.copy rfl hpos (.inr rfl) hRs) hu)⟩
    | memcpyZero _ hz hZd hZs =>
      rw [hN, hz] at h
      exact h ⟨_, _, .copyZero hd hs hZd hZs⟩
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => simp_all

/-- **The start of `__builtin_memcpy`**: C catches up on the operands,
then the `copy`. -/
theorem copy_start {am mem : Bool} {fl : Bool} {vo : Bool} {nm : String} {fe : Bool} {d s k : Ast.Expr} {ty : QualType} {ks : List C.RExpr} {n n₁ : Nat} {pd ps : Expr .ptr}
    {v : Int} (henv : NodeEnv X G L a (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a bf (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) bf) (hv : Frontend.Slice.memcpyLen? X.P.enums k = some v)
    (hargs : MArgsAt X G ρ m fl ks n [] [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) n
      (.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])) [] (some ⟨.ptr, pd⟩) n₁ := by
  have hA := henv.atom
  obtain ⟨-, h0, h1⟩ := memcpyLen_spec hv
  obtain ⟨hn₁, -, hrv⟩ := MArgsAt.bounds hargs
  rcases MArgsAt.catchUp hA hE hargs rfl (fun k hk => gr_kid hg hk) (fun k hk => tr_kid ht hk)
    (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty [] with hw | ⟨ks', ws, fps, hst, hvo, hpw, -⟩
  · simp only [List.nil_append] at hw
    exact ⟨fun _ _ _ _ => .inl hw, fun _ => hw⟩
  · simp only [List.nil_append] at hst
    obtain ⟨w₁, w₂, w₃, rfl, h₁, h₂, h₃⟩ : ∃ w₁ w₂ w₃, ws = [w₁, w₂, w₃] ∧ ValR G ρ w₁ (some ⟨_, pd⟩) ∧
        ValR G ρ w₂ (some ⟨_, ps⟩) ∧ ValR G ρ w₃ (some ⟨_, constOf .b64 false v⟩) := by
      cases hpw with
      | cons h₁ hp => cases hp with
        | cons h₂ hp => cases hp with
          | cons h₃ hp => cases hp; exact ⟨_, _, _, rfl, h₁, h₂, h₃⟩
    obtain ⟨g₁, g₂, g₃, rfl⟩ := valsOf_three hvo
    obtain rfl : w₃ = .int v := Option.some.inj (h₃.1.symm.trans (memcpyLen_valR (G := G) (ρ := ρ) h0 h1).1)
    by_cases hptr : ∃ qd qs, w₁ = .ptr qd ∧ w₂ = .ptr qs
    · obtain ⟨qd, qs, rfl, rfl⟩ := hptr
      obtain ⟨hS, hW⟩ := copy_vals (L := L) (a := a) (X := X) (m := m) (d := d) (s := s) (k := k) (ty := ty)
        (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) h₁.1 h₂.1 (hrv ⟨_, pd⟩ (by simp)) hn₁ h0 h1 (henv.star hst).volAcc
      exact ⟨fun ρ' m' s' h => (hS ρ' m' s' h).pre hst, fun h => (hW h).pre hst⟩
    · have hw : Wrongs L a (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty
          [.val w₁ g₁, .val w₂ g₂, .val (.int v) g₃]) m := by
        refine Wrongs.of_nored ⟨fun k hk => ?_, trivial⟩ ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> rfl
        · rintro ⟨r', m'', hr⟩
          cases hr with
          | memcpy => exact hptr ⟨_, _, rfl, rfl⟩
          | memcpyZero => exact hptr ⟨_, _, rfl, rfl⟩
          | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
          | _ => simp_all
      have := hw.pre hst
      exact ⟨fun _ _ _ _ => .inl this, fun _ => this⟩

end

/-- **The own code of `__builtin_memcpy` and of a structure assignment**,
at either flag. -/
theorem copy_headsAt (fl : Bool) : HeadStepsAt fl (fun X G ρ m => CopyHeadAt X G ρ m fl) := by
  intro bf vo am mem L a X G Y ρ m k n s rest r n' henv hE hg ht hh
  generalize hc : s :: rest = code at hh
  cases hh with
  | start hv hargs =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact copy_start henv hE hg ht hv hargs
  | agg hk hl he hz =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact copy_aggHead hE henv hg ht hk hl he hz
  | aggOp hk hl he hz =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact copy_aggHeadOp hE henv hg ht hk hl he hz

end VerifiedCC.Proof.Lower
