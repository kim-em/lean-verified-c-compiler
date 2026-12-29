/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMidEnter
import VerifiedCC.Proof.Lower.CombinedBf

/-!
# A bit-field compound assignment's and `++`/`--`'s lowered load

Bit-fields, PR BF-4b-iii-c-1 (docs/design/BITFIELDS.md). At a bit-field
compound assignment (`enter_bfcompound`) or `++`/`--`
(`enter_bfincDec`) whose operands are settled, the target's step is the
lowered `bfload`. Where it steps, in the lowered memory, it is one in C's
(`InstrStep.memEq`): C resolves the field at the same object
(`bfAt_layout`, `resolve_det`), and the stages begin (`BfMidH`,
`CompStageW.s₁`), C not having stepped; or C has no designation of the
field there, and the redex is undefined (`RedUB.bitField`). Where it has
no step, C goes wrong: the redex has no successful `C.Red` reduction
(`RedUB.bitField`), or it has one, whose read would give a step of the
`bfload` (`bfload_sim`) given the volatile condition `BfLoadVolOK`'s
first disjunct (`NoVolHit`), or the access touches a volatile object, its
second, and is undefined (`RedUB.volBitField`). A compound assignment in an
integer computation type whose right operand is no integer has no step
(`Red.bfCompound` asks an integer; `Red.bfFCompound`, the floating
computation's, does not apply).

These are the entry lemmas only; `own_enter`'s bit-field cases are
`ExprMidEnterAll`'s, and the stage's steps `BfMidH.step`'s (`MidStep`,
BF-4b-iii-c-2).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **The lowered `bfload` of a bit-field compound assignment**, its
operands settled: a step begins the stages (`BfMidH.compound`), or C goes
wrong; with no step, C goes wrong (given `BfLoadVolOK`). -/
theorem enter_bfcompound {T : Target} {es : Array EnumInfo}
    {cs : Array Composite} (hcs : L.comps a.unit = cs)
    {fe : Bool} {op k lv rv ct tc fc ty x c i bty q f₁ yv f₂ n₀ a' n₂ w wc s sc kl kc vr er xv fl bf sz mL}
    (hty : CompTy T es k lv ct tc fc w wc s sc kl kc) (hkl : lv.ty.ty = .int kl)
    (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s)) (hbk : ∃ kb, bty.ty = .int kb)
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hra : ReadsBelow n₂ a') (hn₀ : n₀ ≤ n₂)
    (hq : a'.eval G ρ = some (.ptr q)) (hy : ValR G ρ yv (some vr)) (hm : MemEq m mL)
    (hvol : BfLoadVolOK L a G ρ m x c i (.loc q f₁) a' bf) :
    (∀ ρ' mL', InstrStep G ρ (.bfload (⟨n₂⟩ : Temp (.int w s)) a' bf sz) mL ρ' mL' →
      Ent L a (.op (.compoundAssign op k lv rv ct tc fc fe) ty [.op (.bitField x c i) bty [.loc q f₁], .val yv f₂]) m
        (fun h' => BfMidH G ρ m T es cs h' n₀ ρ' mL' (compSetsW n₂ (wl := w) (sl := s) er (bfFin n₂ a' bf sz w s))
          (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5))) ∧
    ((¬ ∃ ρ' mL', InstrStep G ρ (.bfload (⟨n₂⟩ : Temp (.int w s)) a' bf sz) mL ρ' mL') →
      Wrongs L a (.op (.compoundAssign op k lv rv ct tc fc fe) ty [.op (.bitField x c i) bty [.loc q f₁], .val yv f₂]) m) := by
  obtain ⟨hbv, -⟩ := bfAcc_spec hacc
  obtain ⟨kb, hkb⟩ := hbk
  have hk : (C.arithIntOf k).isSome := by rw [kindR_arith hty.kind]; rfl
  have hbr : C.BFRedex L.target (L.enums a.unit)
      (.op (.compoundAssign op k lv rv ct tc fc fe) ty [.op (.bitField x c i) bty [.loc q f₁], .val yv f₂]) :=
    .compound hbv hkb hk ⟨kl, hkl⟩ ⟨kc, hty.hct⟩
  -- A right operand that is no integer: no step at all.
  by_cases hyi : ∃ y, yv = .int y
  rotate_left
  · have hno : ¬ ∃ r' m', C.Red ⟨L, a⟩ (.op (.compoundAssign op k lv rv ct tc fc fe) ty
        [.op (.bitField x c i) bty [.loc q f₁], .val yv f₂]) m r' m' := by
      rintro ⟨r', m', hr⟩
      cases hr with
      | bfCompound => exact hyi ⟨_, rfl⟩
      | bfFCompound _ _ _ _ _ _ _ hf => cases k <;> simp [C.arithIntOf, C.arithFltOf] at hk hf
      | @pendLift _ _ _ j _ _ _ _ hi => rcases j with _ | _ | j <;> simp at hi
    have hw := Wrongs.of_ub (.bitField .refl hbr hno)
    exact ⟨fun _ _ _ => .inl hw, fun _ => hw⟩
  obtain ⟨y, rfl⟩ := hyi
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    cases hsC with
    | @bfload _ _ _ _ _ _ _ q' b o _ v _ _ hp hres hnv hrd =>
      rw [hq] at hp; cases hp
      by_cases hat : ∃ bf' b' o', C.BFAt cs m c i q bf' b' o'
      · obtain ⟨bf', b', o', hat⟩ := hat
        obtain rfl := bfAt_layout hacc hat
        have hat' := hat
        obtain ⟨mb, sz', kk, -, -, -, hsz', hres'⟩ := hat'
        obtain ⟨-, -, -, hsz, -⟩ := bfAcc_spec hacc
        rw [hsz] at hsz'; cases hsz'
        obtain ⟨rfl, rfl⟩ := resolve_det hres hres'
        exact .inr ⟨_, .refl, .compound hty hkl hacc ⟨kb, hkb⟩ har hvr hy.1 hq hra hn₀ hat hnv hrd .s₁ hmC⟩
      · refine .inl (Wrongs.of_ub (.bitField .refl hbr ?_))
        rintro ⟨r', m', hr⟩
        obtain ⟨bf', b', o', -, -, -, -, -, -, -, -, -, -, hat', -⟩ := red_bfCompound_inv hk hr
        exact hat ⟨bf', b', o', hcs ▸ hat'⟩
  · by_cases hC : ∃ r' m', C.Red ⟨L, a⟩ (.op (.compoundAssign op k lv rv ct tc fc fe) ty
        [.op (.bitField x c i) bty [.loc q f₁], .val (.int y) f₂]) m r' m'
    · obtain ⟨r', m', hr⟩ := hC
      obtain ⟨bf', b, o, blk, m₁, v, -, -, -, -, -, -, -, hat, hblk, -, -, hrd, -⟩ := red_bfCompound_inv hk hr
      obtain rfl := bfAt_layout hacc (hcs ▸ hat)
      rcases hvol q _ b o .refl hq hat with hnv | ⟨blk', hblk', htouch⟩
      · exact absurd ⟨_, _, bfload_sim hacc (hcs ▸ hat) hnv hrd hq _⟩ (instrStuck_memEq hm hn)
      · exact Wrongs.of_ub (.volBitField rfl hbv hat hblk' htouch hbr)
    · exact Wrongs.of_ub (.bitField .refl hbr hC)

/-- **The lowered `bfload` of a bit-field `++`/`--`**, its designator
settled (as `enter_bfcompound`; `BfMidH.incDec`). -/
theorem enter_bfincDec {T : Target} {es : Array EnumInfo}
    {cs : Array Composite} (hcs : L.comps a.unit = cs)
    {pre inc fe : Bool} {lv k ct ty x c i bty q fp n₀ a' n₁ w wc s sc kl kc xv fl bf sz mL}
    (hty : IncTy T es k lv ct w wc s sc kl kc) (hkl : lv.ty.ty = .int kl)
    (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s)) (hbk : ∃ kb, bty.ty = .int kb)
    (hra : ReadsBelow n₁ a') (hn₀ : n₀ ≤ n₁)
    (hq : a'.eval G ρ = some (.ptr q)) (hm : MemEq m mL)
    (hvol : BfLoadVolOK L a G ρ m x c i (.loc q fp) a' bf) :
    (∀ ρ' mL', InstrStep G ρ (.bfload (⟨n₁⟩ : Temp (.int w s)) a' bf sz) mL ρ' mL' →
      Ent L a (.op (.incDec pre inc lv k ct fe) ty [.op (.bitField x c i) bty [.loc q fp]]) m
        (fun h' => BfMidH G ρ m T es cs h' n₀ ρ' mL'
          (compSetsW n₁ (wl := w) (sl := s) (incEr inc n₁ wc sc) (bfFin n₁ a' bf sz w s))
          (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5))) ∧
    ((¬ ∃ ρ' mL', InstrStep G ρ (.bfload (⟨n₁⟩ : Temp (.int w s)) a' bf sz) mL ρ' mL') →
      Wrongs L a (.op (.incDec pre inc lv k ct fe) ty [.op (.bitField x c i) bty [.loc q fp]]) m) := by
  obtain ⟨hbv, -⟩ := bfAcc_spec hacc
  obtain ⟨kb, hkb⟩ := hbk
  have hk : (C.arithIntOf k).isSome := by rw [kindR_arith hty.kind]; rfl
  have hbr : C.BFRedex L.target (L.enums a.unit) (.op (.incDec pre inc lv k ct fe) ty [.op (.bitField x c i) bty [.loc q fp]]) :=
    .incDec hbv hkb hk ⟨kl, hkl⟩ ⟨kc, hty.hct⟩
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    cases hsC with
    | @bfload _ _ _ _ _ _ _ q' b o _ v _ _ hp hres hnv hrd =>
      rw [hq] at hp; cases hp
      by_cases hat : ∃ bf' b' o', C.BFAt cs m c i q bf' b' o'
      · obtain ⟨bf', b', o', hat⟩ := hat
        obtain rfl := bfAt_layout hacc hat
        have hat' := hat
        obtain ⟨mb, sz', kk, -, -, -, hsz', hres'⟩ := hat'
        obtain ⟨-, -, -, hsz, -⟩ := bfAcc_spec hacc
        rw [hsz] at hsz'; cases hsz'
        obtain ⟨rfl, rfl⟩ := resolve_det hres hres'
        exact .inr ⟨_, .refl, .incDec hty hkl hacc ⟨kb, hkb⟩ hq hra hn₀ hat hnv hrd .s₁ hmC⟩
      · refine .inl (Wrongs.of_ub (.bitField .refl hbr ?_))
        rintro ⟨r', m', hr⟩
        obtain ⟨bf', b', o', -, -, -, -, -, -, -, -, hat', -⟩ := red_bfIncDec_inv hr
        exact hat ⟨bf', b', o', hcs ▸ hat'⟩
  · by_cases hC : ∃ r' m', C.Red ⟨L, a⟩ (.op (.incDec pre inc lv k ct fe) ty [.op (.bitField x c i) bty [.loc q fp]]) m r' m'
    · obtain ⟨r', m', hr⟩ := hC
      obtain ⟨bf', b, o, blk, m₁, v, -, -, -, -, -, hat, hblk, -, -, -, -, hrd, -⟩ := red_bfIncDec_inv hr
      obtain rfl := bfAt_layout hacc (hcs ▸ hat)
      rcases hvol q _ b o .refl hq hat with hnv | ⟨blk', hblk', htouch⟩
      · exact absurd ⟨_, _, bfload_sim hacc (hcs ▸ hat) hnv hrd hq _⟩ (instrStuck_memEq hm hn)
      · exact Wrongs.of_ub (.volBitField rfl hbv hat hblk' htouch hbr)
    · exact Wrongs.of_ub (.bitField .refl hbr hC)

end

end VerifiedCC.Proof.Lower
