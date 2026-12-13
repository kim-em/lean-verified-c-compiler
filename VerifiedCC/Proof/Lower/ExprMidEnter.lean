/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStepOf
import VerifiedCC.Proof.Lower.ExprMid

/-!
# A combined redex's lowered load

`midEnter : MidEnter`. At a head that is a combined redex
(`compoundAssign`, `incDec`, `ptrCompoundAssign`, `ptrIncDec`), the
target's step is the head's lowered load. C catches up on the operands
(`CUL`, `CU`); the operands' values are those the lowered code has. The
lowered load, in the lowered memory, is one in C's (`InstrStep.memEq`)
and is C's load of the redex (`compound_load`, `load_inv`): the stage
begins (`MidH`, with `CompStage.s₁`, `ptrCompound_start`,
`ptrIncDec_start`), and the match is `MidM`, C not having stepped. Or
C's redex is undefined: an operand value of the wrong kind, conflicting
accesses (`compound_load`, `ptrCompound_conflict`), or no load at all.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- C goes wrong from `h`, or reaches `h'` with `P h'` by redex steps
keeping the memory. -/
def Ent (L : C.Linked) (a : C.Act) (h : C.RExpr) (m : C.Mem) (P : C.RExpr → Prop) : Prop :=
  Wrongs L a h m ∨ ∃ h', RStar L a h m h' m ∧ P h'

theorem Ent.pre {k k₁ : C.RExpr} {P : C.RExpr → Prop} (hs : RStar L a k m k₁ m) :
    Ent L a k₁ m P → Ent L a k m P
  | .inl hw => .inl (hw.pre hs)
  | .inr ⟨h', hs', hp⟩ => .inr ⟨h', hs.trans hs', hp⟩

theorem Ent.op1L {n ty k p} {P : C.RExpr → Prop} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, p.eval G ρ = some (.ptr q) → Ent L a (.op n ty [.loc q fp]) m P) : Ent L a (.op n ty [k]) m P := by
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact Ent.pre (hs.ctx (isCtx_one n ty)) (h q fp hq)
  · exact .inl (hw.ctx (isCtx_one n ty))

theorem Ent.op2L {n ty ka kb pa rb} {P : C.RExpr → Prop} (ha : CUL L a G ρ ka m pa) (hb : CU L a G ρ kb m rb)
    (h : ∀ q fx y fy, pa.eval G ρ = some (.ptr q) → ValR G ρ y rb → Ent L a (.op n ty [.loc q fx, .val y fy]) m P) :
    Ent L a (.op n ty [ka, kb]) m P := by
  rcases ha with ⟨q, fx, hsa, hq⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact Ent.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h q fx y fy hq hy)
    · exact .inl (Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _)))
  · exact .inl (hw.ctx (isCtx_two_left n ty kb))

theorem Ent.wrongs {k : C.RExpr} (h : Ent L a k m (fun _ => False)) : Wrongs L a k m := by
  rcases h with h | ⟨_, _, h⟩
  · exact h
  · exact h.elim

theorem Wrongs.of_redWrong {x : C.RExpr} (h : C.RedWrong ⟨L, a⟩ x m) : Wrongs L a x m :=
  ⟨fun x => x, x, m, IsCtx.id, .refl, h⟩

/-- What the load of a combined redex gives, at the redex with its
operands' values. -/
def EnterOK (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m mL : C.Mem) (i : Instr) (n₀ : Nat)
    (rest : List St) (r₀ : Option AExpr) (n₀' : Nat) (h : C.RExpr) : Prop :=
  (∀ ρ' mL', InstrStep G ρ i mL ρ' mL' → Ent L a h m (fun h' => MidH G ρ m h' n₀ ρ' mL' rest r₀ n₀')) ∧
    ((¬ ∃ ρ' mL', InstrStep G ρ i mL ρ' mL') → Wrongs L a h m)

theorem EnterOK.wrongs {mL i n₀ rest r₀ n₀' h} (hw : Wrongs L a h m) : EnterOK L a G ρ m mL i n₀ rest r₀ n₀' h :=
  ⟨fun _ _ _ => .inl hw, fun _ => hw⟩

/-! ### The four redexes -/

theorem enter_compound {op ak lv rv ct tc fc ty q f₁ yv f₂ n₀ a' al n₂ wl sl wc sc kl kc vr er mL}
    (hT : L.target = Target.x86_64_linux) (hty : CompTy Target.x86_64_linux ak lv ct tc fc wl wc sl sc kl kc)
    (hv : lv.ty.quals.volatile = false) (hal : C.alignOf Target.x86_64_linux lv.ty.ty = some al)
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hra : ReadsBelow n₂ a') (hn₀ : n₀ ≤ n₂)
    (hns : C.NodeInSlice L.target (.compoundAssign op ak lv rv ct tc fc) ty)
    (hq : a'.eval G ρ = some (.ptr q)) (hy : ValR G ρ yv (some vr)) (hm : MemEq m mL) :
    EnterOK L a G ρ m mL (.load (⟨n₂⟩ : Temp (.int wl sl)) a' al) n₀ (compSets n₂ a' al (wl := wl) (sl := sl) er)
      (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
      (.op (.compoundAssign op ak lv rv ct tc fc) ty [.loc q f₁, .val yv f₂]) := by
  by_cases hyi : ∃ y, yv = .int y
  rotate_left
  · refine EnterOK.wrongs (Wrongs.of_nored (inSlice2 rfl rfl hns) ?_)
    rintro ⟨r', m', hr⟩
    cases hr with
    | compound => exact hyi ⟨_, rfl⟩
  obtain ⟨y, rfl⟩ := hyi
  have hacc := accessOf_int hty.hl hty.sl' hal
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hacc', hl, hnc | hwr⟩ :=
      compound_load (L := L) (A := a) (o := op) (r := rv) (ty := ty) (f₁ := f₁) (f₂ := f₂) (y := y) hT hty hal hv hq hsC
    · exact .inr ⟨_, .refl, .compound hty hv hacc' hnc hl har hvr hy.1 hq hra hn₀ .s₁ hmC⟩
    · exact .inl (Wrongs.of_redWrong hwr)
  · refine Wrongs.of_nored (inSlice2 rfl rfl hns) ?_
    rintro ⟨r', m', hr⟩
    cases hr with
    | compound _ hacc' _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq hl'⟩

theorem enter_incDec {pre inc lv ak ct ty q fp n₀ a' al n₁ wl sl wc sc kl kc mL}
    (hT : L.target = Target.x86_64_linux) (hty : IncTy Target.x86_64_linux ak lv ct wl wc sl sc kl kc)
    (hv : lv.ty.quals.volatile = false) (hal : C.alignOf Target.x86_64_linux lv.ty.ty = some al)
    (hra : ReadsBelow n₁ a') (hn₀ : n₀ ≤ n₁) (hq : a'.eval G ρ = some (.ptr q)) (hm : MemEq m mL) :
    EnterOK L a G ρ m mL (.load (⟨n₁⟩ : Temp (.int wl sl)) a' al) n₀
      (compSets n₁ a' al (wl := wl) (sl := sl) (incEr inc n₁ wc sc))
      (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
      (.op (.incDec pre inc lv ak ct) ty [.loc q fp]) := by
  have hacc := accessOf_int hty.hl hty.sl' hal
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hl⟩ := load_inv hq hsC
    exact .inr ⟨_, .refl, .incDec hty hv hacc hl hq hra hn₀ .s₁ hmC⟩
  · have hns : C.NodeInSlice L.target (.incDec pre inc lv ak ct) ty := by
      rw [hT]
      exact ⟨hv, by rw [hacc]; rfl, by rw [kindR_arith hty.kind]; rfl, ⟨_, hty.hl⟩, ⟨_, hty.hct⟩⟩
    refine Wrongs.of_nored (inSlice1 rfl hns) ?_
    rintro ⟨r', m', hr⟩
    cases hr with
    | incDec _ hacc' _ _ _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq hl'⟩

theorem enter_ptrCompound {lv i sz sub ty q f₁ yv f₂ n₀ a' al n₂ w s ek cx xr n₃ mL}
    (hT : L.target = Target.x86_64_linux) (hv : lv.ty.quals.volatile = false)
    (hacc : C.accessOf Target.x86_64_linux lv.ty = some (.ptr, al))
    (hx : PtrAddR (.temp ⟨n₂⟩) sz ⟨.int w s, ek⟩ sub (n₂ + 1) cx xr n₃) (hw64 : w ≠ .b64)
    (hek : ReadsBelow n₂ ek) (hra : ReadsBelow n₂ a') (hn₀ : n₀ ≤ n₂)
    (hns : C.NodeInSlice L.target (.ptrCompoundAssign lv i sz sub) ty)
    (hq : a'.eval G ρ = some (.ptr q)) (hy : ValR G ρ yv (some ⟨.int w s, ek⟩)) (hm : MemEq m mL) :
    EnterOK L a G ρ m mL (.load (⟨n₂⟩ : Temp .ptr) a' al) n₀ (cx ++ [.instr (.store a' xr al)]) (some ⟨.ptr, xr⟩) n₃
      (.op (.ptrCompoundAssign lv i sz sub) ty [.loc q f₁, .val yv f₂]) := by
  by_cases hyi : ∃ y, yv = .int y
  rotate_left
  · refine EnterOK.wrongs (Wrongs.of_nored (inSlice2 rfl rfl hns) ?_)
    rintro ⟨r', m', hr⟩
    cases hr with
    | ptrCompound => exact hyi ⟨_, rfl⟩
  obtain ⟨y, rfl⟩ := hyi
  obtain ⟨hye, hyt⟩ := hy
  have hf : OffFits y := offFits_of_intFits (hyt.2 y rfl) hw64
  obtain ⟨-, -, hxr⟩ := ptrAddR_temps hx
  have hn₃ : n₂ + 1 ≤ n₃ := (ptrAddR_temps hx).1
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hl⟩ := load_inv hq hsC
    by_cases hnc : C.NoConflict [f₁ ++ [⟨false, b, off, 8, false⟩], f₂]
    · exact .inr ⟨_, .refl, .ptrCompound hv hacc hnc hl hq hra hn₀
        (ptrCompound_start (a := a') (al := al) (x := x) (m₁ := mL'.withExt m.extDefs) hx hye hek hf) hmC
        ⟨cx, rfl⟩ hxr (by omega)⟩
    · exact .inl (Wrongs.of_redWrong (ptrCompound_conflict hT hv hacc hl hnc))
  · refine Wrongs.of_nored (inSlice2 rfl rfl hns) ?_
    rintro ⟨r', m', hr⟩
    cases hr with
    | ptrCompound _ hacc' _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq hl'⟩

theorem enter_ptrIncDec {pre inc lv sz ty q fp n₀ a' al n₁ mL}
    (hT : L.target = Target.x86_64_linux) (hv : lv.ty.quals.volatile = false)
    (hacc : C.accessOf Target.x86_64_linux lv.ty = some (.ptr, al))
    (hra : ReadsBelow n₁ a') (hn₀ : n₀ ≤ n₁)
    (hns : C.NodeInSlice L.target (.ptrIncDec pre inc lv sz) ty)
    (hq : a'.eval G ρ = some (.ptr q)) (hm : MemEq m mL) :
    EnterOK L a G ρ m mL (.load (⟨n₁⟩ : Temp .ptr) a' al) n₀
      [.instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz),
        .instr (.store a' (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)]
      (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
      (.op (.ptrIncDec pre inc lv sz) ty [.loc q fp]) := by
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hl⟩ := load_inv hq hsC
    exact .inr ⟨_, .refl, .ptrIncDec hv hacc hl hq hra hn₀ (ptrIncDec_start inc) hmC ⟨[_], rfl⟩⟩
  · refine Wrongs.of_nored (inSlice1 rfl hns) ?_
    rintro ⟨r', m', hr⟩
    cases hr with
    | ptrIncDec _ hacc' hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq hl'⟩

end

end VerifiedCC.Proof.Lower
