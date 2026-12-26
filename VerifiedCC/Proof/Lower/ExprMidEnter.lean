/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStepMem
import VerifiedCC.Proof.Lower.ExprMid

/-!
# A combined redex's lowered load

`midEnter_holds fl : MidEnterAt fl`, at either flag. At a head that is a combined redex
(`compoundAssign`, `incDec`, `ptrCompoundAssign`, `ptrIncDec`), the
target's step is the head's lowered load. C catches up on the operands
(`CUL`, `CU`); the operands' values are those the lowered code has. The
lowered load, in the lowered memory, is one in C's (`InstrStep.memEq`)
and is C's load of the redex (`compound_load`, `load_inv`): the stage
begins (`MidHAt`, with `CompStage.s₁`, `ptrCompound_start`,
`ptrIncDec_start`), and the match is `MidMAt`: C has caught up on the
operands (`RStar`) but has not yet taken the combined redex itself. At
a lowered store that succeeds, `midStep` takes it when the redex's
premises hold and the whole expression before that step has no
conflicting accesses, and otherwise establishes that C silently goes
wrong (an unsettled write in the operand's footprint, or a conflict
already in the enclosing expression; C17 6.5p2); a conflict the redex's
own step creates is found by a later C step. A lowered store with no
step (as through a pointer to a `const` object, 6.7.3p6) makes C's
redex undefined too (`instrUB`). With
the floats slice (`own_enter` at either flag), the heads of a floating
compound assignment and of a floating `++`/`--` begin `FCompStage` and
`FIncStage` (`enter_fcompound`, `enter_fincDec`); `Typed` gives the
former's conversion kinds (`fcomp_kinds`). Or
C's redex is undefined, for example by conflicting
accesses (`compound_load`, `ptrCompound_conflict`), an unscaled index
failing `OffFits` (the index and its negation in
signed 64-bit range, in `enter_ptrCompound`: `p += 0x8000000000000000ULL`;
with the modelled address bound and a positive element size, no valid
addition has such an index, C17 6.5.6p8), or no load at all. An index
that passes `OffFits` but whose scaled displacement leaves the modelled
block's permitted range (its bytes and one past them, as
`p += 0x4000000000000000ULL` on an `int *`) fails, after successful
entry, at the later `ptrAdd`. That range is the whole block (`Mem.PtrAdd.blk`,
`docs/C-SEMANTICS.md`), so `p += 3` from `s.a` in
`struct S { int a[2], b[2]; } s;`, undefined in C17, stays in range.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- C goes wrong from `h`, or reaches `h'` with `P h'` by redex steps
keeping the memory. -/
def Ent (L : C.Linked) (a : C.Act) (h : C.RExpr) (m : C.Mem) (P : C.RExpr → Prop) : Prop :=
  Wrongs L a h m ∨ ∃ h', RStar L a h m h' m ∧ P h'

/-- An integer kind read through `intKindIn` at a type the lowering
has a scalar type for (`styOf?`) is the type's own, or the compatible
integer type of an enumerated type of the slice. -/
theorem int_of_intKindIn_sty {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {t : CType} {k : IntKind}
    {fl : Bool} {s : Sty} (hk : C.intKindIn es t = some k) (hs : styOf? es T t fl = some s) :
    t = .int k ∨ ∃ e, t = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some k := by
  cases t with
  | int k' => simp only [C.intKindIn, Option.some.injEq] at hk; rw [hk]; exact .inl rfl
  | enum e =>
    refine .inr ⟨e, rfl, ?_⟩
    cases he : Frontend.Slice.enumSliceKind? es e with
    | none => cases fl <;> simp [styOf?, he] at hs
    | some k' =>
      have := Frontend.Slice.enumSliceKind?_enumKind he
      simp only [C.intKindIn] at hk; rw [this] at hk; rw [hk]
  | _ => simp [C.intKindIn] at hk

/-- `ne_bool_ofAt` at a type of `CompTy.hl`'s shape. -/
theorem ne_bool_of_hl {es : Array EnumInfo} {vo : Bool} {q : QualType} {k : IntKind} (hi : Typed.qIsIntTy es q vo = true)
    (hb : Typed.qIsBool es q vo = false)
    (hq : q.ty = .int k ∨ ∃ e, q.ty = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some k) : k ≠ .bool := by
  rcases hq with hq | ⟨e, -, he⟩
  · exact ne_bool_ofAt hi hb hq
  · exact Frontend.Slice.enumSliceKind?_ne_bool he

/-- `styOf?` at a type of `CompTy.hl`'s shape is its integer kind's. -/
theorem styOf?_of_hl {es : Array EnumInfo} {T : Target} {t : CType} {k : IntKind}
    (hq : t = .int k ∨ ∃ e, t = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some k) :
    styOf? es T t = styOf? es T (.int k) := by
  rcases hq with rfl | ⟨e, rfl, he⟩
  · rfl
  · exact styOf?_enum_int he

theorem Ent.pre {k k₁ : C.RExpr} {P : C.RExpr → Prop} (hs : RStar L a k m k₁ m) :
    Ent L a k₁ m P → Ent L a k m P
  | .inl hw => .inl (hw.pre hs)
  | .inr ⟨h', hs', hp⟩ => .inr ⟨h', hs.trans hs', hp⟩

theorem Ent.op1L {n ty k p} {P : C.RExpr → Prop} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, p.eval G ρ = some (.ptr q) → RStar L a (.op n ty [k]) m (.op n ty [.loc q fp]) m →
      Ent L a (.op n ty [.loc q fp]) m P) : Ent L a (.op n ty [k]) m P := by
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact Ent.pre (hs.ctx (isCtx_one n ty)) (h q fp hq (hs.ctx (isCtx_one n ty)))
  · exact .inl (hw.ctx (isCtx_one n ty))

theorem Ent.op2L {n ty ka kb pa rb} {P : C.RExpr → Prop} (ha : CUL L a G ρ ka m pa) (hb : CU L a G ρ kb m rb)
    (h : ∀ q fx y fy, pa.eval G ρ = some (.ptr q) → ValR G ρ y rb →
      RStar L a (.op n ty [ka, kb]) m (.op n ty [.loc q fx, .val y fy]) m → Ent L a (.op n ty [.loc q fx, .val y fy]) m P) :
    Ent L a (.op n ty [ka, kb]) m P := by
  rcases ha with ⟨q, fx, hsa, hq⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · have hs := (hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))
      exact Ent.pre hs (h q fx y fy hq hy hs)
    · exact .inl (Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _)))
  · exact .inl (hw.ctx (isCtx_two_left n ty kb))

theorem Ent.wrongs {k : C.RExpr} (h : Ent L a k m (fun _ => False)) : Wrongs L a k m := by
  rcases h with h | ⟨_, _, h⟩
  · exact h
  · exact h.elim

theorem Wrongs.of_redWrong {x : C.RExpr} (h : C.RedWrong ⟨L, a⟩ x m) : Wrongs L a x m :=
  ⟨fun x => x, x, m, IsCtx.id, .refl, .inl h⟩

/-- C goes wrong at an undefined redex; so it suffices to go wrong at
one that is not (where `VolAccAt.here` applies). -/
theorem Wrongs.of_ub_or {x : C.RExpr} (h : ¬ C.RedUB ⟨L, a⟩ x m → Wrongs L a x m) : Wrongs L a x m := by
  by_cases hu : C.RedUB ⟨L, a⟩ x m
  · exact Wrongs.of_ub hu
  · exact h hu

/-- What the load of a combined redex gives, at the redex with its
operands' values. -/
def EnterOK (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m mL : C.Mem) (fl : Bool) (es : Array EnumInfo) (i : Instr)
    (n₀ : Nat) (rest : List St) (r₀ : Option AExpr) (n₀' : Nat) (h : C.RExpr) : Prop :=
  (∀ ρ' mL', InstrStep G ρ i mL ρ' mL' → Ent L a h m (fun h' => MidHAt G ρ m es fl h' n₀ ρ' mL' rest r₀ n₀')) ∧
    ((¬ ∃ ρ' mL', InstrStep G ρ i mL ρ' mL') → Wrongs L a h m)

theorem EnterOK.wrongs {mL fl es i n₀ rest r₀ n₀' h} (hw : Wrongs L a h m) :
    EnterOK L a G ρ m mL fl es i n₀ rest r₀ n₀' h :=
  ⟨fun _ _ _ => .inl hw, fun _ => hw⟩

/-! ### The four redexes -/

theorem enter_compound {es : Array LeanCFrontend.Ast.EnumInfo} (hE : L.enums a.unit = es) {fl fe : Bool} {op ak lv rv ct tc fc ty q f₁ yv f₂ n₀ a' al n₂ wl sl wc sc kl kc vr er mL}
    (hT : L.target = Target.x86_64_linux) (hty : CompTy Target.x86_64_linux es ak lv ct tc fc wl wc sl sc kl kc)
    (hv : lv.ty.quals.volatile = false) (hal : C.alignOf Target.x86_64_linux es lv.ty.ty = some al)
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hra : ReadsBelow n₂ a') (hn₀ : n₀ ≤ n₂)
    (hns : C.NodeInSlice L.target (L.enums a.unit) (.compoundAssign op ak lv rv ct tc fc fe) ty)
    (hq : a'.eval G ρ = some (.ptr q)) (hy : ValR G ρ yv (some vr)) (hm : MemEq m mL)
    (hva : VolAccAt L a (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [.loc q f₁, .val yv f₂]) m) :
    EnterOK L a G ρ m mL fl es (.load (⟨n₂⟩ : Temp (.int wl sl)) a' al (readKind Target.x86_64_linux es lv.ty)) n₀ (compSets n₂ a' al (wl := wl) (sl := sl) er)
      (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
      (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [.loc q f₁, .val yv f₂]) := by
  subst hE
  by_cases hyi : ∃ y, yv = .int y
  rotate_left
  · refine EnterOK.wrongs (Wrongs.of_nored (inSlice2 rfl rfl hns) ?_)
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' hr hnp => ?_)
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
    | compound => exact hyi ⟨_, rfl⟩
    | fcompound _ _ _ _ _ hf =>
      have hk := kindR_arith hty.kind
      cases ak <;> simp [C.arithIntOf, C.arithFltOf] at hk hf
  obtain ⟨y, rfl⟩ := hyi
  have hacc := accessOf_hl hty.hl hty.sl' hty.nbl hal
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hacc', hl, hnc | hwr⟩ :=
      compound_load (L := L) (A := a) (o := op) (r := rv) (ty := ty) (f₁ := f₁) (f₂ := f₂) (y := y) hT rfl hty hal (fun _ _ => rfl) hv hq hsC
    · exact .inr ⟨_, .refl, .compound hty hv hacc' hnc hl har hvr hy.1 hq hra hn₀ .s₁ hmC⟩
    · exact .inl (Wrongs.of_redWrong hwr)
  · have hacc₀ := hacc
    rw [← hT] at hacc₀
    refine Wrongs.of_ub_or fun hu => ?_
    refine Wrongs.of_nored (inSlice2 rfl rfl hns) ?_
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' hr hnp => ?_)
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
    | compound _ hacc' _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq (readKind_loadAt hacc hl')
        (readKind_loadOk (hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₀ (resolve_of_loadV hl') (inSlice2 rfl rfl hns)) hu))⟩
    | fcompound _ _ _ _ _ hf =>
      have hk := kindR_arith hty.kind
      cases ak <;> simp [C.arithIntOf, C.arithFltOf] at hk hf

theorem enter_incDec {es : Array LeanCFrontend.Ast.EnumInfo} (hE : L.enums a.unit = es) {fl fe : Bool} {pre inc lv ak ct ty q fp n₀ a' al n₁ wl sl wc sc kl kc mL}
    (hT : L.target = Target.x86_64_linux) (hty : IncTy Target.x86_64_linux es ak lv ct wl wc sl sc kl kc)
    (hv : lv.ty.quals.volatile = false) (hal : C.alignOf Target.x86_64_linux es lv.ty.ty = some al)
    (hra : ReadsBelow n₁ a') (hn₀ : n₀ ≤ n₁) (hq : a'.eval G ρ = some (.ptr q)) (hm : MemEq m mL)
    (hva : VolAccAt L a (.op (.incDec pre inc lv ak ct fe) ty [.loc q fp]) m) :
    EnterOK L a G ρ m mL fl es (.load (⟨n₁⟩ : Temp (.int wl sl)) a' al (readKind Target.x86_64_linux es lv.ty)) n₀
      (compSets n₁ a' al (wl := wl) (sl := sl) (incEr inc n₁ wc sc))
      (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
      (.op (.incDec pre inc lv ak ct fe) ty [.loc q fp]) := by
  subst hE
  have hacc := accessOf_hl hty.hl hty.sl' hty.nbl hal
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hl⟩ := load_inv hq hsC
    exact .inr ⟨_, .refl, .incDec hty hv hacc (loadAt_readKind hacc hl) hq hra hn₀ .s₁ hmC⟩
  · have hns : C.NodeInSlice L.target (L.enums a.unit) (.incDec pre inc lv ak ct fe) ty := by
      rw [hT]
      exact ⟨hv, by rw [hacc]; rfl, .inl ⟨by rw [kindR_arith hty.kind]; rfl, ⟨_, hty.hlk⟩, ⟨_, hty.hct⟩⟩⟩
    have hacc₀ := hacc
    rw [← hT] at hacc₀
    refine Wrongs.of_ub_or fun hu => ?_
    refine Wrongs.of_nored (inSlice1 rfl hns) ?_
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' hr hnp => ?_)
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | incDec _ hacc' _ _ _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq (readKind_loadAt hacc hl')
        (readKind_loadOk (hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₀ (resolve_of_loadV hl') (inSlice1 rfl hns)) hu))⟩
    | fincDec _ _ hf =>
      have hk := kindR_arith hty.kind
      cases ak <;> simp [C.arithIntOf, C.arithFltOf] at hk hf

theorem enter_ptrCompound {es : Array LeanCFrontend.Ast.EnumInfo} (hE : L.enums a.unit = es) {fl : Bool} {lv i sz sub ty q f₁ yv f₂ n₀ a' al n₂ w s ek cx xr n₃ mL}
    (hT : L.target = Target.x86_64_linux) (hv : lv.ty.quals.volatile = false)
    (hacc : C.accessOf Target.x86_64_linux es lv.ty = some (.ptr, al))
    (hx : PtrAddR (.temp ⟨n₂⟩) sz ⟨.int w s, ek⟩ sub (n₂ + 1) cx xr n₃) (hsz : 0 < sz) (hw : C.MInv m)
    (hek : ReadsBelow n₂ ek) (hra : ReadsBelow n₂ a') (hn₀ : n₀ ≤ n₂)
    (hns : C.NodeInSlice L.target (L.enums a.unit) (.ptrCompoundAssign lv i sz sub) ty)
    (hq : a'.eval G ρ = some (.ptr q)) (hy : ValR G ρ yv (some ⟨.int w s, ek⟩)) (hm : MemEq m mL)
    (hva : VolAccAt L a (.op (.ptrCompoundAssign lv i sz sub) ty [.loc q f₁, .val yv f₂]) m) :
    EnterOK L a G ρ m mL fl es (.load (⟨n₂⟩ : Temp .ptr) a' al .char) n₀ (cx ++ [.instr (.store a' xr al)]) (some ⟨.ptr, xr⟩) n₃
      (.op (.ptrCompoundAssign lv i sz sub) ty [.loc q f₁, .val yv f₂]) := by
  subst hE
  by_cases hyi : ∃ y, yv = .int y
  rotate_left
  · refine EnterOK.wrongs (Wrongs.of_nored (inSlice2 rfl rfl hns) ?_)
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' hr hnp => ?_)
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
    | ptrCompound => exact hyi ⟨_, rfl⟩
  obtain ⟨y, rfl⟩ := hyi
  obtain ⟨hye, hyt⟩ := hy
  by_cases hf : OffFits y
  rotate_left
  · refine EnterOK.wrongs (Wrongs.of_nored (inSlice2 rfl rfl hns) ?_)
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' hr hnp => ?_)
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
    | ptrCompound _ _ _ hl' hpa => exact ptrAdd_none_of_not_offFits (loadV_pres hl' hw).1 sub hf hsz hpa
  obtain ⟨-, -, hxr⟩ := ptrAddR_temps hx
  have hn₃ : n₂ + 1 ≤ n₃ := (ptrAddR_temps hx).1
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hl⟩ := load_inv hq hsC
    by_cases hnc : C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off lv, C.touchKindAt m b off .ptr lv⟩ f₂
    · exact .inr ⟨_, .refl, .ptrCompound hv hacc hnc hl hq hra hn₀
        (ptrCompound_start (a := a') (al := al) (x := x) (m₁ := mL'.withExt m.extCalls) hx hye hek hf) hmC
        ⟨cx, rfl⟩ hxr (by omega)⟩
    · exact .inl (Wrongs.of_redWrong (ptrCompound_conflict hT rfl hv hacc hl hnc))
  · have hacc₀ := hacc
    rw [← hT] at hacc₀
    refine Wrongs.of_ub_or fun hu => ?_
    refine Wrongs.of_nored (inSlice2 rfl rfl hns) ?_
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' hr hnp => ?_)
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
    | ptrCompound _ hacc' _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq hl'
        (hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₀ (resolve_of_loadV hl') (inSlice2 rfl rfl hns)) hu)⟩

theorem enter_ptrIncDec {es : Array LeanCFrontend.Ast.EnumInfo} (hE : L.enums a.unit = es) {fl : Bool} {pre inc lv sz ty q fp n₀ a' al n₁ mL}
    (hT : L.target = Target.x86_64_linux) (hv : lv.ty.quals.volatile = false)
    (hacc : C.accessOf Target.x86_64_linux es lv.ty = some (.ptr, al))
    (hra : ReadsBelow n₁ a') (hn₀ : n₀ ≤ n₁)
    (hns : C.NodeInSlice L.target (L.enums a.unit) (.ptrIncDec pre inc lv sz) ty)
    (hq : a'.eval G ρ = some (.ptr q)) (hm : MemEq m mL)
    (hva : VolAccAt L a (.op (.ptrIncDec pre inc lv sz) ty [.loc q fp]) m) :
    EnterOK L a G ρ m mL fl es (.load (⟨n₁⟩ : Temp .ptr) a' al .char) n₀
      [.instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
        .instr (.store a' (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)]
      (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
      (.op (.ptrIncDec pre inc lv sz) ty [.loc q fp]) := by
  subst hE
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hl⟩ := load_inv hq hsC
    exact .inr ⟨_, .refl, .ptrIncDec hv hacc hl hq hra hn₀ (ptrIncDec_start inc) hmC ⟨[_], rfl⟩⟩
  · have hacc₀ := hacc
    rw [← hT] at hacc₀
    refine Wrongs.of_ub_or fun hu => ?_
    refine Wrongs.of_nored (inSlice1 rfl hns) ?_
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' hr hnp => ?_)
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | ptrIncDec _ hacc' hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq hl'
        (hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₀ (resolve_of_loadV hl') (inSlice1 rfl hns)) hu)⟩

theorem enter_fcompound {es : Array LeanCFrontend.Ast.EnumInfo} (hE : L.enums a.unit = es) {fe : Bool} {op ak lv rv ct tc fc ty q f₁ yv f₂ n₀ a' al n₂ tl f fo cy cz mL}
    {er : Expr (.flt f)} (hT : L.target = Target.x86_64_linux)
    (hty : FCompTy Target.x86_64_linux es ak op lv ct tc fc tl f fo) (hv : lv.ty.quals.volatile = false)
    (hal : C.alignOf Target.x86_64_linux es lv.ty.ty = some al)
    (hcy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) cy) (hcz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) cz)
    (hrd : ReadsBelow n₂ er) (hra : ReadsBelow n₂ a') (hn₀ : n₀ ≤ n₂)
    (hq : a'.eval G ρ = some (.ptr q)) (hy : ValR G ρ yv (some ⟨.flt f, er⟩)) (hm : MemEq m mL)
    (hva : VolAccAt L a (fcompRedex op ak lv rv ct tc fc fe ty q f₁ yv f₂) m) :
    EnterOK L a G ρ m mL true es (.load (⟨n₂⟩ : Temp tl) a' al (readKind Target.x86_64_linux es lv.ty)) n₀ (fcompSets n₂ a' al tl fo er cy cz)
      (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4) (fcompRedex op ak lv rv ct tc fc fe ty q f₁ yv f₂) := by
  subst hE
  have hacc := accessOf_styT hty.sl hty.nbl (fltConvR_noPtr hcy).1 hal fun _ _ => rfl
  refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hs.memEq hm
    obtain ⟨b, off, x, rfl, hacc', hl, hnc | hwr⟩ :=
      fcompound_load (L := L) (A := a) (r := rv) (fe := fe) (ty := ty) (f₁ := f₁) (f₂ := f₂) (yv := yv)
        hT rfl hty (fltConvR_noPtr hcy).1 hal (fun _ _ => rfl) hv hq hsC
    · exact .inr ⟨_, .refl, .fcompound hty hv hacc' hnc hl hcy hcz hrd hy.1 hq hra hn₀ .s₁ hmC⟩
    · exact .inl (Wrongs.of_redWrong hwr)
  · have hns : C.NodeInSlice L.target (L.enums a.unit) (.compoundAssign op ak lv rv ct tc fc fe) ty := by
      rw [hT]; exact ⟨hv, by rw [hacc]; rfl, .inr hty.slice⟩
    have hacc₀ := hacc
    rw [← hT] at hacc₀
    refine Wrongs.of_ub_or fun hu => ?_
    refine Wrongs.of_nored (inSlice2 rfl rfl hns) ?_
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) fun r' m' hr hnp => ?_
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
    | compound _ _ _ _ _ hk' => exact fcomp_not_int hty.slice hk'
    | fcompound _ hacc' _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq (readKind_loadAt hacc hl')
        (readKind_loadOk (hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₀ (resolve_of_loadV hl') (inSlice2 rfl rfl hns)) hu))⟩

theorem enter_fincDec {es : Array LeanCFrontend.Ast.EnumInfo} (hE : L.enums a.unit = es) {fe pre inc : Bool} {lv ak ct ty q fp n₀ a' al n₁ f mL}
    (hT : L.target = Target.x86_64_linux) (hv : lv.ty.quals.volatile = false)
    (hacc : C.accessOf Target.x86_64_linux es lv.ty = some (.flt f, al))
    (hk : C.arithFltOf Target.x86_64_linux ak = some f)
    (hs : C.FltIncDecInSlice Target.x86_64_linux ak lv.ty.ty ct.ty)
    (hra : ReadsBelow n₁ a') (hn₀ : n₀ ≤ n₁) (hq : a'.eval G ρ = some (.ptr q)) (hm : MemEq m mL)
    (hva : VolAccAt L a (.op (.incDec pre inc lv ak ct fe) ty [.loc q fp]) m) :
    EnterOK L a G ρ m mL true es (.load (⟨n₁⟩ : Temp (.flt f)) a' al (readKind Target.x86_64_linux es lv.ty)) n₀ (fincSets n₁ a' al f inc)
      (some (if pre then ⟨.flt f, .temp ⟨n₁ + 1⟩⟩ else ⟨.flt f, .temp ⟨n₁⟩⟩)) (n₁ + 2)
      (.op (.incDec pre inc lv ak ct fe) ty [.loc q fp]) := by
  subst hE
  refine ⟨fun ρ' mL' hst => ?_, fun hn => ?_⟩
  · obtain ⟨hsC, hmC⟩ := hst.memEq hm
    obtain ⟨b, off, x, rfl, hl⟩ := load_inv hq hsC
    exact .inr ⟨_, .refl, .fincDec hv hacc hk hs (loadAt_readKind hacc hl) hq hra hn₀ .s₁ hmC⟩
  · have hns : C.NodeInSlice L.target (L.enums a.unit) (.incDec pre inc lv ak ct fe) ty := by
      rw [hT]; exact ⟨hv, by rw [hacc]; rfl, .inr hs⟩
    have hacc₀ := hacc
    rw [← hT] at hacc₀
    refine Wrongs.of_ub_or fun hu => ?_
    refine Wrongs.of_nored (inSlice1 rfl hns) ?_
    refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) fun r' m' hr hnp => ?_
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | incDec _ _ _ _ hk' => cases ak <;> simp [C.arithIntOf, C.arithFltOf] at hk' hk
    | fincDec _ hacc' _ hl' =>
      rw [hT, hacc] at hacc'; cases hacc'
      exact instrStuck_memEq hm hn ⟨_, _, .load hq (readKind_loadAt hacc hl')
        (readKind_loadOk (hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₀ (resolve_of_loadV hl') (inSlice1 rfl hns)) hu))⟩

/-! ### At the head -/

/-- The typing of a node of the integer slice at the flag (`node'`). -/
theorem tr_nodeAt {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {nd ty ks} (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty ks))
    (hl : ∀ c l, Typed.lvalue Y (.mk nd ty c l) fl false vo am = false) (hc : ∀ c l, Typed.callee Y (.mk nd ty c l) = false)
    (hf : Typed.fltNode ty nd = false)
    (ha : ∀ c l, ¬ AggSrcT Y ⟨fl, vo, false, am, mem⟩ (.mk nd ty c l) := by intro _ _; simp [AggSrcT]) :
    Typed.node' Y ty nd fl false vo am = true := by
  obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op h
  rcases hst with h | h | h | h | ⟨⟨⟩, -⟩
  · cases fl <;> simpa [Typed.expr, hf] using h
  · rw [hl] at h; cases h
  · rw [hc] at h; cases h
  · exact (ha c l h).elim

/-- A type of a lowered integer type is no floating type of the floats
slice. -/
theorem flt?_none_of_int {es : Array EnumInfo} {T : Target} {fl : Bool} {q : QualType} {w : Bits} {s : Bool}
    (h : styOf? es T q.ty fl = some (.int w s)) : Slice.QualType.flt? q = none := by
  cases hf : Slice.QualType.flt? q with
  | none => rfl
  | some k => rw [flt?_ty hf] at h; cases fl <;> simp [styOf?] at h

/-- `Typed`'s conversion kinds of a floating compound assignment
(`nodeF`): the usual arithmetic conversions to the computation type,
back as if by assignment. -/
theorem fcomp_kinds {am mem : Bool} {vo : Bool} {Y : Typed.Ctx} {op ak lv rv ct tc fc fe ty c l} {fk : FloatKind}
    (h : SrcTAt Y ⟨true, vo, false, am, mem⟩ (.mk (.compoundAssign op ak lv rv ct tc fc fe) ty c l)) (hct : ct.ty = .float fk) :
    tc = .usualArith ∧ fc = .assign := by
  obtain ⟨t, qs, w⟩ := ct
  change t = _ at hct; subst hct
  rcases h with h | h | h | h
  · cases hf : Slice.QualType.flt? ⟨.float fk, qs, w⟩ with
    | some k =>
      simp only [Typed.expr, Typed.fltNode, hf, Option.isSome_some, ite_true, Typed.nodeF, Bool.and_eq_true] at h
      exact ⟨by cases tc <;> first | rfl | exact absurd h.1.2 (by decide),
        by cases fc <;> first | rfl | exact absurd h.2 (by decide)⟩
    | none =>
      cases vo <;> simp [Typed.expr, Typed.fltNode, hf, Typed.node', Typed.qIsIntTy, Slice.QualType.slice?,
        Slice.CType.slice?, Slice.QualType.sliceV?, Slice.CType.sliceV?] at h
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h

variable {X : ECtx} {Y : Typed.Ctx} in
/-- **A combined head's load**: the head's own code starts with the
load, and each step of it gives C going wrong or the stage beginning
(after C catches up on the operands); no step makes C go wrong. -/
theorem own_enter {am mem : Bool} {fl : Bool} {vo : Bool} {h : C.RExpr} {n₀ c₀ r₀ n₀' mL} (hAt : AtomR X G L a) (hE : X.P.enums = Y.P.enums)
    (hT : L.target = Target.x86_64_linux) (hg : GR L a h) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ h) (ho : OwnAt X G ρ m fl h n₀ c₀ r₀ n₀')
    (hcomb : CombinedHead h) (hm : MemEq m mL) (hw : C.MInv m) (hva : VolAccAt L a h m) :
    ∃ i rest, c₀ = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false ∧
      i.isAtomic = false ∧ (∀ ρ' mL', InstrStep G ρ i mL ρ' mL' → Ent L a h m (fun h' => MidHAt G ρ m X.P.enums fl h' n₀ ρ' mL' rest r₀ n₀')) ∧
      ((¬ ∃ ρ' mL', InstrStep G ρ i mL ρ' mL') → Wrongs L a h m) := by
  have hXT : X.T = Target.x86_64_linux := hAt.T
  cases ho with
  | @compound _ _ _ _ _ _ tc fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hr h₁ h₂ hal hk har =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have hcr := MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, -, ⟨-, ⟨kl, hkl⟩, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
    rotate_left
    · unfold C.FltCompoundInSlice at hflt
      obtain ⟨-, ⟨_, _, -, -, hf⟩, -⟩ := hflt
      cases hk <;> simp [C.arithFltOf] at hf
    have hty := tr_nodeAt ht (fun _ _ => rfl) (fun _ _ => rfl) (by simp [Typed.fltNode, flt?_none_of_int h₂])
    simp only [Typed.node', Bool.and_eq_true, Bool.not_eq_true'] at hty
    replace hty := hty.1
    replace h₁ := styOf?_unflag h₁ (fun _ h => by cases h)
    replace h₂ := styOf?_unflag h₂ (fun _ h => by cases h)
    rw [hAt.enums] at hkl
    replace hkl := int_of_intKindIn_sty hkl h₁
    have hconv : Typed.compoundConv tc fc = true := hty.2.1
    have hnbl : kl ≠ .bool := ne_bool_of_hl hty.1.1.1.1.1.1.2 hty.2.2 (by rw [← hE]; exact hkl)
    have hnbc : kc ≠ .bool := ne_bool_arithAt hty.1.1.1.1.1.1.1.1 hkc
    rw [hXT] at h₁ h₂ hal
    have hct : CompTy Target.x86_64_linux X.P.enums _ _ _ _ _ _ _ _ _ kl kc :=
      ⟨hkl, hkc, (styOf?_of_hl hkl).symm.trans h₁, by rw [← hkc]; exact h₂, hk, hnbl, hnbc, hconv⟩
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op2L hcl hcr fun q fx y fy hq hy hs₀ =>
        (enter_compound hAt.enums hT hct hv hal har (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hns hq hy hm
          (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op2L (P := fun _ => False) hcl hcr fun q fx y fy hq hy hs₀ => .inl
        ((enter_compound (fl := fl) hAt.enums hT hct hv hal har (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hns hq hy hm
          (hva.star hs₀)).2
          hn)).wrongs
  | incDec hl h₁ h₂ hal hk =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, -, ⟨-, ⟨kl, hkl⟩, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
    rotate_left
    · unfold C.FltIncDecInSlice at hflt
      obtain ⟨_, _, -, -, -, hf⟩ := hflt
      cases hk <;> simp [C.arithFltOf] at hf
    have hty := tr_nodeAt ht (fun _ _ => rfl) (fun _ _ => rfl)
      (by simp [Typed.fltNode, Typed.isFlt, Typed.fltOf, flt?_none_of_int h₁])
    simp only [Typed.node', Bool.and_eq_true, Bool.not_eq_true'] at hty
    replace hty := hty.1
    replace h₁ := styOf?_unflag h₁ (fun _ h => by cases h)
    replace h₂ := styOf?_unflag h₂ (fun _ h => by cases h)
    rw [hAt.enums] at hkl
    replace hkl := int_of_intKindIn_sty hkl h₁
    have hnbl : kl ≠ .bool := ne_bool_of_hl hty.1.1.1.2 hty.2.2 (by rw [← hE]; exact hkl)
    have hnbc : kc ≠ .bool := ne_bool_arithAt hty.1.1.1.1.1 hkc
    rw [hXT] at h₁ h₂ hal
    have hit : IncTy Target.x86_64_linux X.P.enums _ _ _ _ _ _ _ kl kc :=
      ⟨hkl, hkc, (styOf?_of_hl hkl).symm.trans h₁, by rw [← hkc]; exact h₂, hk, hnbl, hnbc⟩
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op1L hcl fun q fp hq hs₀ => (enter_incDec (fl := fl) hAt.enums hT hit hv hal bl.2.2 bl.1 hq hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op1L (P := fun _ => False) hcl fun q fp hq hs₀ => .inl
        ((enter_incDec (fl := fl) hAt.enums hT hit hv hal bl.2.2 bl.1 hq hm (hva.star hs₀)).2 hn)).wrongs
  | @ptrCompound _ _ _ _ _ _ _ _ _ _ _ vi _ _ _ _ _ hl hr hal hx hvi =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have hcr := MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, hsome⟩ := hns
    have hty := tr_nodeAt ht (fun _ _ => rfl) (fun _ _ => rfl) rfl
    simp only [Typed.node', Bool.and_eq_true] at hty
    replace hty := hty.1
    obtain ⟨⟨⟨⟨⟨-, hptr⟩, -⟩, -⟩, -⟩, hsz⟩ := hty
    have hsz : 0 < _ := of_decide_eq_true hsz
    obtain ⟨τ, hτ, hnf⟩ := isPtr_invAt hptr
    rw [← hE] at hτ
    rw [hXT] at hal
    rw [hT, hAt.enums] at hsome
    obtain ⟨c, hacc, hcr⟩ := access_chunkR rfl (styOf?_sliceAt hτ) hal hsome
    rw [hcr.eq (by simp [sty]) (access_notFnAt hτ (isFnPtr_ptr_obj hnf) hacc)] at hacc
    obtain ⟨w, sg, ek, rfl⟩ : ∃ w sg ek, vi = (⟨.int w sg, ek⟩ : AExpr) := by cases hx <;> exact ⟨_, _, _, rfl⟩
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op2L hcl hcr fun q fx y fy hq hy hs₀ =>
        (enter_ptrCompound hAt.enums hT hv hacc hx hsz hw (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1)
          ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hy hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op2L (P := fun _ => False) hcl hcr fun q fx y fy hq hy hs₀ => .inl
        ((enter_ptrCompound (fl := fl) hAt.enums hT hv hacc hx hsz hw (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1)
          ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hy hm (hva.star hs₀)).2 hn)).wrongs
  | ptrIncDec hl hal =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, hsome⟩ := hns
    have hty := tr_nodeAt ht (fun _ _ => rfl) (fun _ _ => rfl) rfl
    simp only [Typed.node', Bool.and_eq_true] at hty
    replace hty := hty.1
    obtain ⟨⟨-, hptr⟩, -⟩ := hty
    obtain ⟨τ, hτ, hnf⟩ := isPtr_invAt hptr
    rw [← hE] at hτ
    rw [hXT] at hal
    rw [hT, hAt.enums] at hsome
    obtain ⟨c, hacc, hcr⟩ := access_chunkR rfl (styOf?_sliceAt hτ) hal hsome
    rw [hcr.eq (by simp [sty]) (access_notFnAt hτ (isFnPtr_ptr_obj hnf) hacc)] at hacc
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op1L hcl fun q fp hq hs₀ =>
        (enter_ptrIncDec hAt.enums hT hv hacc bl.2.2 bl.1 ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op1L (P := fun _ => False) hcl fun q fp hq hs₀ => .inl
        ((enter_ptrIncDec (fl := fl) hAt.enums hT hv hacc bl.2.2 bl.1 ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hm (hva.star hs₀)).2 hn)).wrongs
  | fcompound hl hr h₁ h₂ hnb hal hk ho hy hz =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have hcr := MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨fk, hfk, -⟩ := styOf_flt_inv h₂
    obtain ⟨hv, -, ⟨-, -, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
    · rw [hfk] at hkc; cases hkc
    obtain ⟨⟨c, l, hsrc⟩, -⟩ := tr_op ht
    obtain ⟨htc, hfc⟩ := fcomp_kinds hsrc hfk
    rw [hXT] at h₁ h₂ hal hk
    rw [hT] at hflt
    have hty : FCompTy Target.x86_64_linux X.P.enums _ _ _ _ _ _ _ _ _ := ⟨h₁, h₂, hnb, hk, ho, htc, hfc, hAt.enums ▸ hflt⟩
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op2L hcl hcr fun q fx y fy hq hy' hs₀ =>
        (enter_fcompound hAt.enums hT hty hv hal hy hz (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hq hy'
          hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op2L (P := fun _ => False) hcl hcr fun q fx y fy hq hy' hs₀ => .inl
        ((enter_fcompound hAt.enums hT hty hv hal hy hz (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hq hy'
          hm (hva.star hs₀)).2 hn)).wrongs
  | fincDec hl h₁ h₂ hal hk =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨fk, hfk, -⟩ := styOf_flt_inv h₁
    obtain ⟨hv, -, ⟨-, ⟨kl, hkl⟩, -⟩ | hflt⟩ := id hns
    · rw [hfk] at hkl; cases hkl
    rw [hXT] at h₁ hal hk
    rw [hT] at hflt
    have hacc := accessOf_styT h₁ (by rw [hfk]; exact fun h => by cases h) (fun h => by cases h) hal
      (fun _ h => nomatch hfk.symm.trans h)
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op1L hcl fun q fp hq hs₀ => (enter_fincDec hAt.enums hT hv hacc hk hflt bl.2.2 bl.1 hq hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op1L (P := fun _ => False) hcl fun q fp hq hs₀ => .inl
        ((enter_fincDec hAt.enums hT hv hacc hk hflt bl.2.2 bl.1 hq hm (hva.star hs₀)).2 hn)).wrongs
  | cond hc => cases hc <;> exact hcomb.elim
  | ptrConv hc => cases hc <;> exact hcomb.elim
  | ovf hc => cases hc <;> exact hcomb.elim
  | copy hc => cases hc <;> exact hcomb.elim
  | va hc => cases hc <;> exact hcomb.elim
  -- The bit-field accesses have no typing at `bf := false` (BF-4b-iii's).
  | bfcompound | bfincDec => exact (not_tr_bfKid ht).elim
  | _ => exact hcomb.elim

end

/-- **`MidEnterAt`**, at either flag: a combined head's load leads to the
mid-stage `MidMAt`, C having caught up on the operands (its steps before
the redex) but not taken the combined redex, or C silently goes wrong. -/
theorem midEnter_holds (fl : Bool) : MidEnterAt fl := by
  intro vo am mem ps us _ hS E log i S K a' stk' m' e c k a stk m l t' P X n code₀ r n' tail Kx h n₀ c₀ r₀ n₀' tail₀
    hx hinv hnc hns hmr hcode hf hK hrs hc hlo ho hcomb hgh hth hmc hst
  have hAt := hx.act.atomR hS.lower
  rw [← hx.ctx] at hAt
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hx.ctx]; rfl
  obtain ⟨i₀, rest, rfl, hic, hiv, hiva, hiat, hstep, hstuck⟩ := own_enter hAt hE hS.units.target hgh hth ho hcomb hx.mem hinv.sinv.1.1
    (((hinv.volAcc hS.novol).star hrs).ctx hK)
  rw [hc] at hcode
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
  have hlt : meas .skip K < i := by have := hx.meas; simp only [meas, stSize] at *; omega
  cases hst with
  | instr hs =>
    rcases hstep _ _ hs with hw | ⟨h', hrs', hH⟩
    · exact .inl (.inl ((hw.ctx hK).pre hrs).bad)
    rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) (hrs.trans (hrs'.ctx hK)) with
      hstar | hbad
    rotate_left
    · exact .inl (.inl hbad)
    refine .inl (.inr ⟨meas .skip K, _, .inr ⟨hstar, hlt⟩, .inl ?_⟩)
    refine .expr (hx.stepAct (Lc.Step.instr (E := E) (log := log) (stk := stk') hs)) hx.ctx hx.vars (.inr (.inl ⟨n, rest ++ tail₀, r, n', tail,
      ⟨Kx, h', a'.temps, n₀, rest, r₀, n₀', tail₀, hK, rfl, rfl, hH, hmc⟩, ?_, hf⟩)) (Nat.le_refl _) hx.stk hx.dst hx.retRes
    simp [cfg, flatS, hK₁]
  | instrUB _ _ hn => exact .inl (.inl (((hstuck hn).ctx hK).pre hrs).bad)
  | vaArgPlacedUB hv => rw [hiva] at hv; cases hv
  | call hc' => cases hc' <;> simp [Cfg.isCall] at hic
  | callUB hc' => rw [hic] at hc'; cases hc'
  | vol hs => have h' := hs.isVol; rw [hiv] at h'; cases h'
  | atomVol hs => have h' := hs.isAtomic; rw [hiat] at h'; cases h'
  | volUB hv => rw [hiv] at hv; cases hv

/-- **The expression-step theorem** for the expression match, with every
part proved (`stepPartsAt`, `midStep_holds`, `midEnter_holds`), at
either flag. -/
theorem exprMatch_step_all {fl : Bool} {am vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m))
    (hnc : NotCall S) (hlr : LcRes (.stmt S K a' stk' m')) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step (midStep_holds fl) (midEnter_holds fl) hS hms hinv hnc hlr hst

end VerifiedCC.Proof.Lower
