/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VaArgFacts
import VerifiedCC.Proof.Lower.ExprOverflow

/-!
# The own code of `va_start`, `va_end`, `va_copy` and `va_arg`

`StepPartsAt.va`, at either flag, as `va_headsAt`. The operand's code
has run (`VaHeadAt.start`, `VaHeadAt.end_`): C catches up on the operand
(`MRAt.catchUp`), to the pointer the lowered `vaStart` or `vaEnd` goes
through. The lowered step is C's `Red.vaStart` or `Red.vaEnd`: the same
`Mem.Resolve`, block and `WritableBytes` premises (and, for `va_end`, the
same started list), the same result memory, and for `va_start` the same
variadic frame, the lowered context's being the C activation's
(`AtomR.va`, from `ActRAt.va`). The IR is x86-64 only, so the target
condition of the C rules holds (`NodeEnv.T`). If the lowered instruction
has no step, neither has C's redex once its operand has caught up to a
pointer, and that redex is in the C semantics' coverage (`RedInSlice`:
the target's `va_list` is System V's): C goes wrong. The lowered
`vaStart` is also undefined on a volatile byte of the structure
(`IR.NoVolHit`, as a store), where C's redex is undefined
(`RedUB.volVa`, by `OrdAccess.va` and `NodeEnv.volAcc`). No `pendLift` alternative of
`Red` applies, the redex having no pending operand.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {bf : Bool}

/-- The target has System V's `va_list`, so the varargs builtins' redexes
are in the C semantics' coverage (`RedInSlice`). -/
theorem vaList_sysv (h : L.target = Target.x86_64_linux) : L.target.vaList = .sysvX86_64 := by
  rw [h]; rfl

/-- **The start of `va_start`**: C catches up on the operand, then the
lowered `vaStart` is `Red.vaStart`. -/
theorem va_startHead {am mem : Bool} {fl vo : Bool} {nm : String} {fe : Bool} {e : Ast.Expr} {ty : QualType} {k : C.RExpr}
    {n n₁ : Nat} {p : Expr .ptr} (henv : NodeEnv X G L a (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a bf (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) bf)
    (h : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) n (.instr (.vaStart p)) [] none n₁ := by
  have hA := henv.atom
  have hcu := MRAt.catchUp (m := m) hA hE h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hvl := vaList_sysv henv.T
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (fun _ hr => by cases hr) hb.1 fun hst => ?_
  · cases hi with
    | vaStart hva hp hR hbk hw _ =>
      refine CUm.op1 hcu fun v fp hv => ?_
      obtain rfl := Option.some.inj (hv.1.symm.trans hp)
      exact CUm.red (.vaStart (hA.va.symm.trans hva) hR hbk hw hvl) (.inl rfl)
  · rcases hcu with ⟨v, fp, hs, hv⟩ | hw
    · -- An undefined redex (a volatile structure, `RedUB.volVa`) goes wrong;
      -- otherwise the store hits no volatile byte (`OrdAccess.va`).
      by_cases hu : C.RedUB ⟨L, a⟩ (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [.val v fp]) m
      · exact ⟨fun x => x, _, m, IsCtx.id, hs.ctx (isCtx_one _ _), .inl (.inr hu)⟩
      refine ⟨fun x => x, _, m, IsCtx.id, hs.ctx (isCtx_one _ _), .inl (.inl ⟨inSlice1 rfl hvl, ?_⟩)⟩
      rintro ⟨r', m', hred⟩
      cases hred with
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | vaStart hva hR hbk hw _ =>
        exact hst ⟨_, _, .vaStart (hA.va.trans hva) hv.1 hR hbk hw
          ((henv.star (hs.ctx (isCtx_one _ _))).volAcc.here (.va rfl hR (inSlice1 rfl hvl)) hu)⟩
      | builtin h' => simp [C.bitBuiltin] at h'
      | fltBuiltin hf _ => simp [C.fltBuiltinOp] at hf
    · exact hw.ctx (isCtx_one _ _)

/-- **The start of `va_end`**: C catches up on the operand, then the
lowered `vaEnd` is `Red.vaEnd`. -/
theorem va_endHead {am mem : Bool} {fl vo : Bool} {nm : String} {fe : Bool} {e : Ast.Expr} {ty : QualType} {k : C.RExpr}
    {n n₁ : Nat} {p : Expr .ptr} (henv : NodeEnv X G L a (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a bf (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) bf)
    (h : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) n (.instr (.vaEnd p)) [] none n₁ := by
  have hA := henv.atom
  have hcu := MRAt.catchUp (m := m) hA hE h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hvl := vaList_sysv henv.T
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (fun _ hr => by cases hr) hb.1 fun hst => ?_
  · cases hi with
    | vaEnd hp hR hbk hw hl =>
      refine CUm.op1 hcu fun v fp hv => ?_
      obtain rfl := Option.some.inj (hv.1.symm.trans hp)
      exact CUm.red (.vaEnd hR hbk hw hl hvl) (.inl rfl)
  · rcases hcu with ⟨v, fp, hs, hv⟩ | hw
    · refine ⟨fun x => x, _, m, IsCtx.id, hs.ctx (isCtx_one _ _), .inl (.inl ⟨inSlice1 rfl hvl, ?_⟩)⟩
      rintro ⟨r', m', hred⟩
      cases hred with
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | vaEnd hR hbk hw hl _ => exact hst ⟨_, _, .vaEnd hv.1 hR hbk hw hl⟩
      | builtin h' => simp [C.bitBuiltin] at h'
      | fltBuiltin hf _ => simp [C.fltBuiltinOp] at hf
    · exact hw.ctx (isCtx_one _ _)

/-! ### `va_copy` -/

theorem valsOf_two {ks : List C.RExpr} {w₁ w₂ : C.Val} {fps : List C.Footprint}
    (h : C.valsOf ks = some ([w₁, w₂], fps)) : ∃ g₁ g₂, ks = [.val w₁ g₁, .val w₂ g₂] := by
  obtain ⟨h1, h2⟩ := valsOf_eq h
  match fps, h2 with
  | [g₁, g₂], _ => exact ⟨g₁, g₂, by simpa using h1⟩

/-- **The `vaCopy` of `va_copy`** on its operands' values: the lowered
step is `Red.vaCopy`, on the same resolutions, blocks and
`WritableBytes`, to the same memory. Operands whose accesses conflict (a
check the IR, with no footprints, does not make) make C go wrong; so
does a `vaCopy` with no step, but where a structure has a volatile byte,
where C's redex is undefined (`RedUB.volVa`, by `OrdAccess.vaCopy`). -/
theorem va_copyVals {fl : Bool} {nm : String} {fe : Bool} {d s : Ast.Expr} {ty : QualType} {pd ps : Expr .ptr}
    {qd qs : C.Ptr} {g₁ g₂ : C.Footprint} {n n₁ : Nat} (hd : pd.eval G ρ = some (.ptr qd))
    (hs : ps.eval G ρ = some (.ptr qs)) (hn : n ≤ n₁) (hvl : L.target.vaList = .sysvX86_64)
    (hva : VolAccAt L a (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂]) m) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂])
      n (.instr (.vaCopy pd ps)) [] none n₁ := by
  have hin : C.RedInSlice L.target (L.enums a.unit) (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂]) :=
    ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl,
      hvl⟩
  refine HeadOKAt.instr rfl (fun ρ' m' h => ?_) (fun _ hr => by cases hr) hn fun h => ?_
  · cases h with
    | vaCopy hd' hs' hRs hbs hRd hbd hwr _ _ =>
      rw [hd] at hd'; cases hd'
      rw [hs] at hs'; cases hs'
      by_cases hnc : C.NoConflict [g₁, g₂]
      · exact CUm.red (.vaCopy hnc hRs hbs hRd hbd hwr hvl) (.inl rfl)
      · refine CUm.wrong hin ?_
        rintro ⟨r', m'', hr⟩
        cases hr with
        | vaCopy hnc' => exact hnc hnc'
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | vmStride hv => simp [C.vmStride] at hv
  · by_cases hu : C.RedUB ⟨L, a⟩ (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty [.val (.ptr qd) g₁, .val (.ptr qs) g₂]) m
    · exact Wrongs.of_ub hu
    refine Wrongs.of_nored hin ?_
    rintro ⟨r', m'', hr⟩
    cases hr with
    | vaCopy _ hRs hbs hRd hbd hwr _ =>
      exact h ⟨_, _, .vaCopy hd hs hRs hbs hRd hbd hwr (hva.here (.vaCopy rfl (.inr rfl) hRs hin) hu)
        (hva.here (.vaCopy rfl (.inl rfl) hRd hin) hu)⟩
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vmStride hv => simp [C.vmStride] at hv

/-- **The start of `va_copy`**: C catches up on the operands, then the
`vaCopy`. Operands that are not both pointers have no `Red.vaCopy`: C
goes wrong. -/
theorem va_copyHead {am mem : Bool} {fl : Bool} {vo : Bool} {nm : String} {fe : Bool} {d s : Ast.Expr} {ty : QualType}
    {ks : List C.RExpr} {n n₁ : Nat} {pd ps : Expr .ptr}
    (henv : NodeEnv X G L a (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a bf (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks) bf)
    (hargs : MArgsAt X G ρ m fl ks n [] [⟨.ptr, pd⟩, ⟨.ptr, ps⟩] n₁) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks) n (.instr (.vaCopy pd ps)) [] none n₁ := by
  have hA := henv.atom
  have hvl := vaList_sysv henv.T
  obtain ⟨hn₁, -, -⟩ := MArgsAt.bounds hargs
  rcases MArgsAt.catchUp hA hE hargs rfl (fun k hk => gr_kid hg hk) (fun k hk => tr_kid ht hk)
    (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty [] with hw | ⟨ks', ws, fps, hst, hvo, hpw, -⟩
  · simp only [List.nil_append] at hw
    exact ⟨fun _ _ _ _ => .inl hw, fun _ => hw⟩
  · simp only [List.nil_append] at hst
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ : ∃ w₁ w₂, ws = [w₁, w₂] ∧ ValR G ρ w₁ (some ⟨_, pd⟩) ∧
        ValR G ρ w₂ (some ⟨_, ps⟩) := by
      cases hpw with
      | cons h₁ hp => cases hp with
        | cons h₂ hp => cases hp; exact ⟨_, _, rfl, h₁, h₂⟩
    obtain ⟨g₁, g₂, rfl⟩ := valsOf_two hvo
    by_cases hptr : ∃ qd qs, w₁ = .ptr qd ∧ w₂ = .ptr qs
    · obtain ⟨qd, qs, rfl, rfl⟩ := hptr
      obtain ⟨hS, hW⟩ := va_copyVals (L := L) (a := a) (X := X) (m := m) (d := d) (s := s) (ty := ty) (fl := fl)
        (g₁ := g₁) (g₂ := g₂) (nm := nm) (fe := fe) h₁.1 h₂.1 hn₁ hvl (henv.star hst).volAcc
      exact ⟨fun ρ' m' s' h => (hS ρ' m' s' h).pre hst, fun h => (hW h).pre hst⟩
    · have hw : Wrongs L a (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty [.val w₁ g₁, .val w₂ g₂]) m := by
        refine Wrongs.of_nored ⟨fun k hk => ?_, hvl⟩ ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl
        · rintro ⟨r', m'', hr⟩
          cases hr with
          | vaCopy => exact hptr ⟨_, _, rfl, rfl⟩
          | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
          | vmStride hv => simp [C.vmStride] at hv
      have := hw.pre hst
      exact ⟨fun _ _ _ _ => .inl this, fun _ => this⟩

/-! ### `va_arg` -/

/-- A head of one instruction whose stuckness may be at a placement
(`InstrStuck`, `Lc.Step.vaArgPlacedUB`). -/
theorem HeadOKAt.instrS {fl : Bool} {k : C.RExpr} {n n' : Nat} {i : Instr} {r : Option AExpr}
    (hs : ∀ ρ' m', InstrStep G ρ i m ρ' m' → CUm L a G ρ' k m m' r) (hr : RB n' r) (hn : n ≤ n')
    (hw : InstrStuck G ρ i m → Wrongs L a k m) :
    HeadOKAt L a X G ρ m fl k n (.instr i) [] r n' := by
  refine ⟨fun ρ' m' s' h => ?_, fun h => hw h.2⟩
  cases h with
  | instr h => simpa [flatS] using AdvAt.of_cum (fl := fl) (hs _ _ h) hr hn

/-- A load through a pointer to a block reads that block. -/
theorem load_blk {M M' : C.Mem} {c : C.Chunk} {al : Nat} {bo oo b off : Nat} {v : C.Val}
    (h : M.Load c al (.blk bo oo .whole) b off M' v) : b = bo ∧ ∃ blk, M.blocks bo = some blk := by
  cases h with
  | mk hres hb _ => obtain rfl := resolve_norm_blk hres; exact ⟨rfl, _, hb⟩

/-- `va_arg`'s operand, at a step, is a pointer. -/
theorem vaArg_red_ptr {X' : C.Ctx} {ap : Ast.Expr} {ty : QualType} {v : C.Val} {fp} {M r' M'}
    (h : C.Red X' (.op (.vaArg ap) ty [.val v fp]) M r' M') : ∃ q, v = .ptr q := by
  cases h with
  | vaArgReg => exact ⟨_, rfl⟩
  | vaArgOvf => exact ⟨_, rfl⟩
  | vaArgSse => exact ⟨_, rfl⟩
  | vaArgSseOvf => exact ⟨_, rfl⟩
  | @pendLift _ _ _ i _ _ _ _ hk => rcases i with _ | _ <;> cases hk

/-- A step of `va_arg` resolves the structure. -/
theorem vaArg_red_resolve {X' : C.Ctx} {ap : Ast.Expr} {ty : QualType} {q : C.Ptr} {fp} {M r' M'}
    (h : C.Red X' (.op (.vaArg ap) ty [.val (.ptr q) fp]) M r' M') :
    ∃ b off, M.Resolve (M.norm q) C.vaListSize 8 b off := by
  cases h with
  | vaArgReg _ _ hg => cases hg with | mk h => exact ⟨_, _, h⟩
  | vaArgOvf _ _ hg => cases hg with | mk h => exact ⟨_, _, h⟩
  | vaArgSse _ _ hg => cases hg with | mk h => exact ⟨_, _, h⟩
  | vaArgSseOvf _ _ hg => cases hg with | mk h => exact ⟨_, _, h⟩
  | @pendLift _ _ _ i _ _ _ _ hk => rcases i with _ | _ <;> cases hk

/-- **C's `va_arg` step is the lowered one's** where the structure and
the argument read hit no volatile byte. -/
theorem vaArg_instr {fl : Bool} {ap : Ast.Expr} {ty : QualType} {q : C.Ptr} {fp} {M : C.Mem} {r' M'} {t : Sty}
    {x : Nat} {p : Expr .ptr} (hT : L.target = Target.x86_64_linux) (hs : styOf? (L.enums a.unit) L.target ty.ty fl = some t)
    (hok : vaArgTyOk (C.vaTy (L.enums a.unit) ty.ty) = true)
    (hred : C.Red ⟨L, a⟩ (.op (.vaArg ap) ty [.val (.ptr q) fp]) M r' M') (hp : p.eval G ρ = some (.ptr q))
    (hS : ∀ b off, M.Resolve (M.norm q) C.vaListSize 8 b off → NoVolHit M b off C.vaListSize)
    (hA : ∀ c bq oq m₂, C.VaArgLoad ⟨L, a⟩ M q ty c bq oq m₂ → NoVolHit m₂ bq oq c.size) :
    ∃ ρ' M'', InstrStep G ρ (.vaArg (⟨x⟩ : Temp t) p (isFnPtr ty.ty)) M ρ' M'' := by
  obtain ⟨hc, hcl⟩ := vaTy_facts (es := L.enums a.unit) hT hs hok
  cases hred with
  | vaArgReg h1 h2 h3 h4 h5 h6 _ h8 h9 _ _ =>
    have hl := C.VaArgLoad.reg (X := ⟨L, a⟩) h1 h2 h3 h4 h5 h6
    rcases hcl with ⟨hf, hw, -, -⟩ | ⟨-, hw, -, -⟩
    · rw [hw] at h1; cases h1
      rw [hc] at h2; cases h2
      exact ⟨_, _, .vaArgReg hf hp h3 (by simpa using h4) h5 h6 (hA _ _ _ _ hl) h8 h9 (hS _ _ (by cases h3 with | mk h => exact h))⟩
    · rw [hw] at h1; cases h1
  | vaArgOvf h1 h2 h3 h4 h5 h6 h7 h8 h9 _ h11 h12 _ _ h15 =>
    have hl := C.VaArgLoad.ovf (X := ⟨L, a⟩) h1 h2 h3 h4 h5 h6 h7 h8 h9
    rcases hcl with ⟨hf, hw, -, -⟩ | ⟨-, hw, -, -⟩
    · rw [hw] at h1; cases h1
      rw [hc] at h2; cases h2
      subst h8
      exact ⟨_, _, .vaArgOvf hf hp h3 (by simpa using h4) h5 h9 (hA _ _ _ _ hl) h11 h12 (hS _ _ (by cases h3 with | mk h => exact h)) h15⟩
    · rw [hw] at h1; cases h1
  | vaArgSse h1 h2 h3 h4 h5 h6 _ h8 h9 _ =>
    have hl := C.VaArgLoad.sse (X := ⟨L, a⟩) h1 h2 h3 h4 h5 h6
    rcases hcl with ⟨-, -, -, hw⟩ | ⟨hf, -, -, -⟩
    · exact absurd h1 hw
    · rw [hc] at h2; cases h2
      exact ⟨_, _, .vaArgSse hf hp h3 h4 h5 h6 (hA _ _ _ _ hl) h8 h9 (hS _ _ (by cases h3 with | mk h => exact h))⟩
  | vaArgSseOvf h1 h2 h3 h4 h5 h6 _ h8 h9 _ h11 =>
    have hl := C.VaArgLoad.sseOvf (X := ⟨L, a⟩) h1 h2 h3 h4 h5 h6
    rcases hcl with ⟨-, -, -, hw⟩ | ⟨hf, -, -, -⟩
    · exact absurd h1 hw
    · rw [hc] at h2; cases h2
      exact ⟨_, _, .vaArgSseOvf hf hp h3 h4 h5 h6 (hA _ _ _ _ hl) h8 h9 (hS _ _ (by cases h3 with | mk h => exact h)) h11⟩
  | @pendLift _ _ _ i _ _ _ _ hk => rcases i with _ | _ <;> cases hk

/-- The read's checks hold, and C steps, or they fail, and the redex is
undefined (`RedUB.vaArgBad`, at the reads' own placement). -/
theorem vaArg_goodOrBad {ap : Ast.Expr} {ty : QualType} {q : C.Ptr} {fp} {m' : C.Mem} {r : Option AExpr} {Ck : Prop}
    (hin : C.RedInSlice L.target (L.enums a.unit) (.op (.vaArg ap) ty [.val (.ptr q) fp]))
    (hrd : C.VaArgRead ⟨L, a⟩ m q ty Ck) (hgood : Ck → CUm L a G ρ (.op (.vaArg ap) ty [.val (.ptr q) fp]) m m' r) :
    CUm L a G ρ (.op (.vaArg ap) ty [.val (.ptr q) fp]) m m' r := by
  by_cases hck : Ck
  · exact hgood hck
  · exact .inr (Wrongs.of_ub (.vaArgBad .refl hrd hck hin))

/-- **The start of `va_arg`**, once the operand's typing is known: C
catches up on the operand, then the lowered `vaArg` is C's step where
the reads' checks hold (the slot's record, `VaArgOK`, `VaShape`, or an
environment's area), and C's redex is undefined where they fail
(`RedUB.vaArgBad`). If the lowered instruction has no step, at the
memory or at a placement ahead (`InstrStuck`), C's redex has none or is
undefined: a volatile structure (`RedUB.volVa`, by `OrdAccess.vaArg`), a
volatile argument (`RedUB.volVaArg`), or no step at the placement
(`RedUB.placed`). -/
theorem va_argCore {am mem : Bool} {fl vo : Bool} {ap : Ast.Expr} {ty : QualType} {k : C.RExpr} {n n₁ : Nat} {p : Expr .ptr} {t : Sty}
    (henv : NodeEnv X G L a (.op (.vaArg ap) ty [k]) m) (hE : X.P.enums = Y.P.enums) (hgk : GRAt L a bf k) (htk : TRAt Y ⟨fl, vo, false, am, mem⟩ k bf)
    (hs : styOf? X.P.enums X.T ty.ty fl = some t) (hok : vaArgTyOk (C.vaTy X.P.enums ty.ty) = true)
    (h : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁) :
    HeadOKAt L a X G ρ m fl (.op (.vaArg ap) ty [k]) n (.instr (.vaArg (⟨n₁⟩ : Temp t) p (isFnPtr ty.ty))) []
      (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hA := henv.atom
  have hT := henv.T
  rw [hA.T.trans hT.symm, ← henv.enums] at hs
  rw [← henv.enums] at hok
  have hcu := MRAt.catchUp (m := m) hA hE h rfl hgk htk
  have hb := MRAt.bounds h
  have hvl := vaList_sysv hT
  obtain ⟨hc, hcl⟩ := vaTy_facts (es := L.enums a.unit) hT hs hok
  have hin : ∀ v fp, C.RedInSlice L.target (L.enums a.unit) (.op (.vaArg ap) ty [.val v fp]) := fun _ _ =>
    inSlice1 rfl ⟨hvl, by rcases hcl with ⟨-, -, h, -⟩ | ⟨-, -, h, hv⟩ <;> (try rw [hT] at h) <;> simp [h, *], by simp [hc]⟩
  have hrp : ReadsBelow n₁ p := hb.2.2 _ rfl
  refine HeadOKAt.instrS (fun ρ' m' hi => ?_) (rb_temp (Nat.lt_succ_self _)) (Nat.le_succ_of_le hb.1) fun hst => ?_
  · -- The lowered step: C's, or C's redex is undefined.
    cases hi with
    | @vaArgReg _ _ _ _ _ q b off m₁ gp ovf reg q' bq oq m₂ v blk hf hp hg hgp hadd hl _ hbk hw _ =>
      have hag : AgreeBelow n₁ ρ (ρ.set ⟨t, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
      refine CUm.op1 (hcu.agree hb.2.2 hag) fun v₀ fp hv₀ => ?_
      have h₁ := hv₀.1
      rw [← eval_agree hag _ hrp, hp] at h₁; cases h₁
      have hw1 : C.vaWords L.target (C.vaTy (L.enums a.unit) ty.ty) = some 1 := by
        rcases hcl with ⟨-, h, -, -⟩ | ⟨h', -, -, -⟩
        · exact h
        · rw [hf] at h'; cases h'
      refine vaArg_goodOrBad (hin _ _) (.reg hw1 hc hg (by simpa using hgp) hadd hl) fun ⟨hd, hsh⟩ => ?_
      obtain ⟨ovf', bo, oo, u, t', sf, ⟨hg', hd⟩ | he⟩ := hd
      · have hR := C.Red.vaArgReg (X := ⟨L, a⟩) (ap := ap) (fp := fp) hw1 hc hg' (by simpa using hgp) hadd hl
          (.inl hd) hbk hw hvl hsh
        try simp only [Nat.mul_one] at hR
        exact CUm.red hR (valR_set (aload_tyOK hl))
      · have hR := C.Red.vaArgReg (X := ⟨L, a⟩) (ap := ap) (fp := fp) (bo := 0) (oo := 0) (u := 0) (t := .void) (sf := 0)
          hw1 hc hg (by simpa using hgp) hadd hl (.inr he) hbk hw hvl hsh
        try simp only [Nat.mul_one] at hR
        exact CUm.red hR (valR_set (aload_tyOK hl))
    | @vaArgOvf _ _ _ _ _ q b off m₁ gp ovf reg bo oo bq oq m₂ v blk m₃ np hf hp hg hgp hcur hl _ hbk hw _ hn =>
      have hag : AgreeBelow n₁ ρ (ρ.set ⟨t, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
      refine CUm.op1 (hcu.agree hb.2.2 hag) fun v₀ fp hv₀ => ?_
      have h₁ := hv₀.1
      rw [← eval_agree hag _ hrp, hp] at h₁; cases h₁
      have hw1 : C.vaWords L.target (C.vaTy (L.enums a.unit) ty.ty) = some 1 := by
        rcases hcl with ⟨-, h, -, -⟩ | ⟨h', -, -, -⟩
        · exact h
        · rw [hf] at h'; cases h'
      obtain ⟨-, blo, hblo⟩ := load_blk hl
      rw [commit_blocks] at hblo
      have hl' : (m₁.commit ovf true).Load (aChunk (isFnPtr ty.ty) t) 8 (.blk bo (C.vaOvfOff blo 1 oo) .whole) bq oq m₂ v :=
        hl
      refine vaArg_goodOrBad (hin _ _)
        (.ovf hw1 hc hg (by simpa using hgp) hcur hblo (fun h => absurd h (by decide)) rfl hl') fun ⟨hd, hsh⟩ => ?_
      rcases hd with ⟨u, t', sf, h⟩ | h
      rotate_left
      · have hR := C.Red.vaArgOvf (X := ⟨L, a⟩) (ap := ap) (fp := fp) (u := 0) (t := ty.ty) (sf := 0) hw1 hc hg
          (by simpa using hgp) hcur hblo (fun h => absurd h (by decide)) rfl hl' (.inr h) hbk hw hvl hsh hn
        try simp only [Nat.mul_one] at hR
        exact CUm.red hR (valR_set (aload_tyOK hl))
      · have hR := C.Red.vaArgOvf (X := ⟨L, a⟩) (ap := ap) (fp := fp) hw1 hc hg
          (by simpa using hgp) hcur hblo (fun h => absurd h (by decide)) rfl hl' (.inl h) hbk hw hvl hsh hn
        try simp only [Nat.mul_one] at hR
        exact CUm.red hR (valR_set (aload_tyOK hl))
    | @vaArgSse _ _ _ _ _ q b off m₁ fo ovf reg q' bq oq m₂ v blk hf hp hg hgp hadd hl _ hbk hw _ =>
      have hag : AgreeBelow n₁ ρ (ρ.set ⟨t, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
      refine CUm.op1 (hcu.agree hb.2.2 hag) fun v₀ fp hv₀ => ?_
      have h₁ := hv₀.1
      rw [← eval_agree hag _ hrp, hp] at h₁; cases h₁
      have hcs : C.vaClass L.target ty.ty = some .sse := by
        rcases hcl with ⟨h', -, -, -⟩ | ⟨-, -, h, -⟩
        · rw [hf] at h'; cases h'
        · exact h
      refine vaArg_goodOrBad (hin _ _) (.sse hcs hc hg hgp hadd hl) fun hd => ?_
      obtain ⟨ovf', bo, oo, u, t', sg, ⟨hg', hd⟩ | he⟩ := hd
      · exact CUm.red (C.Red.vaArgSse (X := ⟨L, a⟩) (ap := ap) (fp := fp) hcs hc hg' hgp hadd hl (.inl hd) hbk hw hvl)
          (valR_set (aload_tyOK hl))
      · exact CUm.red (C.Red.vaArgSse (X := ⟨L, a⟩) (ap := ap) (fp := fp) (bo := 0) (oo := 0) (u := 0) (t := .void)
          (sg := 0) hcs hc hg hgp hadd hl (.inr he) hbk hw hvl) (valR_set (aload_tyOK hl))
    | @vaArgSseOvf _ _ _ _ _ q b off m₁ fo ovf reg bo oo bq oq m₂ v blk m₃ np hf hp hg hgp hcur hl _ hbk hw _ hn =>
      have hag : AgreeBelow n₁ ρ (ρ.set ⟨t, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
      refine CUm.op1 (hcu.agree hb.2.2 hag) fun v₀ fp hv₀ => ?_
      have h₁ := hv₀.1
      rw [← eval_agree hag _ hrp, hp] at h₁; cases h₁
      have hcs : C.vaClass L.target ty.ty = some .sse := by
        rcases hcl with ⟨h', -, -, -⟩ | ⟨-, -, h, -⟩
        · rw [hf] at h'; cases h'
        · exact h
      refine vaArg_goodOrBad (hin _ _) (.sseOvf hcs hc hg hgp hcur hl) fun hd => ?_
      rcases hd with ⟨u, t', sg, h⟩ | h
      · exact CUm.red (C.Red.vaArgSseOvf (X := ⟨L, a⟩) (ap := ap) (fp := fp) hcs hc hg hgp hcur hl (.inl h) hbk hw hvl hn)
          (valR_set (aload_tyOK hl))
      · exact CUm.red (C.Red.vaArgSseOvf (X := ⟨L, a⟩) (ap := ap) (fp := fp) (u := 0) (t := ty.ty) (sg := 0)
          hcs hc hg hgp hcur hl (.inr h) hbk hw hvl hn) (valR_set (aload_tyOK hl))
  · -- The lowered instruction has no step: nor has C's redex, or it is undefined.
    rcases hcu with ⟨v, fp, hsK, hv⟩ | hw
    · have hpre := hsK.ctx (isCtx_one (.vaArg ap) ty)
      refine Wrongs.pre hpre ?_
      by_cases hu : C.RedUB ⟨L, a⟩ (.op (.vaArg ap) ty [.val v fp]) m
      · exact Wrongs.of_ub hu
      by_cases hr : ∃ r' m', C.Red ⟨L, a⟩ (.op (.vaArg ap) ty [.val v fp]) m r' m'
      rotate_left
      · exact Wrongs.of_nored (hin _ _) hr
      exfalso
      obtain ⟨r', m', hred⟩ := hr
      obtain ⟨q, rfl⟩ := vaArg_red_ptr hred
      have hp : p.eval G ρ = some (.ptr q) := hv.1
      have hS : ∀ b off, m.Resolve (m.norm q) C.vaListSize 8 b off → NoVolHit m b off C.vaListSize :=
        fun b off hR => (henv.star hpre).volAcc.here (.vaArg rfl hR (hin _ _)) hu
      have hAr : ∀ {M}, C.Mem.RevealMore m M → ∀ c bq oq m₂, C.VaArgLoad ⟨L, a⟩ M q ty c bq oq m₂ →
          NoVolHit m₂ bq oq c.size := by
        intro M hM c bq oq m₂ hl
        refine Classical.byContradiction fun hh => hu ?_
        obtain ⟨blk, hbk, hvb⟩ := hit_bits hh
        exact .volVaArg hM hl hbk (volTouch_of_hit hvb (by intro _ _ _ _ _ _ h; cases h)) (hin _ _)
      rcases hst with hno | ⟨-, m₁, hrm, hno₁⟩
      · exact hno (vaArg_instr hT hs hok hred hp hS (hAr .refl))
      · by_cases hr₁ : ∃ r' m', C.Red ⟨L, a⟩ (.op (.vaArg ap) ty [.val (.ptr q) fp]) m₁ r' m'
        · obtain ⟨r₁, m₁', hred₁⟩ := hr₁
          refine hno₁ (vaArg_instr hT hs hok hred₁ hp (fun b off hR => ?_) (hAr hrm))
          obtain ⟨b₀, off₀, hR₀⟩ := vaArg_red_resolve hred
          obtain ⟨rfl, rfl⟩ := resolve_det (revealMore_resolve hrm hR₀) hR
          exact NoVolHit.revealMore hrm (hS _ _ hR₀)
        · exact hu (.placed hrm (hin _ _) hr₁)
    · exact hw.ctx (isCtx_one _ _)

end

/-- **The own code of `va_start`, `va_end`, `va_copy` and `va_arg`**, at either flag. -/
theorem va_headsAt (fl : Bool) : HeadStepsAt fl (fun X G ρ m => VaHeadAt X G ρ m fl) := by
  intro bf vo am mem L a X G Y ρ m k n s rest r n' henv hE hg ht hh
  generalize hc : s :: rest = code at hh
  cases hh with
  | start h =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact va_startHead henv hE hg ht h
  | end_ h =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact va_endHead henv hE hg ht h
  | arg hs hok h =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact va_argCore henv hE (gr_kid hg (by simp)) (tr_kid ht (by simp)) hs hok h
  | copy hargs =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact va_copyHead henv hE hg ht hargs

end VerifiedCC.Proof.Lower
