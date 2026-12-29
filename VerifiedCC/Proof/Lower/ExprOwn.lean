/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDecomp
import VerifiedCC.Proof.Lower.CombinedFlt

/-!
# One step of a head node's own code

For a head node (`OwnAt`) whose own code starts with `s`: every step of
`s` gives an `AdvAt` (C goes wrong, or reaches an expression matching
the code after `s`), and an `s` with no step makes C go wrong
(`HeadOKAt`). The heads here hold at either flag; at `true` an integer
head may meet the floating typing (`tr_nodeFl`), and then C goes wrong
on its integer operands (`conv_flt_wrongs`, `cmp_nonInt_wrongs`). They
hold at any `bf` of the invariant and the typing (BF-4b-iii-a). The
typing inversions `node'_load_any` and `node'_assignScalarAny` read a
load's and a scalar assignment's typing at any `bf`, discarding their
designator's typing check; they do not make `head_load` and
`head_assign` cover bit-field accesses: these heads' other premises
(`MLAt`) exclude an unfolded runtime `.bitField` child. The bit-field load's head is
`BfHead.head_bfload`. `head_steps` (`HeadStepsAt`) is at any `bf`
(BF-4b-iii-a-2).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {vo bf : Bool}

variable (X L a G ρ m) in
/-- **The steps of a head's first own statement `s`**; with `floats`
(`fl`), against `MRAt` at the flag (`AdvAt`). -/
def HeadOKAt (fl : Bool) (k : C.RExpr) (n : Nat) (s : St) (rest : List St) (r : Option AExpr) (n' : Nat) : Prop :=
  (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' → AdvAt X L a G fl ρ' k m m' n (flatS s' ++ rest) r n') ∧
    (CodeStuck G ρ m s → Wrongs L a k m)

variable (X L a G ρ m) in
/-- `HeadOKAt` without `floats`. -/
abbrev HeadOK := HeadOKAt L a X G ρ m false

/-- A catch-up to a value of the result is an advance with no code left. -/
theorem AdvAt.of_cum {fl : Bool} {ρ' : Cfg.Temps} {k : C.RExpr} {m' : C.Mem} {n n' : Nat} {r : Option AExpr}
    (h : CUm L a G ρ' k m m' r) (hr : RB n' r) (hn : n ≤ n') : AdvAt X L a G fl ρ' k m m' n [] r n' := by
  rcases h with ⟨v, fp, hs, hv⟩ | hw
  · exact .inr ⟨_, hs, .val hv hr hn⟩
  · exact .inl hw

/-- A head whose own code is one instruction other than a call. -/
theorem HeadOKAt.instr {fl : Bool} {k : C.RExpr} {n n' : Nat} {i : Instr} {r : Option AExpr} (hc : Cfg.isCall i = false)
    (hs : ∀ ρ' m', InstrStep G ρ i m ρ' m' → CUm L a G ρ' k m m' r) (hr : RB n' r) (hn : n ≤ n')
    (hw : (¬ ∃ ρ' m', InstrStep G ρ i m ρ' m') → Wrongs L a k m) (hva : i.isVaArg = false := by rfl) :
    HeadOKAt L a X G ρ m fl k n (.instr i) [] r n' := by
  refine ⟨fun ρ' m' s' h => ?_, fun h => hw (h.2.of_not_va hva)⟩
  cases h with
  | instr h => simpa [flatS] using AdvAt.of_cum (fl := fl) (hs _ _ h) hr hn

theorem nis_of_gr {nd ty ks} (hg : GRAt L a bf (.op nd ty ks)) (hnc : ∀ f args fty gen, nd ≠ .call f args fty gen)
    (htr : ∀ nm fe, nd ≠ .builtin .trap ⟨[]⟩ nm fe)
    (hag : ¬ AggOK L.target (L.comps a.unit) (L.enums a.unit) nd ty := by simp [AggOK])
    (hvo : ¬ VolOK L.target (L.enums a.unit) nd ty := by simp [VolOK])
    (hat : ¬ AtomOK L.target (L.enums a.unit) nd := by simp [AtomOK])
    (hnb : bf = true → ∀ x c i, nd ≠ .bitField x c i := by bf_nb_tac) : C.NodeInSlice L.target (L.enums a.unit) nd ty :=
  nodeOK_slice (gr_op hg hnb).1 hnc htr hag hvo hat

/-- Discharges a premise `bf = true → isBfDesig _ = false` (possibly
`∀ c l` inside): trivially at `bf := false`, by computation for a
concrete non-bit-field node. -/
macro "bf_desig_tac" : tactic =>
  `(tactic| first
    | (intro h; cases h; done)
    | (intro _ _ _; first | rfl | simp [isBfDesig])
    | (intro _; first | rfl | simp [isBfDesig]))

theorem rb_temp {t : Sty} {x n' : Nat} (h : x < n') : RB n' (some ⟨t, .temp ⟨x⟩⟩) :=
  fun _ hv => by cases hv; exact ReadsBelow.temp h

/-- The typing of a node other than a designator or a callee. -/
theorem srcT_expr {Y : Typed.Ctx} {nd ty c l} (h : SrcTAt Y ⟨false, vo, false, false, false⟩ (.mk nd ty c l) bf)
    (hl : Typed.lvalue Y (.mk nd ty c l) false false vo false bf = false)
    (hc : Typed.callee Y (.mk nd ty c l) = false) (ha : ¬ AggSrcT Y ⟨false, vo, false, false, false⟩ (.mk nd ty c l) bf)
    (hnb : bf = true → isBfDesig (.mk nd ty c l) = false := by bf_desig_tac) :
    Typed.node' Y ty nd false false vo false bf = true := by
  rcases h with h | h | h | h | ⟨hbt, hb⟩
  · simpa [Typed.expr] using h
  · rw [hl] at h; cases h
  · rw [hc] at h; cases h
  · exact (ha h).elim
  · rw [bfLvalue_nb (hnb hbt)] at hb; cases hb

theorem tr_node {Y : Typed.Ctx} {nd ty ks} (h : TRAt Y ⟨false, vo, false, false, false⟩ (.op nd ty ks) bf)
    (hl : ∀ c l, Typed.lvalue Y (.mk nd ty c l) false false vo false bf = false) (hc : ∀ c l, Typed.callee Y (.mk nd ty c l) = false)
    (ha : ∀ c l, ¬ AggSrcT Y ⟨false, vo, false, false, false⟩ (.mk nd ty c l) bf := by intro _ _; simp [AggSrcT])
    (hnb : bf = true → ∀ c l, isBfDesig (.mk nd ty c l) = false := by bf_desig_tac) :
    Typed.node' Y ty nd false false vo false bf = true := by
  obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op h
  exact srcT_expr hst (hl c l) (hc c l) (ha c l) (fun hbt => hnb hbt c l)

/-- The typing of a node with the flag: of the floats slice (`nodeF`) for
its nodes (`fltNode`), the other typing (`node'`) otherwise. -/
theorem tr_nodeFl {am mem : Bool} {fl : Bool} {Y : Typed.Ctx} {nd ty ks} (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty ks) bf)
    (hl : ∀ c l, Typed.lvalue Y (.mk nd ty c l) fl false vo am bf = false) (hc : ∀ c l, Typed.callee Y (.mk nd ty c l) = false)
    (ha : ∀ c l, ¬ AggSrcT Y ⟨fl, vo, false, am, mem⟩ (.mk nd ty c l) bf := by intro _ _; simp [AggSrcT])
    (hnb : bf = true → ∀ c l, isBfDesig (.mk nd ty c l) = false := by bf_desig_tac) :
    (fl = true ∧ Typed.fltNode ty nd = true ∧ Typed.nodeF Y ty nd false vo am bf = true) ∨ Typed.node' Y ty nd fl false vo am bf = true := by
  obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op h
  rcases hst with h | h | h | h | ⟨hbt, hb⟩
  rotate_right
  · rw [bfLvalue_nb (hnb hbt c l)] at hb; cases hb
  · cases fl
    · exact .inr (by simpa [Typed.expr] using h)
    · by_cases hf : Typed.fltNode ty nd = true
      · exact .inl ⟨rfl, hf, by simpa [Typed.expr, hf] using h⟩
      · exact .inr (by simpa [Typed.expr, hf] using h)
  · rw [hl] at h; cases h
  · rw [hc] at h; cases h
  · exact (ha c l h).elim

/-! Pins: at `bf := false` the designator premises are discharged for an
abstract node (BF-4b-iii-a review). -/
example {nd ty ks} (hg : GRAt L a false (.op nd ty ks)) (hnc : ∀ f args fty gen, nd ≠ .call f args fty gen)
    (htr : ∀ nm fe, nd ≠ .builtin .trap ⟨[]⟩ nm fe)
    (hag : ¬ AggOK L.target (L.comps a.unit) (L.enums a.unit) nd ty)
    (hvo : ¬ VolOK L.target (L.enums a.unit) nd ty) (hat : ¬ AtomOK L.target (L.enums a.unit) nd) :
    C.NodeInSlice L.target (L.enums a.unit) nd ty := nis_of_gr hg hnc htr hag hvo hat

example {Y : Typed.Ctx} {nd ty c l} (h : SrcTAt Y ⟨false, vo, false, false, false⟩ (.mk nd ty c l) false)
    (hl : Typed.lvalue Y (.mk nd ty c l) false false vo false false = false)
    (hc : Typed.callee Y (.mk nd ty c l) = false) (ha : ¬ AggSrcT Y ⟨false, vo, false, false, false⟩ (.mk nd ty c l) false) :
    Typed.node' Y ty nd false false vo false false = true := srcT_expr h hl hc ha

example {Y : Typed.Ctx} {nd ty ks} (h : TRAt Y ⟨false, vo, false, false, false⟩ (.op nd ty ks) false)
    (hl : ∀ c l, Typed.lvalue Y (.mk nd ty c l) false false vo false false = false)
    (hc : ∀ c l, Typed.callee Y (.mk nd ty c l) = false)
    (ha : ∀ c l, ¬ AggSrcT Y ⟨false, vo, false, false, false⟩ (.mk nd ty c l) false) :
    Typed.node' Y ty nd false false vo false false = true := tr_node h hl hc ha

example {am mem fl : Bool} {Y : Typed.Ctx} {nd ty ks} (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty ks) false)
    (hl : ∀ c l, Typed.lvalue Y (.mk nd ty c l) fl false vo am false = false)
    (hc : ∀ c l, Typed.callee Y (.mk nd ty c l) = false)
    (ha : ∀ c l, ¬ AggSrcT Y ⟨fl, vo, false, am, mem⟩ (.mk nd ty c l) false) :
    (fl = true ∧ Typed.fltNode ty nd = true ∧ Typed.nodeF Y ty nd false vo am false = true) ∨
      Typed.node' Y ty nd fl false vo am false = true := tr_nodeFl h hl hc ha

/-- The typing of a load at any `bf`, but for its designator's (an
lvalue, or at `bf := true` also a bit-field designator). -/
theorem node'_load_any {Y : Typed.Ctx} {fl am : Bool} {ty : QualType} {e : Ast.Expr} {cf fe rp}
    (h : Typed.node' Y ty (.conv .lvalue e cf fe rp) fl false vo am bf = true) :
    ∃ b : Bool, (b && Typed.isScalar Y.P.enums e vo && Slice.QualType.sliceAt? Y.P.enums vo ty == Typed.tyOf Y.P.enums e vo) = true := by
  cases bf <;> cases vo <;> simp only [Typed.node'] at h <;> exact ⟨_, h⟩

/-- A slice type has the same lowered type with the flag (it is no
floating type). -/
theorem styOf?_slice_fl {es : Array EnumInfo} {T : Target} {q : QualType} {τ : Slice.Ty} (fl : Bool)
    (h : Slice.QualType.slice? es q = some τ) : styOf? es T q.ty fl = styOf? es T q.ty := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  cases fl
  · rfl
  · rcases ctype_slice ht with ⟨k, -, rfl | ⟨e, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩
    · cases k <;> rfl
    · rfl
    · rfl

/-! ### The heads with one instruction -/

theorem head_valSet {fl : Bool} {v fp n t x n'} {e : Expr t} (he : e.eval G ρ = some v) (hty : TyOK t v) (hx : n ≤ x)
    (hx' : x < n') : HeadOKAt L a X G ρ m fl (.val v fp) n (.instr (.set (⟨x⟩ : Temp t) e)) [] (some ⟨t, .temp ⟨x⟩⟩) n' :=
  HeadOKAt.instr rfl (fun ρ' m' h => by
      cases h with
      | set he' => rw [he] at he'; cases he'; exact .inl ⟨v, fp, RStar.toB .refl, valR_set hty⟩)
    (rb_temp hx') (by omega) fun h => (h ⟨_, _, .set he⟩).elim

/-- **A value whose `bfload` is still to run** (`OwnAt.valBfRead`): given
its premises (every step of the `bfload` keeps the memory and leaves the
value in the result temporary `y`, and it has one), the `bfload` steps, C
does not, and the value matches with no code left; the `bfload` is never
stuck. The callers that establish the premises are the bit-field store
after its `bfstore` (`head_bfassign`) and the bit-field compound
assignment and `++`/`--` after theirs (`MidHAt.step`). -/
theorem head_valBfRead {fl : Bool} {v fp n x y n' p bo sz w s}
    (hst : ∀ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) p bo sz) m ρ' m' →
      m' = m ∧ (Expr.temp (⟨y⟩ : Temp (.int w s))).eval G ρ' = some v)
    (hex : ∃ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) p bo sz) m ρ' m') (hty : TyOK (.int w s) v)
    (hx : n ≤ x) (hx' : x < n') (hy : y < n') :
    HeadOKAt L a X G ρ m fl (.val v fp) n (.instr (.bfload (⟨x⟩ : Temp (.int w s)) p bo sz)) [] (some ⟨.int w s, .temp ⟨y⟩⟩) n' :=
  HeadOKAt.instr rfl (fun ρ' m' h => by
      obtain ⟨rfl, he⟩ := hst _ _ h
      exact .inl ⟨v, fp, RStar.toB .refl, he, hty⟩)
    (rb_temp hy) (by omega) fun h => (h hex).elim

/-- A value whose `set`s are still to run (`OwnAt.valSets`): each `set`
runs, C does not step, and the value matches the rest, or with no code
left. -/
theorem head_valSets {fl : Bool} {v fp n code t x n' s rest} (hs : SetsTo G ρ code t x v) (hty : TyOK t v)
    (hw : WritesIn n n' code) (hx : x < n') (hn : n ≤ n') (hc : code = s :: rest) :
    HeadOKAt L a X G ρ m fl (.val v fp) n s rest (some ⟨t, .temp ⟨x⟩⟩) n' := by
  subst hc
  cases hs with
  | last he =>
    have hx₀ := (hw _ List.mem_cons_self x (by simp [stWrites, Instr.dst])).1
    exact head_valSet he hty hx₀ hx
  | @cons _ t₁ y u _ _ _ _ e he hr =>
    refine ⟨fun ρ' m' s' h => ?_, fun h => ((h.2.of_not_va rfl) ⟨_, _, .set he⟩).elim⟩
    cases h with
    | instr hi =>
      cases hi with
      | set he' =>
        rw [he] at he'; cases he'
        exact .inr ⟨_, RStar.toB .refl, by
          simpa [flatS] using MRAt.valSets (X := X) (m := m) (fl := fl) (fp := fp) hr hty
            (fun c hc => hw c (List.mem_cons_of_mem _ hc)) hx hn⟩

/-- A conversion of an operand of a floating type, whose value is an
integer one, has no C step. -/
theorem conv_flt_wrongs {cf fe : Bool} {rp} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {v : Expr (.int w s)} {fk : FloatKind} {k₂ : IntKind}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv ck e cf fe rp) ty)
    (he : e.ty.ty = .float fk) (hty : ty.ty = .int k₂ ∨ ∃ en, ty.ty = .enum en ∧ C.enumKind (L.enums a.unit) en ≠ some .bool)
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩)) :
    Wrongs L a (.op (.conv ck e cf fe rp) ty [k]) m := by
  obtain ⟨t₂, hty, ht₂⟩ : ∃ t₂, ty.ty = t₂ ∧
      (t₂ = .int k₂ ∨ ∃ en, t₂ = .enum en ∧ C.enumKind (L.enums a.unit) en ≠ some .bool) := ⟨_, rfl, hty⟩
  rcases hk with ⟨x, fp, hs, hx⟩ | hw
  · refine Wrongs.pre (hs.ctx (isCtx_one _ _)) (Wrongs.of_nored (inSlice1 rfl hn) ?_)
    rintro ⟨r', m', hred⟩
    have hxo : TyOK (.int w s) x := hx.2
    cases hred with
    | conv hc =>
      rw [he, hty] at hc
      rcases ht₂ with rfl | ⟨en, rfl, hen⟩ <;>
      rcases hck with rfl | rfl | rfl | rfl | rfl <;> cases hc <;>
        first | (simp_all [TyOK, C.intKindIn, prog_enums]; done) | (cases x <;> (try cases ‹C.FFmt›) <;> simp_all [TyOK, C.fltToInt])
    | castAgg _ hty' => rw [hty] at hty'; rcases ht₂ with rfl | ⟨en, rfl, -⟩ <;> cases hty'
    | convQualImplicit hq => rw [he, hty] at hq; rcases ht₂ with rfl | ⟨en, rfl, -⟩ <;> simp [C.qualsOnly] at hq
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  · exact hw.ctx (isCtx_one _ _)

section
variable (hA : AtomR X G L a)
include hA

theorem head_unary {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {fl₀ : Bool} (hP : StepPartsAt fl₀ bf) {op ak e ty k n w s v n₁} (hg : GRAt L a bf (.op (.unary op ak e) ty [k]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.unary op ak e) ty [k]) bf) (h : MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁)
    (hk : KindR ak (.int w s)) :
    HeadOKAt L a X G ρ m fl (.op (.unary op ak e) ty [k]) n
      (.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match (generalizing := false) op with | .neg => .neg | .bitNot => .not) v)))
      [] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA hE h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      have h2 := step_unary (e := e) (ty := ty) hk hcu (hb.2.2 _ rfl) hi; rw [h2.1]; exact h2.2)
    (rb_temp (by omega)) (by omega) (hP.unaryStuck (nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) hk hcu)

theorem head_builtin {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {b e ty k n w s v n₁ r nm fe} (hg : GRAt L a bf (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) bf) (h : MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁)
    (hb : BitOps.bitExpr? b v = some r) :
    HeadOKAt L a X G ρ m fl (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n (.instr (.set (⟨n₁⟩ : Temp r.1) r.2)) []
      (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA hE h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hbd := MRAt.bounds h
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      have h2 := step_builtin (e := e) (ty := ty) (nm := nm) (fe := fe) hb hcu (hbd.2.2 _ rfl) hi; rw [h2.1]; exact h2.2)
    (rb_temp (by omega)) (by omega) (stuck_builtin hb hcu)

theorem head_arith {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl fe : Bool} {op ak x y ty ka kb n va n₁ vb n₂ r} (hg : GRAt L a bf (.op (.arith op ak x y fe) ty [ka, kb]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.arith op ak x y fe) ty [ka, kb]) bf) (ha : MRAt X G ρ m fl ka n [] (some va) n₁)
    (hb : MRAt X G ρ m fl kb n₁ [] (some vb) n₂) (hk : KindR ak va.1) (har : ArithR op va vb r) :
    HeadOKAt L a X G ρ m fl (.op (.arith op ak x y fe) ty [ka, kb]) n (.instr (.set (⟨n₂⟩ : Temp r.1) r.2)) []
      (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA hE ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hE hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_arith hn hk har hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi; exact CUm.of_cu h')
    (rb_temp (by omega)) (by omega) (step_arith_stuck hn hk har hca hcb)

theorem head_convInt {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl cf fe : Bool} {rp} {ck e ty k n w s v n₁ w' s'} (hT : X.T = L.target)
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hg : GRAt L a bf (.op (.conv ck e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv ck e cf fe rp) ty [k]) bf)
    (h : MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁) (hs : styOf? X.P.enums X.T ty.ty fl = some (.int w' s')) :
    HeadOKAt L a X G ρ m fl (.op (.conv ck e cf fe rp) ty [k]) n (.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))) []
      (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA hE h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hnl : ck ≠ .lvalue := by rcases hck with rfl | rfl | rfl | rfl | rfl <;> decide
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (not_aggOK_conv hnl) (not_volOK_conv hnl)
  have hs := styOf?_unflag hs (fun _ h => by cases h)
  obtain ⟨k₂, hk₂, hs₂, hnb₂, hsh⟩ := styOf_int_inv hs
  have hsh' : ty.ty = .int k₂ ∨ ∃ en, ty.ty = .enum en ∧ C.enumKind (L.enums a.unit) en ≠ some .bool :=
    hsh.imp_right fun ⟨en, h, hk⟩ => ⟨en, h, by
      rw [hA.enums, Frontend.Slice.enumSliceKind?_enumKind hk]
      simpa using Frontend.Slice.enumSliceKind?_ne_bool hk⟩
  rcases tr_nodeFl ht (fun _ _ => by rcases hck with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun _ _ => by rcases hck with rfl | rfl | rfl | rfl | rfl <;> rfl) (fun _ _ => not_aggSrcT_conv hnl) with ⟨-, hf, -⟩ | hty
  · -- A floating operand: its lowered value is an integer one, which C
    -- does not convert.
    have hfty : Slice.QualType.flt? ty = none := by
      cases h' : Slice.QualType.flt? ty with
      | none => rfl
      | some fk => rw [flt?_ty h'] at hk₂; simp [C.intKindIn] at hk₂
    have hfe : Typed.isFlt e = true := by
      rcases hck with rfl | rfl | rfl | rfl | rfl <;> simpa [Typed.fltNode, hfty] using hf
    obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.mp hfe
    have hw := conv_flt_wrongs hck hn (flt?_ty hfk) hsh' hcu
    exact ⟨fun _ _ _ _ => .inl hw, fun _ => hw⟩
  -- An identity pointer cast's result is a pointer, not an integer.
  have hnid : ∀ k' q, Slice.identityPtrCast Y.P.enums k' q ty ≠ true := fun k' q hid => by
    obtain ⟨-, ⟨τ, hτ⟩, hd, -⟩ := identityPtrCast_spec hid
    obtain ⟨t, qs, w₀, hq, ht⟩ := sliceV_ty (hd.trans hτ)
    rw [hq] at hk₂
    rcases ctype_sliceV ht with ⟨_, -, -, h'⟩ | ⟨_, _, rfl, -⟩
    · cases h'
    · simp [C.intKindIn, QualType.ty] at hk₂
  have hI : Typed.isIntTy Y.P.enums e vo = true ∧ Typed.qIsIntTy Y.P.enums ty vo = true ∧
      Typed.qIsBool Y.P.enums ty vo = false := by
    rcases hck with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Typed.node', Typed.intConv, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hty
      exact hty.2.resolve_right (fun h => hnid _ _ h.1.1)
  have hnb : k₂ ≠ .bool := hnb₂ fun h => ne_bool_ofAt hI.2.1 hI.2.2 h rfl
  have he : ∃ k₁, C.intKindIn (L.enums a.unit) e.ty.ty = some k₁ := by
    rw [hA.enums, hE]
    obtain ⟨k₁, h | ⟨en, h, hen⟩⟩ := intTy_tyAt (q := e.ty) hI.1
    · exact ⟨k₁, by rw [h]; rfl⟩
    · exact ⟨k₁, by rw [h]; simp [C.intKindIn, Frontend.Slice.enumSliceKind?_enumKind hen]⟩
  have hkL : C.intKindIn (L.enums a.unit) ty.ty = some k₂ := by rw [hA.enums]; exact hk₂
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_convIntK hT.symm hck hn he hkL hs₂ hnb hcu (hb.2.2 _ rfl) hi; exact CUm.of_cu h')
    (rb_temp (by omega)) (by omega) (step_convIntK_stuck hck hn he hkL hcu)

theorem head_ptrToInt {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl cf fe : Bool} {rp} {e ty k n p n₁ w s} (hT : X.T = L.target)
    (hg : GRAt L a bf (.op (.conv .pointerToInt e cf fe rp) ty [k]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .pointerToInt e cf fe rp) ty [k]) bf) (h : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁)
    (hs : styOf? X.P.enums X.T ty.ty fl = some (.int w s)) :
    HeadOKAt L a X G ρ m fl (.op (.conv .pointerToInt e cf fe rp) ty [k]) n (.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)) []
      (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA hE h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hs := styOf?_unflag hs (fun _ h => by cases h)
  obtain ⟨k₂, hk₂, hs₂, hnb₂, -⟩ := styOf_int_inv hs
  rw [hT] at hs₂
  have hnb : k₂ ≠ .bool := by
    rcases tr_nodeFl ht (fun _ _ => rfl) (fun _ _ => rfl) with ⟨-, -, h⟩ | h
    · simp (config := { decide := true }) [Typed.nodeF, Slice.fltConvOk] at h
    · simp only [Typed.node', Bool.and_eq_true] at h
      exact hnb₂ fun hq => ne_bool_ofAt h.1.2.1 (by simpa using h.1.2.2) hq rfl
  have hkL : C.intKindIn (L.enums a.unit) ty.ty = some k₂ := by rw [hA.enums]; exact hk₂
  exact HeadOKAt.instr rfl (fun ρ' m' hi => step_ptrToInt hkL hs₂ hnb hcu (hb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_ptrToInt_stuck hn hkL hs₂ hnb hcu)

theorem head_ptrDiff {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {x y sz ty ka kb n pa n₁ pb n₂} (hT : X.T = L.target)
    (hg : GRAt L a bf (.op (.ptrDiff x y sz) ty [ka, kb])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.ptrDiff x y sz) ty [ka, kb]) bf)
    (ha : MRAt X G ρ m fl ka n [] (some ⟨.ptr, pa⟩) n₁) (hb : MRAt X G ρ m fl kb n₁ [] (some ⟨.ptr, pb⟩) n₂)
    (hs : styOf? X.P.enums X.T ty.ty fl = some .offset) :
    HeadOKAt L a X G ρ m fl (.op (.ptrDiff x y sz) ty [ka, kb]) n (.instr (.ptrDiff ⟨n₂⟩ pa pb sz)) []
      (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA hE ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hE hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hs := styOf?_unflag hs (fun _ h => by cases h)
  obtain ⟨k₂, hk₂, hs₂, -, -⟩ := styOf_int_inv hs
  rw [hT] at hs₂
  have hkL : C.intKindIn (L.enums a.unit) ty.ty = some k₂ := by rw [hA.enums]; exact hk₂
  exact HeadOKAt.instr rfl (fun ρ' m' hi =>
      step_ptrDiff hn hkL hs₂ hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_ptrDiff_stuck hn hkL hs₂ hca hcb)

theorem head_cmpPtr {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl fe : Bool} {fl₀ : Bool} (hP : StepPartsAt fl₀ bf) {op x y ty ka kb n pa n₁ pb n₂}
    (hg : GRAt L a bf (.op (.cmp op .pointer x y fe) ty [ka, kb]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.cmp op .pointer x y fe) ty [ka, kb]) bf) (ha : MRAt X G ρ m fl ka n [] (some ⟨.ptr, pa⟩) n₁)
    (hb : MRAt X G ρ m fl kb n₁ [] (some ⟨.ptr, pb⟩) n₂) :
    HeadOKAt L a X G ρ m fl (.op (.cmp op .pointer x y fe) ty [ka, kb]) n (.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)) []
      (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA hE ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hE hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hra := (ba.2.2 _ rfl).mono bb.1; have hrb := bb.2.2 _ rfl
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega) (hP.cmpPtrStuck hn hca hcb)
  cases op with
  | eq => exact step_ptrEq (.inl rfl) hn hca hcb hra hrb hi
  | ne => exact step_ptrEq (.inr rfl) hn hca hcb hra hrb hi
  | lt => exact step_ptrRel (.inl rfl) hn hca hcb hra hrb hi
  | gt => exact step_ptrRel (.inr (.inl rfl)) hn hca hcb hra hrb hi
  | le => exact step_ptrRel (.inr (.inr (.inl rfl))) hn hca hcb hra hrb hi
  | ge => exact step_ptrRel (.inr (.inr (.inr rfl))) hn hca hcb hra hrb hi

omit hA in
/-- An integer comparison of a kind that is not an integer one, of
integer values, has no C step. -/
theorem cmp_nonInt_wrongs {fe : Bool} {op ck x y ty ka kb w s} {ea eb : Expr (.int w s)}
    (hck : ck ≠ .pointer) (hci : C.cmpIsInt ck = false) (hn : C.NodeInSlice L.target (L.enums a.unit) (.cmp op ck x y fe) ty)
    (ha : CU L a G ρ ka m (some ⟨.int w s, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.int w s, eb⟩)) :
    Wrongs L a (.op (.cmp op ck x y fe) ty [ka, kb]) m := by
  refine Wrongs.op2 ha hb fun xv fx yv fy hx hy => Wrongs.of_nored (inSlice2 rfl rfl hn) ?_
  have hxo : TyOK (.int w s) xv := hx.2
  rintro ⟨r', m', hred⟩
  cases hred with
  | cmpCplx _ _ _ hce =>
    cases xv <;> (try cases ‹C.FFmt›) <;> simp [C.cplxEq, C.FFmt.partsOf] at hce <;> simp [TyOK] at hxo
  | _ => first | (simp_all; done) |
    (rename_i hk; simp [C.vmStride] at hk; done) |
    (rename_i hi; exact absurd (List.mem_of_getElem? hi) (by simp)) |
    (cases xv <;> cases yv <;> (try cases ‹C.FFmt›) <;> simp_all [TyOK, C.fltCmp])

theorem head_cmpInt {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl fe : Bool} {fl₀ : Bool} (hP : StepPartsAt fl₀ bf) {op ck x y ty ka kb n w s ea n₁ eb n₂} (hck : ck ≠ .pointer)
    (hg : GRAt L a bf (.op (.cmp op ck x y fe) ty [ka, kb])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.cmp op ck x y fe) ty [ka, kb]) bf)
    (ha : MRAt X G ρ m fl ka n [] (some ⟨.int w s, ea⟩) n₁) (hb : MRAt X G ρ m fl kb n₁ [] (some ⟨.int w s, eb⟩) n₂) :
    HeadOKAt L a X G ρ m fl (.op (.cmp op ck x y fe) ty [ka, kb]) n
      (.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))) [] (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA hE ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hE hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  cases hci : C.cmpIsInt ck with
  | false =>
    have hw := cmp_nonInt_wrongs hck hci hn hca hcb
    exact ⟨fun _ _ _ _ => .inl hw, fun _ => hw⟩
  | true =>
    exact HeadOKAt.instr rfl (fun ρ' m' hi => by
        obtain ⟨rfl, h'⟩ := step_cmpInt hci hn hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi; exact h')
      (rb_temp (by omega)) (by omega) (hP.cmpIntStuck hci hn hca hcb)

end

/-! ### Typing facts of the heads -/

/-- A pointer to a function type (`IsFnPtr`) is one. -/
theorem isFnPtr_inv {t : CType} (h : IsFnPtr t) : ∃ f qs w, t = .pointer (.mk (.function f) qs w) := by
  match t, h with
  | .pointer ⟨.function f, qs, w⟩, _ => exact ⟨f, qs, w, rfl⟩

/-- An access of a type the lowering types (`styOf?`), as the lowering's
chunk and alignment: the same chunk, but `.bool` for `_Bool` and
`.fnPtr` for a pointer to a function (`ChunkR`). -/
theorem access_chunkR {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {t : Sty} {al : Nat} (hT : T = Target.x86_64_linux)
    (hs : styOf? es T q.ty = some t) (hal : C.alignOf T es q.ty = some al)
    (ha : (C.accessOf T es q).isSome) : ∃ c, C.accessOf T es q = some (c, al) ∧ ChunkR c t := by
  obtain ⟨⟨c, al'⟩, hacc⟩ := Option.isSome_iff_exists.mp ha
  by_cases hb : q.ty = .int .bool
  · obtain ⟨rfl, hal'⟩ := chunk_of_bool hb hacc
    rw [hal] at hal'; cases hal'
    subst hT; rw [hb, styOf_bool] at hs; cases hs
    exact ⟨_, hacc, .inr (.inl ⟨rfl, rfl⟩)⟩
  · by_cases hf : IsFnPtr q.ty
    · -- A pointer to a function (fn-ptr F3a): C's `fnPtr` chunk, the
      -- lowered pointer's marked read.
      obtain ⟨f, qs, w, hq⟩ := isFnPtr_inv hf
      rw [hq] at hs; simp only [styOf?, Option.some.injEq] at hs; subst hs
      have hc : C.chunkOf T es q.ty = some .fnPtr := by rw [hq]; rfl
      unfold C.accessOf at hacc ⊢; rw [hc, hal] at hacc ⊢
      exact ⟨_, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩
    · obtain ⟨rfl, hal'⟩ := chunk_of_sty hs hf hb hacc
      rw [hal] at hal'; cases hal'; exact ⟨_, hacc, .refl _⟩

/-- An access of a slice type, at either flag `vol`, other than a
pointer to a function is at no `fnPtr` chunk. -/
theorem access_notFnAt {vo : Bool} {T : Target} {es es₀ : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Slice.Ty} {c : C.Chunk} {al : Nat}
    (h : Slice.QualType.sliceAt? es₀ vo q = some τ) (hnf : τ.isFnPtr = false) (hacc : C.accessOf T es q = some (c, al)) :
    c ≠ .fnPtr := by
  rintro rfl
  have hn := (isFnPtr_sliceAt h).trans hnf
  unfold C.accessOf at hacc
  split at hacc
  · rename_i hc _
    cases hacc
    obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨en, rfl, -⟩, -⟩ | ⟨⟨qt, qq, qw⟩, τ', rfl, -⟩⟩ := sliceAt_shape h
    · simp only [QualType.ty] at hc; cases k <;> simp [C.chunkOf] at hc
    · simp only [QualType.ty, C.chunkOf] at hc; split at hc <;> (try split at hc) <;> simp at hc
    · simp only [QualType.ty] at hc hn
      cases qt <;> simp_all [C.chunkOf, isFnPtr]
  · cases hacc

/-- **A `_Bool` load**: the lowered load of the unsigned byte is C's
`_Bool` load where the byte is 0 or 1, or indeterminate. Where it is
neither, C's load is undefined (C17 6.2.6.1p5): with the addresses the
load revealed fixed in advance (`load_placed`), C's load has no step
(`RedUB.placed`). -/
theorem step_loadBool {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {n₁ al : Nat} {pa : Expr .ptr} {ρ' m'}
    (hw : C.MInv m) (hpos : ObjPos m)
    (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (.bool, al))
    (hk : CUL L a G ρ k m pa) (hr : ReadsBelow n₁ pa)
    (h : InstrStep G ρ (.load (⟨n₁⟩ : Temp (.int .b8 false)) pa al (readKind L.target (L.enums a.unit) e.ty)) m ρ' m') :
    CUm L a G ρ' (.op (.conv .lvalue e cf fe rp) ty [k]) m m' (some ⟨.int .b8 false, .temp ⟨n₁⟩⟩) := by
  have hf : readKind L.target (L.enums a.unit) e.ty = .plain := by unfold readKind; rw [hacc]; rfl
  rw [hf] at h
  cases h with
  | @load _ _ _ _ _ _ q b off _ v hp hl =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int .b8 false, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
    refine CUm.op1L (CUL.agree hk hr hag) fun q' fp hq => ?_
    rw [← eval_agree hag _ hr, hp] at hq; cases hq
    by_cases hc : C.WriteClash fp ⟨false, b, off, C.Chunk.bool.size, false, false, C.MemberRepr m b off e, C.touchKindAt m b off C.Chunk.bool e⟩
    · exact CUm.loadClash hv hacc hl hc
    have hok := valR_set (G := G) (ρ := ρ) (x := n₁) (load_tyOK hl)
    have hin : C.RedInSlice L.target (L.enums a.unit) (.op (.conv .lvalue e cf fe rp) ty [.loc q fp]) :=
      inSlice1 rfl ⟨hv, by rw [hacc]; rfl⟩
    have hL := hl
    cases hl with
    | mk hres hb hd =>
      cases hd with
      | int he hi =>
        obtain ⟨y, rfl⟩ := intBytes_single hi
        by_cases hle : y.toNat ≤ 1
        · have hd' := C.Mem.Decode.bool he hi hle
          rw [← intOfBytes_byte] at hd'
          exact CUm.red (.load hv hacc (.ofNonPick (.mk hres hb hd') rfl) hc) hok
        · obtain ⟨hmore, hdet⟩ := load_placed hw hpos hL
          refine .inr ⟨id, _, m, IsCtx.id, .refl .., .inl (.inr (.placed hmore hin ?_))⟩
          refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m₂ hred hnp => ?_)
          cases hred with
          | defer => exact hnp _ _ rfl
          | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
          | load _ hacc' hl₂ _ =>
            rw [hacc] at hacc'; cases hacc'
            replace hl₂ := hl₂.load_of_nonPick rfl
            obtain ⟨-, -, -, rfl⟩ := hdet _ _ _ _ (load_bool_int hl₂)
            rcases load_bool_val hl₂ with h₀ | ⟨z, hz, hz'⟩
            · cases h₀
            · rw [intOfBytes_byte] at hz
              have : y.toNat = z.toNat := by exact_mod_cast C.Val.int.inj hz
              omega
          | loadNullptr _ ht => simp [C.accessOf, C.chunkOf, ht] at hacc
          | loadAgg _ _ hcomp => simp [C.accessOf, C.chunkOf, hcomp] at hacc
      | indet h₁ h₂ he hi =>
        exact CUm.red (.load hv hacc (.ofNonPick (.mk hres hb (.indet (by simp) (by simp) he hi)) rfl) hc) hok

section
variable (hA : AtomR X G L a)
include hA

theorem head_load {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl cf fe : Bool} {rp} {fl₀ : Bool} (hP : StepPartsAt fl₀ bf) {e ty k n p n₁ t al} (hT : X.T = L.target)
    (hT' : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hnv : VolAccAt L a (.op (.conv .lvalue e cf fe rp) ty [k]) m) (hg : GRAt L a bf (.op (.conv .lvalue e cf fe rp) ty [k]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) ty [k]) bf)
    (hl : MLAt X G ρ m fl k n [] p n₁) (hs : styOf? X.P.enums X.T ty.ty fl = some t) (hal : C.alignOf X.T X.P.enums e.ty.ty = some al)
    (hnv' : e.ty.quals.volatile = false) (hen : convKind X e cf = .entry → ∃ s, p = .slot s)
    (hvp : ∀ p ∈ a.body.params.toList, p.var.type.quals.volatile = true →
      ∃ k q w, p.var.type = .mk (.int k) q w ∧ k ≠ .bool) :
    HeadOKAt L a X G ρ m fl (.op (.conv .lvalue e cf fe rp) ty [k]) n (.instr (.load (⟨n₁⟩ : Temp t) p al (convKind X e cf))) []
      (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  rw [← hA.enums] at hal
  have hcu := MLAt.catchUp (m := m) hA hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MLAt.bounds hl
  have hna : ∀ c l, ¬ AggSrcT Y ⟨fl, vo, false, am, mem⟩ (.mk (.conv .lvalue e cf fe rp) ty c l) bf := by
    rintro _ _ ⟨_, _, _, _, _, _, _, k', he, hk', -⟩
    simp only [Ast.Expr.mk.injEq] at he
    rw [← he.2.1] at hk'; exact styOf?_noComp hs k' hk'
  have hne : ∀ k', e.ty.ty ≠ .composite k' := by
    rcases tr_nodeFl ht (fun _ _ => rfl) (fun _ _ => rfl) hna with ⟨-, -, hty⟩ | hty
    · simp only [Typed.nodeF, Bool.and_eq_true] at hty
      obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.mp hty.1.2
      rw [flt?_ty hfk]; intro _ h; cases h
    · obtain ⟨_, hty⟩ := node'_load_any hty
      simp only [Bool.and_eq_true, Typed.isScalar, Typed.tyOf] at hty
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hty.1.2
      exact styOf?_noComp (styOf?_sliceAt (vo := vo) (q := e.ty) hτ)
  -- Not a volatile access: the lowering emitted a plain `load` (`OwnAt.load`'s
  -- non-volatile premise, from `ldInstr`'s `false` branch, `inv_load`).
  obtain ⟨hv, hacc⟩ := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun ⟨_, _, ⟨c, hc⟩, _⟩ => hne c hc) (fun h => by simp only [VolOK, hnv'] at h; exact Bool.false_ne_true h.1)
  rw [hT] at hs hal
  have hfin : ∃ c, C.accessOf L.target (L.enums a.unit) e.ty = some (c, al) ∧ ChunkR c t := by
    rcases tr_nodeFl ht (fun _ _ => rfl) (fun _ _ => rfl) hna with ⟨-, -, hty⟩ | hty
    · -- A floating load: the chunk of the format.
      simp only [Typed.nodeF, Bool.and_eq_true] at hty
      obtain ⟨⟨-, hfe⟩, heq⟩ := hty
      have heq' : Slice.QualType.flt? ty = Typed.fltOf e := by simpa [fltKind_beq] using heq
      obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.mp hfe
      have hety := flt?_ty hfk
      have htyty := flt?_ty (heq'.trans hfk)
      rw [htyty, ← hety] at hs
      exact ⟨_, flt_access hety (by rw [hA.enums]; exact hs) hal, .refl _⟩
    · obtain ⟨_, hty⟩ := node'_load_any hty
      simp only [Bool.and_eq_true, Typed.isScalar, Typed.tyOf, beq_iff_eq] at hty
      obtain ⟨⟨-, hsc⟩, heq⟩ := hty
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hsc
      rw [hE, styOf?_sliceAt_fl (vo := vo) (q := ty) fl (heq.trans hτ)] at hs
      have hs' : styOf? (L.enums a.unit) L.target e.ty.ty = some t := by
        rw [hT'] at hs; rw [hA.enums, hE, hT', styOf?_sliceAt (vo := vo) (q := e.ty) hτ]
        rw [styOf?_sliceAt (vo := vo) (q := ty) (heq.trans hτ)] at hs; exact hs
      exact access_chunkR hT' hs' hal hacc
  obtain ⟨c, hacc', hcr⟩ := hfin
  -- The load's kind decides C's read (`convKind_entry_iff`): an `entry`
  -- load is C's entry read of a volatile parameter, proved by its own step
  -- (`step_loadEntry`, `StepParts.entryStuck`); every other load is no
  -- entry read, and `OrdAccess.scalar` applies to it (`StepParts.loadStuck`).
  rcases convKind_cases X e cf with hk | hk
  · obtain ⟨s, rfl⟩ := hen hk
    -- The parameter is an integer other than `_Bool` (`NodeEnv.volParam`):
    -- its chunk is `Cfg`'s of the lowered type.
    obtain ⟨x, t', c', l', rfl, q, hq, -, hqv, rfl⟩ := convKind_entry_param hA hk
    obtain ⟨ki, qi, wi, hqt, hkb⟩ := hvp q hq hqv
    have hty : (Ast.Expr.mk (.var (.local x)) (.mk q.var.type.ty { q.var.type.quals with volatile := false }
        q.var.type.written) c' l').ty.ty = .int ki := by rw [hqt]; rfl
    have hc : c = Cfg.chunkOf t := by
      simp only [C.accessOf, hty] at hacc'
      rcases hcr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · cases ki <;> simp_all [C.chunkOf]
      · cases ki <;> simp_all [C.chunkOf]
    subst hc
    rw [hk]
    exact HeadOKAt.instr rfl (fun ρ' m' hi => step_loadEntry hv hacc' hcu hb.2.2 hi) (rb_temp (by omega)) (by omega)
      (fun h => hP.entryStuck hv hacc' hcu h)
  have hner : ∀ q fp, ¬ C.EntryRead ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) ty [.loc q fp]) := fun q fp hE =>
    readKind_ne_entry X.T X.P.enums e.ty (hk.symm.trans ((convKind_entry_iff hA).2 hE))
  rw [hk, ← hA.enums, hT]
  rcases hcr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact HeadOKAt.instr rfl (fun ρ' m' hi => step_load hv hacc' hcu hb.2.2 hi) (rb_temp (by omega)) (by omega)
      (fun h => hP.loadStuck hv hacc' (.refl _) hcu h hner hnv)
  · exact HeadOKAt.instr rfl (fun ρ' m' hi => step_loadBool hw hpos hv hacc' hcu hb.2.2 hi) (rb_temp (by omega))
      (by omega) (fun h => hP.loadStuck hv hacc' (.inr (.inl ⟨rfl, rfl⟩)) hcu h hner hnv)
  · exact HeadOKAt.instr rfl (fun ρ' m' hi => step_loadFn hv hacc' hcu hb.2.2 hi) (rb_temp (by omega)) (by omega)
      (fun h => hP.loadStuck hv hacc' (.inr (.inr ⟨rfl, rfl⟩)) hcu h hner hnv)

theorem head_assign {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {fl₀ : Bool} (hP : StepPartsAt fl₀ bf) {lv rv ty kl kr n p n₁ t v n₂ al} (hT : X.T = L.target)
    (hT' : L.target = Target.x86_64_linux) (hnv : VolAccAt L a (.op (.assign lv rv) ty [kl, kr]) m)
    (hg : GRAt L a bf (.op (.assign lv rv) ty [kl, kr])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv rv) ty [kl, kr]) bf)
    (hl : MLAt X G ρ m fl kl n [] p n₁) (hs : styOf? X.P.enums X.T lv.ty.ty fl = some t)
    (hr : MRAt X G ρ m fl kr n₁ [] (some ⟨t, v⟩) n₂) (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al)
    (hnv' : lv.ty.quals.volatile = false) :
    HeadOKAt L a X G ρ m fl (.op (.assign lv rv) ty [kl, kr]) n (.instr (.store p v al)) [] (some ⟨t, v⟩) n₂ := by
  rw [← hA.enums] at hal
  have hcl := MLAt.catchUp (m := m) hA hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcr := MRAt.catchUp (m := m) hA hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have bl := MLAt.bounds hl; have br := MRAt.bounds hr
  -- Not a volatile access: the lowering emitted a plain `store` (`OwnAt.assign`'s
  -- non-volatile premise, from `stInstr`'s `false` branch, `inv_assign`).
  obtain ⟨hv, hacc⟩ := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun ⟨⟨c, hc⟩, _⟩ => styOf?_noComp hs c hc) (fun h => by simp only [VolOK, hnv'] at h; exact Bool.false_ne_true h.1)
  have hnc := styOf?_noComp hs
  rw [hT] at hs hal
  have hfin : ∃ c, C.accessOf L.target (L.enums a.unit) lv.ty = some (c, al) ∧ ChunkR c t := by
    rcases tr_nodeFl ht (fun _ _ => rfl) (fun _ _ => rfl) with ⟨-, -, hty⟩ | hty
    · -- A floating assignment: the chunk of the format.
      simp only [Typed.nodeF, Bool.and_eq_true] at hty
      obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.mp hty.1.1.1.2
      exact ⟨_, flt_access (flt?_ty hfk) (by rw [hA.enums]; exact hs) hal, .refl _⟩
    · obtain ⟨hsc, -⟩ := node'_assignScalarAny hty hnc
      simp only [Typed.isScalar, Typed.tyOf] at hsc
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hsc
      rw [hE, styOf?_sliceAt_fl (vo := vo) (q := lv.ty) fl hτ, ← hE, ← hA.enums] at hs
      exact access_chunkR hT' hs hal hacc
  obtain ⟨c, hacc', hch⟩ := hfin
  exact HeadOKAt.instr rfl (fun ρ' m' hi => by
      have h2 := step_assign (rv := rv) (ty := ty) hv hacc' hch hcl hcr hi; rw [h2.1]; exact h2.2) br.2.2 (by omega)
    (fun h => hP.assignStuck hv hacc' hch hcl hcr h hnv)

omit hA in
/-- A typed pointer type has a non-function pointee type (`void`
included, C17 6.2.5p19): a fact about the type, not about a value of it,
which may have no provenance and designate no object (`(void *)16`,
6.3.2.3p5). -/
theorem qIsPtr_obj {es : Array EnumInfo} {ty : QualType} (h : Typed.qIsPtr es ty = true) :
    ∃ q, ty.ty = .pointer q ∧ ∀ f, q.ty ≠ .function f := by
  obtain ⟨τ, hτ, hnf⟩ := qIsPtr_inv h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨_, -, -, h'⟩ | ⟨q, τ', rfl, -⟩
  · cases h'
  · refine ⟨q, rfl, fun f hf => ?_⟩
    obtain ⟨qt, qq, qw⟩ := q
    simp only [QualType.ty] at hf; subst hf
    rcases ptr_slice ht with ⟨_, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, h1, -⟩ | ⟨_, _, _, r, ps, -, h1⟩
    · cases h1
    · cases h1
    · simp [Slice.QualType.elem?, Slice.CType.slice?] at h1
    · cases h1; exact hnf r ps rfl

omit hA in
/-- `qIsPtr_obj` at the flag `vol`. -/
theorem qIsPtr_objAt {es : Array EnumInfo} {ty : QualType} (h : Typed.qIsPtr es ty vo = true) :
    ∃ q, ty.ty = .pointer q ∧ ∀ f, q.ty ≠ .function f := by
  cases vo
  · exact qIsPtr_obj h
  · have hp : ∃ τ, Slice.QualType.sliceV? es ty = some (.ptr τ) ∧ ∀ r ps, τ ≠ .fn r ps := by
      unfold Typed.qIsPtr at h
      split at h
      · cases h
      · rename_i τ hn hτ; exact ⟨τ, hτ, hn⟩
      · cases h
    obtain ⟨τ, hτ, hnf⟩ := hp
    obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_ty hτ
    rcases ctype_sliceV ht with ⟨_, -, -, h'⟩ | ⟨q, τ', rfl, h'⟩
    · cases h'
    · cases h'
      refine ⟨q, rfl, fun f hf => ?_⟩
      obtain ⟨qt, qq, qw⟩ := q
      simp only [QualType.ty] at hf; subst hf
      obtain ⟨r, ps, v, p⟩ := f
      obtain ⟨-, -, r', ps', -, -, h1⟩ := ctype_sliceV_fn ht
      cases h1; exact hnf _ _ rfl

/-- **An integer to pointer conversion** (admitted since #440 PR 3b): the
lowered `intToPtr` is C's `Conv.intToPtr`, to a pointer to an object type. -/
theorem head_intToPtr {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl cf fe : Bool} {rp} {fl₀ : Bool} (hP : StepPartsAt fl₀ bf) {e ty k n w s v n₁}
    (hg : GRAt L a bf (.op (.conv .intToPointer e cf fe rp) ty [k]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .intToPointer e cf fe rp) ty [k]) bf) (h : MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁) :
    HeadOKAt L a X G ρ m fl (.op (.conv .intToPointer e cf fe rp) ty [k]) n (.instr (.intToPtr ⟨n₁⟩ v)) []
      (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA hE h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨q, hty, hq⟩ : ∃ q, ty.ty = .pointer q ∧ ∀ f, q.ty ≠ .function f := by
    rcases tr_nodeFl ht (fun _ _ => rfl) (fun _ _ => rfl) with ⟨-, -, h⟩ | h
    · simp (config := { decide := true }) [Typed.nodeF, Slice.fltConvOk] at h
    · simp only [Typed.node', Bool.and_eq_true] at h; exact qIsPtr_objAt h.2
  exact HeadOKAt.instr rfl (fun ρ' m' hi => step_intToPtr hty hq hcu (hb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (hP.intToPtrStuck hty hq hn hcu)

end

/-! ### Heads proved apart, and calls -/

theorem head_steps {am mem : Bool} {fl : Bool}
    {H : ECtx → Cfg.Ctx → Cfg.Temps → C.Mem → C.RExpr → Nat → List St → Option AExpr → Nat → Prop}
    (hH : HeadStepsAt fl H) {k n s rest r n'} (hN : NodeEnv X G L a k m) (hE : X.P.enums = Y.P.enums) (hg : GRAt L a bf k) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ k bf)
    (h : H X G ρ m k n (s :: rest) r n') : HeadOKAt L a X G ρ m fl k n s rest r n' :=
  hH hN hE hg ht h

/-- A call is no instruction step: its head has none to take. -/
theorem head_call {fl : Bool} {k n dst callee sig vs r n'} :
    HeadOKAt L a X G ρ m fl k n (.instr (.call dst callee sig vs)) [] r n' :=
  ⟨fun _ _ _ h => by (cases h with | instr h => cases h), fun h => by cases h.1⟩

end

end VerifiedCC.Proof.Lower
