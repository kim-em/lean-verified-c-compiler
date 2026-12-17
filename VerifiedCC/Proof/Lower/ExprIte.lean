/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDoneCond

/-!
# The own code of `&&`, `||` and `?:`

`StepParts.cond : HeadSteps CondHead`, as `cond_heads`; at either flag,
`cond_headsAt`. The first operand's code has run, then:

* the truth value's `CondRAt` code. For a pointer, its `ptrTruth` takes
  the node to its ready state (`MRAt.logAndReady`, …), while C catches up
  on the operand; a floating value (with `floats`) has no code, its
  `ftruth` being the condition (`ready_ftruth`);
* the lowered `ite` from the ready state. This is C's first rule of the
  node (`Red.logAndL`, `Red.logOrL`, `Red.condL`: `ite_logAnd`, …).

When there is no lowered step, the value has no truth value, and the
node has no rule.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

theorem AdvAt.pre {fl : Bool} {ρ' : Cfg.Temps} {k k₁ : C.RExpr} {m' : C.Mem} {n code r n'} (h : RStar L a k m k₁ m) :
    AdvAt X L a G fl ρ' k₁ m m' n code r n' → AdvAt X L a G fl ρ' k m m' n code r n'
  | .inl hw => .inl (hw.pre h)
  | .inr ⟨k', hs, hm⟩ => .inr ⟨k', hs.pre h, hm⟩

theorem AdvAt.ctx1 {fl : Bool} {ρ' : Cfg.Temps} {nd ty} {k k₁ : C.RExpr} {m' : C.Mem} {n code r n'} (h : RStar L a k m k₁ m) :
    AdvAt X L a G fl ρ' (.op nd ty [k₁]) m m' n code r n' → AdvAt X L a G fl ρ' (.op nd ty [k]) m m' n code r n' :=
  AdvAt.pre (h.ctx (isCtx_one nd ty))

/-- The nodes whose first rule branches on the truth value. -/
def SeqNode : ExprNode → Prop
  | .logAnd .. | .logOr .. | .cond .. => True
  | _ => False

/-- A sequenced node at a value with no truth value has no rule. -/
theorem seq_wrongsD {nd ty} {w : C.Val} {fp} (hnd : SeqNode nd) (ht : C.truth m w = none) :
    Wrongs L a (.op nd ty [.val w fp]) m := by
  cases nd <;> simp only [SeqNode] at hnd <;>
    refine Wrongs.of_nored (inSlice1 rfl trivial) ?_ <;> rintro ⟨r', m', hr⟩ <;> cases hr <;>
    first | exact absurd (List.mem_of_getElem? ‹_ = some (C.RExpr.pend _ _)›) (by simp) | simp_all

/-- **A floating condition is ready**: `ftruth x` is the C truth value
of `x`'s value, 1 or 0 (C17 6.3.1.2, 6.8.4.1p2: a NaN is true, `-0.0`
false). -/
theorem eval_ftruth {f : C.FFmt} {x : Expr (.flt f)} {w : C.Val} {b : Bool}
    (hv : ValR G ρ w (some ⟨.flt f, x⟩)) (ht : C.truth m w = some b) :
    (Expr.ftruth x).eval G ρ = some (.int (if b then 1 else 0)) := by
  obtain ⟨he, hty⟩ := hv
  simp only [Expr.eval, he]
  cases w <;> simp_all [C.truth, TyOK, isFltOf]

/-- The value of `ftruth x` is the C truth value of `x`'s. -/
theorem ftruth_eval {f : C.FFmt} {x : Expr (.flt f)} {w val : C.Val} (hx : x.eval G ρ = some w)
    (he : (Expr.ftruth x).eval G ρ = some val) : ∃ b, C.truth m w = some b ∧ val = .int (if b then 1 else 0) := by
  simp only [Expr.eval, hx] at he
  split at he
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨b, ?_, rfl⟩
    cases w <;> simp_all [C.truth, C.fltTruth]
  · cases he

theorem ready_ftruth {f : C.FFmt} {x : Expr (.flt f)} {w : C.Val} {b : Bool}
    (hv : ValR G ρ w (some ⟨.flt f, x⟩)) (ht : C.truth m w = some b) : Ready G ρ m w ⟨.b32, true, .ftruth x⟩ :=
  ⟨if b then 1 else 0, b, eval_ftruth hv ht, by cases b <;> rfl, ht⟩

/-- **From a non-ready node to its ready state**: C catches up on the
first operand; the `CondR` code runs, then the `ite`. -/
theorem head_of_readyD {fl : Bool} {nd ty ka n va n₁ cc cv n₂ ite rr n'} {s : St} {rest : List St} (hnd : SeqNode nd)
    (hmr : MRAt X G ρ m fl ka n [] (some va) n₁) (hcr : CondRAt fl va n₁ cc cv n₂) (hcu : CU L a G ρ ka m (some va))
    (hc : s :: rest = cc ++ [ite])
    (hready : ∀ w fp, Ready G ρ m w cv → n ≤ n₂ →
      (∀ ρ' m' s', CodeStep G ρ m ite ρ' m' s' → AdvAt X L a G fl ρ' (.op nd ty [.val w fp]) m m' n (flatS s' ++ []) rr n') ∧
        (CodeStuck G ρ m ite → Wrongs L a (.op nd ty [.val w fp]) m))
    (hmrR : ∀ ρ₁ w fp, Ready G ρ₁ m w cv → n ≤ n₂ → MRAt X G ρ₁ m fl (.op nd ty [.val w fp]) n [ite] rr n') :
    (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' → AdvAt X L a G fl ρ' (.op nd ty [ka]) m m' n (flatS s' ++ rest) rr n') ∧
      (CodeStuck G ρ m s → Wrongs L a (.op nd ty [ka]) m) := by
  have hb₁ := (MRAt.bounds hmr).1
  rcases hcu with ⟨w, fp, hs, hv⟩ | hw
  rotate_left
  · exact ⟨fun _ _ _ _ => .inl (hw.ctx (isCtx_one nd ty)), fun _ => hw.ctx (isCtx_one nd ty)⟩
  cases hcr with
  | @int _ wb sg ev =>
    simp only [List.nil_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases ht : C.truth m w with
    | none =>
      exact ⟨fun _ _ _ _ => .inl ((seq_wrongsD hnd ht).pre (hs.ctx (isCtx_one nd ty))),
        fun _ => (seq_wrongsD hnd ht).pre (hs.ctx (isCtx_one nd ty))⟩
    | some b =>
      obtain ⟨z, rfl⟩ := int_of_truthD hv.2 ht
      obtain ⟨h₁, h₂⟩ := hready _ fp ⟨z, b, hv.1, ht, ht⟩ hb₁
      exact ⟨fun ρ' m' s' h => AdvAt.ctx1 hs (h₁ ρ' m' s' h), fun h => (h₂ h).pre (hs.ctx (isCtx_one nd ty))⟩
  | @flt f x _ =>
    simp only [List.nil_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases ht : C.truth m w with
    | none =>
      exact ⟨fun _ _ _ _ => .inl ((seq_wrongsD hnd ht).pre (hs.ctx (isCtx_one nd ty))),
        fun _ => (seq_wrongsD hnd ht).pre (hs.ctx (isCtx_one nd ty))⟩
    | some b =>
      obtain ⟨h₁, h₂⟩ := hready _ fp (ready_ftruth hv ht) hb₁
      exact ⟨fun ρ' m' s' h => AdvAt.ctx1 hs (h₁ ρ' m' s' h), fun h => (h₂ h).pre (hs.ctx (isCtx_one nd ty))⟩
  | @ptr _ p =>
    simp only [List.singleton_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun ρ' m' s' h => ?_, fun h => ?_⟩
    · cases h with
      | instr hi =>
        cases hi with
        | @ptrTruth _ _ _ v₀ b₀ he htr =>
          rw [hv.1] at he; cases he
          refine .inr ⟨_, (hs.ctx (isCtx_one nd ty)).toB, ?_⟩
          exact hmrR _ w fp ⟨if b₀ then 1 else 0, b₀, eval_temp_set, by cases b₀ <;> rfl, htr⟩ (by omega)
    · obtain ⟨-, hno⟩ := h
      cases ht : C.truth m w with
      | none => exact (seq_wrongsD hnd ht).pre (hs.ctx (isCtx_one nd ty))
      | some b => exact absurd ⟨_, _, .ptrTruth hv.1 ht⟩ hno

/-- The `ite` of a ready node has a step: its condition has a truth value. -/
theorem ready_not_stuckD {w : C.Val} {cv : (w : Bits) × (s : Bool) × Expr (.int w s)} {s₁ s₂ : St}
    (hr : Ready G ρ m w cv) (h : CodeStuck G ρ m (.ite cv.2.2 s₁ s₂)) : False := by
  obtain ⟨z, b, hz, htz, -⟩ := hr
  have := h _ hz
  rw [htz] at this; cases this

section Nodes
variable {fl : Bool} {x y : Ast.Expr} {ty : QualType} {w : C.Val} {fp : C.Footprint} {n n₂ n₃ : Nat}
  {cv : (w : Bits) × (s : Bool) × Expr (.int w s)} {cb : List St} {vb : AExpr} {sb : St}

theorem logAnd_ready (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hy : LowRAt X fl y (n₂ + 1) cb (some vb) n₃)
    (hsb : TruthRAt ⟨n₂⟩ fl vb sb) :
    (∀ ρ' m' s', CodeStep G ρ m
        (.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))) ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.logAnd x y) ty [.val w fp]) m m' n (flatS s' ++ []) (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃) ∧
    (CodeStuck G ρ m
        (.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))) →
      Wrongs L a (.op (.logAnd x y) ty [.val w fp]) m) := by
  have hat : Atoms (cb ++ [sb]) := (lowR_atoms hy).append (by cases hsb <;> rfl)
  refine ⟨fun ρ' m' s' h => ?_, fun h => (ready_not_stuckD hr h).elim⟩
  obtain ⟨wb, sg, ce⟩ := cv
  cases h with
  | @ite _ _ _ _ _ _ b hv hb =>
    obtain ⟨hred, hm⟩ := ite_logAnd (L := L) (a := a) (m₀ := m) (x := x) (ty := ty) (fp := fp) hr hn hy hsb hv hb
    refine .inr ⟨_, RStarB.red hred, ?_⟩
    cases b <;> simpa [flatS, Atoms.seqList hat] using hm

theorem logOr_ready (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hy : LowRAt X fl y (n₂ + 1) cb (some vb) n₃)
    (hsb : TruthRAt ⟨n₂⟩ fl vb sb) :
    (∀ ρ' m' s', CodeStep G ρ m
        (.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))) ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.logOr x y) ty [.val w fp]) m m' n (flatS s' ++ []) (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃) ∧
    (CodeStuck G ρ m
        (.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))) →
      Wrongs L a (.op (.logOr x y) ty [.val w fp]) m) := by
  have hat : Atoms (cb ++ [sb]) := (lowR_atoms hy).append (by cases hsb <;> rfl)
  refine ⟨fun ρ' m' s' h => ?_, fun h => (ready_not_stuckD hr h).elim⟩
  obtain ⟨wb, sg, ce⟩ := cv
  cases h with
  | @ite _ _ _ _ _ _ b hv hb =>
    obtain ⟨hred, hm⟩ := ite_logOr (L := L) (a := a) (m₀ := m) (x := x) (ty := ty) (fp := fp) hr hn hy hsb hv hb
    refine .inr ⟨_, RStarB.red hred, ?_⟩
    cases b <;> simpa [flatS, Atoms.seqList hat] using hm

theorem condVoid_ready {Y : Typed.Ctx} {c : Ast.Expr} {cc : ValueCat} {l : SrcPos} {ca cb' : List St}
    {ra rb : Option AExpr} {n₄ : Nat} (hsrc : SrcTAt Y fl (.mk (.cond c x y) ty cc l)) (hvt : ty.ty = .void)
    (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hx : LowRAt X fl x n₂ ca ra n₃) (hy : LowRAt X fl y n₃ cb' rb n₄) :
    (∀ ρ' m' s', CodeStep G ρ m (.ite cv.2.2 (seqList ca) (seqList cb')) ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.cond c x y) ty [.val w fp]) m m' n (flatS s' ++ []) none n₄) ∧
    (CodeStuck G ρ m (.ite cv.2.2 (seqList ca) (seqList cb')) → Wrongs L a (.op (.cond c x y) ty [.val w fp]) m) := by
  refine ⟨fun ρ' m' s' h => ?_, fun h => (ready_not_stuckD hr h).elim⟩
  obtain ⟨wb, sg, ce⟩ := cv
  cases h with
  | @ite _ _ _ _ _ _ b hv hb =>
    obtain ⟨hred, hm⟩ := ite_condVoid (L := L) (a := a) (m₀ := m) (fp := fp) hsrc hvt hr hn hx hy hv hb
    refine .inr ⟨_, RStarB.red hred, ?_⟩
    cases b <;> simpa [Atoms.seqList (lowR_atoms hx), Atoms.seqList (lowR_atoms hy)] using hm

theorem condVal_ready {c : Ast.Expr} {t : Sty} {ca cb' : List St} {ea eb : Expr t} {n₄ : Nat} (hvt : ty.ty ≠ .void)
    (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hx : LowRAt X fl x (n₂ + 1) ca (some ⟨t, ea⟩) n₃)
    (hy : LowRAt X fl y n₃ cb' (some ⟨t, eb⟩) n₄) :
    (∀ ρ' m' s', CodeStep G ρ m (.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
        (seqList (cb' ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))) ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.cond c x y) ty [.val w fp]) m m' n (flatS s' ++ []) (some ⟨t, .temp ⟨n₂⟩⟩) n₄) ∧
    (CodeStuck G ρ m (.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
        (seqList (cb' ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))) →
      Wrongs L a (.op (.cond c x y) ty [.val w fp]) m) := by
  refine ⟨fun ρ' m' s' h => ?_, fun h => (ready_not_stuckD hr h).elim⟩
  obtain ⟨wb, sg, ce⟩ := cv
  cases h with
  | @ite _ _ _ _ _ _ b hv hb =>
    obtain ⟨hred, hm⟩ := ite_condVal (L := L) (a := a) (m₀ := m) (fp := fp) hvt hr hn hx hy hv hb
    refine .inr ⟨_, RStarB.red hred, ?_⟩
    have ha := Atoms.seqList ((lowR_atoms hx).append (.instr (.set (⟨n₂⟩ : Temp t) ea)))
    have hb' := Atoms.seqList ((lowR_atoms hy).append (.instr (.set (⟨n₂⟩ : Temp t) eb)))
    cases b <;> simpa [ha, hb'] using hm

end Nodes

end

/-- **The own code of `&&`, `||` and `?:`**, at either flag. -/
theorem cond_headsAt (fl : Bool) : HeadStepsAt fl (fun X G ρ m => CondHeadAt X G ρ m fl) := by
  intro L a X G Y ρ m k n s rest r n' henv hg ht hh
  generalize hc : s :: rest = code at hh
  cases hh with
  | logAnd hmr hcr hy hsb =>
    obtain ⟨-, hg', ht'⟩ := kid1 hg ht
    exact head_of_readyD trivial hmr hcr (MRAt.catchUp henv.atom hmr rfl hg' ht') hc
      (fun w fp hr hn => logAnd_ready hr hn hy hsb) (fun _ w fp hr hn => .logAndReady hr hn hy hsb)
  | logOr hmr hcr hy hsb =>
    obtain ⟨-, hg', ht'⟩ := kid1 hg ht
    exact head_of_readyD trivial hmr hcr (MRAt.catchUp henv.atom hmr rfl hg' ht') hc
      (fun w fp hr hn => logOr_ready hr hn hy hsb) (fun _ w fp hr hn => .logOrReady hr hn hy hsb)
  | condVoid hvt hmr hcr hx hy =>
    obtain ⟨-, hg', ht'⟩ := kid1 hg ht
    obtain ⟨⟨c', l', hsrc⟩, -⟩ := tr_op ht
    exact head_of_readyD trivial hmr hcr (MRAt.catchUp henv.atom hmr rfl hg' ht') hc
      (fun w fp hr hn => condVoid_ready hsrc hvt hr hn hx hy) (fun _ w fp hr hn => .condVoidReady hvt hr hn hx hy)
  | condVal hvt hmr hcr hst hx hy =>
    obtain ⟨-, hg', ht'⟩ := kid1 hg ht
    exact head_of_readyD trivial hmr hcr (MRAt.catchUp henv.atom hmr rfl hg' ht') hc
      (fun w fp hr hn => condVal_ready hvt hr hn hx hy) (fun _ w fp hr hn => .condValReady hvt hr hn hst hx hy)
  | logAndReady hr hn hy hsb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    exact logAnd_ready hr hn hy hsb
  | logOrReady hr hn hy hsb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    exact logOr_ready hr hn hy hsb
  | condVoidReady hvt hr hn hx hy =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨⟨c', l', hsrc⟩, -⟩ := tr_op ht
    exact condVoid_ready hsrc hvt hr hn hx hy
  | condValReady hvt hr hn _ hx hy =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    exact condVal_ready hvt hr hn hx hy

/-- **The own code of `&&`, `||` and `?:`.** -/
theorem cond_heads : HeadSteps CondHead := cond_headsAt false

end VerifiedCC.Proof.Lower
