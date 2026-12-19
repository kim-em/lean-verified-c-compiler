/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Rules.Code

/-!
# Matching: what a match binds

Facts about `Pat.matchAt` and `Pat.matchI` for every pattern, used by the
tiler (`Backend/X64/Select.lean`: termination, and that a covering
pattern matches) and by its proof (`Proof/Select/Tiler.lean`):

* `matchAt_binds`, `matchI_binds`: a match has the pattern's holes and
  metadata (`Pat.Binds`);
* `matchTop_size`: a top-level match binds strict subterms;
* `matchAt_of_covers`, `matchI_of_covers`: a pattern that covers a
  signature matches every node of it;
* `matchAt_defined`, `matchI_defined`: where the flat semantics evaluates
  the matched node, it evaluates every hole.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Rules

open VerifiedCC.IR VerifiedCC.Bridge Select

/-! ### Binds -/

@[simp] theorem both_eq_some {x y : Option Match} {m : Match} :
    both x y = some m ↔ ∃ m₁, x = some m₁ ∧ ∃ m₂, y = some m₂ ∧ m₁ ++ m₂ = m := by
  cases x <;> cases y <;> simp [both]

@[simp] theorem withMeta_eq_some {ms : List MetaV} {x : Option Match} {m : Match} :
    withMeta ms x = some m ↔ ∃ m', x = some m' ∧ ⟨[], ms⟩ ++ m' = m := by
  cases x <;> simp [withMeta]

theorem matchAt_binds : ∀ (p : Pat) (t : Sty) (e : Expr t) (m : Match), p.matchAt t e = some m → p.Binds m := by
  intro p
  induction p with
  | expr => intro t e m h; simp only [Pat.matchAt, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | reg => intro t e m h; simp only [Pat.matchAt, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | addr =>
    intro t e m h
    cases t with
    | ptr => simp only [Pat.matchAt, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    | int | flt => cases e <;> simp [Pat.matchAt] at h
  | temp t' =>
    intro t e m h
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rename_i h'; subst h'; exact ⟨rfl, rfl⟩
    · cases h
  | const w' s' =>
    intro t e m h
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rename_i h'; obtain ⟨rfl, rfl⟩ := h'; exact ⟨rfl, rfl⟩
    · cases h
  | bin w' s' op' pa pb iha ihb | cmp w' s' op' pa pb iha ihb | shift _ _ _ _ _ pa pb iha ihb =>
    intro t e m h
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [both_eq_some] at h
      obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
      have b₁ := iha _ _ _ h₁
      have b₂ := ihb _ _ _ h₂
      exact ⟨by simp [Pat.holeKinds, b₁.1, b₂.1], by simp [Pat.metaKinds, b₁.2, b₂.2]⟩
    · cases h
  | fcmp _ _ pa pb iha ihb =>
    intro t e m h
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [both_eq_some] at h
      obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
      have b₁ := iha _ _ _ h₁
      have b₂ := ihb _ _ _ h₂
      exact ⟨by simp [Pat.holeKinds, b₁.1, b₂.1], by simp [Pat.metaKinds, b₁.2, b₂.2]⟩
    · cases h
  | un _ _ _ pa ih | lnot _ _ pa ih | conv _ _ _ _ pa ih | fneg _ pa ih | ftruth _ pa ih | itof _ _ _ pa ih
  | ftoi _ _ _ pa ih =>
    intro t e m h
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · have b := ih _ _ _ h; exact ⟨by simp [Pat.holeKinds, b.1], by simp [Pat.metaKinds, b.2]⟩
    · cases h
  | fconst _ =>
    intro t e m h
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    · cases h
  | sym | slot | null =>
    intro t e m h
    cases e <;> simp only [Pat.matchAt, reduceCtorEq, Option.some.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  | set | load | store | init | ptrAdd | ptrCmp | ptrDiff | ptrToInt | intToPtr | ptrTruth | copy | farith | fconv =>
    intro t e m h; cases e <;> simp [Pat.matchAt] at h

theorem matchE_binds {p : Pat} {t : Sty} {e : Expr t} {m : Match} (h : p.matchE e = some m) : p.Binds m :=
  matchAt_binds p t e m h

theorem matchI_binds {p : Pat} {i : IR.Instr} {m : Match} (h : p.matchI i = some m) : p.Binds m := by
  cases p <;> cases i <;> simp only [Pat.matchI, reduceCtorEq] at h
  all_goals (try (split at h <;> try contradiction))
  all_goals (try simp only [withMeta_eq_some, both_eq_some] at h)
  all_goals first
    | (have b₁ := matchE_binds h
       exact ⟨by simp [Pat.holeKinds, b₁.1], by simp [Pat.metaKinds, b₁.2]⟩)
    | (obtain ⟨m₁, h₁, rfl⟩ := h
       have b₁ := matchE_binds h₁
       exact ⟨by simp [Pat.holeKinds, b₁.1], by simp [Pat.metaKinds, MetaV.kind, b₁.2]⟩)
    | (obtain ⟨m', ⟨m₁, h₁, m₂, h₂, rfl⟩, rfl⟩ := h
       have b₁ := matchE_binds h₁
       have b₂ := matchE_binds h₂
       exact ⟨by simp [Pat.holeKinds, b₁.1, b₂.1], by simp [Pat.metaKinds, MetaV.kind, b₁.2, b₂.2]⟩)
    | (obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
       have b₁ := matchE_binds h₁
       have b₂ := matchE_binds h₂
       exact ⟨by simp [Pat.holeKinds, b₁.1, b₂.1], by simp [Pat.metaKinds, b₁.2, b₂.2]⟩)

/-! ### Instruction patterns -/

theorem matchAt_not_instr {p : Pat} {t : Sty} {e : Expr t} {m : Match} (h : p.matchAt t e = some m) :
    p.isInstr = false := by
  cases p <;> first | rfl | (cases e <;> simp [Pat.matchAt] at h)

theorem matchI_instr {p : Pat} {i : IR.Instr} {m : Match} (h : p.matchI i = some m) : p.isInstr = true := by
  cases p <;> first | rfl | (cases i <;> simp [Pat.matchI] at h)

/-- The destination the tiler gives a matched instruction is one for the
pattern. -/
theorem matchI_destFor {p : Pat} {i : IR.Instr} {m : Match} (h : p.matchI i = some m) : DestFor p (destOf i) := by
  cases p <;> cases i <;> simp [Pat.matchI] at h <;>
    simp [DestFor, Pat.defines, destOf, instrDst] <;> exact ⟨_, _, rfl⟩

theorem destFor_expr {p : Pat} {t : Sty} {e : Expr t} {m : Match} (h : p.matchAt t e = some m) : DestFor p .none := by
  have := matchAt_not_instr h
  cases p <;> simp_all [DestFor, Pat.defines, Pat.isInstr]

/-! ### Sizes -/

theorem Expr.sizeOf_pos {t : Sty} (e : Expr t) : 0 < sizeOf e := by
  cases e <;> simp <;> omega

theorem matchAt_size_le : ∀ (p : Pat) (t : Sty) (e : Expr t) (m : Match), p.matchAt t e = some m →
    ∀ b ∈ m.holes, b.size ≤ sizeOf e := by
  intro p
  induction p with
  | expr | reg =>
    intro t e m h b hb; simp only [Pat.matchAt, Option.some.injEq] at h; subst h
    simp only [List.mem_singleton] at hb; subst hb; simp [Bound.size]
  | addr =>
    intro t e m h b hb
    cases t with
    | ptr => simp only [Pat.matchAt, Option.some.injEq] at h; subst h; simp only [List.mem_singleton] at hb
             subst hb; simp [Bound.size]
    | int | flt => cases e <;> simp [Pat.matchAt] at h
  | temp t' | const _ _ =>
    intro t e m h b hb
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp only [List.mem_singleton] at hb; subst hb
      simp [Bound.size]
    · cases h
  | bin _ _ _ pa pb iha ihb | cmp _ _ _ pa pb iha ihb | shift _ _ _ _ _ pa pb iha ihb
  | fcmp _ _ pa pb iha ihb =>
    intro t e m h b hb
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [both_eq_some] at h
      obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
      simp only [Match.append_holes, List.mem_append] at hb
      rcases hb with hb | hb
      · have := iha _ _ _ h₁ b hb; simp; omega
      · have := ihb _ _ _ h₂ b hb; simp; omega
    · cases h
  | un _ _ _ pa ih | lnot _ _ pa ih | conv _ _ _ _ pa ih | fneg _ pa ih | ftruth _ pa ih | itof _ _ _ pa ih
  | ftoi _ _ _ pa ih =>
    intro t e m h b hb
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · have := ih _ _ _ h b hb; simp; omega
    · cases h
  | fconst _ =>
    intro t e m h b hb
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp at hb
    · cases h
  | sym | slot | null =>
    intro t e m h b hb
    cases e <;> simp only [Pat.matchAt, reduceCtorEq, Option.some.injEq] at h
    subst h; simp at hb
  | set | load | store | init | ptrAdd | ptrCmp | ptrDiff | ptrToInt | intToPtr | ptrTruth | copy | farith | fconv =>
    intro t e m h; cases e <;> simp [Pat.matchAt] at h

/-- A top-level match binds strict subterms (or no expression). -/
theorem matchTop_size {p : Pat} {t : Sty} {e : Expr t} {m : Match} (h : p.matchTop e = some m) :
    ∀ b ∈ m.holes, b.size < sizeOf e := by
  unfold Pat.matchTop at h
  split at h
  · cases h
  rename_i hany
  change p.matchAt t e = some m at h
  intro b hb
  cases p with
  | expr | reg => simp [Pat.anyAt] at hany
  | addr =>
    cases t with
    | ptr => simp [Pat.anyAt] at hany
    | int | flt => cases e <;> simp [Pat.matchAt] at h
  | temp _ | const _ _ =>
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    all_goals split at h
    all_goals cases h
    all_goals (simp at hb; subst hb; simp only [Bound.size]; exact Expr.sizeOf_pos _)
  | bin _ _ _ pa pb | cmp _ _ _ pa pb | shift _ _ _ _ _ pa pb | fcmp _ _ pa pb =>
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [both_eq_some] at h
      obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
      simp only [Match.append_holes, List.mem_append] at hb
      rcases hb with hb | hb
      · have := matchAt_size_le _ _ _ _ h₁ b hb; simp; omega
      · have := matchAt_size_le _ _ _ _ h₂ b hb; simp; omega
    · cases h
  | un _ _ _ pa | lnot _ _ pa | conv _ _ _ _ pa | fneg _ pa | ftruth _ pa | itof _ _ _ pa | ftoi _ _ _ pa =>
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · have := matchAt_size_le _ _ _ _ h b hb; simp; omega
    · cases h
  | fconst _ =>
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp at hb
    · cases h
  | sym | slot | null =>
    cases e <;> simp only [Pat.matchAt, reduceCtorEq, Option.some.injEq] at h
    subst h; simp at hb
  | set | load | store | init | ptrAdd | ptrCmp | ptrDiff | ptrToInt | intToPtr | ptrTruth | copy | farith | fconv =>
    cases e <;> simp [Pat.matchAt] at h

/-! ### Covering patterns match -/

theorem isSome_matchAt_of_any {p : Pat} {t : Sty} (h : p.anyAt t = true) (e : Expr t) :
    (p.matchAt t e).isSome = true := by
  cases p <;> cases t <;> simp [Pat.anyAt] at h <;> simp [Pat.matchAt]

theorem matchAt_any {p : Pat} {t : Sty} (h : p.anyAt t = true) (e : Expr t) : ∃ m, p.matchAt t e = some m :=
  Option.isSome_iff_exists.1 (isSome_matchAt_of_any h e)

theorem matchE_any {p : Pat} {t : Sty} (h : p.anyAt t = true) (e : Expr t) : ∃ m, p.matchE e = some m :=
  matchAt_any h e

@[simp] theorem isSome_both {x y : Option Match} : (both x y).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

@[simp] theorem isSome_withMeta {ms : List MetaV} {x : Option Match} : (withMeta ms x).isSome = x.isSome := by
  cases x <;> rfl

theorem sigOf_expr_ne_fixed {t : Sty} (e : Expr t) (f : FSig) : sigOf e ≠ .fixed f := by
  cases e <;> simp [sigOf]

/-- No expression has a refused signature: the table lowers every one. -/
theorem sigOf_expr_ne_refused {t : Sty} (e : Expr t) (r : RSig) : sigOf e ≠ .refused r := by
  cases e <;> simp [sigOf]

/-- An expression's signature is a table one. -/
theorem sigOf_expr_table {t : Sty} (e : Expr t) : ∃ s, sigOf e = .table s := by
  cases h : sigOf e with
  | table s => exact ⟨s, rfl⟩
  | fixed f => exact absurd h (sigOf_expr_ne_fixed e f)
  | refused r => exact absurd h (sigOf_expr_ne_refused e r)

/-- An instruction of a refused signature is a call, with a floating
result type. -/
theorem sigOf_refused_instrFltFree {i : IR.Instr} {r : RSig} (h : sigOf i = .refused r) :
    instrFltFree i = false := by
  cases i with
  | call d c g as =>
    rcases g with ⟨ps, _ | ⟨⟨w, s⟩ | _ | f⟩⟩ <;> cases c <;> simp [sigOf] at h <;>
      simp [instrFltFree, sigFltFree, Sty.isFlt]
  | _ => simp [sigOf] at h

/-- An instruction of a refused signature is a call. -/
theorem sigOf_refused_call {i : IR.Instr} {r : RSig} (h : sigOf i = .refused r) :
    ∃ d c g as, i = .call d c g as := by
  cases i with
  | call d c g as => exact ⟨d, c, g, as, rfl⟩
  | _ => simp [sigOf] at h

/-- A pattern that covers the signature of an expression matches it, at
the top level. -/
theorem matchTop_of_covers {p : Pat} {s : TSig} (hc : p.covers s = true) {t : Sty} {e : Expr t}
    (hs : sigOf e = .table s) : ∃ m, p.matchTop e = some m := by
  rw [← Option.isSome_iff_exists]
  cases e <;> simp only [sigOf, OpSig.table.injEq] at hs <;> subst hs <;> cases p <;>
    simp only [Pat.covers, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hc <;>
    simp only [Pat.matchTop, Pat.matchE, Pat.anyAt, Bool.false_eq_true, ↓reduceIte] <;>
    repeat (obtain ⟨hc, _⟩ := hc) <;> subst_vars <;> simp_all [Pat.matchAt, isSome_matchAt_of_any]

/-- A pattern that covers the signature of an instruction matches it. -/
theorem matchI_of_covers {p : Pat} {s : TSig} (hc : p.covers s = true) {i : IR.Instr}
    (hs : sigOf i = .table s) : ∃ m, p.matchI i = some m := by
  rw [← Option.isSome_iff_exists]
  have hcall : ∀ d c g as, sigOf (IR.Instr.call d c g as) ≠ .table s := by
    intro d c g as; cases c <;> simp only [sigOf] <;> split <;> simp
  cases i
  case call => exact absurd hs (hcall _ _ _ _)
  all_goals simp only [sigOf, OpSig.table.injEq] at hs
  all_goals subst hs
  all_goals cases p
  all_goals simp only [Pat.covers, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hc
  all_goals simp only [Pat.matchI, Pat.matchE]
  all_goals repeat (obtain ⟨hc, _⟩ := hc)
  all_goals subst_vars
  all_goals simp_all [isSome_matchAt_of_any]

/-! ### Defined holes -/

/-- The flat semantics evaluates a hole's expression or pointer. -/
def Bound.Defined (FL : FlatLayout) (fa : Cfg.FAct) : Bound → Prop
  | .expr _ e _ => ∃ v, fa.eval FL e = some v
  | .addr p => ∃ v, fa.eval FL p = some v
  | _ => True

/-- Every hole of a match is defined. -/
def Match.Defined (FL : FlatLayout) (fa : Cfg.FAct) (m : Match) : Prop := ∀ b ∈ m.holes, b.Defined FL fa

theorem Match.Defined.append {FL : FlatLayout} {fa : Cfg.FAct} {m₁ m₂ : Match} (h₁ : m₁.Defined FL fa)
    (h₂ : m₂.Defined FL fa) : (m₁ ++ m₂).Defined FL fa := by
  intro b hb
  simp only [Match.append_holes, List.mem_append] at hb
  rcases hb with hb | hb
  · exact h₁ b hb
  · exact h₂ b hb

theorem Match.Defined.nil_holes {FL : FlatLayout} {fa : Cfg.FAct} {m : Match} (h : m.holes = []) :
    m.Defined FL fa := by
  intro b hb; rw [h] at hb; cases hb

theorem Match.Defined.meta {FL : FlatLayout} {fa : Cfg.FAct} {ms : List MetaV} {m : Match} (h : m.Defined FL fa) :
    ((⟨[], ms⟩ : Match) ++ m).Defined FL fa :=
  Match.Defined.append (Match.Defined.nil_holes rfl) h

/-- Where the flat semantics evaluates a matched expression, it evaluates
every hole (it is strict: `Expr.feval` evaluates every operand). -/
theorem matchAt_defined (FL : FlatLayout) (fa : Cfg.FAct) :
    ∀ (p : Pat) (t : Sty) (e : Expr t) (m : Match), p.matchAt t e = some m →
      ∀ v, fa.eval FL e = some v → m.Defined FL fa := by
  intro p
  induction p with
  | expr | reg =>
    intro t e m h v hv b hb; simp only [Pat.matchAt, Option.some.injEq] at h; subst h
    simp only [List.mem_singleton] at hb; subst hb; exact ⟨v, hv⟩
  | addr =>
    intro t e m h v hv b hb
    cases t with
    | ptr => simp only [Pat.matchAt, Option.some.injEq] at h; subst h; simp only [List.mem_singleton] at hb
             subst hb; exact ⟨v, hv⟩
    | int | flt => cases e <;> simp [Pat.matchAt] at h
  | temp t' | const _ _ =>
    intro t e m h v hv b hb
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp only [List.mem_singleton] at hb; subst hb
      trivial
    · cases h
  | bin _ _ _ pa pb iha ihb | cmp _ _ _ pa pb iha ihb | shift _ _ _ _ _ pa pb iha ihb
  | fcmp _ _ pa pb iha ihb =>
    intro t e m h v hv
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [both_eq_some] at h
      obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
      simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, -⟩ := hv
      exact (iha _ _ _ h₁ va hva).append (ihb _ _ _ h₂ vb hvb)
    · cases h
  | un _ _ _ pa ih | lnot _ _ pa ih | conv _ _ _ _ pa ih | fneg _ pa ih | ftruth _ pa ih | itof _ _ _ pa ih
  | ftoi _ _ _ pa ih =>
    intro t e m h v hv
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, -⟩ := hv
      exact ih _ _ _ h va hva
    · cases h
  | fconst _ =>
    intro t e m h v hv
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Match.Defined.nil_holes rfl
    · cases h
  | sym | slot | null =>
    intro t e m h v hv
    cases e <;> simp only [Pat.matchAt, reduceCtorEq, Option.some.injEq] at h
    subst h; exact Match.Defined.nil_holes rfl
  | set | load | store | init | ptrAdd | ptrCmp | ptrDiff | ptrToInt | intToPtr | ptrTruth | copy | farith | fconv =>
    intro t e m h; cases e <;> simp [Pat.matchAt] at h

theorem matchE_defined {FL : FlatLayout} {fa : Cfg.FAct} {p : Pat} {t : Sty} {e : Expr t} {m : Match}
    (h : p.matchE e = some m) {v : BitVec t.width} (hv : fa.eval FL e = some v) :
    m.Defined FL fa :=
  matchAt_defined FL fa p t e m h v hv

/-- Where the flat semantics runs a matched instruction, it evaluates
every hole. -/
theorem matchI_defined {FL : FlatLayout} {fa : Cfg.FAct} {R W : Nat → Bool} {mem : Mx.FMem} {p : Pat}
    {i : IR.Instr} {m : Match} (h : p.matchI i = some m) {r : FTemps × Mx.FMem}
    (hi : fa.instr FL R W mem i = some r) : m.Defined FL fa := by
  cases p <;> cases i <;> simp only [Pat.matchI, reduceCtorEq] at h
  all_goals (try (split at h <;> try contradiction))
  all_goals (try simp only [withMeta_eq_some, both_eq_some] at h)
  all_goals simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
  all_goals first
    | (obtain ⟨v, hv, -⟩ := hi
       first
        | exact matchE_defined h hv
        | (obtain ⟨m₁, h₁, rfl⟩ := h; exact (matchE_defined h₁ hv).meta))
    | (obtain ⟨v, hv, w, hw, -⟩ := hi
       first
        | (obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
           exact (matchE_defined h₁ hv).append (matchE_defined h₂ hw))
        | (obtain ⟨m', ⟨m₁, h₁, m₂, h₂, rfl⟩, rfl⟩ := h
           exact ((matchE_defined h₁ hv).append (matchE_defined h₂ hw)).meta))

end VerifiedCC.Backend.X64.Rules
