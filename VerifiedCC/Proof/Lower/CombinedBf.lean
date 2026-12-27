/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Combined
import VerifiedCC.Proof.Lower.BfHead

/-!
# A bit-field compound assignment and `++`/`--`, between the lowered load and store

Bit-fields, PR BF-4b-iii-c-1 (docs/design/BITFIELDS.md). `Red.bfCompound`
(a compound assignment in an integer computation type; a floating one is
`Red.bfFCompound`, BF-7's) and `Red.bfIncDec` read, compute and write a
bit-field in one C step;
their lowering (`OwnAt.bfcompound`, `OwnAt.bfincDec`) is a `bfload`,
three `set`s, a `bfstore` and the read-back `bfload` (`bfFin`). Between
the lowered `bfload` and the `bfstore` C has not stepped: the C memory is
the one before the combined step, and the lowered temporaries hold what
the code has computed so far, the stages of `CompStageW` with `bfFin` as
the final code (`BfCompStage`: the final code `bfFin`, the `bfstore` and
the read-back `bfload`; an integer compound assignment's is the `store`
alone, `compSets`). `BfMidH` records that state, with
C's read of the field (the read the lowered `bfload` made). The lemmas:

* each `set` continues the stages (`bfStage_step`, from
  `compStageW_step`);
* the lowered `bfstore` is the C step (`bfStage_store`,
  `bfIncStage_store`: `Red.bfCompound`, `Red.bfIncDec` with the
  `bfstore`'s write), with the facts the read-back needs in the memory
  the read left (`bfRead_facts`: the field still designated, its bytes
  with no volatile bit, the pointer's choice committed); or the redex is
  undefined;
* an instruction with no step makes the redex undefined
  (`bfStage_stuck`, then `bfcompound_wrong` or `bfincDec_wrong`).

Undefined behaviour of the redex is `RedWrong` in the memory before the
combined step, by `RedUB.bitField` in the memory with the read's
addresses fixed in advance (`bfRead_placed`, as `load_placed` is for a
scalar read; `Mem.RevealMore`), where the read has one result, the
lowered one, which has no completion (`BfCompTail`, `BfIncTail`; their
lowered forms `bfCompTail_iff`, `bfIncTail_iff`), or the conflict check
fails. A read of an indeterminate field (`.undef`) has no completion
(`Conv` and `Red.bfIncDec` ask an integer), so no case here depends on how
an indeterminate store is treated (ledger 236). The conflict check
(`C.BFCompoundNoConflict`) is consulted at the `bfstore`, not at the
`bfload`: C has not stepped before, and a failed check makes the redex
undefined from the start.

The `bfload` itself, from the operands' match to `BfMidH`, is
`ExprMidEnterBf`'s.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.C.Mem

/-- The final code of a bit-field compound assignment or `++`/`--`, after
its three `set`s (`OwnAt.bfcompound`, `OwnAt.bfincDec`): the `bfstore`
of the converted result and the read-back `bfload`. -/
abbrev bfFin (n₂ : Nat) (a : Expr .ptr) (bf : BitFieldLayout) (sz : Nat) (w : Bits) (s : Bool) : List St :=
  [.instr (.bfstore a (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bf sz false),
    .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) a bf sz)]

/-- **A bit-field read with its addresses fixed**: revealing in advance
what the read revealed (`fillAddr m m₁`, which `Mem.RevealMore` reaches),
every read there has the same result (as `load_placed`): uniqueness, not
existence. -/
theorem bfRead_placed {m m₁ : C.Mem} {q : C.Ptr} {bf : BitFieldLayout} {b : C.BlockId} {o : Nat} {x : C.Val}
    (h : (m.commit q true).BFRead bf b o m₁ x) :
    C.Mem.RevealMore m (fillAddr m m₁) ∧
      ∀ m₁' x', ((fillAddr m m₁).commit q true).BFRead bf b o m₁' x' → m₁' = m₁ ∧ x' = x := by
  cases h with
  | @mk blk _ hb he =>
    have hpe : PlaceEq (m.commit q true) m := ⟨fun b => by rw [commit_blocks], by
      unfold C.Mem.commit; split
      · split <;> rfl
      · rfl⟩
    refine ⟨exposeFrags_more he m hpe, fun m₁' x' h' => ?_⟩
    rw [fillAddr_commit] at h'
    cases h' with
    | mk hb' he' =>
      rw [fillAddr_some hb] at hb'; cases hb'
      obtain rfl := exposeFrags_fill he _ he'
      exact ⟨rfl, rfl⟩

section
variable {L : C.Linked} {A : C.Act} {m : C.Mem}

/-- **A successful `C.Red` reduction of a bit-field compound assignment
whose operands are settled, of an integer right operand and an integer
computation**, is `Red.bfCompound`'s: its object, layout, writability,
conflict checks, read, arithmetic and write. -/
theorem red_bfCompound_inv {op : ArithOp} {k : ArithKind} {l r : Ast.Expr} {ct : QualType} {tc fc : ConvKind} {fe : Bool}
    {ty x c i bty q f₁ y f₂ r' m'}
    (hk : (C.arithIntOf k).isSome)
    (h : C.Red ⟨L, A⟩ (.op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc q f₁], .val (.int y) f₂]) m r' m') :
    ∃ bf b o blk m₁ v m₂ a s w z m₃ z', C.BFAt (L.comps A.unit) m c i q bf b o ∧ m.blocks b = some blk ∧
      blk.BFWritable bf o ∧ C.BFCompoundNoConflict f₁ bf b o f₂ ∧ (m.commit q true).BFRead bf b o m₁ v ∧
      C.Conv L.target (L.prog A.unit) m₁ tc l.ty.ty ct.ty v m₂ (.int a) ∧ C.arithIntOf k = some (s, w) ∧
      C.intArith op s w a y = some z ∧ C.Conv L.target (L.prog A.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ (.int z') ∧
      m₃.BFWrite bf b o z' m' ∧ ¬ C.BFClash (f₁ ++ f₂) bf b o ∧
      r' = .val (.int (C.bfWrap bf z')) (f₁ ++ f₂ ++ C.bfFoot bf false b o ++ C.bfFoot bf true b o) := by
  cases h with
  | bfCompound _ hat hb hwr hnc hrd hc₁ hak hi hc₂ hw hcl =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hat, hb, hwr, hnc, hrd, hc₁, hak, hi, hc₂, hw, hcl, rfl⟩
  | bfFCompound _ _ _ _ _ _ _ hf => cases k <;> simp [C.arithIntOf, C.arithFltOf] at hk hf
  | @pendLift _ _ _ j _ _ _ _ hi => rcases j with _ | _ | j <;> simp at hi

/-- **A successful `C.Red` reduction of a bit-field `++`/`--` whose
designator is settled** is `Red.bfIncDec`'s. -/
theorem red_bfIncDec_inv {pre inc : Bool} {l : Ast.Expr} {k : ArithKind} {ct : QualType} {fe : Bool}
    {ty x c i bty q fp r' m'}
    (h : C.Red ⟨L, A⟩ (.op (.incDec pre inc l k ct fe) ty [.op (.bitField x c i) bty [.loc q fp]]) m r' m') :
    ∃ bf b o blk m₁ v kl kc s w rr, C.BFAt (L.comps A.unit) m c i q bf b o ∧ m.blocks b = some blk ∧
      blk.BFWritable bf o ∧ l.ty.ty = .int kl ∧ ct.ty = .int kc ∧ C.arithIntOf k = some (s, w) ∧
      (m.commit q true).BFRead bf b o m₁ (.int v) ∧
      C.intArith (if inc then .add else .sub) s w (C.convInt L.target kc v) 1 = some rr ∧
      m₁.BFWrite bf b o (C.convInt L.target kl rr) m' ∧ ¬ C.BFClash fp bf b o ∧
      r' = .val (.int (if pre then C.bfWrap bf (C.convInt L.target kl rr) else v))
        (fp ++ C.bfFoot bf false b o ++ C.bfFoot bf true b o) := by
  cases h with
  | bfIncDec _ hat hb hwr hkl hkc hak hrd hi hw hcl =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hat, hb, hwr, hkl, hkc, hak, hrd, hi, hw, hcl, rfl⟩
  | pendLift _ hi => simp at hi

/-- Two `C.BFAt`s of one member, through pointers that normalize alike,
are of one layout, object and offset. -/
theorem bfAt_same {cs : Array Composite} {m m' : C.Mem} {c i : Nat} {q : C.Ptr} {bf bf' : BitFieldLayout}
    {b b' : C.BlockId} {o o' : Nat} (h : C.BFAt cs m c i q bf b o) (h' : C.BFAt cs m' c i q bf' b' o')
    (hn : m'.norm q = m.norm q) : bf' = bf ∧ b' = b ∧ o' = o := by
  obtain ⟨mb, sz, k, hm, hmb, -, hsz, hres⟩ := h
  obtain ⟨mb', sz', k', hm', hmb', -, hsz', hres'⟩ := h'
  rw [hm] at hm'; cases hm'; rw [hmb] at hmb'; cases hmb'
  rw [hn] at hres'
  obtain ⟨rfl, rfl⟩ := resolve_det hres hres'
  exact ⟨rfl, rfl, rfl⟩

/-- The memory a field's read left: the composite still resolves at the
same object, the pointer's choice is committed, the field's bytes still
have no volatile bit, and the accessed block `b` is there, as writable
at the field as before (the read changes only its address and flags). -/
theorem bfRead_facts {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s))
    {m : C.Mem} {q : C.Ptr} {b o} (hat : C.BFAt cs m c i q bf b o)
    (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf)) {m₁ v}
    (hrd : (m.commit q true).BFRead bf b o m₁ v) :
    C.BFAt cs m₁ c i q bf b o ∧ m₁.commit q true = m₁ ∧ NoVolHit m₁ b (o + C.bfCoverOff bf) (C.bfCoverLen bf) ∧
      ∀ blk, m.blocks b = some blk → ∃ blk', m₁.blocks b = some blk' ∧ (blk'.BFWritable bf o ↔ blk.BFWritable bf o) := by
  obtain ⟨-, -, -, hsz, -, h0, -, -, hcov⟩ := bfAcc_spec hacc
  obtain ⟨mb, sz', k, hm, hmb, hty, hsz', hres⟩ := hat
  rw [hsz] at hsz'; cases hsz'
  have hpos : 0 < sz := by simp only [C.bfCoverLen] at hcov; omega
  have rc := Bridge.resolve_commit hpos hres
  cases hrd with
  | mk hb he =>
    have hg := Bridge.exposeFrags_grow he
    have hk₀ : Bridge.Keeps m (m.commit q true) := Bridge.Keeps.ofBlocks (Bridge.commit_blocks' m q true)
    refine ⟨⟨mb, sz, k, hm, hmb, hty, hsz, ?_⟩, commit_again (m := m) (s' := true) hg.amb hg.rep,
      noVolHit_keeps (hk₀.trans (Bridge.Keeps.ofGrow hg)) hnv, fun blk hb₀ => ?_⟩
    · rw [hg.norm]; exact resolve_keeps (Bridge.Keeps.ofGrow hg) rc
    · obtain ⟨ad, e, sh, hb₁, -⟩ := hg.same b blk (by rw [Bridge.commit_blocks']; exact hb₀)
      exact ⟨_, hb₁, Iff.rfl⟩

/-- The redex of a bit-field compound assignment, its operands settled. -/
abbrev bfcompRedex (op : ArithOp) (k : ArithKind) (l r : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (fe : Bool)
    (ty : QualType) (x : Ast.Expr) (c i : Nat) (bty : QualType) (q : C.Ptr) (f₁ : C.Footprint) (y : Int)
    (f₂ : C.Footprint) : C.RExpr :=
  .op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc q f₁], .val (.int y) f₂]

/-- The premises of `Red.bfCompound` beyond the field's designation, its
read of `x` into `m₁` and `C.BFCompoundNoConflict` (which the callers
take separately): the block, in the memory `m` before the read, writable
at the field; the conversions and arithmetic; the write from `m₁`'s
successor; and no clash. -/
def BfCompTail (L : C.Linked) (A : C.Act) (op : ArithOp) (k : ArithKind) (l : Ast.Expr) (ct : QualType) (tc fc : ConvKind)
    (y : Int) (f₁ f₂ : C.Footprint) (bf : BitFieldLayout) (b : C.BlockId) (o : Nat) (m m₁ : C.Mem) (x : C.Val) : Prop :=
  ∃ blk m₂ a s w z m₃ z' m₄, m.blocks b = some blk ∧ blk.BFWritable bf o ∧
    C.Conv L.target (L.prog A.unit) m₁ tc l.ty.ty ct.ty x m₂ (.int a) ∧ C.arithIntOf k = some (s, w) ∧
    C.intArith op s w a y = some z ∧ C.Conv L.target (L.prog A.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ (.int z') ∧
    m₃.BFWrite bf b o z' m₄ ∧ ¬ C.BFClash (f₁ ++ f₂) bf b o

/-- **A bit-field compound assignment is undefined** if the result `x`
of its read has no completion (`BfCompTail`), or its conflict check
fails: in the memory with the read's addresses fixed (`bfRead_placed`)
it has no step (`RedUB.bitField`). -/
theorem bfcompound_wrong {op : ArithOp} {k : ArithKind} {l r : Ast.Expr} {ct : QualType} {tc fc : ConvKind} {fe : Bool}
    {ty x c i bty q f₁ y f₂ bf b o m₁ v}
    (hbv : bty.quals.volatile = false) (hbk : ∃ kb, bty.ty = .int kb) (hk : (C.arithIntOf k).isSome)
    (hkl : ∃ kl, l.ty.ty = .int kl) (hkc : ∃ kc, ct.ty = .int kc)
    (hat : C.BFAt (L.comps A.unit) m c i q bf b o) (hrd : (m.commit q true).BFRead bf b o m₁ v)
    (ht : ¬ (C.BFCompoundNoConflict f₁ bf b o f₂ ∧ BfCompTail L A op k l ct tc fc y f₁ f₂ bf b o m m₁ v)) :
    C.RedWrong ⟨L, A⟩ (bfcompRedex op k l r ct tc fc fe ty x c i bty q f₁ y f₂) m := by
  obtain ⟨hmore, hdet⟩ := bfRead_placed hrd
  obtain ⟨kb, hkb⟩ := hbk
  refine .inr (.bitField hmore (.compound hbv hkb hk hkl hkc) ?_)
  rintro ⟨r', m', hr⟩
  obtain ⟨bf', b', o', blk, m₁', v', m₂, a, s, w, z, m₃, z', hat', hb, hwr, hnc, hrd', hc₁, hak, hi, hc₂, hw, hcl, -⟩ :=
    red_bfCompound_inv hk hr
  obtain ⟨h₁, h₂, h₃⟩ := bfAt_same hat hat' (fillAddr_norm _ _ _)
  subst bf' b' o'
  obtain ⟨rfl, rfl⟩ := hdet _ _ hrd'
  cases hb₀ : m.blocks b with
  | none => rw [fillAddr_blocks, hb₀] at hb; cases hb
  | some blk₀ =>
    rw [fillAddr_some hb₀] at hb; cases hb
    exact ht ⟨hnc, blk₀, m₂, a, s, w, z, m₃, z', m', hb₀, hwr, hc₁, hak, hi, hc₂, hw, hcl⟩

/-- `BfCompTail` in the terms of the lowered code (as `compoundTail_iff`):
the block is writable at the field, the read value is an integer, the
arithmetic is defined, and the write of its conversion to the field's
lowered type succeeds without clashing. -/
theorem bfCompTail_iff {T : Target} {es : Array EnumInfo} (hE : L.enums A.unit = es) {op k l ct tc fc w wc s sc kl kc}
    (hty : CompTy T es k l ct tc fc w wc s sc kl kc) (hT : L.target = T) {y f₁ f₂ bf b o m₁ x} :
    BfCompTail L A op k l ct tc fc y f₁ f₂ bf b o m m₁ x ↔
      ∃ blk xi z m₄, m.blocks b = some blk ∧ blk.BFWritable bf o ∧ x = .int xi ∧
        C.intArith op sc wc.n (convTo wc sc xi) y = some z ∧ m₁.BFWrite bf b o (convTo w s z) m₄ ∧
        ¬ C.BFClash (f₁ ++ f₂) bf b o := by
  subst hT
  have hk := kindR_arith hty.kind
  have hlP : C.intKindIn (L.prog A.unit).enums l.ty.ty = some kl := by rw [prog_enums₀, hE]; exact hty.hlk
  have hcP : C.intKindIn (L.prog A.unit).enums ct.ty = some kc := by rw [hty.hct]; rfl
  constructor
  · rintro ⟨blk, m₂, a', s', w', z, m₃, z', m₄, hb, hwr, hc₁, hk', hi, hc₂, hw, hcl⟩
    rw [hk] at hk'; cases hk'
    obtain ⟨xi, rfl, rfl, h₁⟩ := conv_intKind_inv hty.htc hlP hcP hc₁
    cases h₁
    obtain ⟨zi, h₂, rfl, h₃⟩ := conv_intKind_inv hty.hfc hcP hlP hc₂
    cases h₂; cases h₃
    refine ⟨blk, xi, z, m₄, hb, hwr, rfl, ?_, ?_, hcl⟩
    · rw [convTo_convInt hty.sc' hty.nbc]; exact hi
    · rw [convTo_convInt hty.sl' hty.nbl]; exact hw
  · rintro ⟨blk, xi, z, m₄, hb, hwr, rfl, hi, hw, hcl⟩
    refine ⟨blk, m₁, C.convInt L.target kc xi, sc, wc.n, z, m₁, C.convInt L.target kl z, m₄, hb, hwr,
      .int hty.htc hlP hcP, hk, ?_, .int hty.hfc hcP hlP, ?_, hcl⟩
    · rw [← convTo_convInt hty.sc' hty.nbc]; exact hi
    · rw [← convTo_convInt hty.sl' hty.nbl]; exact hw

/-- **The stages of a bit-field compound assignment** (`CompStageW` with
`bfFin`): between the lowered `bfload` (of `x`, from `ρ`) and its
`bfstore`. -/
abbrev BfCompStage (G : Cfg.Ctx) (ρ : Cfg.Temps) (n₂ : Nat) (a : Expr .ptr) (bf : BitFieldLayout) (sz : Nat)
    {w wc : Bits} {s sc : Bool} (er : Expr (.int wc sc)) (x : C.Val) : List St → Cfg.Temps → Prop :=
  CompStageW G ρ n₂ er x (wl := w) (sl := s) (bfFin n₂ a bf sz w s)

/-- **A `set` of a bit-field stage continues it** (`compStageW_step`):
any instruction before the `bfstore`. -/
theorem bfStage_step {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₂ : Nat} {a : Expr .ptr} {bf : BitFieldLayout} {sz : Nat}
    {w wc : Bits} {s sc : Bool} {er : Expr (.int wc sc)} {x : C.Val} {op : ArithOp} {vr : AExpr} {y : Int}
    {ρ' ρ'' : Cfg.Temps} {cs cs' : List St} {i : Instr} {m₁ m'' : C.Mem}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y))
    (h : BfCompStage G ρ n₂ a bf sz (w := w) (s := s) er x cs ρ') (hc : cs = .instr i :: cs')
    (hne : cs' ≠ [.instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) a bf sz)])
    (hs : InstrStep G ρ' i m₁ ρ'' m'') : m'' = m₁ ∧ BfCompStage G ρ n₂ a bf sz (w := w) (s := s) er x cs' ρ'' :=
  compStageW_step har hvr hy h hc (fun he => hne (List.cons.inj he).2.symm) hs

/-- **An instruction of a bit-field stage with no step**: the read's
result has no completion in the lowered code's terms (as
`compStage_stuck`; `bfCompTail_iff`, `bfIncTail_iff`), given that the
field's bytes have no volatile bit (`hnv`, which the lowered `bfload`
checked). -/
theorem bfStage_stuck {T : Target} {es : Array EnumInfo} {w wc : Bits} {s sc : Bool} {op : ArithOp}
    {c i bty xv fl bf sz} (hacc : bfAcc T es (L.comps A.unit) c i bty xv fl = some (bf, sz, w, s))
    {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₂ : Nat} {a : Expr .ptr} {er : Expr (.int wc sc)} {vr : AExpr} {y : Int}
    {q : C.Ptr} {b o m₁ x} {ρ' : Cfg.Temps} {cs cs' : List St} {i' : Instr}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y)) (ha : a.eval G ρ = some (.ptr q)) (hra : ReadsBelow n₂ a)
    (hat : C.BFAt (L.comps A.unit) m c i q bf b o) (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf))
    (hrd : (m.commit q true).BFRead bf b o m₁ x)
    (h : BfCompStage G ρ n₂ a bf sz (w := w) (s := s) er x cs ρ') (hc : cs = .instr i' :: cs')
    (hn : ¬ ∃ ρ'' m'', InstrStep G ρ' i' m₁ ρ'' m'') :
    ¬ ∃ blk xi z m₄, m.blocks b = some blk ∧ blk.BFWritable bf o ∧ x = .int xi ∧
      C.intArith op sc wc.n (convTo wc sc xi) y = some z ∧ m₁.BFWrite bf b o (convTo w s z) m₄ := by
  rintro ⟨blk, xi, z, m₄, hb, hwr, rfl, hi, hw⟩
  apply hn
  have hag := compStage_agree h
  cases h with
  | s₁ =>
    simp only [compSetsW, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, _, .set (v := .int (convTo wc sc xi)) (by simp [Expr.eval, compT₁, Cfg.Temps.set, IR.asInt])⟩
  | s₂ hx =>
    cases hx
    simp only [List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, _, .set (v := .int z) (by rw [compEr_eval har hvr hy, hi]; rfl)⟩
  | @s₃ xi' z' hx hz =>
    simp only [List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, _, .set (v := .int (convTo w s z')) (by simp [Expr.eval, Cfg.Temps.set, IR.asInt])⟩
  | s₄ hx hz =>
    cases hx
    simp only [List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [compEr_eval har hvr hy, hi] at hz; cases hz
    obtain ⟨hat₁, hcm, hnv₁, hbk⟩ := bfRead_facts hacc hat hnv hrd
    obtain ⟨blk₁, hb₁, hwr₁⟩ := hbk blk hb
    exact ⟨_, _, bfstore_sim hacc hat₁ hb₁ (hwr₁.2 hwr) hnv₁ (by rw [hcm]; exact hw)
      (by rw [← eval_agree hag _ hra]; exact ha) (by simp [Expr.eval, Cfg.Temps.set]) (.inl rfl)⟩

/-- **The lowered `bfstore` of a bit-field compound assignment is the C
step** (as `compStage_store`): in the memory before the combined step,
the redex steps to the field's new value (`Red.bfCompound`), with the
memory after the lowered store; or it is undefined. Where it steps, the
read-back's facts hold in the memory the read left: the converted store
operand `z'` (held in the stored temporary; the field then holds
`bfWrap bf z'`), its write, and the field's designation and no volatile
bit there (`bfreadback_sim`,
`bfreadback_det`). -/
theorem bfStage_store {T : Target} {es : Array EnumInfo} (hE : L.enums A.unit = es) {op k l r ct tc fc fe ty w wc s sc kl kc}
    (hty : CompTy T es k l ct tc fc w wc s sc kl kc) (hT : L.target = T) (hkl : l.ty.ty = .int kl)
    {x' c i bty xv fl bf sz} (hacc : bfAcc T es (L.comps A.unit) c i bty xv fl = some (bf, sz, w, s))
    (hbk : ∃ kb, bty.ty = .int kb)
    {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₂ : Nat} {a : Expr .ptr} {er : Expr (.int wc sc)} {vr : AExpr} {y : Int}
    {q : C.Ptr} {b o m₁ x f₁ f₂} {ρ' ρ'' : Cfg.Temps} {cs : List St} {i' : Instr} {m₄ : C.Mem}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y)) (ha : a.eval G ρ = some (.ptr q)) (hra : ReadsBelow n₂ a)
    (hat : C.BFAt (L.comps A.unit) m c i q bf b o) (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf))
    (hrd : (m.commit q true).BFRead bf b o m₁ x)
    (h : BfCompStage G ρ n₂ a bf sz (w := w) (s := s) er x cs ρ')
    (hc : cs = [.instr i', .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) a bf sz)])
    (hs : InstrStep G ρ' i' m₁ ρ'' m₄) :
    (ρ'' = ρ' ∧ ∃ z', (Expr.temp (⟨n₂ + 3⟩ : Temp (.int w s))).eval G ρ' = some (.int z') ∧
      C.BFAt (L.comps A.unit) m₁ c i q bf b o ∧ NoVolHit m₁ b (o + C.bfCoverOff bf) (C.bfCoverLen bf) ∧
      (m₁.commit q true).BFWrite bf b o z' m₄ ∧
      C.Red ⟨L, A⟩ (bfcompRedex op k l r ct tc fc fe ty x' c i bty q f₁ y f₂) m
        (.val (.int (C.bfWrap bf z')) (f₁ ++ f₂ ++ C.bfFoot bf false b o ++ C.bfFoot bf true b o)) m₄) ∨
      C.RedWrong ⟨L, A⟩ (bfcompRedex op k l r ct tc fc fe ty x' c i bty q f₁ y f₂) m := by
  obtain ⟨hbv, -, -, hsz, -⟩ := bfAcc_spec hacc
  have hag := compStage_agree h
  obtain ⟨hat₁, hcm, hnv₁, -⟩ := bfRead_facts hacc hat hnv hrd
  have hwrong := bfcompound_wrong (op := op) (tc := tc) (fc := fc) (r := r) (fe := fe) (ty := ty) (x := x') (y := y) (f₁ := f₁) (f₂ := f₂) hbv hbk
    (by rw [kindR_arith hty.kind]; rfl) ⟨kl, hkl⟩ ⟨kc, hty.hct⟩ hat hrd
  cases h with
  | s₁ | s₂ | s₃ => simp [compSetsW] at hc
  | @s₄ xi z hx hz =>
    simp only [List.tail, bfFin, List.cons.injEq, Lc.Stmt.instr.injEq, and_true] at hc
    subst hc
    cases hs with
    | bfstore _ hp he hv hres _ _ _ hw =>
      rw [← eval_agree hag _ hra, ha] at hp; cases hp
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he
      subst he
      rcases hv with hv | ⟨hi, -⟩
      rotate_left
      · simp [C.bfIndetVal] at hi
      cases hv
      have hat₁' := hat₁
      obtain ⟨mb, sz', kk, -, -, -, hsz', hres'⟩ := hat₁'
      rw [hsz] at hsz'; cases hsz'
      obtain ⟨rfl, rfl⟩ := resolve_det hres hres'
      have hi : C.intArith op sc wc.n (convTo wc sc xi) y = some z := by
        have hz' := hz
        rw [compEr_eval har hvr hy] at hz'
        cases h' : C.intArith op sc wc.n (convTo wc sc xi) y with
        | none => rw [h'] at hz'; cases hz'
        | some z₀ => rw [h'] at hz'; cases hz'; rfl
      by_cases ht : C.BFCompoundNoConflict f₁ bf b o f₂ ∧ BfCompTail L A op k l ct tc fc y f₁ f₂ bf b o m m₁ x
      · obtain ⟨hnc, ht⟩ := ht
        obtain ⟨blk, xi', z', m₄', hb, hwr, hx', hi', -, hcl⟩ := (bfCompTail_iff hE hty hT).1 ht
        subst hx
        cases hx'
        rw [hi] at hi'; cases hi'
        refine .inl ⟨rfl, convTo w s z, by simp [Expr.eval, Cfg.Temps.set], hat₁, hnv₁, hw, ?_⟩
        subst hT hE
        have hlP : C.intKindIn (L.prog A.unit).enums l.ty.ty = some kl := by rw [prog_enums₀]; exact hty.hlk
        have hcP : C.intKindIn (L.prog A.unit).enums ct.ty = some kc := by rw [hty.hct]; rfl
        rw [hcm, convTo_convInt hty.sl' hty.nbl] at hw
        rw [convTo_convInt hty.sl' hty.nbl]
        exact C.Red.bfCompound hbv hat hb hwr hnc hrd (.int hty.htc hlP hcP) (kindR_arith hty.kind)
          (by rw [← convTo_convInt hty.sc' hty.nbc]; exact hi) (.int hty.hfc hcP hlP) hw hcl
      · exact .inr (hwrong ht)

/-- The redex of a bit-field `++`/`--`, its designator settled. -/
abbrev bfincRedex (pre inc : Bool) (l : Ast.Expr) (k : ArithKind) (ct : QualType) (fe : Bool) (ty : QualType)
    (x : Ast.Expr) (c i : Nat) (bty : QualType) (q : C.Ptr) (fp : C.Footprint) : C.RExpr :=
  .op (.incDec pre inc l k ct fe) ty [.op (.bitField x c i) bty [.loc q fp]]

/-- The premises of `Red.bfIncDec` beyond the field's designation and its
read of `x` into `m₁` (as `BfCompTail`): the block, in the memory `m`
before the read, writable at the field; the types; the read an integer;
the arithmetic; the write; and no clash. -/
def BfIncTail (L : C.Linked) (inc : Bool) (l : Ast.Expr) (k : ArithKind) (ct : QualType) (fp : C.Footprint)
    (bf : BitFieldLayout) (b : C.BlockId) (o : Nat) (m m₁ : C.Mem) (x : C.Val) : Prop :=
  ∃ blk kl kc s w v rr m₂, m.blocks b = some blk ∧ blk.BFWritable bf o ∧ l.ty.ty = .int kl ∧ ct.ty = .int kc ∧
    C.arithIntOf k = some (s, w) ∧ x = .int v ∧
    C.intArith (if inc then .add else .sub) s w (C.convInt L.target kc v) 1 = some rr ∧
    m₁.BFWrite bf b o (C.convInt L.target kl rr) m₂ ∧ ¬ C.BFClash fp bf b o

/-- **A bit-field `++`/`--` is undefined** if the result `x` of its read
has no completion (`BfIncTail`; as `bfcompound_wrong`). -/
theorem bfincDec_wrong {pre inc : Bool} {l : Ast.Expr} {k : ArithKind} {ct : QualType} {fe : Bool}
    {ty x c i bty q fp bf b o m₁ v}
    (hbv : bty.quals.volatile = false) (hbk : ∃ kb, bty.ty = .int kb) (hk : (C.arithIntOf k).isSome)
    (hkl : ∃ kl, l.ty.ty = .int kl) (hkc : ∃ kc, ct.ty = .int kc)
    (hat : C.BFAt (L.comps A.unit) m c i q bf b o) (hrd : (m.commit q true).BFRead bf b o m₁ v)
    (ht : ¬ BfIncTail L inc l k ct fp bf b o m m₁ v) :
    C.RedWrong ⟨L, A⟩ (bfincRedex pre inc l k ct fe ty x c i bty q fp) m := by
  obtain ⟨hmore, hdet⟩ := bfRead_placed hrd
  obtain ⟨kb, hkb⟩ := hbk
  refine .inr (.bitField hmore (.incDec hbv hkb hk hkl hkc) ?_)
  rintro ⟨r', m', hr⟩
  obtain ⟨bf', b', o', blk, m₁', v', kl, kc, s, w, rr, hat', hb, hwr, hl, hc, hak, hrd', hi, hw, hcl, -⟩ :=
    red_bfIncDec_inv hr
  obtain ⟨h₁, h₂, h₃⟩ := bfAt_same hat hat' (fillAddr_norm _ _ _)
  subst bf' b' o'
  obtain ⟨rfl, rfl⟩ := hdet _ _ hrd'
  cases hb₀ : m.blocks b with
  | none => rw [fillAddr_blocks, hb₀] at hb; cases hb
  | some blk₀ =>
    rw [fillAddr_some hb₀] at hb; cases hb
    exact ht ⟨blk₀, kl, kc, s, w, v', rr, m', hb₀, hwr, hl, hc, hak, rfl, hi, hw, hcl⟩

/-- `BfIncTail` in the terms of the lowered code (as `bfCompTail_iff`). -/
theorem bfIncTail_iff {T : Target} {es : Array EnumInfo} {inc k l ct w wc s sc kl kc}
    (hty : IncTy T es k l ct w wc s sc kl kc) (hT : L.target = T) (hkl : l.ty.ty = .int kl) {fp bf b o m₁ x} :
    BfIncTail L inc l k ct fp bf b o m m₁ x ↔
      ∃ blk xi z m₄, m.blocks b = some blk ∧ blk.BFWritable bf o ∧ x = .int xi ∧
        C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 = some z ∧
        m₁.BFWrite bf b o (convTo w s z) m₄ ∧ ¬ C.BFClash fp bf b o := by
  subst hT
  have hk := kindR_arith hty.kind
  constructor
  · rintro ⟨blk, kl', kc', s', w', v, rr, m₂, hb, hwr, hl', hc', hk', rfl, hi, hw, hcl⟩
    rw [hkl] at hl'; cases hl'
    rw [hty.hct] at hc'; cases hc'
    rw [hk] at hk'; cases hk'
    refine ⟨blk, v, rr, m₂, hb, hwr, rfl, ?_, ?_, hcl⟩
    · rw [convTo_convInt hty.sc' hty.nbc]; exact hi
    · rw [convTo_convInt hty.sl' hty.nbl]; exact hw
  · rintro ⟨blk, xi, z, m₄, hb, hwr, rfl, hi, hw, hcl⟩
    refine ⟨blk, kl, kc, sc, wc.n, xi, z, m₄, hb, hwr, hkl, hty.hct, hk, rfl, ?_, ?_, hcl⟩
    · rw [← convTo_convInt hty.sc' hty.nbc]; exact hi
    · rw [← convTo_convInt hty.sl' hty.nbl]; exact hw

/-- **The lowered `bfstore` of a bit-field `++`/`--` is the C step** (as
`bfStage_store`; `Red.bfIncDec`), or the redex is undefined. The
redex's value is the field's new value for a prefix operator, the read
one, held in the `bfload`'s temporary, for a postfix one. -/
theorem bfIncStage_store {T : Target} {es : Array EnumInfo} {pre inc l k ct fe ty w wc s sc kl kc}
    (hty : IncTy T es k l ct w wc s sc kl kc) (hT : L.target = T) (hkl : l.ty.ty = .int kl)
    {x' c i bty xv fl bf sz} (hacc : bfAcc T es (L.comps A.unit) c i bty xv fl = some (bf, sz, w, s))
    (hbk : ∃ kb, bty.ty = .int kb)
    {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₁ : Nat} {a : Expr .ptr}
    {q : C.Ptr} {b o m₁ x fp} {ρ' ρ'' : Cfg.Temps} {cs : List St} {i' : Instr} {m₄ : C.Mem}
    (ha : a.eval G ρ = some (.ptr q)) (hra : ReadsBelow n₁ a)
    (hat : C.BFAt (L.comps A.unit) m c i q bf b o) (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf))
    (hrd : (m.commit q true).BFRead bf b o m₁ x)
    (h : BfCompStage G ρ n₁ a bf sz (w := w) (s := s) (incEr inc n₁ wc sc) x cs ρ')
    (hc : cs = [.instr i', .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz)])
    (hs : InstrStep G ρ' i' m₁ ρ'' m₄) :
    (ρ'' = ρ' ∧ ∃ z', (Expr.temp (⟨n₁ + 3⟩ : Temp (.int w s))).eval G ρ' = some (.int z') ∧
      C.BFAt (L.comps A.unit) m₁ c i q bf b o ∧ NoVolHit m₁ b (o + C.bfCoverOff bf) (C.bfCoverLen bf) ∧
      (m₁.commit q true).BFWrite bf b o z' m₄ ∧
      ∃ v, (Expr.temp (⟨n₁⟩ : Temp (.int w s))).eval G ρ' = some v ∧
      C.Red ⟨L, A⟩ (bfincRedex pre inc l k ct fe ty x' c i bty q fp) m
        (.val (if pre then .int (C.bfWrap bf z') else v) (fp ++ C.bfFoot bf false b o ++ C.bfFoot bf true b o)) m₄) ∨
      C.RedWrong ⟨L, A⟩ (bfincRedex pre inc l k ct fe ty x' c i bty q fp) m := by
  obtain ⟨hbv, -, -, hsz, -⟩ := bfAcc_spec hacc
  have hag := compStage_agree h
  have har := incEr_arithR inc n₁ wc sc
  obtain ⟨hat₁, hcm, hnv₁, -⟩ := bfRead_facts hacc hat hnv hrd
  have hwrong := bfincDec_wrong (pre := pre) (inc := inc) (fe := fe) (ty := ty) (x := x') (fp := fp) hbv hbk
    (by rw [kindR_arith hty.kind]; rfl) ⟨kl, hkl⟩ ⟨kc, hty.hct⟩ hat hrd
  cases h with
  | s₁ | s₂ | s₃ => simp [compSetsW] at hc
  | @s₄ xi z hx hz =>
    simp only [List.tail, bfFin, List.cons.injEq, Lc.Stmt.instr.injEq, and_true] at hc
    subst hc
    cases hs with
    | bfstore _ hp he hv hres _ _ _ hw =>
      rw [← eval_agree hag _ hra, ha] at hp; cases hp
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he
      subst he
      rcases hv with hv | ⟨hi, -⟩
      rotate_left
      · simp [C.bfIndetVal] at hi
      cases hv
      have hat₁' := hat₁
      obtain ⟨mb, sz', kk, -, -, -, hsz', hres'⟩ := hat₁'
      rw [hsz] at hsz'; cases hsz'
      obtain ⟨rfl, rfl⟩ := resolve_det hres hres'
      have hi : C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 = some z := by
        have hz' := hz
        rw [compEr_eval har (readsBelow_const wc sc) (constOf_one wc sc)] at hz'
        cases h' : C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 with
        | none => rw [h'] at hz'; cases hz'
        | some z₀ => rw [h'] at hz'; cases hz'; rfl
      by_cases ht : BfIncTail L inc l k ct fp bf b o m m₁ x
      · obtain ⟨blk, xi', z', m₄', hb, hwr, hx', hi', -, hcl⟩ := (bfIncTail_iff hty hT hkl).1 ht
        subst hx
        cases hx'
        rw [hi] at hi'; cases hi'
        refine .inl ⟨rfl, convTo w s z, by simp [Expr.eval, Cfg.Temps.set], hat₁, hnv₁, hw, .int xi, ?_, ?_⟩
        · simp only [compT₁]
          rw [eval_temp_set_ne (by omega), eval_temp_set_ne (by omega), eval_temp_set_ne (by omega),
            eval_temp_set]
        · subst hT
          rw [hcm, convTo_convInt hty.sl' hty.nbl] at hw
          have e : (if pre then C.Val.int (C.bfWrap bf (convTo w s z)) else .int xi) =
              .int (if pre then C.bfWrap bf (C.convInt L.target kl z) else xi) := by
            cases pre <;> simp [convTo_convInt hty.sl' hty.nbl]
          rw [e]
          exact C.Red.bfIncDec hbv hat hb hwr hkl hty.hct (kindR_arith hty.kind) hrd
            (by rw [← convTo_convInt hty.sc' hty.nbc]; exact hi) hw hcl
      · exact .inr (hwrong ht)

end

variable (G : Cfg.Ctx) (ρ₀ : Cfg.Temps) (m : C.Mem) in
/-- **A bit-field compound assignment or `++`/`--` between its lowered
`bfload` and `bfstore`** (as `MidHAt`'s integer constructors): the redex
`h` (its temporaries from the starting bound `n₀`), C's read of the field
in `m` (the field's designation `C.BFAt`, no volatile bit in its bytes,
the read `v` to `m₁`), the stage (`BfCompStage`) of the code still to run
`code` and of the lowered temporaries `ρ` (from `ρ₀` at the `bfload`),
and the C memory of
the stage equal to the lowered one `mL` but for `extCalls`. The facts
are those of the target `T`, the enumerations `es` and the structures and
unions `cs` of the access's unit. -/
inductive BfMidH (T : Target) (es : Array EnumInfo) (cs : Array Composite) :
    C.RExpr → Nat → Cfg.Temps → C.Mem → List St → Option AExpr → Nat → Prop
  | compound {op k l r ct tc fc fe ty x c i bty q f₁ y f₂ w wc s sc kl kc xv fl bf sz n₀ a vr er n₂ b o m₁ v
      code ρ mL} :
      CompTy T es k l ct tc fc w wc s sc kl kc → l.ty.ty = .int kl →
      bfAcc T es cs c i bty xv fl = some (bf, sz, w, s) → (∃ kb, bty.ty = .int kb) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ → ReadsBelow n₂ vr.2 →
      vr.2.eval G ρ₀ = some (.int y) → a.eval G ρ₀ = some (.ptr q) → ReadsBelow n₂ a → n₀ ≤ n₂ →
      C.BFAt cs m c i q bf b o → NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf) →
      (m.commit q true).BFRead bf b o m₁ v →
      BfCompStage G ρ₀ n₂ a bf sz (w := w) (s := s) er v code ρ → MemEq m₁ mL →
      BfMidH T es cs (bfcompRedex op k l r ct tc fc fe ty x c i bty q f₁ y f₂) n₀ ρ mL code
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  | incDec {pre inc l k ct fe ty x c i bty q fp w wc s sc kl kc xv fl bf sz n₀ a n₁ b o m₁ v code ρ mL} :
      IncTy T es k l ct w wc s sc kl kc → l.ty.ty = .int kl →
      bfAcc T es cs c i bty xv fl = some (bf, sz, w, s) → (∃ kb, bty.ty = .int kb) →
      a.eval G ρ₀ = some (.ptr q) → ReadsBelow n₁ a → n₀ ≤ n₁ →
      C.BFAt cs m c i q bf b o → NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf) →
      (m.commit q true).BFRead bf b o m₁ v →
      BfCompStage G ρ₀ n₁ a bf sz (w := w) (s := s) (incEr inc n₁ wc sc) v code ρ → MemEq m₁ mL →
      BfMidH T es cs (bfincRedex pre inc l k ct fe ty x c i bty q fp) n₀ ρ mL code
        (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5)


end VerifiedCC.Proof.Lower
