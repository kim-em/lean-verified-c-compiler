/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimVal
import VerifiedCC.Proof.CStep.Placed
import VerifiedCC.Proof.Lower.NoVol

/-!
# The combined load-and-compute redexes, between the lowered load and store

`Red.compound` and `Red.incDec` load, compute and store in one C step;
their lowering is a `load`, three `set`s and a `store` (for `++`/`--`,
the arithmetic is `± 1`, `incEr`, and the stages are the same). Between the
lowered load and the lowered store the C semantics has not stepped: the
C memory is the one before the combined step, the lowered memory the one
after the load (`m.Load … m₁ x`), and the lowered temporaries hold what
the code has computed so far (`CompStage`: `CompStageW`, the stages of
the three `set`s before any final code, `compSetsW`, at the `store`; a
bit-field's has the `bfstore` and its read-back, `CombinedBf.lean`). The
lemmas:

* the lowered load starts the stages (`compound_load`; `load_inv`):
  the C load of the same address with the same result is the lowered
  one, unless the operands' accesses conflict, which is undefined;
* each `set` continues them (`compStage_step`, from `compStageW_step` at
  any final code);
* the lowered `store` is the C step (`compStage_store`,
  `incStage_store`), unless the store clashes with an unsettled write of
  an operand, which is undefined;
* an instruction with no step makes the C redex undefined
  (`compStage_stuck`, then `compound_wrong` or `incDec_wrong`): it means that this result of the
  load has no completion, so `CombinedLoadUB` (`combinedLoadUB`) applies.

Undefined behaviour of the C redex is `RedWrong` in the memory before
the combined step. The pointer forms (`ptrCompound`, `ptrIncDec`) are
`CombinedPtr.lean`.

The conversion kinds of a compound assignment are integer conversions
(`IntConv`, `CompTy.htc`, `CompTy.hfc`): `Typed` gives a compound
assignment the usual arithmetic conversions (or the integer promotions)
into the computation type and the conversion as if by assignment back
(`Typed.compoundConv`, `compoundConv_of_srcT`); with `toBool` the C
semantics would compute a truth value where the lowering converts by
`convTo`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

/-- An integer conversion kind (`C.Conv.int`). -/
def IntConv (k : ConvKind) : Prop :=
  k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast

theorem conv_int_inv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : C.Mem} {k : ConvKind} {k₁ k₂ : IntKind} {v v' : C.Val}
    (hk : IntConv k) (h : C.Conv T P m k (.int k₁) (.int k₂) v m' v') :
    ∃ xi, v = .int xi ∧ m' = m ∧ v' = .int (C.convInt T k₂ xi) := by
  cases h with
  | int _ h₁ h₂ => cases h₁; cases h₂; exact ⟨_, rfl, rfl, rfl⟩
  | intToFlt _ _ _ h => cases h
  | fltToInt _ h => cases h
  | fltToFlt _ h => cases h
  | castPtr h => cases h
  | wideToFlt _ _ _ h => cases h
  | fltToWide _ h => cases h
  | _ => first | contradiction | (rcases hk with h | h | h | h | h <;> cases h)

/-- `conv_int_inv` for integer and enumerated types: an integer
conversion between types of the integer kinds `k₁` and `k₂`
(`C.intKindIn`, an enumerated type's compatible integer type's) is
`Conv.int`. -/
theorem conv_intKind_inv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : C.Mem} {k : ConvKind} {src dst : CType}
    {k₁ k₂ : IntKind} {v v' : C.Val} (hk : IntConv k) (hs : C.intKindIn P.enums src = some k₁)
    (hd : C.intKindIn P.enums dst = some k₂) (h : C.Conv T P m k src dst v m' v') :
    ∃ xi, v = .int xi ∧ m' = m ∧ v' = .int (C.convInt T k₂ xi) := by
  have hsrc : (∃ k, src = .int k) ∨ ∃ e, src = .enum e := by
    cases src <;> simp [C.intKindIn] at hs ⊢
  have hdst : (∃ k, dst = .int k) ∨ ∃ e, dst = .enum e := by
    cases dst <;> simp [C.intKindIn] at hd ⊢
  cases h with
  | int _ _ h₂ => rw [hd] at h₂; cases h₂; exact ⟨_, rfl, rfl, rfl⟩
  | _ =>
    rcases hsrc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hdst with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first | contradiction | (simp_all; done) | (rcases hk with h | h | h | h | h <;> cases h <;> simp_all)

theorem conv_int {T : Target} {P : LeanCFrontend.Ast.Program} {m : C.Mem} {k : ConvKind} {k₁ k₂ : IntKind} (hk : IntConv k) (xi : Int) :
    C.Conv T P m k (.int k₁) (.int k₂) (.int xi) m (.int (C.convInt T k₂ xi)) :=
  .int hk rfl rfl

/-! ### Temporaries -/

theorem eval_temp_set {G : Cfg.Ctx} {ρ : Cfg.Temps} {t : Sty} {x : Nat} {v : C.Val} :
    (Expr.temp (⟨x⟩ : Temp t)).eval G (ρ.set ⟨t, ⟨x⟩⟩ v) = some v := by
  simp [Expr.eval, Cfg.Temps.set]

theorem eval_temp_set_ne {G : Cfg.Ctx} {ρ : Cfg.Temps} {t t' : Sty} {x y : Nat} {v : C.Val} (h : y ≠ x) :
    (Expr.temp (⟨y⟩ : Temp t')).eval G (ρ.set ⟨t, ⟨x⟩⟩ v) = (Expr.temp (⟨y⟩ : Temp t')).eval G ρ := by
  simp only [Expr.eval, Cfg.Temps.set]
  have : (⟨t', ⟨y⟩⟩ : ATemp) ≠ ⟨t, ⟨x⟩⟩ := fun e => by cases e; exact h rfl
  simp [this]

theorem agree_set {hi : Nat} {ρ : Cfg.Temps} {t : Sty} {x : Nat} (hx : hi ≤ x) (v : C.Val) :
    AgreeBelow hi ρ (ρ.set ⟨t, ⟨x⟩⟩ v) := AgreeBelow.set ρ (x := ⟨t, ⟨x⟩⟩) hx v

/-! ### Compound assignment -/

section Compound
variable (G : Cfg.Ctx) (ρ : Cfg.Temps) (n₂ : Nat) (a : Expr .ptr) (al : Nat) {wl wc : Bits} {sl sc : Bool}
  (er : Expr (.int wc sc)) (x : C.Val)

variable (fin : List St) in
/-- The lowered instructions of a compound assignment, or `++`/`--`, after
its load: three `set`s, then the final code `fin` (the `store`,
`compSets`; for a bit-field, the `bfstore` and its read-back `bfload`). -/
abbrev compSetsW : List St :=
  .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))) ::
    .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er) ::
    .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))) :: fin

/-- The lowered instructions of a compound assignment after its load. -/
abbrev compSets : List St :=
  compSetsW n₂ (wl := wl) (sl := sl) er [.instr (.store a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)]

/-- The temporaries once the load has given `x`. -/
def compT₁ (wl : Bits) (sl : Bool) : Cfg.Temps := ρ.set ⟨.int wl sl, ⟨n₂⟩⟩ x

variable (fin : List St) in
/-- **The stages of a compound assignment** between the lowered load
(of `x`, from `ρ`) and its final code `fin` (`compSetsW`): the code
still to run and the temporaries. -/
inductive CompStageW : List St → Cfg.Temps → Prop
  | s₁ : CompStageW (compSetsW n₂ (wl := wl) (sl := sl) er fin) (compT₁ ρ n₂ x wl sl)
  | s₂ {xi} : x = .int xi →
      CompStageW (compSetsW n₂ (wl := wl) (sl := sl) er fin).tail
        ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi)))
  | s₃ {xi z} : x = .int xi →
      er.eval G ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))) = some (.int z) →
      CompStageW (compSetsW n₂ (wl := wl) (sl := sl) er fin).tail.tail
        (((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))).set
          ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int z))
  | s₄ {xi z} : x = .int xi →
      er.eval G ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))) = some (.int z) →
      CompStageW (compSetsW n₂ (wl := wl) (sl := sl) er fin).tail.tail.tail
        ((((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))).set
          ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int z)).set ⟨.int wl sl, ⟨n₂ + 3⟩⟩ (.int (convTo wl sl z)))

/-- **The stages of a compound assignment** between the lowered load
(of `x`, from `ρ`) and the lowered store (`CompStageW` with the `store`
as its final code). -/
abbrev CompStage : List St → Cfg.Temps → Prop :=
  CompStageW G ρ n₂ er x (wl := wl) (sl := sl) [.instr (.store a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)]

end Compound

section CompoundLemmas
variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₂ : Nat} {a : Expr .ptr} {al : Nat}
  {wl wc : Bits} {sl sc : Bool} {er : Expr (.int wc sc)} {x : C.Val}
  {o : ArithOp} {k : ArithKind} {l r : Ast.Expr} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty : QualType}
  {p : C.Ptr} {y : Int} {f₁ f₂ : C.Footprint} {m m₁ : C.Mem} {c : C.Chunk} {b : C.BlockId} {off : Nat}
  {kl kc : IntKind} {vr : AExpr} {T : Target}

/-- The redex of a compound assignment. -/
abbrev compRedex (o : ArithOp) (k : ArithKind) (l r : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (fe : Bool) (ty : QualType)
    (p : C.Ptr) (f₁ : C.Footprint) (y : Int) (f₂ : C.Footprint) : C.RExpr :=
  .op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]

/-- The facts about the types of a compound assignment the lemmas use. -/
structure CompTy (T : Target) (es : Array EnumInfo) (k : ArithKind) (l : Ast.Expr) (ct : QualType) (tc fc : ConvKind)
    (wl wc : Bits) (sl sc : Bool) (kl kc : IntKind) : Prop where
  /-- The lvalue's type: the integer type `kl`, or an enumerated type of
  the slice compatible with it (docs/design/ENUMS.md E3-i). -/
  hl : l.ty.ty = .int kl ∨ ∃ e, l.ty.ty = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some kl
  hct : ct.ty = .int kc
  sl' : styOf? es T (.int kl) = some (.int wl sl)
  sc' : styOf? es T (.int kc) = some (.int wc sc)
  kind : KindR k (.int wc sc)
  /-- The lvalue is not a `_Bool` (`Typed` refuses a compound assignment to one). -/
  nbl : kl ≠ .bool
  /-- The computation type is not `_Bool` (it is promoted). -/
  nbc : kc ≠ .bool
  /-- `Typed`'s conversions of a compound assignment (`compoundConv_of_srcT`). -/
  conv : Frontend.Typed.compoundConv tc fc = true

theorem compoundConv_intConv {tc fc : ConvKind} (h : Frontend.Typed.compoundConv tc fc = true) :
    IntConv tc ∧ IntConv fc := by
  cases tc <;> cases fc <;> first | exact absurd h (by decide) | simp [IntConv]

theorem CompTy.htc {T es k l ct tc fc wl wc sl sc kl kc} (h : CompTy T es k l ct tc fc wl wc sl sc kl kc) : IntConv tc :=
  (compoundConv_intConv h.conv).1

theorem CompTy.hfc {T es k l ct tc fc wl wc sl sc kl kc} (h : CompTy T es k l ct tc fc wl wc sl sc kl kc) : IntConv fc :=
  (compoundConv_intConv h.conv).2

/-- A unit's program's enum table is the unit's. -/
theorem prog_enums₀ (L : C.Linked) (u : Nat) : (L.prog u).enums = L.enums u := by
  unfold C.Linked.prog C.Linked.enums; cases L.units[u]? <;> rfl

/-- An lvalue type of `CompTy.hl`'s shape has the integer kind `kl`. -/
theorem intKindIn_of_hl {es : Array EnumInfo} {t : CType} {kl : IntKind}
    (h : t = .int kl ∨ ∃ e, t = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some kl) : C.intKindIn es t = some kl := by
  rcases h with rfl | ⟨e, rfl, he⟩
  · rfl
  · exact Frontend.Slice.intKindIn_enum_slice he

/-- An lvalue type of `CompTy.hl`'s shape, at the x86-64 target, has the
chunk of the integer type `kl`. -/
theorem chunkOf_of_hl {es : Array EnumInfo} {t : CType} {kl : IntKind}
    (h : t = .int kl ∨ ∃ e, t = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some kl) :
    C.chunkOf Target.x86_64_linux es t = C.chunkOf Target.x86_64_linux es (.int kl) := by
  rcases h with rfl | ⟨e, rfl, he⟩
  · rfl
  · exact Frontend.Slice.chunkOf_enum_slice he

theorem CompTy.hlk {T es k l ct tc fc wl wc sl sc kl kc} (h : CompTy T es k l ct tc fc wl wc sl sc kl kc) :
    C.intKindIn es l.ty.ty = some kl := intKindIn_of_hl h.hl

/-- `CompoundTail` in the terms of the lowered code: the loaded value is
an integer, the arithmetic is defined, and the store of its conversion
succeeds without clashing. -/
theorem compoundTail_iff {X : C.Ctx} {es : Array EnumInfo} (hE : X.L.enums X.act.unit = es)
    (hty : CompTy X.L.target es k l ct tc fc wl wc sl sc kl kc) :
    CompoundTail X o k l ct tc fc p y f₁ f₂ c al b off m m₁ x ↔
      ∃ xi z m₄, x = .int xi ∧ C.intArith o sc wc.n (convTo wc sc xi) y = some z ∧
        m₁.Store c al p (.int (convTo wl sl z)) b off m₄ ∧
        ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩ := by
  have hk := kindR_arith hty.kind
  have hlP : C.intKindIn (X.L.prog X.act.unit).enums l.ty.ty = some kl := by rw [prog_enums₀, hE]; exact hty.hlk
  have hcP : C.intKindIn (X.L.prog X.act.unit).enums ct.ty = some kc := by rw [hty.hct]; rfl
  constructor
  · rintro ⟨m₂, a', s, w, z, m₃, z', m₄, hc₁, hk', hi, hc₂, hs, hwc⟩
    rw [hk] at hk'; cases hk'
    obtain ⟨xi, rfl, rfl, h₁⟩ := conv_intKind_inv hty.htc hlP hcP hc₁
    cases h₁
    obtain ⟨zi, h₂, rfl, rfl⟩ := conv_intKind_inv hty.hfc hcP hlP hc₂
    cases h₂
    refine ⟨xi, z, m₄, rfl, ?_, ?_, hwc⟩
    · rw [convTo_convInt hty.sc' hty.nbc]; exact hi
    · rw [convTo_convInt hty.sl' hty.nbl]; exact hs
  · rintro ⟨xi, z, m₄, rfl, hi, hs, hwc⟩
    refine ⟨m₁, C.convInt X.L.target kc xi, sc, wc.n, z, m₁, .int (C.convInt X.L.target kl z), m₄, ?_, hk, ?_, ?_, ?_, hwc⟩
    · exact .int hty.htc hlP hcP
    · rw [← convTo_convInt hty.sc' hty.nbc]; exact hi
    · exact .int hty.hfc hcP hlP
    · rw [← convTo_convInt hty.sl' hty.nbl]; exact hs

/-- The stages keep every temporary below `n₂` (`AgreeBelow n₂`), so the
expressions that read only those (`ReadsBelow n₂`: the address and the
right operand) keep their values. -/
theorem compStage_agree {fin : List St} {ρ' : Cfg.Temps} {cs : List St}
    (h : CompStageW G ρ n₂ er x (wl := wl) (sl := sl) fin cs ρ') : AgreeBelow n₂ ρ ρ' := by
  have h₀ : AgreeBelow n₂ ρ (compT₁ ρ n₂ x wl sl) := agree_set (Nat.le_refl _) _
  cases h with
  | s₁ => exact h₀
  | s₂ => exact h₀.trans (agree_set (by omega) _)
  | s₃ => exact (h₀.trans (agree_set (by omega) _)).trans (agree_set (by omega) _)
  | s₄ => exact ((h₀.trans (agree_set (by omega) _)).trans (agree_set (by omega) _)).trans (agree_set (by omega) _)

/-- The value of the lowered arithmetic in the stages. -/
theorem compEr_eval {op : ArithOp} (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩)
    (hvr : ReadsBelow n₂ vr.2) (hy : vr.2.eval G ρ = some (.int y)) (xi : Int) :
    er.eval G ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))) =
      (C.intArith op sc wc.n (convTo wc sc xi) y).map .int := by
  have hag : AgreeBelow n₂ ρ ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))) :=
    (agree_set (Nat.le_refl _) _).trans (agree_set (by omega) _)
  obtain ⟨w, s, h₁, -, h₃⟩ := arithR_eval (G := G)
    (ρ := (compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))) har
    (by exact eval_temp_set) (by rw [← eval_agree hag _ hvr]; exact hy)
  cases h₁
  exact h₃

/-- Two loads in one memory access the same bytes. -/
theorem load_resolve {m m₁ m₁' : C.Mem} {c c' : C.Chunk} {al al' : Nat} {p : C.Ptr} {b b' : C.BlockId}
    {off off' : Nat} {x x' : C.Val} (h : m.Load c al p b off m₁ x) (h' : m.Load c' al' p b' off' m₁' x') :
    b' = b ∧ off' = off := by
  cases h with
  | mk hr _ _ => cases h' with
    | mk hr' _ _ => exact resolve_det hr hr'

/-- Two reads in one memory at one pointer resolve to the same block and
starting offset (`C.Mem.LoadV.toLoad`). -/
theorem loadV_resolve {m m₁ m₁' : C.Mem} {c c' : C.Chunk} {al al' : Nat} {p : C.Ptr} {b b' : C.BlockId}
    {off off' : Nat} {x x' : C.Val} (h : m.LoadV c al p b off m₁ x) (h' : m.LoadV c' al' p b' off' m₁' x') :
    b' = b ∧ off' = off := by
  obtain ⟨_, _, h⟩ := h.toLoad
  obtain ⟨_, _, h'⟩ := h'.toLoad
  cases h with
  | mk hr _ _ => cases h' with
    | mk hr' _ _ => exact resolve_det hr hr'

/-- **The lowered load of a compound assignment**: either the operands'
accesses conflict (with the read of the load), which is undefined, or
the load is the C load and the stages begin. -/
theorem compound_load {es : Array LeanCFrontend.Ast.EnumInfo} {ρ' : Cfg.Temps} (hT : L.target = T) (hE : L.enums A.unit = es) (hty : CompTy T es k l ct tc fc wl wc sl sc kl kc)
    (hal : C.alignOf T es l.ty.ty = some al) (hTe : ∀ e, l.ty.ty = .enum e → T = Target.x86_64_linux)
    (hv : l.ty.quals.volatile = false)
    (ha : a.eval G ρ = some (.ptr p))
    (h : InstrStep G ρ (.load (⟨n₂⟩ : Temp (.int wl sl)) a al (readKind T es l.ty)) m ρ' m₁) :
    ∃ b off x, ρ' = compT₁ ρ n₂ x wl sl ∧ C.accessOf T es l.ty = some (Cfg.chunkOf (.int wl sl), al) ∧
      m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x ∧
      (C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩ f₂ ∨
        C.RedWrong ⟨L, A⟩ (compRedex o k l r ct tc fc fe ty p f₁ y f₂) m) := by
  cases h with
  | @load _ _ _ _ _ _ _ b off _ _ ha' hl =>
    rw [ha] at ha'; cases ha'
    have hacc : C.accessOf T es l.ty = some (Cfg.chunkOf (.int wl sl), al) := by
      unfold C.accessOf
      have hc : C.chunkOf T es l.ty.ty = some (Cfg.chunkOf (.int wl sl)) := by
        have hcl : C.chunkOf T es l.ty.ty = C.chunkOf T es (.int kl) := by
          rcases hty.hl with h | ⟨e, h, -⟩
          · rw [h]
          · obtain rfl := hTe e h; exact chunkOf_of_hl hty.hl
        rw [hcl]
        obtain ⟨hb, -, rfl⟩ := styOf_int hty.sl' hty.nbl
        have : C.chunkOf T es (.int kl) = some (.int (T.intLayout kl).size (T.isSigned kl)) := by
          have hs' := hty.sl'
          cases kl <;> first | exact absurd rfl hb | rfl | simp [styOf?] at hs'
        rw [this]; simp [Cfg.chunkOf, styOf_bytes hty.sl' hty.nbl]
      rw [hc, hal]
    replace hl := loadAt_readKind hacc hl
    refine ⟨_, _, _, rfl, hacc, hl, ?_⟩
    by_cases hnc : C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩ f₂
    · exact .inl hnc
    · refine .inr (.inl ⟨⟨fun k hk => ?_, ?_⟩, ?_⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> rfl
      · subst hT hE
        refine ⟨hv, by rw [hacc]; rfl, .inl ⟨?_, ⟨_, hty.hlk⟩, ⟨_, hty.hct⟩⟩⟩
        rw [kindR_arith hty.kind]; rfl
      · refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) fun r' m' hr hnp => ?_
        cases hr with
        | defer => exact hnp _ _ rfl
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
        | compound _ hacc' hnc' hl' =>
          subst hT hE
          rw [hacc] at hacc'; cases hacc'
          obtain ⟨rfl, rfl⟩ := loadV_resolve hl hl'
          exact hnc hnc'
        | fcompound _ _ _ _ _ hf =>
          have hk := kindR_arith hty.kind
          cases k <;> simp [C.arithIntOf, C.arithFltOf] at hk hf

/-- **A `set` of the stages continues them**, for any final code `fin`,
while the code still to run has not reached it (`hfin`: the remaining
code after the instruction is not `fin` itself). -/
theorem compStageW_step {op : ArithOp} {fin : List St} {ρ' ρ'' : Cfg.Temps} {cs cs' : List St} {i : Instr} {m'' : C.Mem}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y))
    (h : CompStageW G ρ n₂ er x (wl := wl) (sl := sl) fin cs ρ') (hc : cs = .instr i :: cs') (hfin : fin ≠ .instr i :: cs')
    (hs : InstrStep G ρ' i m₁ ρ'' m'') : m'' = m₁ ∧ CompStageW G ρ n₂ er x (wl := wl) (sl := sl) fin cs' ρ'' := by
  cases h with
  | s₁ =>
    simp only [compSetsW, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he =>
      refine ⟨rfl, ?_⟩
      simp only [Expr.eval, compT₁, Cfg.Temps.set] at he
      cases x with
      | int xi => simp [IR.asInt] at he; subst he; exact .s₂ rfl
      | _ => simp [IR.asInt] at he
  | s₂ hx =>
    simp only [List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he =>
      refine ⟨rfl, ?_⟩
      have he' := he
      rw [compEr_eval har hvr hy] at he'
      cases hz : C.intArith op sc wc.n _ y with
      | none => rw [hz] at he'; cases he'
      | some z =>
        rw [hz] at he'; cases he'
        exact .s₃ hx he
  | s₃ hx hz =>
    simp only [List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he =>
      refine ⟨rfl, ?_⟩
      simp [Expr.eval, Cfg.Temps.set, IR.asInt] at he
      subst he
      exact .s₄ hx hz
  | s₄ =>
    simp only [List.tail] at hc
    exact absurd hc hfin

/-- **A `set` of the stages continues them.** -/
theorem compStage_step {op : ArithOp} {ρ' ρ'' : Cfg.Temps} {cs cs' : List St} {i : Instr} {m'' : C.Mem}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y))
    (h : CompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') (hc : cs = .instr i :: cs') (hne : cs' ≠ [])
    (hs : InstrStep G ρ' i m₁ ρ'' m'') : m'' = m₁ ∧ CompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs' ρ'' :=
  compStageW_step har hvr hy h hc (fun he => hne (List.cons.inj he).2.symm) hs

/-- **The C redex of a compound assignment is undefined** if the load's
result `x` has no completion: `CombinedLoadUB`. -/
theorem compound_wrong {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = T) (hE : L.enums A.unit = es) (hty : CompTy T es k l ct tc fc wl wc sl sc kl kc)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (Cfg.chunkOf (.int wl sl), al))
    (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩ f₂)
    (hl : m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x)
    (ht : ¬ ∃ xi z m₄, x = .int xi ∧ C.intArith o sc wc.n (convTo wc sc xi) y = some z ∧
        m₁.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₄ ∧
        ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩) :
    C.RedWrong ⟨L, A⟩ (compRedex o k l r ct tc fc fe ty p f₁ y f₂) m := by
  subst hT hE
  refine (combinedLoadUB ⟨L, A⟩).compound hw hpos hv hacc ?_ ⟨_, hty.hlk⟩ ⟨_, hty.hct⟩ hnc hl ?_
  · rw [kindR_arith hty.kind]; rfl
  · exact fun h => ht ((compoundTail_iff (X := ⟨L, A⟩) rfl hty).1 h)

theorem store_resolve {m m' m'' : C.Mem} {c c' : C.Chunk} {al al' : Nat} {p : C.Ptr} {v v' : C.Val}
    {b b' : C.BlockId} {off off' : Nat} (h : m.Store c al p v b off m') (h' : m.Store c' al' p v' b' off' m'') :
    b' = b ∧ off' = off := by
  cases h with
  | mk hr _ _ _ => cases h' with
    | mk hr' _ _ _ => exact resolve_det hr hr'

/-- **An instruction of the stages with no step**: the load's result has
no completion. -/
theorem compStage_stuck {op : ArithOp} {ρ' : Cfg.Temps} {cs cs' : List St} {i : Instr}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y)) (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₂ a)
    (h : CompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') (hc : cs = .instr i :: cs')
    (hn : ¬ ∃ ρ'' m'', InstrStep G ρ' i m₁ ρ'' m'') (hnv : IR.NoVolHit m₁ b off (Cfg.chunkOf (.int wl sl)).size) :
    ¬ ∃ xi z m₄, x = .int xi ∧ C.intArith op sc wc.n (convTo wc sc xi) y = some z ∧
        m₁.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₄ ∧
        ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩ := by
  rintro ⟨xi, z, m₄, rfl, hi, hs, -⟩
  apply hn
  have hag := compStage_agree h
  cases h with
  | s₁ =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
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
    exact ⟨_, _, .set (v := .int (convTo wl sl z')) (by simp [Expr.eval, Cfg.Temps.set, IR.asInt])⟩
  | s₄ hx hz =>
    cases hx
    simp only [List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [compEr_eval har hvr hy, hi] at hz; cases hz
    exact ⟨_, _, .store (by rw [← eval_agree hag _ hra]; exact ha) (by simp [Expr.eval, Cfg.Temps.set]) hs
      hnv⟩

/-- **The lowered store of a compound assignment is the C step**: in the
memory before the combined step, the redex steps to the stored value,
with the memory after the lowered store; or it is undefined. -/
theorem compStage_store {es : Array LeanCFrontend.Ast.EnumInfo} {ρ' ρ'' : Cfg.Temps} {cs : List St} {i : Instr} {m₄ : C.Mem}
    (hT : L.target = T) (hE : L.enums A.unit = es) (hty : CompTy T es k l ct tc fc wl wc sl sc kl kc)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (Cfg.chunkOf (.int wl sl), al))
    (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩ f₂)
    (hl : m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x)
    (har : ArithR o ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y)) (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₂ a)
    (h : CompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') (hc : cs = [.instr i])
    (hs : InstrStep G ρ' i m₁ ρ'' m₄) :
    (ρ'' = ρ' ∧ ∃ v, (Expr.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))).eval G ρ' = some v ∧
      C.Red ⟨L, A⟩ (compRedex o k l r ct tc fc fe ty p f₁ y f₂) m
        (.val v (f₁ ++ f₂ ++ [⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩,
          ⟨true, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩])) m₄) ∨
      C.RedWrong ⟨L, A⟩ (compRedex o k l r ct tc fc fe ty p f₁ y f₂) m := by
  have hag := compStage_agree h
  cases h with
  | s₁ | s₂ | s₃ => simp at hc
  | @s₄ xi z hx hz =>
    simp only [List.tail, List.cons.injEq, and_true] at hc
    cases hc
    cases hs with
    | store hp he hst =>
      rw [← eval_agree hag _ hra, ha] at hp; cases hp
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he
      subst he
      have hz' := hz
      rw [compEr_eval har hvr hy] at hz'
      have hi : C.intArith o sc wc.n (convTo wc sc xi) y = some z := by
        cases h' : C.intArith o sc wc.n (convTo wc sc xi) y with
        | none => rw [h'] at hz'; cases hz'
        | some z₀ => rw [h'] at hz'; cases hz'; rfl
      by_cases ht : ∃ xi z m₄, x = .int xi ∧ C.intArith o sc wc.n (convTo wc sc xi) y = some z ∧
          m₁.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₄ ∧
          ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩
      · obtain ⟨xi', z', m₄', hx', hi', hs', hwc⟩ := ht
        rw [hx] at hx'; cases hx'
        rw [hi] at hi'; cases hi'
        obtain ⟨rfl, rfl⟩ := store_resolve hs' hst
        refine .inl ⟨rfl, .int (convTo wl sl z), by simp [Expr.eval, Cfg.Temps.set], ?_⟩
        subst hx hT hE
        have hk := kindR_arith hty.kind
        refine C.Red.compound (m₂ := m₁) (m₃ := m₁) (a := C.convInt L.target kc xi) (z := z) hv hacc hnc hl ?_ hk ?_ ?_ ?_ hwc
        · exact .int hty.htc (by rw [prog_enums₀]; exact hty.hlk) (by rw [hty.hct]; rfl)
        · rw [← convTo_convInt hty.sc' hty.nbc]; exact hi
        · rw [convTo_convInt hty.sl' hty.nbl]
          exact .int hty.hfc (by rw [hty.hct]; rfl) (by rw [prog_enums₀]; exact hty.hlk)
        · exact hst
      · exact .inr (compound_wrong hT hE hty hw hpos hv hacc hnc hl ht)

end CompoundLemmas

/-! ### `++` and `--`

The lowering of `++`/`--` is the code of a compound assignment whose
arithmetic is `± 1` (`incEr`), so `CompStage` describes its stages, with
the constant `1` as the right operand. -/

section IncDec
variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₁ : Nat} {a : Expr .ptr} {al : Nat}
  {wl wc : Bits} {sl sc : Bool} {x : C.Val} {pre inc : Bool} {l : Ast.Expr} {k : ArithKind} {ct ty : QualType} {fe : Bool}
  {p : C.Ptr} {fp : C.Footprint} {m m₁ : C.Mem} {b : C.BlockId} {off : Nat} {kl kc : IntKind} {T : Target}

/-- The arithmetic of `++`/`--`. -/
def incEr (inc : Bool) (n₁ : Nat) (wc : Bits) (sc : Bool) : Expr (.int wc sc) :=
  .bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1)

theorem incEr_arithR (inc : Bool) (n₁ : Nat) (wc : Bits) (sc : Bool) :
    ArithR (if inc then .add else .sub) ⟨.int wc sc, .temp ⟨n₁ + 1⟩⟩ ⟨.int wc sc, constOf wc sc 1⟩
      ⟨.int wc sc, incEr inc n₁ wc sc⟩ := by
  cases inc <;> exact .bin rfl rfl

theorem constOf_one {G : Cfg.Ctx} {ρ : Cfg.Temps} (wc : Bits) (sc : Bool) :
    (constOf wc sc 1).eval G ρ = some (.int 1) := by
  cases wc <;> cases sc <;> rfl

theorem readsBelow_const {hi : Nat} (wc : Bits) (sc : Bool) : ReadsBelow hi (constOf wc sc 1) := ReadsBelow.const

/-- The facts about the types of `++`/`--` the lemmas use. -/
structure IncTy (T : Target) (es : Array EnumInfo) (k : ArithKind) (l : Ast.Expr) (ct : QualType) (wl wc : Bits) (sl sc : Bool)
    (kl kc : IntKind) : Prop where
  /-- The lvalue's type, as `CompTy.hl`. -/
  hl : l.ty.ty = .int kl ∨ ∃ e, l.ty.ty = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some kl
  hct : ct.ty = .int kc
  sl' : styOf? es T (.int kl) = some (.int wl sl)
  sc' : styOf? es T (.int kc) = some (.int wc sc)
  kind : KindR k (.int wc sc)
  /-- The lvalue is not a `_Bool` (`Typed` refuses `++`/`--` on one). -/
  nbl : kl ≠ .bool
  /-- The computation type is not `_Bool` (it is promoted). -/
  nbc : kc ≠ .bool

theorem IncTy.hlk {T es k l ct wl wc sl sc kl kc} (h : IncTy T es k l ct wl wc sl sc kl kc) :
    C.intKindIn es l.ty.ty = some kl := intKindIn_of_hl h.hl

/-- The redex of `++`/`--`. -/
abbrev incRedex (pre inc : Bool) (l : Ast.Expr) (k : ArithKind) (ct : QualType) (fe : Bool) (ty : QualType) (p : C.Ptr) (fp : C.Footprint) :
    C.RExpr :=
  .op (.incDec pre inc l k ct fe) ty [.loc p fp]

/-- The C redex of `++`/`--` is undefined if the load's result has no
completion. -/
theorem incDec_wrong {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = T) (hE : L.enums A.unit = es) (hty : IncTy T es k l ct wl wc sl sc kl kc)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (Cfg.chunkOf (.int wl sl), al))
    (hl : m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x)
    (ht : ¬ ∃ xi z m₄, x = .int xi ∧ C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 = some z ∧
        m₁.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₄ ∧
        ¬ C.WriteClash (fp ++ []) ⟨true, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩) :
    C.RedWrong ⟨L, A⟩ (incRedex pre inc l k ct fe ty p fp) m := by
  subst hT hE
  refine (combinedLoadUB ⟨L, A⟩).incDec hw hpos hv hacc ?_ ⟨_, hty.hlk⟩ ⟨_, hty.hct⟩ hl ?_
  · rw [kindR_arith hty.kind]; rfl
  · rintro ⟨kl', kc', s, w, xi, r, m₂, hl', hc', hk, rfl, hi, hs, hwc⟩
    rw [hty.hlk] at hl'; cases hl'
    rw [hty.hct] at hc'; cases hc'
    rw [kindR_arith hty.kind] at hk; cases hk
    refine ht ⟨xi, r, m₂, rfl, ?_, ?_, by simpa using hwc⟩
    · rw [convTo_convInt hty.sc' hty.nbc]; exact hi
    · rw [convTo_convInt hty.sl' hty.nbl]; exact hs

/-- **The lowered store of `++`/`--` is the C step**, or the redex is
undefined. The value is the new one for a prefix operator, the loaded one
for a postfix one. -/
theorem incStage_store {es : Array LeanCFrontend.Ast.EnumInfo} {ρ' ρ'' : Cfg.Temps} {cs : List St} {i : Instr} {m₄ : C.Mem}
    (hT : L.target = T) (hE : L.enums A.unit = es) (hty : IncTy T es k l ct wl wc sl sc kl kc)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (Cfg.chunkOf (.int wl sl), al))
    (hl : m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x)
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₁ a)
    (h : CompStage G ρ n₁ a al (incEr inc n₁ wc sc) x (wl := wl) (sl := sl) cs ρ') (hc : cs = [.instr i])
    (hs : InstrStep G ρ' i m₁ ρ'' m₄) :
    (ρ'' = ρ' ∧ ∃ v, ValR G ρ' v (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) ∧
      C.Red ⟨L, A⟩ (incRedex pre inc l k ct fe ty p fp) m
        (.val v (fp ++ [⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩,
          ⟨true, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩])) m₄) ∨
      C.RedWrong ⟨L, A⟩ (incRedex pre inc l k ct fe ty p fp) m := by
  have hag := compStage_agree h
  have har := incEr_arithR inc n₁ wc sc
  cases h with
  | s₁ | s₂ | s₃ => simp at hc
  | @s₄ xi z hx hz =>
    simp only [List.tail, List.cons.injEq, and_true] at hc
    cases hc
    cases hs with
    | store hp he hst =>
      rw [← eval_agree hag _ hra, ha] at hp; cases hp
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he
      subst he
      have hz' := hz
      rw [compEr_eval har (readsBelow_const wc sc) (constOf_one wc sc)] at hz'
      have hi : C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 = some z := by
        cases h' : C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 with
        | none => rw [h'] at hz'; cases hz'
        | some z₀ => rw [h'] at hz'; cases hz'; rfl
      by_cases ht : ∃ xi z m₄, x = .int xi ∧
          C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 = some z ∧
          m₁.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₄ ∧
          ¬ C.WriteClash (fp ++ []) ⟨true, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) l⟩
      · obtain ⟨xi', z', m₄', hx', hi', hs', hwc⟩ := ht
        rw [hx] at hx'; cases hx'
        rw [hi] at hi'; cases hi'
        obtain ⟨rfl, rfl⟩ := store_resolve hs' hst
        subst hx
        refine .inl ⟨rfl, if pre then .int (convTo wl sl z) else .int xi, ?_, ?_⟩
        · cases pre
          · refine ⟨?_, loadV_tyOK hl⟩
            show (Expr.temp (⟨n₁⟩ : Temp (.int wl sl))).eval G _ = _
            simp only [compT₁]
            rw [eval_temp_set_ne (by omega), eval_temp_set_ne (by omega), eval_temp_set_ne (by omega),
              eval_temp_set]; rfl
          · exact ⟨by simp [Expr.eval, Cfg.Temps.set], TyOK.int (intFits_convTo _ _ _)⟩
        · subst hT hE
          have e : (if pre then C.Val.int (convTo wl sl z) else C.Val.int xi) =
              .int (if pre then C.convInt L.target kl z else xi) := by
            cases pre <;> simp [convTo_convInt hty.sl' hty.nbl]
          rw [e]
          refine C.Red.incDec hv hacc hty.hlk hty.hct (kindR_arith hty.kind) hl ?_ ?_ (by simpa using hwc)
          · rw [← convTo_convInt hty.sc' hty.nbc]; exact hi
          · rw [← convTo_convInt hty.sl' hty.nbl]; exact hst
      · exact .inr (incDec_wrong hT hE hty hw hpos hv hacc hl ht)

/-- A lowered load: the C semantics' load of the address. -/
theorem load_inv {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {t : Sty} {n : Nat} {a : Expr .ptr} {al : Nat} {p : C.Ptr}
    {ch : LoadKind} {m m₁ : C.Mem} (ha : a.eval G ρ = some (.ptr p)) (h : InstrStep G ρ (.load (⟨n⟩ : Temp t) a al ch) m ρ' m₁) :
    ∃ b off x, ρ' = ρ.set ⟨t, ⟨n⟩⟩ x ∧ IR.LoadAt ch m (Cfg.chunkOf t) al p b off m₁ x := by
  cases h with
  | load ha' hl => rw [ha] at ha'; cases ha'; exact ⟨_, _, _, rfl, hl⟩

/-- The C access of an integer lvalue of a lowered type. -/
theorem accessOf_int {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {kl : IntKind} {wl : Bits} {sl : Bool} {al : Nat}
    (hl : q.ty = .int kl) (hs : styOf? es T (.int kl) = some (.int wl sl)) (hnb : kl ≠ .bool)
    (hal : C.alignOf T es q.ty = some al) :
    C.accessOf T es q = some (Cfg.chunkOf (.int wl sl), al) := by
  obtain ⟨c, hc⟩ : ∃ c, C.chunkOf T es q.ty = some c := by
    rw [hl]; obtain ⟨hb, -⟩ := styOf_int hs hnb
    cases kl <;> first | exact absurd rfl hb | exact ⟨_, rfl⟩ | simp [styOf?] at hs
  have : C.accessOf T es q = some (c, al) := by unfold C.accessOf; rw [hc, hal]
  have h := chunk_of_sty (t := .int wl sl) (by rw [hl]; exact hs) (by rw [hl]; exact id)
    (by rw [hl]; exact fun h => hnb (by cases h; rfl)) this
  rw [this, h.1]

/-- `accessOf_int` at a lvalue type of `CompTy.hl`'s shape, at the
x86-64 target: an enumerated type of the slice is accessed as its
compatible integer type. -/
theorem accessOf_hl {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {kl : IntKind} {wl : Bits} {sl : Bool} {al : Nat}
    (hl : q.ty = .int kl ∨ ∃ e, q.ty = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some kl)
    (hs : styOf? es Target.x86_64_linux (.int kl) = some (.int wl sl)) (hnb : kl ≠ .bool)
    (hal : C.alignOf Target.x86_64_linux es q.ty = some al) :
    C.accessOf Target.x86_64_linux es q = some (Cfg.chunkOf (.int wl sl), al) := by
  rcases hl with hl | ⟨e, hl, he⟩
  · exact accessOf_int hl hs hnb hal
  · obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at hl hal; subst hl
    rw [Frontend.Slice.accessOf_enum_slice he]
    rw [Frontend.Slice.alignOf_enum_slice he] at hal
    exact accessOf_int rfl hs hnb hal

end IncDec

end VerifiedCC.Proof.Lower
