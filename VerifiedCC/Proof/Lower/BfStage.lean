/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Combined

/-!
# The stage of a bit-field compound assignment (integer computation) or `++`/`--`

Bit-fields (docs/design/BITFIELDS.md). The definitions of the state between
the lowered `bfload` and the `bfstore` of a bit-field compound assignment
in an integer computation type (`Red.bfCompound`; a floating one,
`Red.bfFCompound`, is BF-7's) or of a `++`/`--` (`Red.bfIncDec`), below
`MidStage` so that `MidHAt` can carry it (`MidHAt.bf`, BF-4b-iii-c-2): the
final code (`bfFin`), the stages (`BfCompStage`), the two redexes
(`bfcompRedex`, `bfincRedex`) and the state (`BfMidH`). The state's head
facts are here (`BfMidH.head`, `BfMidH.head_nonAtomic`); the stage lemmas
are `CombinedBf`'s, and the state's step `MidStep`'s (`BfMidH.step`).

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

/-- The redex of a bit-field compound assignment, its operands settled. -/
abbrev bfcompRedex (op : ArithOp) (k : ArithKind) (l r : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (fe : Bool)
    (ty : QualType) (x : Ast.Expr) (c i : Nat) (bty : QualType) (q : C.Ptr) (f₁ : C.Footprint) (y : Int)
    (f₂ : C.Footprint) : C.RExpr :=
  .op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc q f₁], .val (.int y) f₂]

/-- The redex of a bit-field `++`/`--`, its designator settled. -/
abbrev bfincRedex (pre inc : Bool) (l : Ast.Expr) (k : ArithKind) (ct : QualType) (fe : Bool) (ty : QualType)
    (x : Ast.Expr) (c i : Nat) (bty : QualType) (q : C.Ptr) (fp : C.Footprint) : C.RExpr :=
  .op (.incDec pre inc l k ct fe) ty [.op (.bitField x c i) bty [.loc q fp]]

/-- **The stages of a bit-field compound assignment** (`CompStageW` with
`bfFin`): between the lowered `bfload` (of `x`, from `ρ`) and its
`bfstore`. -/
abbrev BfCompStage (G : Cfg.Ctx) (ρ : Cfg.Temps) (n₂ : Nat) (a : Expr .ptr) (bf : BitFieldLayout) (sz : Nat)
    {w wc : Bits} {s sc : Bool} (er : Expr (.int wc sc)) (x : C.Val) : List St → Cfg.Temps → Prop :=
  CompStageW G ρ n₂ er x (wl := w) (sl := s) (bfFin n₂ a bf sz w s)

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


/-- A `BfMidH` stage's next instruction is an ordinary one (as
`compStage_head`). -/
theorem BfMidH.head {G ρ₀ m T es cs h n₀ ρ mL code r₀ n₀'} (h : BfMidH G ρ₀ m T es cs h n₀ ρ mL code r₀ n₀') :
    ∃ i rest, code = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false := by
  cases h with
  | compound _ _ _ _ _ _ _ _ _ _ _ _ _ hs => cases hs <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | incDec _ _ _ _ _ _ _ _ _ _ hs => cases hs <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- The head instruction of a `BfMidH` stage is no atomic operation. -/
theorem BfMidH.head_nonAtomic {G ρ₀ m T es cs h n₀ ρ mL code r₀ n₀'} (h : BfMidH G ρ₀ m T es cs h n₀ ρ mL code r₀ n₀')
    {i : Instr} {rest : List St} (he : code = .instr i :: rest) : i.isAtomic = false := by
  cases h with
  | compound _ _ _ _ _ _ _ _ _ _ _ _ _ hs => cases hs <;> cases he <;> rfl
  | incDec _ _ _ _ _ _ _ _ _ _ hs => cases hs <;> cases he <;> rfl

end VerifiedCC.Proof.Lower
