/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprVla

/-!
# The element size of the VLA updates and the stored bound

Milestone 9, PR 2c-ii-a (docs/design/VLA.md, section 10): the match
(`MRAt`) of `+=`/`-=` and `++`/`--` on a pointer to a variable length
array (`vmPtrCompoundAssign`, `vmPtrIncDec`) and of the bound of a VLA
type name in an expression (`vlaBoundExpr`), against C's rules at
`vla := true`.

* `MRAt.vmPtrCompound_stride`, `MRAt.vmPtrIncDec_stride` (a `Red` step
  and the new `MRAt`): once the designator (and, for `+=`/`-=`, the
  index) are evaluated and their code has run, C starts the element
  size (`Red.vmCompoundStride`, `Red.vmIncDecStride`, the size still
  `.src sz`) and the match moves to the stage with the size as an
  operand, with the same lowered code and no read held.

The catch-up of the stored bound's `rest` (`MRAt.vlaBoundRight`, through
`Red.vlaBoundR`) is in `CatchUp.lean` (`CU.vlaBoundR`). The steps of the
lowered read, `ptrAddDyn` and write against `Red.vmPtrCompound` and
`Red.vmPtrIncDec`, and of the bound's `init` against `Red.vlaBoundL`, are
VLA PR 2c-ii-b; the decomposition at `vla := true` is 2c-iv.

Owner: the VLA lane (2c-ii).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **The element size of `l += i`, `l -= i` is started** once the
designator and the index are evaluated and their code has run: C's
`Red.vmCompoundStride` appends the size, unevaluated, as the third
operand, and the match is `MRAt.vmPtrCompoundSz`, with the same code
and no read held (`C.heldRead`: the third operand is not yet a value). -/
theorem MRAt.vmPtrCompound_stride {X : ECtx} {fl : Bool} {lv i sz : Ast.Expr} {sub : Bool} {ty : QualType}
    {p : C.Ptr} {y : C.Val} {f₁ f₂ : C.Footprint} {n n₁ n₂ n₃ al : Nat} {pa : Expr .ptr} {w s}
    {ei : Expr (.int w s)} {cs : List St} {es : Expr .size} (hv : lv.ty.quals.volatile = false)
    (hl : MLAt X G ρ m fl (.loc p f₁) n [] pa n₁)
    (hi : MRAt X G ρ m fl (.val y f₂) n₁ [] (some ⟨.int w s, ei⟩) n₂)
    (hs : LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃) (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) :
    C.Red ⟨L, a⟩ (.op (.vmPtrCompoundAssign lv i sz sub) ty [.loc p f₁, .val y f₂]) m
        (.op (.vmPtrCompoundAssign lv i sz sub) ty [.loc p f₁, .val y f₂, .src sz]) m ∧
      MRAt X G ρ m fl (.op (.vmPtrCompoundAssign lv i sz sub) ty [.loc p f₁, .val y f₂, .src sz]) n
        (cs ++ [.instr (.load (⟨n₃⟩ : Temp .ptr) pa al .char),
          .instr (.ptrAddDyn ⟨n₃ + 1⟩ (.temp ⟨n₃⟩) ei sub es),
          .instr (.store pa (.temp (⟨n₃ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp ⟨n₃ + 1⟩⟩) (n₃ + 2) :=
  ⟨.vmCompoundStride rfl rfl, .vmPtrCompoundSz hv hl hi (.src hs) hal (by simp [C.heldRead])⟩

/-- **The element size of `++`/`--` is started** once the designator is
evaluated and its code has run (`Red.vmIncDecStride`,
`MRAt.vmPtrIncDecSz`). -/
theorem MRAt.vmPtrIncDec_stride {X : ECtx} {fl : Bool} {pre inc : Bool} {lv sz : Ast.Expr} {ty : QualType}
    {p : C.Ptr} {fp : C.Footprint} {n n₁ n₂ al : Nat} {pa : Expr .ptr} {cs : List St} {es : Expr .size}
    (hv : lv.ty.quals.volatile = false) (hl : MLAt X G ρ m fl (.loc p fp) n [] pa n₁)
    (hs : LowRAt X fl sz n₁ cs (some ⟨.size, es⟩) n₂) (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) :
    C.Red ⟨L, a⟩ (.op (.vmPtrIncDec pre inc lv sz) ty [.loc p fp]) m
        (.op (.vmPtrIncDec pre inc lv sz) ty [.loc p fp, .src sz]) m ∧
      MRAt X G ρ m fl (.op (.vmPtrIncDec pre inc lv sz) ty [.loc p fp, .src sz]) n
        (cs ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) pa al .char),
          .instr (.ptrAddDyn ⟨n₂ + 1⟩ (.temp ⟨n₂⟩) (constOf .b32 true 1) (!inc) es),
          .instr (.store pa (.temp (⟨n₂ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₂ + 1⟩ else ⟨n₂⟩)⟩) (n₂ + 2) :=
  ⟨.vmIncDecStride rfl, .vmPtrIncDecSz hv hl (.src hs) hal⟩

end

end VerifiedCC.Proof.Lower
