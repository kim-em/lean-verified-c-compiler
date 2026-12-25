/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code
import VerifiedCC.Proof.Lower.SliceV

/-!
# The typing of an atomic operation's object, against the lowering's access

docs/design/ATOMICS.md, PR A5-4: `Typed` at `atom := true` types an
atomic operation's object by `Typed.atomTyOf` (its non-atomic slice type,
an integer or pointer type, lock-free and not volatile); the lowering
accesses it by `Lower.atomAcc`. These are the facts that relate them:

* `atomTyOf_spec`: the slice type is that of the object's non-atomic type
  (`Typed.atomBase`), an integer or pointer type, with a non-volatile
  lock-free access (`C.atomicAccessNV`);
* `atomAcc_sty`: the lowered type of the access is the lowered type of
  that slice type;
* `valOkAt_atom`: so a lowered result at that type is of the lowered type
  of the node's slice type, where the typing makes it `atomTyOf`'s.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- **The slice type of an atomic operation's object** (`atomTyOf`): its
non-atomic type's (`atomBase`), an integer or pointer type, with a
non-volatile lock-free access. -/
theorem atomTyOf_spec {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} (h : Typed.atomTyOf Y obj = some τ) :
    Slice.QualType.slice? Y.P.enums (Typed.atomBase obj.ty) = some τ ∧
      (C.atomicAccessNV Y.T Y.P.enums obj.ty).isSome = true ∧ ((∃ k, τ = .int k) ∨ ∃ p, τ = .ptr p) := by
  have hnv : (C.atomicAccessNV Y.T Y.P.enums obj.ty).isSome = true := by
    cases hc : (C.atomicAccessNV Y.T Y.P.enums obj.ty).isSome
    · simp [Typed.atomTyOf, hc] at h
    · rfl
  cases hsl : Slice.QualType.slice? Y.P.enums (Typed.atomBase obj.ty) with
  | none => simp [Typed.atomTyOf, hsl] at h
  | some τ' =>
    cases τ' <;> simp [Typed.atomTyOf, hsl] at h
    · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, hnv, .inl ⟨_, rfl⟩⟩
    · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, hnv, .inr ⟨_, rfl⟩⟩

/-- **The lowered type of an atomic access** is the lowered type of the
object's slice type. -/
theorem atomAcc_sty {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} {fl : Bool} {t : Sty} {al : Nat} {lk : LoadKind}
    (h : Typed.atomTyOf Y obj = some τ) (hA : atomAcc Target.x86_64_linux Y.P.enums obj.ty fl = some (t, al, lk)) :
    t = sty τ := by
  obtain ⟨hsl, -, -⟩ := atomTyOf_spec h
  have h0 : styOf? Y.P.enums Target.x86_64_linux obj.ty.ty.nonAtomic = some (sty τ) := styOf?_slice hsl
  have hnf : ∀ k, obj.ty.ty.nonAtomic ≠ .float k := slice_not_float hsl
  have h1 : styOf? Y.P.enums Target.x86_64_linux obj.ty.ty.nonAtomic fl = some (sty τ) := by
    cases fl
    · exact h0
    · rw [styOf?_true hnf]; exact h0
  unfold atomAcc at hA
  split at hA
  · cases hA
  split at hA <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hA
  all_goals (rename_i hs; obtain ⟨rfl, -, -⟩ := hA; rw [h1] at hs; exact (Option.some.inj hs).symm)

/-- **A lowered atomic result has the node's type**: where the typing
gives the node the object's slice type (`atomTyOf`), a result of the
access's lowered type is of the lowered type of the node's slice type at
the flag `vol`. -/
theorem valOkAt_atom {Y : Typed.Ctx} {obj : Ast.Expr} {ty : QualType} {vo fl : Bool} {t : Sty} {al : Nat}
    {lk : LoadKind} (hA : atomAcc Target.x86_64_linux Y.P.enums obj.ty fl = some (t, al, lk))
    (h : Slice.QualType.sliceAt? Y.P.enums vo ty = Typed.atomTyOf Y obj) (x : Expr t) :
    ValOkAt Y.P.enums vo ty (some ⟨t, x⟩) :=
  valOkAt_some fun _ hτ => atomAcc_sty (h ▸ hτ) hA

end VerifiedCC.Proof.Lower
