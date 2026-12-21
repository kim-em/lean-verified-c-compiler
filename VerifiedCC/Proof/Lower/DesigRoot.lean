/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Desig

/-!
# A named lvalue's root variable

Every lvalue `namedObj` designates, and every pointer `ptrObj` finds an
object for, has a root variable (`rootL`, `rootP`): the designation
invariant (D2, `DesigOK`) places its location in that variable's block.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

theorem subscriptObj_some {X : Ctx} {i : Option Nat} {o r} (h : subscriptObj X i o = some r) : o.isSome := by
  unfold subscriptObj at h; split at h <;> simp_all

theorem firstMemberObj_some {X : Ctx} {d : QualType} {f : Nat} {o r} (h : firstMemberObj X d f o = some r) :
    o.isSome := by
  unfold firstMemberObj at h; split at h <;> simp_all

theorem bind_some {α β} {o : Option α} {f : α → Option β} {r} (h : o.bind f = some r) : ∃ a, o = some a ∧ f a = some r := by
  cases o <;> simp_all

mutual
theorem namedObj_root {X : Ctx} : ∀ (e : Ast.Expr) {o}, namedObj X e = some o → (rootL e).isSome
  | ⟨n, ty, cat, loc⟩, o, h => by
    cases n
    case var r => simp [rootL]
    case member e c i =>
      simp only [namedObj] at h
      split at h
      · rename_i hn _; simp only [rootL]; exact namedObj_root e hn
      · cases h
    case deref p s =>
      rcases p with ⟨pn, pty, pcat, ploc⟩
      cases pn
      case ptrAdd p k el sub => simp only [namedObj] at h; simp only [rootL, rootP]; exact ptrObj_root p h
      all_goals (simp only [namedObj] at h; simp only [rootL]; exact ptrObj_root _ h)
    all_goals simp [namedObj] at h

theorem parentObj_root {X : Ctx} {dst : QualType} : ∀ (e : Ast.Expr) {o}, parentObj X dst e = some o → (rootL e).isSome
  | ⟨n, ty, cat, loc⟩, o, h => by
    cases n
    case member p c i =>
      simp only [parentObj] at h
      simp only [rootL]
      split at h
      · split at h
        · split at h
          · exact namedObj_root p h
          · exact parentObj_root p h
        · cases h
      · cases h
    all_goals simp [parentObj] at h

theorem ptrObj_root {X : Ctx} : ∀ (p : Ast.Expr) {acc : Option Int} {pd : Option QualType} {o},
    ptrObj X acc pd p = some o → (rootP p).isSome
  | ⟨n, ty, cat, loc⟩, acc, pd, o, h => by
    cases n
    case conv k a fc fe rp =>
      cases k
      case arrayDecay =>
        simp only [ptrObj] at h; simp only [rootP]
        split at h
        · obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (subscriptObj_some h); exact namedObj_root a hn
        · split at h
          · obtain ⟨_, -, h⟩ := bind_some h
            obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (firstMemberObj_some h)
            obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (subscriptObj_some h); exact namedObj_root a hn
          · cases h
      all_goals
        simp only [ptrObj] at h; simp only [rootP]
        split at h
        · exact ptrObj_root a h
        · split at h
          · exact ptrObj_root a h
          · split at h
            · exact ptrObj_root a h
            · obtain ⟨_, -, h⟩ := bind_some h; exact ptrObj_root a h
    case ptrAdd q j el sub =>
      simp only [ptrObj] at h; simp only [rootP]
      split at h
      · exact ptrObj_root q h
      · split at h
        · exact ptrObj_root q h
        · split at h
          · exact ptrObj_root q h
          · split at h
            · obtain ⟨_, -, h⟩ := bind_some h
              obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (firstMemberObj_some h); exact ptrObj_root q hn
            · cases h
    case addrOf e =>
      rcases e with ⟨en, ety, ecat, eloc⟩
      cases en
      case deref q s =>
        simp only [ptrObj] at h; simp only [rootP]
        split at h
        · exact ptrObj_root q h
        · split at h
          · exact ptrObj_root q h
          · exact ptrObj_root q h
      all_goals
        simp only [ptrObj] at h; simp only [rootP]
        split at h
        · have h1 := subscriptObj_some h
          rw [Option.isSome_map] at h1
          obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 h1; exact namedObj_root _ hn
        · split at h
          · obtain ⟨dst, -, h⟩ := bind_some h
            cases hc : (if ptrToComp ty then firstMemberObj X dst (X.L.comps X.act.unit).size (namedObj X _) else none) with
            | some r =>
              rw [hc] at h; split at hc
              · obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (firstMemberObj_some hc); exact namedObj_root _ hn
              · cases hc
            | none => rw [hc] at h; exact parentObj_root (X := X) (dst := dst) _ (by simpa using h)
          · cases h
    case comma a b => simp only [ptrObj] at h; simp only [rootP]; exact ptrObj_root b h
    case vlaBoundExpr x sz b => simp only [ptrObj] at h; simp only [rootP]; exact ptrObj_root b h
    all_goals simp [ptrObj] at h
end

end VerifiedCC.Proof.Lower
