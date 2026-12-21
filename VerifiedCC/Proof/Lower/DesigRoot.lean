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

/-! ### The volatility a designation inherits from its root -/

/-- `hasVolatile` is the volatility the innermost elements get. -/
theorem hasVolatile_arrayQuals : ∀ t : QualType, hasVolatile t = (arrayQuals t).volatile
  | ⟨.array e _, q, _⟩ => by
    simp only [hasVolatile, arrayQuals, Quals.union, hasVolatile_arrayQuals e, Bool.or_comm]
  | ⟨.void, _, _⟩ | ⟨.int _, _, _⟩ | ⟨.enum _, _, _⟩ | ⟨.float _, _, _⟩ | ⟨.complex _, _, _⟩
  | ⟨.pointer _, _, _⟩ | ⟨.function _, _, _⟩ | ⟨.composite _, _, _⟩ | ⟨.atomic .., _, _⟩ | ⟨.nullptr, _, _⟩ => by
    simp [hasVolatile, arrayQuals]

/-- The declared type of the root variable `r`, as `namedObj` reads it. -/
def rootTy (X : Ctx) : VarRef → Option QualType
  | .local x => (X.act.localVar x).map (·.type)
  | .global s _ =>
    match X.L.units[X.act.unit]? with
    | some P => (P.globals.toList.find? (·.symbol == s)).map (·.type)
    | none => none

/-- **What a designation inherits from a root of type `T`**: it is
`volatile` when its own type is, and when `T` has a volatile part, it
is `volatile` or its innermost elements are. -/
def NInv (T : QualType) (o : QualType × Bool × Bool × (Nat → Option (Nat × Option Nat))) : Prop :=
  (o.1.quals.volatile = true → o.2.1 = true) ∧ (hasVolatile T = true → o.2.1 = true ∨ (arrayQuals o.1).volatile = true)

theorem NInv.member {T t : QualType} {v p : Bool} {l l'} (mt : QualType) (hc : ∃ c, t.ty = .composite c)
    (h : NInv T (t, v, p, l)) : NInv T (mt, v || mt.quals.volatile, p, l') := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2 ⊢
  refine ⟨fun hm => by simp [hm], fun hv => ?_⟩
  rcases h2 hv with h3 | h3
  · simp [h3]
  · rcases t with ⟨ty, q, w⟩
    simp only [QualType.ty] at hc; subst hc
    simp only [arrayQuals] at h3
    simp [h1 h3]

theorem NInv.sub {T : QualType} {X : Ctx} {i : Option Nat} {o o'} (h : NInv T o)
    (hs : subscriptObj X i (some o) = some o') : NInv T o' := by
  obtain ⟨⟨ty, q, w⟩, v, p, l⟩ := o
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  cases ty with
  | array el len =>
    simp only [subscriptObj] at hs
    split at hs
    · cases hs
    · cases hs
      refine ⟨fun hm => by simp [hm], fun hv => ?_⟩
      dsimp only
      rcases h2 hv with h3 | h3
      · simp [h3]
      · simp only [arrayQuals, Quals.union, Bool.or_eq_true] at h3
        rcases h3 with h3 | h3
        · exact .inr h3
        · simp [h1 h3]
  | _ => simp [subscriptObj] at hs

theorem NInv.wrap {T t : QualType} {v p : Bool} {l} (h : NInv T (t, v, p, l)) :
    NInv T (.mk (.array t (.fixed 1)) {} none, v, p, l) :=
  ⟨fun hm => absurd hm Bool.false_ne_true, fun hv => by
    rcases h.2 hv with h1 | h1
    · exact .inl h1
    · exact .inr (by simp [arrayQuals, Quals.union, h1])⟩

theorem NInv.fms {T : QualType} {X : Ctx} {dst : QualType} :
    ∀ (f : Nat) {o o'}, NInv T o → o' ∈ firstMemberObjs X dst f o → NInv T o'
  | 0, ⟨t, v, p, l⟩, o', h, hm => by
    unfold firstMemberObjs at hm
    split at hm
    · simp only [List.mem_singleton] at hm; subst hm; exact h
    · simp at hm
  | f + 1, ⟨t, v, p, l⟩, o', h, hm => by
    unfold firstMemberObjs at hm
    split at hm
    · simp only [List.mem_singleton] at hm; subst hm; exact h
    · cases ht : t.ty with
      | composite c =>
        simp only [ht] at hm
        split at hm
        · simp only [List.mem_flatMap, List.mem_filter] at hm
          obtain ⟨mb, -, hm⟩ := hm
          exact NInv.fms f (NInv.member mb.type ⟨c, ht⟩ h) hm
        · simp at hm
      | _ => simp [ht] at hm

theorem NInv.fm {T : QualType} {X : Ctx} {dst : QualType} {f : Nat} {o o'} (h : NInv T o)
    (hs : firstMemberObj X dst f (some o) = some o') : NInv T o' := by
  simp only [firstMemberObj] at hs
  split at hs
  · obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.1 hs
    exact NInv.fms f h (by rw [htl]; exact List.mem_cons_self ..)
  · cases hs

end VerifiedCC.Proof.Lower
