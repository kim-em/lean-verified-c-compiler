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

theorem samePointee_ptr : ∀ {s d : QualType}, samePointee s d = true → isPtrTy d = true
  | ⟨.pointer ⟨_, _, _⟩, _, _⟩, ⟨.pointer ⟨_, _, _⟩, _, _⟩, _ => rfl
  | ⟨.void, _, _⟩, _, h | ⟨.int _, _, _⟩, _, h | ⟨.enum _, _, _⟩, _, h | ⟨.float _, _, _⟩, _, h
  | ⟨.complex _, _, _⟩, _, h | ⟨.array .., _, _⟩, _, h | ⟨.function _, _, _⟩, _, h | ⟨.composite _, _, _⟩, _, h
  | ⟨.atomic .., _, _⟩, _, h | ⟨.nullptr, _, _⟩, _, h => by simp [samePointee] at h
  | ⟨.pointer _, _, _⟩, ⟨.void, _, _⟩, h | ⟨.pointer _, _, _⟩, ⟨.int _, _, _⟩, h
  | ⟨.pointer _, _, _⟩, ⟨.enum _, _, _⟩, h | ⟨.pointer _, _, _⟩, ⟨.float _, _, _⟩, h
  | ⟨.pointer _, _, _⟩, ⟨.complex _, _, _⟩, h | ⟨.pointer _, _, _⟩, ⟨.array .., _, _⟩, h
  | ⟨.pointer _, _, _⟩, ⟨.function _, _, _⟩, h | ⟨.pointer _, _, _⟩, ⟨.composite _, _, _⟩, h
  | ⟨.pointer _, _, _⟩, ⟨.atomic .., _, _⟩, h | ⟨.pointer _, _, _⟩, ⟨.nullptr, _, _⟩, h => by
    simp [samePointee] at h

theorem ptr_of_tests {s d : QualType} (h : signPointee s d = true ∨ ptrToChar d = true ∨ ptrToVoid d = true) :
    isPtrTy d = true := by
  rcases d with ⟨dt, _, _⟩
  cases dt <;> simp_all [isPtrTy, signPointee, ptrToChar, ptrToVoid] <;>
    (rcases s with ⟨st, _, _⟩; cases st <;> simp_all [signPointee])

/-- A conversion's `convAcc` is a pointer's. -/
theorem convAcc_ptr {s d : QualType} {acc r} (h : convAcc s d acc = some r) : isPtrTy d = true := by
  unfold convAcc at h
  split at h
  · rename_i hs
    rcases Bool.or_eq_true_iff.1 hs with hs | hs
    · exact samePointee_ptr hs
    · exact ptr_of_tests (.inl hs)
  · split at h
    · rename_i hs; exact ptr_of_tests (s := s) (.inr (.inl (Bool.and_eq_true_iff.1 hs).2))
    · split at h
      · rename_i hs; exact ptr_of_tests (s := s) (.inr (.inr (Bool.and_eq_true_iff.1 hs).2))
      · cases h

theorem firstMemberObjs_ptr {X : Ctx} {d : QualType} :
    ∀ (f : Nat) (o) {r}, r ∈ firstMemberObjs X d f o → isPtrTy d = true
  | f, ⟨t, v, pk, loc⟩, r, h => by
    unfold firstMemberObjs at h
    split at h
    · rename_i hs; exact samePointee_ptr hs
    · split at h
      · split at h
        · obtain ⟨mb, -, hm⟩ := List.mem_flatMap.1 h
          exact firstMemberObjs_ptr _ _ hm
        · simp at h
      · simp at h

theorem firstMemberObj_ptr {X : Ctx} {d : QualType} {f : Nat} {o r} (h : firstMemberObj X d f o = some r) :
    isPtrTy d = true := by
  unfold firstMemberObj at h
  split at h
  · split at h
    · exact firstMemberObjs_ptr f _ (List.mem_of_head? h)
    · cases h
  · cases h

theorem parentObj_ptr {X : Ctx} {d : QualType} : ∀ (e : Ast.Expr) {o}, parentObj X d e = some o → isPtrTy d = true
  | ⟨n, ty, cat, loc⟩, o, h => by
    cases n
    case member p c i =>
      simp only [parentObj] at h
      split at h
      · split at h
        · split at h
          · rename_i hs; exact samePointee_ptr hs
          · exact parentObj_ptr p h
        · cases h
      · cases h
    all_goals simp [parentObj] at h

theorem ptr_of_vc {d : QualType} (h : (ptrToVoid d || ptrToChar d) = true) : isPtrTy d = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ptr_of_tests (s := d) (.inr (.inr h))
  · exact ptr_of_tests (s := d) (.inr (.inl h))

theorem pendAcc_some_ptr {d : QualType} {ty acc r} (h : pendAcc (some d) ty acc = some r) : isPtrTy d = true :=
  convAcc_ptr h

/-- **A pending conversion `ptrObj` finds an object through is to a
pointer type** (c-2a-ii settled item 17 (1), from the trusted `convAcc`
and `ptrObj` as they stand): so the operand of a conversion to a type
that is not a pointer, such as a pointer-to-integer conversion's under
an integer-to-pointer one, designates nothing. -/
theorem ptrObj_some_ptr {X : Ctx} : ∀ (p : Ast.Expr) {acc : Option Int} {d : QualType} {o},
    ptrObj X acc (some d) p = some o → isPtrTy d = true
  | ⟨n, ty, cat, loc⟩, acc, d, o, h => by
    cases n
    case conv k a fc fe rp =>
      cases k
      case arrayDecay =>
        simp only [ptrObj] at h
        split at h
        · rename_i _ hp; exact pendAcc_some_ptr hp
        · split at h
          · obtain ⟨_, he, h⟩ := bind_some h; cases he; exact firstMemberObj_ptr h
          · cases h
      all_goals
        simp only [ptrObj] at h
        split at h
        · rename_i hs
          simp only [Option.any_some, Bool.and_eq_true, Bool.or_eq_true] at hs
          rcases hs.2 with hs | hs
          · exact samePointee_ptr hs
          · exact ptr_of_tests (s := a.ty) (.inl hs)
        · split at h
          · exact ptrObj_some_ptr a h
          · split at h
            · exact ptrObj_some_ptr a h
            · obtain ⟨_, hp, -⟩ := bind_some h; exact pendAcc_some_ptr hp
    case ptrAdd q j el sub =>
      simp only [ptrObj] at h
      split at h
      · exact ptrObj_some_ptr q h
      · split at h
        · rename_i _ hp; exact pendAcc_some_ptr hp
        · split at h
          · exact ptrObj_some_ptr q h
          · split at h
            · obtain ⟨_, he, h⟩ := bind_some h; cases he; exact firstMemberObj_ptr h
            · cases h
    case addrOf e =>
      rcases e with ⟨en, ety, ecat, eloc⟩
      cases en
      case deref q s =>
        simp only [ptrObj] at h
        split at h
        · exact ptrObj_some_ptr q h
        · split at h
          · rename_i _ hp; exact pendAcc_some_ptr hp
          · exact ptrObj_some_ptr q h
      all_goals
        simp only [ptrObj] at h
        split at h
        · rename_i _ hp; exact pendAcc_some_ptr hp
        · split at h
          · obtain ⟨dst, he, h⟩ := bind_some h
            cases he
            cases hc : (if ptrToComp ty then firstMemberObj X _ (X.L.comps X.act.unit).size (namedObj X _) else none) with
            | some r =>
              rw [hc] at h; split at hc
              · exact firstMemberObj_ptr hc
              · cases hc
            | none => rw [hc] at h; exact parentObj_ptr (X := X) _ (by simpa using h)
          · cases h
    case comma a b => simp only [ptrObj] at h; exact ptrObj_some_ptr b h
    case vlaBoundExpr x sz b => simp only [ptrObj] at h; exact ptrObj_some_ptr b h
    all_goals simp [ptrObj] at h

/-- A conversion node `ptrObj` finds an object through is of a pointer
type, an array's decay aside. -/
theorem conv_ty_ptr {X : Ctx} {k : ConvKind} {a : Ast.Expr} {fc fe rp ty cat loc acc pd o}
    (hk : k ≠ .arrayDecay) (h : ptrObj X acc pd ⟨.conv k a fc fe rp, ty, cat, loc⟩ = some o) : isPtrTy ty = true := by
  cases k
  case arrayDecay => exact absurd rfl hk
  all_goals
    simp only [ptrObj] at h
    split at h
    · rename_i hs
      cases pd with
      | none => simp at hs
      | some T => simp only [Option.any_some, Bool.and_eq_true] at hs; exact ptr_of_vc hs.1
    · split at h
      · rename_i hs; simp only [Bool.and_eq_true] at hs; exact ptr_of_vc hs.1.2
      · split at h
        · rename_i hs; simp only [Bool.and_eq_true] at hs; exact samePointee_ptr hs.2
        · obtain ⟨_, -, h⟩ := bind_some h; exact ptrObj_some_ptr a h

mutual
theorem namedObj_root {X : Ctx} : ∀ (e : Ast.Expr) {o}, ChainL e → namedObj X e = some o → (rootL e).isSome
  | ⟨n, ty, cat, loc⟩, o, hc, h => by
    cases n
    case var r => simp [rootL]
    case member e c i =>
      simp only [namedObj] at h; simp only [ChainL] at hc
      split at h
      · rename_i hn _; simp only [rootL]; exact namedObj_root e hc hn
      · cases h
    case deref p s =>
      rcases p with ⟨pn, pty, pcat, ploc⟩
      cases pn
      case ptrAdd p k el sub =>
        simp only [namedObj] at h; simp only [ChainL, ChainP] at hc; simp only [rootL, rootP]; exact ptrObj_root p hc h
      all_goals (simp only [namedObj] at h; simp only [ChainL] at hc; simp only [rootL]; exact ptrObj_root _ hc h)
    all_goals simp [namedObj] at h

theorem parentObj_root {X : Ctx} {dst : QualType} : ∀ (e : Ast.Expr) {o}, ChainL e → parentObj X dst e = some o →
    (rootL e).isSome
  | ⟨n, ty, cat, loc⟩, o, hc, h => by
    cases n
    case member p c i =>
      simp only [parentObj] at h; simp only [ChainL] at hc
      simp only [rootL]
      split at h
      · split at h
        · split at h
          · exact namedObj_root p hc h
          · exact parentObj_root p hc h
        · cases h
      · cases h
    all_goals simp [parentObj] at h

theorem ptrObj_root {X : Ctx} : ∀ (p : Ast.Expr) {acc : Option Int} {pd : Option QualType} {o},
    ChainP p → ptrObj X acc pd p = some o → (rootP p).isSome
  | ⟨n, ty, cat, loc⟩, acc, pd, o, hc, h => by
    cases n
    case conv k a fc fe rp =>
      cases k
      case arrayDecay =>
        simp only [ptrObj] at h; simp only [ChainP] at hc; simp only [rootP]
        split at h
        · obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (subscriptObj_some h); exact namedObj_root a hc hn
        · split at h
          · obtain ⟨_, -, h⟩ := bind_some h
            obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (firstMemberObj_some h)
            obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (subscriptObj_some h); exact namedObj_root a hc hn
          · cases h
      case toBool =>
        have := conv_ty_ptr (by decide) h; simp only [ChainP] at hc; simp [hc.1 trivial] at this
      all_goals
        have hty := conv_ty_ptr (by decide) h
        simp only [ptrObj] at h; simp only [ChainP] at hc
        set_option linter.unusedSimpArgs false in
        simp only [rootP, hty, Bool.true_and, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        split at h
        · exact ptrObj_root a hc.2 h
        · split at h
          · exact ptrObj_root a hc.2 h
          · split at h
            · exact ptrObj_root a hc.2 h
            · obtain ⟨_, -, h⟩ := bind_some h; exact ptrObj_root a hc.2 h
    case ptrAdd q j el sub =>
      simp only [ptrObj] at h; simp only [ChainP] at hc; simp only [rootP]
      split at h
      · exact ptrObj_root q hc h
      · split at h
        · exact ptrObj_root q hc h
        · split at h
          · exact ptrObj_root q hc h
          · split at h
            · obtain ⟨_, -, h⟩ := bind_some h
              obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (firstMemberObj_some h); exact ptrObj_root q hc hn
            · cases h
    case addrOf e =>
      rcases e with ⟨en, ety, ecat, eloc⟩
      cases en
      case deref q s =>
        simp only [ptrObj] at h; simp only [ChainP] at hc; simp only [rootP]
        split at h
        · exact ptrObj_root q hc h
        · split at h
          · exact ptrObj_root q hc h
          · exact ptrObj_root q hc h
      all_goals
        simp only [ptrObj] at h; simp only [ChainP] at hc; simp only [rootP]
        split at h
        · have h1 := subscriptObj_some h
          rw [Option.isSome_map] at h1
          obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 h1; exact namedObj_root _ hc hn
        · split at h
          · obtain ⟨dst, -, h⟩ := bind_some h
            cases hc' : (if ptrToComp ty then firstMemberObj X dst (X.L.comps X.act.unit).size (namedObj X _) else none) with
            | some r =>
              rw [hc'] at h; split at hc'
              · obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (firstMemberObj_some hc'); exact namedObj_root _ hc hn
              · cases hc'
            | none => rw [hc'] at h; exact parentObj_root (X := X) (dst := dst) _ hc (by simpa using h)
          · cases h
    case comma a b => simp only [ptrObj] at h; simp only [ChainP] at hc; simp only [rootP]; exact ptrObj_root b hc h
    case vlaBoundExpr x sz b =>
      simp only [ptrObj] at h; simp only [ChainP] at hc; simp only [rootP]; exact ptrObj_root b hc h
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
is `volatile` or its innermost elements are; and then, when `T` has a
size in the unit (`typeSize`), a designation that is not `volatile` is
an array or element whose instance `[lo, h)` is exactly its own size
(the position fact, c-2a-ii settled item 30), so all of its bytes are
volatile (`volRangesWith_typeSize`). -/
def NInv (X : Ctx) (T : QualType) (o : QualType × Bool × Bool × (Nat → Option (Nat × Option Nat))) : Prop :=
  (o.1.quals.volatile = true → o.2.1 = true) ∧ (hasVolatile T = true → o.2.1 = true ∨ (arrayQuals o.1).volatile = true) ∧
  (hasVolatile T = true → (typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) T).isSome = true → o.2.1 = false → ∀ off lo hi, o.2.2.2 off = some (lo, hi) →
    ∃ h, hi = some h ∧ lo ≤ h ∧ typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) o.1 = some (h - lo))

theorem NInv.member {X : Ctx} {T t : QualType} {v p : Bool} {l l'} (mt : QualType)
    (hc : hasVolatile T = true → ∃ c, t.ty = .composite c)
    (h : NInv X T (t, v, p, l)) : NInv X T (mt, v || mt.quals.volatile, p, l') := by
  obtain ⟨h1, h2, -⟩ := h
  dsimp only at h1 h2
  have hv : hasVolatile T = true → v = true := fun hT => by
    obtain ⟨c, hc⟩ := hc hT
    rcases h2 hT with h3 | h3
    · exact h3
    · rcases t with ⟨ty, q, w⟩
      simp only [QualType.ty] at hc; subst hc
      simp only [arrayQuals] at h3
      exact h1 h3
  refine ⟨fun hm => by simp [hm], fun hT => .inl (by simp [hv hT]), fun hT _ hf => ?_⟩
  simp [hv hT] at hf

theorem NInv.sub {X : Ctx} {T : QualType} {i : Option Nat} {o o'} (h : NInv X T o)
    (hs : subscriptObj X i (some o) = some o') : NInv X T o' := by
  obtain ⟨⟨ty, q, w⟩, v, p, l⟩ := o
  obtain ⟨h1, h2, hP⟩ := h
  dsimp only at h1 h2 hP
  cases ty with
  | array el len =>
    simp only [subscriptObj] at hs
    split at hs
    · cases hs
    · cases hs
      refine ⟨fun hm => by simp [hm], fun hv => ?_, fun hv hn hf off lo hi hl => ?_⟩
      · dsimp only
        rcases h2 hv with h3 | h3
        · simp [h3]
        · simp only [arrayQuals, Quals.union, Bool.or_eq_true] at h3
          rcases h3 with h3 | h3
          · exact .inr h3
          · simp [h1 h3]
      · dsimp only at hf hl ⊢
        have hv' : v = false := by simp only [Bool.or_eq_false_iff] at hf; exact hf.1
        simp only [elemLoc] at hl
        obtain ⟨⟨lo₀, hi₀⟩, hl₀, hl⟩ := Option.bind_eq_some_iff.1 hl
        obtain ⟨h₀, rfl, -, hN⟩ := hP hv hn hv' off lo₀ hi₀ hl₀
        cases len with
        | fixed n =>
          simp only [typeSize] at hN
          obtain ⟨sz, hsz, -⟩ := Option.map_eq_some_iff.1 hN
          simp only [hsz] at hl
          split at hl <;>
            (simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hl
             obtain ⟨-, rfl, rfl⟩ := hl
             exact ⟨_, rfl, Nat.le_add_right _ _, by simp [hsz]⟩)
        | _ => simp [typeSize, objSize, scalarSize] at hN
  | _ => simp [subscriptObj] at hs

theorem NInv.wrap {X : Ctx} {T t : QualType} {v p : Bool} {l} (h : NInv X T (t, v, p, l)) :
    NInv X T (.mk (.array t (.fixed 1)) {} none, v, p, l) :=
  ⟨fun hm => absurd hm Bool.false_ne_true, fun hv => by
    rcases h.2.1 hv with h1 | h1
    · exact .inl h1
    · exact .inr (by simp [arrayQuals, Quals.union, h1]), fun hv hn hf off lo hi hl => by
    obtain ⟨h₀, rfl, hle, hN⟩ := h.2.2 hv hn hf off lo hi hl
    exact ⟨h₀, rfl, hle, by simp [typeSize, hN]⟩⟩

theorem NInv.fms {T : QualType} {X : Ctx} {dst : QualType} :
    ∀ (f : Nat) {o o'}, NInv X T o → o' ∈ firstMemberObjs X dst f o → NInv X T o'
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
          exact NInv.fms f (NInv.member mb.type (fun _ => ⟨c, ht⟩) h) hm
        · simp at hm
      | _ => simp [ht] at hm

theorem NInv.fm {T : QualType} {X : Ctx} {dst : QualType} {f : Nat} {o o'} (h : NInv X T o)
    (hs : firstMemberObj X dst f (some o) = some o') : NInv X T o' := by
  simp only [firstMemberObj] at hs
  split at hs
  · obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.1 hs
    exact NInv.fms f h (by rw [htl]; exact List.mem_cons_self ..)
  · cases hs

/-! ### The root lemma

A designation `namedObj` finds for a named lvalue rooted at a variable
of declared type `T` (`rootTy`) has `NInv T`: when `T` has a volatile
part, it is `volatile` or an array of volatile elements. It needs each
member access on the path to be of a structure or union (`MemsC`, from
`PathTyped`; c-2a-ii settled item 26). -/

/-- Each member operand of `e` rooted at `r` designates a structure or
union, when `r`'s declared type has a volatile part (from `PathTyped`,
`memsC_of_pt`). -/
def MemsC (X : Ctx) (r : VarRef) (e : Ast.Expr) : Prop :=
  ∀ e' ∈ exprMems e, rootL e' = some r → ∀ T, rootTy X r = some T → hasVolatile T = true →
    ∀ ob, namedObj X e' = some ob → ∃ c, ob.1.ty = .composite c

theorem MemsC.sub {X : Ctx} {r : VarRef} {e e' : Ast.Expr} (h : MemsC X r e) (hs : exprMems e' ⊆ exprMems e) :
    MemsC X r e' :=
  fun x hx => h x (hs hx)

/-- `NInv` of a root's designation carried to a derived one. -/
theorem NInv.ex {X : Ctx} {r : VarRef} {o o'} (h : ∃ T, rootTy X r = some T ∧ NInv X T o)
    (f : ∀ T, rootTy X r = some T → NInv X T o → NInv X T o') : ∃ T, rootTy X r = some T ∧ NInv X T o' :=
  let ⟨T, hT, hi⟩ := h; ⟨T, hT, f T hT hi⟩

theorem ninv_root {X : Ctx} {r : VarRef} {ty cat loc o}
    (h : namedObj X ⟨.var r, ty, cat, loc⟩ = some o) : ∃ T, rootTy X r = some T ∧ NInv X T o := by
  have hv : ∀ t : QualType, NInv X t (t, t.quals.volatile, false, fun _ => some (0, typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t)) :=
    fun t => ⟨fun hq => hq, fun hv => .inr (by rw [← hasVolatile_arrayQuals]; exact hv),
      fun _ hn _ off lo hi hl => by
        obtain ⟨h₀, hh⟩ := Option.isSome_iff_exists.1 hn
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨h₀, hh, Nat.zero_le _, by simp [hh]⟩⟩
  cases r with
  | «local» x =>
    simp only [namedObj] at h
    obtain ⟨lv, hlv, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, by simp [rootTy, hlv], hv _⟩
  | «global» s so =>
    cases so with
    | some _ => simp [namedObj] at h
    | none =>
    cases hP : X.L.units[X.act.unit]? with
    | none => simp [namedObj, hP] at h
    | some P =>
      have h' : (P.globals.toList.find? (·.symbol == s)).map (fun g =>
          (g.type, g.type.quals.volatile, false, fun _ => some (0, typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) g.type))) = some o := by
        simpa [namedObj, hP] using h
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact ⟨g.type, by simp [rootTy, hP, hg], hv _⟩

mutual
theorem namedObj_ninv {X : Ctx} {r : VarRef} : ∀ (e : Ast.Expr) {o}, MemsC X r e →
    rootL e = some r → namedObj X e = some o → ∃ T, rootTy X r = some T ∧ NInv X T o
  | ⟨n, ty, cat, loc⟩, o, hm, hr, h => by
    cases n
    case var r' =>
      simp only [rootL, Option.some.injEq] at hr; subst hr; exact ninv_root h
    case member e c i =>
      simp only [namedObj] at h; simp only [rootL] at hr
      split at h
      · rename_i t v pk lc d hn hd
        obtain ⟨mb, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact NInv.ex (namedObj_ninv e (hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])) hr hn) fun T hT hi =>
          NInv.member mb.type (fun hv => hm e (by simp [exprMems, nodeMems]) hr T hT hv _ hn) hi
      · cases h
    case deref p sf =>
      have hmp : MemsC X r p := hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])
      rcases p with ⟨pn, pty, pcat, ploc⟩
      cases pn
      case ptrAdd p k el sub =>
        simp only [namedObj] at h; simp only [rootL, rootP] at hr
        exact ptrObj_ninv p (hmp.sub (by intro x hx; simp [exprMems, nodeMems, hx])) hr h
      all_goals
        simp only [namedObj] at h; simp only [rootL] at hr
        exact ptrObj_ninv _ hmp hr h
    all_goals simp [namedObj] at h

theorem parentObj_ninv {X : Ctx} {r : VarRef} {dst : QualType} : ∀ (e : Ast.Expr) {o}, MemsC X r e →
    rootL e = some r → parentObj X dst e = some o → ∃ T, rootTy X r = some T ∧ NInv X T o
  | ⟨n, ty, cat, loc⟩, o, hm, hr, h => by
    cases n
    case member p c i =>
      simp only [parentObj] at h; simp only [rootL] at hr
      have hm' : MemsC X r p := hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])
      split at h
      · split at h
        · split at h
          · exact namedObj_ninv p hm' hr h
          · exact parentObj_ninv p hm' hr h
        · cases h
      · cases h
    all_goals simp [parentObj] at h

theorem ptrObj_ninv {X : Ctx} {r : VarRef} : ∀ (p : Ast.Expr) {acc : Option Int} {pd : Option QualType} {o},
    MemsC X r p → rootP p = some r → ptrObj X acc pd p = some o → ∃ T, rootTy X r = some T ∧ NInv X T o
  | ⟨n, ty, cat, loc⟩, acc, pd, o, hm, hr, h => by
    cases n
    case conv k a fc fe rp =>
      have hma : MemsC X r a := hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])
      cases k
      case arrayDecay =>
        simp only [ptrObj] at h; simp only [rootP] at hr
        split at h
        · obtain ⟨o₁, hn⟩ := Option.isSome_iff_exists.1 (subscriptObj_some h)
          rw [hn] at h; exact NInv.ex (namedObj_ninv a hma hr hn) fun _ _ hi => hi.sub h
        · split at h
          · obtain ⟨_, -, h⟩ := bind_some h
            cases hs : subscriptObj X (some 0) (namedObj X a) with
            | none => rw [hs] at h; simp [firstMemberObj] at h
            | some o₂ =>
              rw [hs] at h
              obtain ⟨o₁, hn⟩ := Option.isSome_iff_exists.1 (subscriptObj_some hs)
              rw [hn] at hs
              exact NInv.ex (namedObj_ninv a hma hr hn) fun _ _ hi => (hi.sub hs).fm h
          · cases h
      all_goals
        have hr' : rootP a = some r := by
          simp only [rootP] at hr; split at hr
          · exact hr
          · simp at hr
        simp only [ptrObj] at h
        split at h
        · exact ptrObj_ninv a hma hr' h
        · split at h
          · exact ptrObj_ninv a hma hr' h
          · split at h
            · exact ptrObj_ninv a hma hr' h
            · obtain ⟨_, -, h⟩ := bind_some h; exact ptrObj_ninv a hma hr' h
    case ptrAdd q j el sub =>
      have hmq : MemsC X r q := hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])
      simp only [ptrObj] at h; simp only [rootP] at hr
      split at h
      · exact ptrObj_ninv q hmq hr h
      · split at h
        · exact ptrObj_ninv q hmq hr h
        · split at h
          · exact ptrObj_ninv q hmq hr h
          · split at h
            · obtain ⟨_, -, h⟩ := bind_some h
              cases hs : ptrObj X (constOff X.L.target sub j) none q with
              | none => rw [hs] at h; simp [firstMemberObj] at h
              | some o₂ => rw [hs] at h; exact NInv.ex (ptrObj_ninv q hmq hr hs) fun _ _ hi => hi.fm h
            · cases h
    case addrOf e =>
      have hme : MemsC X r e := hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])
      rcases e with ⟨en, ety, ecat, eloc⟩
      cases en
      case deref q s =>
        have hmq : MemsC X r q := hme.sub (by intro x hx; simp [exprMems, nodeMems, hx])
        simp only [ptrObj] at h; simp only [rootP] at hr
        split at h
        · exact ptrObj_ninv q hmq hr h
        · split at h
          · exact ptrObj_ninv q hmq hr h
          · exact ptrObj_ninv q hmq hr h
      all_goals
        simp only [ptrObj] at h; simp only [rootP] at hr
        split at h
        · cases hn : namedObj X _ with
          | none => rw [hn] at h; simp [subscriptObj] at h
          | some o₁ =>
            rw [hn] at h
            obtain ⟨t, v, pk, l⟩ := o₁
            exact NInv.ex (namedObj_ninv _ hme hr hn) fun _ _ hi => hi.wrap.sub h
        · split at h
          · obtain ⟨dst, -, h⟩ := bind_some h
            cases hc' : (if ptrToComp ty then firstMemberObj X dst (X.L.comps X.act.unit).size (namedObj X _) else none) with
            | some r =>
              rw [hc'] at h; cases h
              split at hc'
              · cases hn : namedObj X _ with
                | none => rw [hn] at hc'; simp [firstMemberObj] at hc'
                | some o₁ => rw [hn] at hc'; exact NInv.ex (namedObj_ninv _ hme hr hn) fun _ _ hi => hi.fm hc'
              · cases hc'
            | none => rw [hc'] at h; exact parentObj_ninv (X := X) (dst := dst) _ hme hr (by simpa using h)
          · cases h
    case comma a b =>
      simp only [ptrObj] at h; simp only [rootP] at hr
      exact ptrObj_ninv b (hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])) hr h
    case vlaBoundExpr x sz b =>
      simp only [ptrObj] at h; simp only [rootP] at hr
      exact ptrObj_ninv b (hm.sub (by intro x hx; simp [exprMems, nodeMems, hx])) hr h
    all_goals simp [ptrObj] at h
end

/-! ### The object a copy's pointer operand names (`addrObj`)

`rootL (addrObj q) = rootP q` (c-2a-ii settled items 28, 29: option (A)).
`addrObjP` follows a node with no pending conversion (`pd = none`)
whatever its type, so the lemma needs the typing facts `PtrAt` of those
positions: the operand is of a pointer type (`isPtrTy`), and along the
path a `&*p`'s and a `p + k`'s `p` are, and a comma expression's or a
`vlaBoundExpr`'s type is its right operand's. They come from the typing
invariant at the use sites (`Typed.expr`: `addrOf`, `ptrAdd`, `comma`,
`vlaBoundExpr`; `Typed.lvalue`'s `deref`). -/

/-- The typing facts of `addrObjP`'s path (`PtrAt`). -/
def PtrAt : Ast.Expr → Prop
  | .mk (.addrOf (.mk (.deref p _) _ _ _)) _ _ _ => isPtrTy p.ty = true ∧ PtrAt p
  | .mk (.ptrAdd p _ _ _) _ _ _ => isPtrTy p.ty = true ∧ PtrAt p
  | .mk (.conv _ p _ _ _) _ _ _ => PtrAt p
  | .mk (.comma _ b) ty _ _ => isPtrTy b.ty = isPtrTy ty ∧ PtrAt b
  | .mk (.vlaBoundExpr _ _ b) ty _ _ => isPtrTy b.ty = isPtrTy ty ∧ PtrAt b
  | _ => True

theorem pointee_ptr_left : ∀ {s d : QualType}, (samePointee s d || signPointee s d) = true → isPtrTy s = true
  | ⟨.pointer _, _, _⟩, _, _ => rfl
  | ⟨.void, _, _⟩, _, h | ⟨.int _, _, _⟩, _, h | ⟨.enum _, _, _⟩, _, h | ⟨.float _, _, _⟩, _, h
  | ⟨.complex _, _, _⟩, _, h | ⟨.array .., _, _⟩, _, h | ⟨.function _, _, _⟩, _, h | ⟨.composite _, _, _⟩, _, h
  | ⟨.atomic .., _, _⟩, _, h | ⟨.nullptr, _, _⟩, _, h => by simp [samePointee, signPointee] at h

theorem pendKeeps_some_ptr {T ty : QualType} (h : pendKeeps (some T) ty = true) : isPtrTy ty = true := by
  simp only [pendKeeps, Bool.and_eq_true] at h; exact h.1

/-- **The root of the object a pointer operand names is the operand's.** -/
theorem addrObjP_root : ∀ (q : Ast.Expr) {pd : Option QualType} {e : Ast.Expr}, ChainP q → PtrAt q →
    (pd = none → isPtrTy q.ty = true) → addrObjP pd q = some e → rootL e = rootP q
  | ⟨n, ty, cat, loc⟩, pd, e, hc, hp, ht, h => by
    cases n
    case addrOf a =>
      rcases a with ⟨an, aty, acat, aloc⟩
      cases an
      case deref q s =>
        simp only [addrObjP] at h; simp only [ChainP] at hc; simp only [PtrAt] at hp; simp only [rootP]
        have hq : ∀ {pd'}, addrObjP pd' q = some e → rootL e = rootP q :=
          fun h => addrObjP_root q hc hp.2 (fun _ => hp.1) h
        split at h
        · exact hq h
        · split at h
          · cases hx : addrObjP none q with
            | some x => rw [hx] at h; cases h; exact hq hx
            | none => rw [hx] at h; cases h; rfl
          · exact hq h
      all_goals
        simp only [addrObjP] at h; split at h
        · cases h; rfl
        · cases h
    case conv k a fc fe rp =>
      cases k
      case arrayDecay =>
        simp only [addrObjP] at h; split at h
        · cases h; rfl
        · cases h
      all_goals
        simp only [ChainP] at hc; simp only [PtrAt] at hp
        have hty : isPtrTy ty = true := by
          cases pd with
          | none => exact ht rfl
          | some T =>
            simp only [addrObjP] at h
            split at h
            · rename_i hs; simp only [Option.any_some, Bool.and_eq_true] at hs; exact ptr_of_vc hs.1
            · split at h
              · rename_i hs; simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hs; exact ptr_of_vc hs.1
              · split at h
                · rename_i hs; simp only [Option.isSome_some, Bool.true_and] at hs; exact samePointee_ptr hs
                · split at h
                  · rename_i hs; exact pendKeeps_some_ptr hs
                  · cases h
        try (have h0 : isPtrTy ty = false := by simpa using hc.1
             rw [h0] at hty; cases hty)
        all_goals
          set_option linter.unusedSimpArgs false in
          simp only [rootP, hty, Bool.true_and, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
          simp only [addrObjP] at h
          split at h
          · rename_i hs
            cases pd with
            | none => simp at hs
            | some T =>
              simp only [Option.any_some, Bool.and_eq_true] at hs
              exact addrObjP_root a hc.2 hp (fun _ => pointee_ptr_left hs.2) h
          · split at h
            · exact addrObjP_root a hc.2 hp (by rintro rfl; simp at *) h
            · split at h
              · exact addrObjP_root a hc.2 hp (by rintro rfl; simp at *) h
              · split at h
                · exact addrObjP_root a hc.2 hp (by intro h'; cases h') h
                · cases h
    case ptrAdd q j el sub =>
      simp only [addrObjP] at h; simp only [ChainP] at hc; simp only [PtrAt] at hp; simp only [rootP]
      split at h
      · exact addrObjP_root q hc hp.2 (fun _ => hp.1) h
      · split at h
        · exact addrObjP_root q hc hp.2 (fun _ => hp.1) h
        · cases h
    case comma a b =>
      simp only [addrObjP] at h; simp only [ChainP] at hc; simp only [PtrAt] at hp; simp only [rootP]
      exact addrObjP_root b hc hp.2 (fun hn => hp.1.trans (ht hn)) h
    case vlaBoundExpr x sz b =>
      simp only [addrObjP] at h; simp only [ChainP] at hc; simp only [PtrAt] at hp; simp only [rootP]
      exact addrObjP_root b hc hp.2 (fun hn => hp.1.trans (ht hn)) h
    all_goals simp [addrObjP] at h

/-- `rootL (addrObj q) = rootP q`, for a pointer operand `q`. -/
theorem addrObj_root {q e : Ast.Expr} (hc : ChainP q) (hp : PtrAt q) (ht : isPtrTy q.ty = true)
    (h : addrObj q = some e) : rootL e = rootP q :=
  addrObjP_root q hc hp (fun _ => ht) h

end VerifiedCC.Proof.Lower
