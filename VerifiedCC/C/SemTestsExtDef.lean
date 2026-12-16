/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsStructs
import VerifiedCC.C.SemTestsSmallGaps

/-!
# Regression tests of the C semantics: the home unit of an external definition

The environment's definition of a function belongs to no unit, so its
type has no composite or enumeration table of its own. `ExtDefOK` reads
it in the table of a home unit `h`, which the first call chooses and
`Mem.extDefs` records with the type (docs/C-SEMANTICS.md, *External
functions*). Each unit's declaration is compared with it across the two
tables (`Linked.CompatTy d.1 h`), and so is each call
(`ExtTypeOK L u h`).

* `void send(struct pt)` declared in two units whose tables give
  `struct pt` different entries: one definition matches both
  declarations, and the call from the second unit
  (`ext_def_struct_two_units`). No single type does when each
  declaration is compared within its own unit's table
  (`ext_def_struct_own_tables`).
* `int f(enum e *)` declared in two units whose tables give `enum e`
  different entries: the same (`ext_def_enum_two_units`,
  `ext_def_enum_own_tables`).
* `int f();` in two units, called as `f(s)` with a `struct pt` from
  unit 0 and then as `f(v)` with a `union u` from unit 1, both entry 0
  of their units' tables. The first call is defined and fixes the
  definition `int f(struct pt)` with home 0 (`ext_bind_first`; the home
  is a unit of the program, `ext_def_home_in_units`). The
  second call is checked against that definition across the two tables,
  so it matches no definition and is undefined (C17 6.5.2.2p6,
  `ext_bind_second_ub`). Against unit 1's own table, which is what a
  definition without a home would have been compared in, it would match
  (`ext_bind_second_own_table`).
-/

namespace VerifiedCC.C.SemTestsExtDef

open CFrontend CFrontend.Ast
open VerifiedCC.C.SemTests (T intTy fd)
open VerifiedCC.C.SemTestsStructs (ptComp uComp)
open VerifiedCC.C.SemTestsSmallGaps (enumAB enumD)

def voidTy : QualType := .mk .void {} none

/-! ### `void send(struct pt)` in two units -/

/-- `struct pt` is entry 0 of unit 0's table and entry 1 of unit 1's. -/
def sendTy (c : Nat) : FunType := .mk voidTy [.mk (.composite c) {} none] false true

def unitS0 : Program where
  target := "x86_64-linux"
  composites := #[ptComp]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "send" .external .none none with type := sendTy 0 }]

def unitS1 : Program := { unitS0 with composites := #[uComp, ptComp], functions :=
  #[{ fd "send" .external .none none with type := sendTy 1 }] }

def LS : Linked := { target := T, units := [unitS0, unitS1] }

theorem ls_decls : LS.funDecls ⟨none, "send"⟩ =
    [(0, { fd "send" .external .none none with type := sendTy 0 }),
      (1, { fd "send" .external .none none with type := sendTy 1 })] := rfl

/-- Entry `a` of unit `u₁`'s table and entry `b` of unit `u₂`'s, both
`struct pt`, are compatible. -/
theorem ls_compat {u₁ u₂ a b : Nat} (h₁ : (LS.comps u₁)[a]? = some ptComp) (h₂ : (LS.comps u₂)[b]? = some ptComp)
    (hid : u₁ = u₂ → a = b) (hm : compMatch (fun x y => x == a && y == b) (LS.enumRel u₁ u₂) ptComp ptComp = true)
    (t₁ t₂ : CType) (h : tyCompatIn (fun x y => x == a && y == b) (LS.enumRel u₁ u₂) t₁ t₂ = true) : LS.CompatTy u₁ u₂ t₁ t₂ :=
  ⟨fun x y => x == a && y == b, fun x y hr => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
      exact ⟨ptComp, ptComp, h₁, h₂, hm⟩,
    fun hu x y hr => by simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact hid hu, h⟩

/-- **One definition matches declarations of two units** whose tables
give `struct pt` different entries (C17 6.2.7p1: compatibility across
units is member by member, not by entry): `void send(struct pt)` read in
unit 0's table (home 0), and the call `send(s)` from unit 1, whose
`struct pt` is its entry 1. -/
theorem ext_def_struct_two_units (bs : List AByte) :
    ExtCallOK LS EnvSpec.any Mem.empty 1 "send" (sendTy 1) [.composite 1] [.agg bs] 0 (sendTy 0) false := by
  refine ⟨⟨by decide, rfl, fun t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => by simp [Mem.empty] at hd, ls_compat (a := 0) (b := 1) rfl rfl (by omega) (by decide) _ _ (by decide),
    fun _ => .cons (.inl (ls_compat (a := 1) (b := 0) rfl rfl (by omega) (by decide) _ _ (by decide))) .nil⟩
  rw [ls_decls] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ls_compat (a := 0) (b := 0) rfl rfl (fun _ => rfl) (by decide) _ _ (by decide)
  · exact ls_compat (a := 1) (b := 0) rfl rfl (by omega) (by decide) _ _ (by decide)

/-- Within one unit, an entry is compatible only with itself. -/
theorem compat_self_comp {L : Linked} {u a b : Nat} (h : L.CompatTy u u (.composite a) (.composite b)) : a = b := by
  obtain ⟨R, -, hid, h⟩ := h
  exact hid rfl a b (by simpa [tyCompatIn] using h)

/-- **No type matches both declarations within their own tables**: a
definition compared with each unit's declaration in that unit's table
names entry 0 for unit 0 and entry 1 for unit 1. -/
theorem ext_def_struct_own_tables (t : FunType) (hp : t.prototyped = true) :
    ¬ (LS.CompatTy 0 0 (.function (sendTy 0)) (.function t) ∧ LS.CompatTy 1 1 (.function (sendTy 1)) (.function t)) := by
  rintro ⟨⟨R₀, -, hid₀, h₀⟩, ⟨R₁, -, hid₁, h₁⟩⟩
  obtain ⟨r, ps, v, pr⟩ := t
  simp only [FunType.prototyped] at hp; subst hp
  rcases ps with _ | ⟨⟨q, qs, nm⟩, _ | _⟩ <;>
    simp [tyCompatIn, funCompatIn, paramsCompatIn, sendTy] at h₀ h₁
  cases q <;> simp [tyCompatIn] at h₀ h₁
  rename_i c
  have e₀ := hid₀ rfl 0 c (by simp_all)
  have e₁ := hid₁ rfl 1 c (by simp_all)
  omega

/-! ### `int f(enum e *)` in two units -/

def enumPtr (e : Nat) : QualType := .mk (.pointer (.mk (.enum e) {} none)) {} none

def fETy (e : Nat) : FunType := .mk intTy [enumPtr e] false true

/-- `enum e` is entry 0 of unit 0's table and entry 1 of unit 1's. -/
def unitE0 : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[enumAB]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := fETy 0 }]

def unitE1 : Program := { unitE0 with enums := #[enumD, enumAB], functions :=
  #[{ fd "f" .external .none none with type := fETy 1 }] }

def LE : Linked := { target := T, units := [unitE0, unitE1] }

/-- **The same for an enumerated type** (C17 6.2.7p1: compatible across
units by tag and constants): `int f(enum e *)` read in unit 0's table,
the declarations of both units, and the call `f(p)` from unit 1. -/
theorem ext_def_enum_two_units (p : Ptr) :
    ExtCallOK LE EnvSpec.any Mem.empty 1 "f" (fETy 1) [(enumPtr 1).ty] [.ptr p] 0 (fETy 0) false := by
  refine ⟨⟨by decide, rfl, fun t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => by simp [Mem.empty] at hd, Linked.compatTy_none (by decide +kernel),
    fun _ => .cons (.inl (Linked.compatTy_none (by decide +kernel))) .nil⟩
  have : LE.funDecls ⟨none, "f"⟩ =
      [(0, { fd "f" .external .none none with type := fETy 0 }), (1, { fd "f" .external .none none with type := fETy 1 })] :=
    rfl
  rw [this] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact Linked.compatTy_none (by decide +kernel)

/-- **No type matches both within their own tables**: within one unit,
an enumerated type is compatible only with its own entry
(`Linked.enumRel`). -/
theorem ext_def_enum_own_tables (t : FunType) (hp : t.prototyped = true) :
    ¬ (LE.CompatTy 0 0 (.function (fETy 0)) (.function t) ∧ LE.CompatTy 1 1 (.function (fETy 1)) (.function t)) := by
  rintro ⟨⟨R₀, -, -, h₀⟩, ⟨R₁, -, -, h₁⟩⟩
  obtain ⟨r, ps, v, pr⟩ := t
  simp only [FunType.prototyped] at hp; subst hp
  rcases ps with _ | ⟨⟨q, qs, nm⟩, _ | _⟩ <;>
    simp [tyCompatIn, funCompatIn, paramsCompatIn, fETy, enumPtr] at h₀ h₁
  cases q <;> simp [tyCompatIn] at h₀ h₁
  rename_i pt
  obtain ⟨pq, pqs, pn⟩ := pt
  cases pq <;> simp [tyCompatIn, qtCompatIn, Linked.enumRel] at h₀ h₁
  omega

/-! ### `int f();` in two units: one definition, fixed by the first call -/

def noProto : FunType := .mk intTy [] false false

/-- Unit 0's entry 0 is `struct pt`; unit 1's is `union u`. Both declare
`int f();`. -/
def unitB0 : Program where
  target := "x86_64-linux"
  composites := #[ptComp]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := noProto }]

def unitB1 : Program := { unitB0 with composites := #[uComp] }

def LB : Linked := { target := T, units := [unitB0, unitB1] }

/-- The definition the first call finds: `int f(struct pt)`. -/
def fPt : FunType := .mk intTy [.mk (.composite 0) {} none] false true

theorem lb_decls : LB.funDecls ⟨none, "f"⟩ =
    [(0, { fd "f" .external .none none with type := noProto }), (1, { fd "f" .external .none none with type := noProto })] :=
  rfl

/-- **The first call is defined**: `f(s)` from unit 0, with `s` a
`struct pt`, matches the definition `int f(struct pt)` with home 0. -/
theorem ext_bind_first (bs : List AByte) :
    ExtCallOK LB EnvSpec.any Mem.empty 0 "f" noProto [.composite 0] [.agg bs] 0 fPt false := by
  refine ⟨⟨by decide, rfl, fun t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => by simp [Mem.empty] at hd, Linked.compatTy_none (by decide), fun _ => .cons (.inl ?_) .nil⟩
  · rw [lb_decls] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact Linked.compatTy_none (by decide)
  · exact ⟨fun x y => x == 0 && y == 0, fun x y hr => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
        exact ⟨ptComp, ptComp, rfl, rfl, by decide⟩,
      fun _ x y hr => by simp only [Bool.and_eq_true, beq_iff_eq] at hr; omega, by decide⟩

/-- The home is a unit of the linked program: with two units, there is
no home 2, whose table would be empty. -/
theorem ext_def_home_in_units (t : FunType) (knr : Bool) : ¬ ExtDefOK LB EnvSpec.any "f" 2 t knr :=
  fun ⟨h, _⟩ => by simp [LB] at h

/-- The memory after the first call: `f`'s definition fixed. -/
def mB : Mem := Mem.empty.bindExt "f" 0 fPt false

/-- **The second call is undefined**: `f(v)` from unit 1, with `v` a
`union u` (unit 1's entry 0), is checked against the definition the
first call fixed, `int f(struct pt)` read in unit 0's table, and `union
u` is not compatible with `struct pt` (C17 6.5.2.2p6): no definition
matches it, though both types are entry 0 of their units' tables. -/
theorem ext_bind_second_ub (bs : List AByte) (h : Nat) (t : FunType) (knr : Bool) :
    ¬ ExtCallOK LB EnvSpec.any mB 1 "f" noProto [.composite 0] [.agg bs] h t knr := by
  rintro ⟨-, hag, -, hargs⟩
  have e := hag (0, fPt, false) (by simp [mB, Mem.bindExt])
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  cases hargs rfl with
  | cons hc _ =>
    rcases hc with ⟨R, hR, -, hr⟩ | ⟨hx, -⟩
    · have hr' : R 0 0 = true := by simpa [tyCompatIn, QualType.ty] using hr
      obtain ⟨c, c', hc, hc', hm⟩ := hR 0 0 hr'
      have e₁ : (LB.comps 1)[0]? = some uComp := rfl
      have e₂ : (LB.comps 0)[0]? = some ptComp := rfl
      rw [e₁] at hc; rw [e₂] at hc'
      cases hc; cases hc'
      simp [compMatch, uComp, ptComp] at hm
    · cases hx

/-- Compared in unit 1's own table instead, the same definition would
match the second call: its entry 0 is `union u` there, the argument's
own type. -/
theorem ext_bind_second_own_table (bs : List AByte) :
    ExtTypeOK LB 1 1 noProto [.composite 0] [.agg bs] fPt false := by
  have hc : LB.CompatTy 1 1 (.composite 0) (.composite 0) :=
    ⟨fun x y => x == 0 && y == 0, fun x y hr => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
        exact ⟨uComp, uComp, rfl, rfl, by decide⟩,
      fun _ x y hr => by simp only [Bool.and_eq_true, beq_iff_eq] at hr; omega, by decide⟩
  exact ⟨Linked.compatTy_none (by decide), fun _ => .cons (.inl hc) .nil⟩

end VerifiedCC.C.SemTestsExtDef
