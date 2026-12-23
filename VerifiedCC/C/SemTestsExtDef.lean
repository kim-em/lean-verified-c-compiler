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
  (`ext_def_struct_two_units`), also after a call has bound it
  (`ext_def_struct_after_bind`). No single type does when each
  declaration is compared within its own unit's table
  (`ext_def_struct_own_tables`).
* `int f(enum e *)` declared in two units whose tables give `enum e`
  different entries: the same (`ext_def_enum_two_units`); within their
  own tables, only a type naming `enum e`'s compatible type instead,
  `int f(unsigned *)`, matches both (`ext_def_enum_own_tables`).
* `int f();` in two units, called as `f(s)` with a `struct pt` from
  unit 0 and then as `f(v)` with a `union u` from unit 1, both entry 0
  of their units' tables. The first call is defined and fixes the
  definition `int f(struct pt)` with home 0 (`ext_bind_first`; the home
  is a unit of the program, `ext_def_home_in_units`), and the step
  records it (`ext_call_records`). The second call is checked against
  that definition across the two tables, so it matches no definition
  and is undefined (C17 6.5.2.2p6, `ext_bind_second_ub`). Against unit
  1's own table, which is what a definition without a home would have
  been compared in, it would match (`ext_bind_second_own_table`).
* A contract that gives the type `int f(struct pt)` gives its home,
  unit 0, too: the same call from unit 1 cannot read it in its own table
  (`ext_contract_home`).
* `int f(struct fwd)` and `struct fwd f(void)` with a home that only
  declares `struct fwd` are no definitions (C17 6.7.6.3p4, 6.9.1p3;
  `ext_def_incomplete_param`, `ext_def_incomplete_ret`), nor is `enum e
  f(void)` with a home whose `enum e` is incomplete
  (`ext_def_incomplete_enum`).
* A call from a unit other than the home is ready (`CallReady`) as from
  the home (`ext_cross_unit_ready`).
-/

namespace VerifiedCC.C.SemTestsExtDef

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy fd)
open VerifiedCC.C.SemTestsStructs (ptComp uComp fwdComp)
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

def LS : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS0, unitS1] }

theorem ls_decls : LS.funDecls ⟨none, "send"⟩ =
    [(0, { fd "send" .external .none none with type := sendTy 0 }),
      (1, { fd "send" .external .none none with type := sendTy 1 })] := rfl

/-- `struct pt` matches itself (`CompMatch`), under any relation of
enumerated types. -/
theorem ptMatch {E : EnumCmp} {a b : Nat} :
    CompMatch (fun x y => x == a && y == b) E ptComp ptComp :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; exact ⟨rfl, by simp [ptComp, memberMatch]; exact ⟨rfl, rfl, rfl⟩⟩⟩⟩

/-- Entry `a` of unit `u₁`'s table and entry `b` of unit `u₂`'s, both
`struct pt`, are compatible. -/
theorem ls_compat {u₁ u₂ a b : Nat} (h₁ : (LS.comps u₁)[a]? = some ptComp) (h₂ : (LS.comps u₂)[b]? = some ptComp)
    (hid : u₁ = u₂ → a = b) (hm : CompMatch (fun x y => x == a && y == b) (LS.enumRel u₁ u₂) ptComp ptComp)
    (t₁ t₂ : CType) (h : tyCompatIn (fun x y => x == a && y == b) (LS.enumRel u₁ u₂) t₁ t₂ = true) : LS.CompatTy u₁ u₂ t₁ t₂ :=
  ⟨fun x y => x == a && y == b, fun x y hr => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
      exact ⟨ptComp, ptComp, h₁, h₂, hm⟩,
    fun hu x y hr => by simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact hid hu, h⟩

/-- The call from unit 1 is defined in any memory that agrees with the
definition (home 0). -/
theorem ext_send_from_1 (m : Mem) (hm : ExtDefAgrees m "send" 0 (sendTy 0) false) (bs : List AByte) :
    ExtCallOK LS EnvSpec.any m 1 "send" (sendTy 1) [.composite 1] [.agg bs] 0 (sendTy 0) false := by
  refine ⟨⟨by decide, rfl, by decide, fun h' t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    hm, ls_compat (a := 0) (b := 1) rfl rfl (by omega) ptMatch _ _ (by decide),
    fun _ => .cons (.inl (ls_compat (a := 1) (b := 0) rfl rfl (by omega) ptMatch _ _ (by decide))) .nil⟩
  rw [ls_decls] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ls_compat (a := 0) (b := 0) rfl rfl (fun _ => rfl) ptMatch _ _ (by decide)
  · exact ls_compat (a := 1) (b := 0) rfl rfl (by omega) ptMatch _ _ (by decide)

/-- **One definition matches declarations of two units** whose tables
give `struct pt` different entries (C17 6.2.7p1: compatibility across
units is member by member, not by entry): `void send(struct pt)` read in
unit 0's table (home 0), and the call `send(s)` from unit 1, whose
`struct pt` is its entry 1. -/
theorem ext_def_struct_two_units (bs : List AByte) :
    ExtCallOK LS EnvSpec.any Mem.empty 1 "send" (sendTy 1) [.composite 1] [.agg bs] 0 (sendTy 0) false :=
  ext_send_from_1 _ (fun d hd => by simp [Mem.empty] at hd) bs

/-- **The bound definition serves every unit**: after a call from unit 0
fixed `void send(struct pt)` with home 0, the same call from unit 1 is
still defined (`ExtDefAgrees`: the record is not tied to the caller). -/
theorem ext_def_struct_after_bind (bs : List AByte) :
    ExtCallOK LS EnvSpec.any (Mem.empty.bindExt "send" 0 (sendTy 0) false) 1 "send" (sendTy 1) [.composite 1]
      [.agg bs] 0 (sendTy 0) false :=
  ext_send_from_1 _ (fun d hd => by simp [Mem.bindExt] at hd; exact hd.symm) bs

/-- **A call from a unit other than the home is ready** (`CallReady`, the
condition under which `Step.callUB` may make a call with an argument of
unknown layout undefined, or exempt it): unit 1's `send(s)`, with the
definition's home 0, whatever the memory and operands that resolve the
callee to the environment's `send`. -/
theorem ext_cross_unit_ready (log : List Event) (m : Mem) (args : Array Expr) (kids : List RExpr) (p : Ptr)
    (bs : List AByte) (fps : List Footprint) (b : BlockId) (blk : Block)
    (hv : valsOf kids = some ([.ptr p, .agg bs], fps)) (hnc : NoConflict fps) (hn : m.norm p = .blk b 0 .whole)
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hk : blk.kind = .function none "send")
    (hpass : Passable m (.agg bs)) (hargs : args.toList.map (·.ty.ty) = [.composite 1])
    (hm : ExtDefAgrees m "send" 0 (sendTy 0) false) :
    CallReady LS EnvSpec.any log 1 m args (sendTy 1) kids :=
  ⟨p, [.agg bs], fps, b, .whole, blk, hv, hnc, hn, hb, hal, fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact ⟨(fun h => by cases h), hpass⟩,
    .inl ⟨"send", 0, sendTy 0, false, hk, hargs ▸ ext_send_from_1 m hm bs,
      ⟨fun _ _ _ _ _ _ => trivial, fun ⟨f, m₁, m₂, h₀, h₁, h₂⟩ _ => ⟨f, m₁, m₂, fun _ => 0, fun _ _ => some 0, h₀, h₁, h₂, trivial⟩⟩⟩⟩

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

def LE : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitE0, unitE1] }

/-- **The same for an enumerated type** (C17 6.2.7p1: compatible across
units by tag and constants): `int f(enum e *)` read in unit 0's table,
the declarations of both units, and the call `f(p)` from unit 1. -/
theorem ext_def_enum_two_units (p : Ptr) :
    ExtCallOK LE EnvSpec.any Mem.empty 1 "f" (fETy 1) [(enumPtr 1).ty] [.ptr p] 0 (fETy 0) false := by
  refine ⟨⟨by decide, rfl, by decide, fun h' t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => by simp [Mem.empty] at hd, Linked.compatTy_none (by decide +kernel),
    fun _ => .cons (.inl (Linked.compatTy_none (by decide +kernel))) .nil⟩
  have : LE.funDecls ⟨none, "f"⟩ =
      [(0, { fd "f" .external .none none with type := fETy 0 }), (1, { fd "f" .external .none none with type := fETy 1 })] :=
    rfl
  rw [this] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact Linked.compatTy_none (by decide +kernel)

/-- **No enumerated type matches both within their own tables**: within
one unit, an enumerated type is compatible only with its own entry
(`Linked.enumRel`), so no `int f(enum e *)` matches both declarations,
each read in its own unit's table; `int f(unsigned *)` does, through
`enum e`'s compatible type in each (C17 6.7.2.2p4). -/
theorem ext_def_enum_own_tables (k : Nat) :
    ¬ (LE.CompatTy 0 0 (.function (fETy 0)) (.function (fETy k)) ∧ LE.CompatTy 1 1 (.function (fETy 1)) (.function (fETy k))) ∧
      LE.CompatTy 0 0 (.function (fETy 0)) (.function (.mk intTy [.mk (.pointer (.mk (.int .uint) {} none)) {} none] false true)) ∧
      LE.CompatTy 1 1 (.function (fETy 1)) (.function (.mk intTy [.mk (.pointer (.mk (.int .uint) {} none)) {} none] false true)) := by
  refine ⟨?_, Linked.compatTy_none (by decide +kernel), Linked.compatTy_none (by decide +kernel)⟩
  rintro ⟨⟨R₀, -, -, h₀⟩, ⟨R₁, -, -, h₁⟩⟩
  simp [tyCompatIn, funCompatIn, paramsCompatIn, qtCompatIn, fETy, enumPtr, Linked.enumRel] at h₀ h₁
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

def LB : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitB0, unitB1] }

/-- The definition the first call finds: `int f(struct pt)`. -/
def fPt : FunType := .mk intTy [.mk (.composite 0) {} none] false true

theorem lb_decls : LB.funDecls ⟨none, "f"⟩ =
    [(0, { fd "f" .external .none none with type := noProto }), (1, { fd "f" .external .none none with type := noProto })] :=
  rfl

/-- **The first call is defined**: `f(s)` from unit 0, with `s` a
`struct pt`, matches the definition `int f(struct pt)` with home 0. -/
theorem ext_bind_first (bs : List AByte) :
    ExtCallOK LB EnvSpec.any Mem.empty 0 "f" noProto [.composite 0] [.agg bs] 0 fPt false := by
  refine ⟨⟨by decide, rfl, by decide, fun h' t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => by simp [Mem.empty] at hd, Linked.compatTy_none (by decide), fun _ => .cons (.inl ?_) .nil⟩
  · rw [lb_decls] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact Linked.compatTy_none (by decide)
  · exact ⟨fun x y => x == 0 && y == 0, fun x y hr => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
        exact ⟨ptComp, ptComp, rfl, rfl, ptMatch⟩,
      fun _ x y hr => by simp only [Bool.and_eq_true, beq_iff_eq] at hr; omega, by decide⟩

/-- The home is a unit of the linked program: with two units, there is
no home 2, whose table would be empty. -/
theorem ext_def_home_in_units (t : FunType) (knr : Bool) : ¬ ExtDefOK LB EnvSpec.any "f" 2 t knr :=
  fun ⟨h, _⟩ => by simp [LB] at h

/-- A call to the environment records the definition, with its home, that
it was checked against (`CallStep.external`, `Mem.bindExt`), so a later
call is checked against the same one. -/
theorem ext_call_records (L : Linked) (log : List Event) (E : EnvSpec) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) (sym : String) (abis : List AbiVal) (stk' : List Frame) (m' : Mem)
    (sp : Nat) (hs : CallStep L E log e c k a stk m (some (.extCall sym abis sp)) (.wait stk' m')) :
    ∃ fty argTys vs h t knr, ExtCallOK L E m a.unit sym fty argTys vs h t knr ∧ m'.extDefs sym = some (h, t, knr) := by
  cases hs with
  | external _ _ _ _ _ _ _ hok | externalMem _ _ _ _ _ _ _ hok => exact ⟨_, _, _, _, _, _, hok, by simp [Mem.bindExt]⟩

/-- In unit 1's call, the argument `union u` (unit 1's entry 0) is not
compatible with `int f(struct pt)` read in unit 0's table (C17 6.5.2.2p6),
though both types are entry 0 of their units' tables. -/
theorem union_not_pt (bs : List AByte) {exc : Bool} : ¬ ExtTypeOK LB 1 0 noProto [.composite 0] [.agg bs] fPt exc := by
  rintro ⟨-, hargs⟩
  cases hargs rfl with
  | cons hc _ =>
    rcases hc with ⟨R, hR, -, hr⟩ | ⟨-, hx⟩
    · have hr' : R 0 0 = true := by simpa [tyCompatIn, QualType.ty, CType.nonAtomic] using hr
      obtain ⟨c, c', hc, hc', hm⟩ := hR 0 0 hr'
      have e₁ : (LB.comps 1)[0]? = some uComp := rfl
      have e₂ : (LB.comps 0)[0]? = some ptComp := rfl
      rw [e₁] at hc; rw [e₂] at hc'
      cases hc; cases hc'
      simp [CompMatch, uComp, ptComp] at hm
    · -- Neither exception of 6.5.2.2p6 takes a union argument.
      rcases hx with ⟨_, _, _, ⟨h1, -⟩ | ⟨h1, -⟩, -⟩ | ⟨h1, -⟩
      · cases h1
      · cases h1
      · simp [charOrVoidPtr] at h1

/-- The memory after the first call: `f`'s definition fixed. -/
def mB : Mem := Mem.empty.bindExt "f" 0 fPt false

/-- **The second call is undefined**: once a call has fixed `int f(struct
pt)` with home 0 (`ext_bind_first`, `ext_call_records`), `f(v)` from
unit 1, with `v` a `union u`, is checked against that definition read in
unit 0's table (`union_not_pt`): no definition matches it. -/
theorem ext_bind_second_ub (m : Mem) (hm : m.extDefs "f" = some (0, fPt, false)) (bs : List AByte) (h : Nat)
    (t : FunType) (knr : Bool) : ¬ ExtCallOK LB EnvSpec.any m 1 "f" noProto [.composite 0] [.agg bs] h t knr := by
  rintro ⟨-, hag, hty⟩
  have e := hag (0, fPt, false) hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact union_not_pt bs hty

/-- `mB` is such a memory. -/
example (bs : List AByte) (h : Nat) (t : FunType) (knr : Bool) :
    ¬ ExtCallOK LB EnvSpec.any mB 1 "f" noProto [.composite 0] [.agg bs] h t knr :=
  ext_bind_second_ub mB (by simp [mB, Mem.bindExt]) bs h t knr

/-- **A contract's type is read in its home's table**: the environment
defines `int f(struct pt)`, with unit 0 as the type's home. A call `f(v)`
from unit 1, with `v` a `union u`, unit 1's entry 0, cannot read the type
in unit 1's table instead (where entry 0 is `union u`): it is undefined. -/
def ptSpec : EnvSpec :=
  { contract := fun g => if g = "f" then { type := some (0, fPt) } else Contract.any }

theorem ext_contract_home (bs : List AByte) (h : Nat) (t : FunType) (knr : Bool) :
    ¬ ExtCallOK LB ptSpec Mem.empty 1 "f" noProto [.composite 0] [.agg bs] h t knr := by
  rintro ⟨⟨-, -, -, hc, -⟩, -, hty⟩
  obtain ⟨rfl, rfl, rfl⟩ := hc 0 fPt (by simp [ptSpec])
  exact union_not_pt bs (by simpa [ptSpec] using hty)

/-- `int f();` in a unit that only declares `struct fwd`. -/
def unitI : Program := { unitB0 with composites := #[fwdComp] }

def LI : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitI] }

/-- **A definition's by-value parameter is complete in its home's table**
(C17 6.7.6.3p4): `int f(struct fwd)`, with home the unit that only
declares `struct fwd`, is no definition, though `int f();` is compatible
with it. -/
theorem ext_def_incomplete_param (knr : Bool) :
    ¬ ExtDefOK LI EnvSpec.any "f" 0 (.mk intTy [.mk (.composite 0) {} none] false true) knr :=
  fun ⟨_, _, hc, _⟩ => absurd hc (by decide)

/-- **A definition's result is complete in its home's table** (C17
6.9.1p3): `struct fwd f(void)`, with the same home, is no definition. -/
theorem ext_def_incomplete_ret (knr : Bool) :
    ¬ ExtDefOK LI EnvSpec.any "f" 0 (.mk (.mk (.composite 0) {} none) [] false true) knr :=
  fun ⟨_, _, hc, _⟩ => absurd hc (by decide)

/-- `enum e f(void);` in a unit whose only `enum e` is a GNU forward
declaration (incomplete). -/
def unitIE : Program := { unitB0 with composites := #[], enums := #[{ enumAB with enumerators := #[], complete := false }] }

def LIE : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitIE] }

/-- **A definition's enumerated result is complete in its home's table**
(C17 6.9.1p3): `enum e f(void)` with that home is no definition. -/
theorem ext_def_incomplete_enum (knr : Bool) :
    ¬ ExtDefOK LIE EnvSpec.any "f" 0 (.mk (.mk (.enum 0) {} none) [] false true) knr :=
  fun ⟨_, _, hc, _⟩ => absurd hc (by decide)

/-- Compared in unit 1's own table instead, the same definition would
match the second call: its entry 0 is `union u` there, the argument's
own type. -/
theorem ext_bind_second_own_table (bs : List AByte) :
    ExtTypeOK LB 1 1 noProto [.composite 0] [.agg bs] fPt false := by
  have hc : LB.CompatTy 1 1 (.composite 0) (.composite 0) :=
    ⟨fun x y => x == 0 && y == 0, fun x y hr => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
        exact ⟨uComp, uComp, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ⟨uComp.members.toList, .refl _, rfl, by decide⟩⟩⟩,
      fun _ x y hr => by simp only [Bool.and_eq_true, beq_iff_eq] at hr; omega, by decide⟩
  exact ⟨Linked.compatTy_none (by decide), fun _ => .cons (.inl hc) .nil⟩

/-! ### Old-style without a contract type (fn-ptr F3e, #1356; c17-46)

tests/intake/accept/fnptr-unproto.c calls the foreign `int ext_klen(s)
char *s; { ... }` directly through its prototype `int ext_klen(char *);`
and then through `int (*)()` with a `void *`, which 6.5.2.2p6's
exception defines for the old-style definition. Without a contract type
a call is checked as for an old-style definition whatever the first call
recorded (`ExtCallOK`), so a first call that fixed `klenTy` as the
definition's type cannot leave the second call without a witness for the
old-style flag (`ext_knr_after_proto`). The type the first call fixes is
a separate matter (#1404, docs/C-SEMANTICS.md c17-1356-1). With an exact
contract the recorded flag is the contract's, and decides the exception
(`ext_klen_exact_proto_refuses`, `ext_klen_exact_knr_takes`). -/

/-- `int ext_klen(char *)`, the prototype of the old-style definition's
promoted parameter types. -/
def klenTy : FunType := .mk intTy [.mk (.pointer (.mk (.int .char) {} none)) {} none] false true

/-- `int ()`. -/
def intUnproto : FunType := .mk intTy [] false false

/-- **The call through `int (*)()` with a `void *` after the direct
call has a witness**: with no contract, if the first call fixed the
definition `(h, klenTy, knr)` (`hd`, recorded in `Mem.extDefs`, `hm`),
even with `knr = false`, and `int ()` is compatible with `klenTy` (`hc`),
the second call meets `ExtCallOK` with that definition: the `void *`
argument meets the `char *` parameter by the exception of 6.5.2.2p6. -/
theorem ext_knr_after_proto {L : Linked} {m : Mem} {u h : Nat} {knr : Bool} {v : Val}
    (hd : ExtDefOK L EnvSpec.any "ext_klen" h klenTy knr)
    (hm : m.extDefs "ext_klen" = some (h, klenTy, knr))
    (hc : L.CompatTy h u (.function klenTy) (.function intUnproto)) :
    ExtCallOK L EnvSpec.any m u "ext_klen" intUnproto [.pointer (.mk .void {} none)] [v] h klenTy knr :=
  ⟨hd, fun d hd' => by rw [hm] at hd'; exact (Option.some.inj hd').symm, hc,
    fun _ => .cons (.inr ⟨by cases knr <;> rfl, .inr ⟨rfl, rfl⟩⟩) .nil⟩

/-- The environment's contract for `ext_klen`: the exact type `klenTy`,
read in unit `h`'s table, old-style if `k`. -/
def klenSpec (h : Nat) (k : Bool) : EnvSpec :=
  { contract := fun g => if g = "ext_klen" then { type := some (h, klenTy), knr := k } else Contract.any }

/-- **With an exact prototyped contract the `void *` argument is
refused**: the contract fixes `klenTy` and `knr = false`, so the call
through `int (*)()` has no exception (6.5.2.2p6), and `void *` is not
compatible with `char *` (6.7.6.1p2), whatever definition is offered. -/
theorem ext_klen_exact_proto_refuses {L : Linked} {m : Mem} {u h h' : Nat} {t : FunType} {knr : Bool} {v : Val} :
    ¬ ExtCallOK L (klenSpec h false) m u "ext_klen" intUnproto [.pointer (.mk .void {} none)] [v] h' t knr := by
  rintro ⟨⟨-, -, -, hct, -⟩, -, -, ha⟩
  obtain ⟨rfl, rfl, rfl⟩ := hct h klenTy (by simp [klenSpec])
  cases ha rfl with
  | cons hc _ =>
    rcases hc with ⟨R, -, -, hc⟩ | ⟨he, -⟩
    · change tyCompatIn R _ (.pointer (.mk .void {} none)) (.pointer (.mk (.int .char) {} none)) = true at hc
      simp [tyCompatIn, qtCompatIn] at hc
    · simp [klenSpec, intUnproto] at he

/-- **And with an exact old-style contract it is taken**: the contract's
`knr = true` gives the exception of 6.5.2.2p6, given the definition the
contract fixes (`hd`, `hm`) and the compatibility of `int ()` with
`klenTy` (`hc`). -/
theorem ext_klen_exact_knr_takes {L : Linked} {m : Mem} {u h : Nat} {v : Val}
    (hd : ExtDefOK L (klenSpec h true) "ext_klen" h klenTy true)
    (hm : ExtDefAgrees m "ext_klen" h klenTy true)
    (hc : L.CompatTy h u (.function klenTy) (.function intUnproto)) :
    ExtCallOK L (klenSpec h true) m u "ext_klen" intUnproto [.pointer (.mk .void {} none)] [v] h klenTy true :=
  ⟨hd, hm, hc, fun _ => .cons (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩) .nil⟩

end VerifiedCC.C.SemTestsExtDef
