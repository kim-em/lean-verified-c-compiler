/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.LinkAttrs
import VerifiedCC.C.SemTestsR1
import VerifiedCC.C.SemTestsMainArgv

/-!
# Regression tests of the C semantics: linkage attributes and inline-only definitions

`EXT` in these comments stands for the C storage-class keyword for external
linkage, which may not be spelt in Lean source.

Definitions-only tests of symbol resolution (`Linked.Resolves`,
`VerifiedCCSpec/C/LinkAttrs.lean`; docs/C-SEMANTICS.md, *Linkage
attributes and inline definitions*), on small units written as the
frontend elaborates them; `scripts/mutation_check.py` checks that they
reject their mutations. The frontend-parsed tests are in
`SemTestsLinkAttrsFrontend.lean`.

* units without attributes: `plain_resolves_self` (the only resolution
  is the units themselves, so the semantics is the existing one);
* `weak` definitions: `weak_overridden` (a strong definition in another
  unit prevails), `weak_first_kept` (of two weak ones the first in link
  order), `weak_env_overrides` (the environment's prevails),
  `weak_alone_kept`, `env_strong_refused` (the environment's definition
  and a strong one of the units do not link);
* undefined weak references: `weak_undef_null` (every reference becomes
  `*(int *)0`, and the symbol is no longer one of the program),
  `weak_null_addr_false` (so `if (&w)` takes the false branch),
  `weak_null_call_ub` and `weak_call_resolved_ub` (calling an
  undefined weak function is undefined, also as resolution rewrites the
  call), `weak_array_null` (an undefined weak array decays to a null
  pointer), `weak_flat_null` (`int *p = &w;` holds a null pointer), `weak_null_zeros_merged`,
  `weak_env_defines` (when the environment defines it, it is an ordinary
  external symbol), `weak_unit_defines` (when a unit defines it, it is
  not null), `strong_undef_refused` (an undefined strong reference does
  not link), `env_conflict_refused`;
* aliases: `alias_shared` (an alias and its target are one block, from
  every unit), `alias_fun_order` (a function alias declared before its
  target), `alias_weak_overridden` (a weak alias overridden by a strong
  definition elsewhere), `alias_type_mismatch_unlinkable`, `alias_float_mismatch_unlinkable`,
  `alias_internal_refused`, `alias_fun_internal_refused`,
  `alias_dup_refused`, `alias_undefined_target_refused`,
  `alias_static_clash_refused`, `alias_main_refused`;
* inline-only definitions: `inline_copy_called` (a call that chooses the
  inline definition calls an internal copy), `inline_external_called`
  (one that does not calls the external definition, which the unit no
  longer has), `inline_variadic_never`, `inline_static_ref_refused`,
  `inline_static_modifiable_refused` (C17 6.7.4p3),
  `inline_unused_static_refused`, `inline_owned_init_refused`,
  `inline_owned_typed_refused`, `inline_knr_refused`, `inline_no_external_refused`,
  `inline_main_refused`, `inline_fresh_string_refused`, `inline_mixed_resolves` (two choices, two
  resolutions, two results),
  `inline_fresh_refused`, `inline_copy_inj_refused`, `inline_attrs_refused`;
* the other attributes: `section_names`,
  `obj_section_refused`, `fun_section_refused`, `section_bounds_refused`,
  `hidden_undefined_refused`, `hidden_static_ok`, `hidden_unused_ok`, `hidden_static_used_ok`, `pack_bounds_not_live`, `pack_static_dead`, `uncalled_inline_static_dead`, `address_use_inline_live`, `inline_chain_dead`, `owner_static_dead`, `pack_static_resolves`, `pack_static_null_refused`, `dead_init_refused`, `dead_matrix_triggers`, `dead_matrix_resolves`, `main_alias_not_defined`, `section_dead_static`, `section_conflict_refused`,
  `typed_ref_undef_refused`, `typed_bounds_refused`, `section_uses_defs`,
  `alias_section_refused`, `inert_attrs_plain`, `live_decl_attrs_stripped`,
  `typed_dropped_resolves`, `main_overridden_no_closed_start`, `foreign_main_no_closed_start`, `weak_tls_refused`, `section_tls_refused`, `section_puts_refused`, `compiler_call_names`, `gone_tls_refused`, `pack_tls_not_live`, `pack_tls_resolves`, `alias_unseen_refused`, `alias_seen_other_refused`, `alias_tls_refused`,
  `inline_env_decl_refused`, `weak_array_cast_null`, `env_bounds_refused`,
  `weak_knr_dropped_refused`, `weak_null_offset_refused`, `inline_env_weak_refused`,
  `noreturn_main_refused`, `weak_array_deref_addr_null`, `null_decls_refused`,
  `typed_kept_resolves`, `typed_kept_inline_resolves`, `inline_asm_refused`,
  `null_kind_refused`, `weak_static_refused`, `alias_string_refused`,
  `local_kept_refused`, `env_kept_refused`, `foreign_kept_refused`, `mix_links`,
  `env_alias_kept_refused`, `null_typed_refused`, `main_asm_refused`,
  `weak_scalar_cast_not_null`, `static_inline_main_refused`, `null_tls_other_refused`,
  `weak_fun_decay_typed_ok`, `weak_conv_typed_ok`, `inline_noreturn_refused`,
  `inline_noreturn_alias_refused`, `inline_noreturn_sibling_refused`,
  `inline_noreturn_static_namesake`, `bound_defined_not_ref`, `alias_noreturn_refused`,
  `variadic_inline_not_caller`, `var_resolves`, `var_links`,
  `asm_bound_refused`, `asm_macro_bound_refused`, `asm_weak_refused`, `block_attrs_refused`,
  `section_sym_refused`, `dot_sym_refused`, `quote_sym_refused`, `space_sym_refused`, `digit_sym_refused`, `ld_eh_frame_refused`, `ld_ref_refused`, `bound_foreign_refused`, `ld_ref_foreign_def`, `dot_link_refused`, `alias_resolves`, `sym_spell_cases`, `open_env_bad`, `dropped_init_refused`, `pack_refs_not_live`, `inline_statics_distinct`, `ld_assign_refused`, `ld_dynamic_refused`, `ld_env_refused`, `inline_unused_not_kept`,
  `weak_env_override_kept`,
  `alias_gone_decls_refused`, `static_main_helper_allowed`, `weak_array_same_cast_null`, and `noop_attrs_dropped`
  (`section`, `visibility`, `used` have no effect).
-/

namespace VerifiedCC.C.SemTestsLinkAttrs

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

/-! ### Fixtures -/

/-- Units without function aliases define no symbol by one. -/
theorem funAliasDef_false {L : Linked}
    (h : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.attrs.aliasOf.isNone = true) (s : String) :
    L.funAliasDef s = false := by
  refine Bool.eq_false_iff.2 fun hc => ?_
  simp only [Linked.funAliasDef, List.any_eq_true, Bool.and_eq_true] at hc <;>
    obtain ⟨P, hP, f, hf', -, ha⟩ := hc <;>
    have := h P hP f hf' <;>
    cases e : f.attrs.aliasOf <;> simp_all

/-- A unit whose symbols of a non-default visibility the link defines
meets `Linked.visOK`, whatever its index. -/
theorem visOK_of {L : Linked} {u : Nat} {P : Program}
    (hg : P.globals.toList.all (fun g => !nonDefaultVis g.attrs || L.anyDef g.symbol) = true)
    (hf : P.functions.toList.all (fun f => !nonDefaultVis f.attrs || L.anyDef f.symbol) = true) :
    L.visOK u P = true := by
  simp only [Linked.visOK, Bool.and_eq_true, List.all_eq_true] at hg hf ⊢
  exact ⟨fun g h => by
      have := hg g h; revert this
      cases nonDefaultVis g.attrs <;> cases L.anyDef g.symbol <;> simp,
    fun f h => by
      have := hf f h; revert this
      cases nonDefaultVis f.attrs <;> cases L.anyDef f.symbol <;> simp⟩

/-- `Linked.WF.tlsNoRef` from a decidable form: no unit has a
thread-local object. -/
theorem tlsNoRef_of {L : Linked} (h : ∀ P ∈ L.units, P.globals.toList.all (fun g => !g.threadLocal) = true) :
    ∀ (u : Nat) (P : Program), L.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false := by
  intro u P hP _ _ _ _ _ _ g' hg' _
  have := List.all_eq_true.1 (h P (List.mem_of_getElem? hP)) g' hg'
  simpa using this

/-- `ResolveOK.deadInit`, from its decided form. -/
theorem deadInit_of {L : Linked}
    (h : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, deadStatic P g = true →
      (g.init.map fun i => (staticScalars i.typed).all litInit) ≠ some false) :
    ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, deadStatic P g = true → ∀ i, g.init = some i →
      ∀ e ∈ staticScalars i.typed, litInit e = true := by
  intro P hP g hg hd i hi e he
  have := h P hP g hg hd
  rw [hi] at this
  cases hc : (staticScalars i.typed).all litInit
  · simp [hc] at this
  · exact List.all_eq_true.1 hc e he

def weakA : SymbolAttrs := { weak := true }

def unitOf (gs : Array GlobalVar) (fs : Array FunctionDecl) : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[], globals := gs, functions := fs }

def LOf (us : List Program) : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := us }

/-- `int f(void) { return n; }`, weak or not. -/
def fDef (n : Int) (weak : Bool) : FunctionDecl :=
  { fd "f" .external .external (some { mainRet0 with body := .ret (some (ex (.intConst n))) }) with
    type := mainTy, attrs := { weak := weak } }

/-- A choice that never uses an inline definition. -/
def noInl : LinkChoice := ⟨fun _ f => f ++ "@inline", fun _ _ => false⟩

/-- A choice that always does. -/
def allInl : LinkChoice := ⟨fun _ f => f ++ "@inline", fun _ _ => true⟩

/-- The units of the definitions of the function `f` after resolution. -/
def defUnits (LE : LinkEnv) (ch : LinkChoice) (L : Linked) (s : Sym) : List Nat :=
  ((L.resolveWith LE ch).funDefs s).map (·.1)

def overEnv (s : String) : LinkEnv := ⟨fun _ => false, fun x => x == s, fun _ => false⟩
def undefEnv (s : String) : LinkEnv := ⟨fun x => x == s, fun _ => false, fun _ => false⟩

/-! ### Units without attributes -/

/-- **Units without attributes resolve to themselves**: the two units of
`SemTests` (`L2`) have no other resolution, so their semantics is the
existing one (`openInitA_plain`). -/
theorem plain_resolves_self : L2.plain = true ∧ ∀ L', L2.Resolves LinkEnv.plain L' ↔ L' = L2 :=
  ⟨by decide, fun _ => resolves_plain (by decide)⟩

/-! ### Weak definitions -/

def LWS : Linked := LOf [unitOf #[] #[fDef 1 true], unitOf #[] #[fDef 2 false]]
def LWW : Linked := LOf [unitOf #[] #[fDef 1 true], unitOf #[] #[fDef 2 true]]
def LW1 : Linked := LOf [unitOf #[] #[fDef 1 true]]

/-- A strong definition in another unit prevails over a weak one: only
unit 1's definition of `f` remains. -/
theorem weak_overridden : defUnits LinkEnv.plain noInl LWS ⟨none, "f"⟩ = [1] := by decide

/-- Of two weak definitions, the first in link order is kept. -/
theorem weak_first_kept : defUnits LinkEnv.plain noInl LWW ⟨none, "f"⟩ = [0] := by decide

/-- A definition of the environment that prevails drops every weak one:
the function is the environment's. -/
theorem weak_env_overrides : defUnits (overEnv "f") noInl LWW ⟨none, "f"⟩ = [] := by decide

/-- A weak definition alone is the definition. -/
theorem weak_alone_kept : defUnits LinkEnv.plain noInl LW1 ⟨none, "f"⟩ = [0] := by decide

/-- The environment's prevailing definition and a strong one of the
units do not link. -/
theorem env_strong_refused : ¬ ∃ ch, LWS.ResolveOK (overEnv "f") ch := by
  rintro ⟨ch, h⟩; exact absurd (h.envStrong "f" (by decide)) (by decide)

/-- `int t __attribute__((weak)) = 1; int main(void) { return t; }` and
`int t = 2;` in another unit. -/
def tWeak : GlobalVar := { gv "t" .external .definition with
  attrs := weakA, init := some { typed := .scalar (ex (.intConst 1)), flat := #[.int 4 1] } }

def tStrong2 : GlobalVar := { gv "t" .external .definition with
  init := some { typed := .scalar (ex (.intConst 2)), flat := #[.int 4 2] } }

def useT : FunctionDecl := mainFd { mainRet0 with body := .expr (ex (.var (.global "t"))) }

def LWObj' : Linked := (LOf [unitOf #[tWeak] #[useT], unitOf #[tStrong2] #[]]).resolveWith LinkEnv.plain noInl

/-- **A strong object definition prevails over a weak one**: the weak
definition of unit 0 becomes a declaration without its initialiser,
unit 0's reference to `t` reaches unit 1's object, and the one
definition left starts as 2. -/
theorem weak_obj_overridden :
    (LWObj'.objDefs ⟨none, "t"⟩).map (·.1) = [1] ∧
      (LWObj'.objDefs ⟨none, "t"⟩).map (fun d => d.2.init.map (·.flat.toList)) = [some [.int 4 2]] ∧
      ((LWObj'.units[0]?).bind fun P => P.globals.toList.head?.map fun g => (g.status, g.init.isNone)) =
        some (.declaration, true) ∧
      LWObj'.resolve 0 "t" = LWObj'.resolve 1 "t" ∧ (LWObj'.resolve 0 "t").isSome := by
  decide

/-! ### Undefined weak references -/

def wDecl : GlobalVar := { gv "w" .external .declaration with attrs := weakA }

/-- `&w` -/
def addrW : Ast.Expr := .mk (.addrOf (.mk (.var (.global "w")) intTy .lvalue default)) ptrTy .rvalue default

def useW : FunctionDecl := mainFd { mainRet0 with body := .expr addrW }

def LNull : Linked := LOf [unitOf #[wDecl] #[useW]]

/-- The body of `main` after resolution. -/
def mainBodyOf (L : Linked) : Option Stmt :=
  ((L.units[0]?).bind fun P => P.functions.toList.find? (·.symbol == "main")).bind fun f => f.body.map (·.body)

/-- The statement is `&*(int *)0;`. -/
def isNullAddr : Option Stmt → Bool
  | some (.expr (.mk (.addrOf (.mk (.deref (.mk (.conv .nullToPointer (.mk (.intConst 0) _ _ _) _ _ _) _ _ _) _)
      _ _ _)) _ _ _)) => true
  | _ => false

/-- The globals a statement refers to. -/
def refsOf : Option Stmt → List String
  | some s => stmtRefs s
  | none => []

/-- **An undefined weak reference is null**: `&w` becomes `&*(int *)0`,
and `w` is no longer a symbol of the program. -/
theorem weak_undef_null :
    isNullAddr (mainBodyOf (LNull.resolveWith (undefEnv "w") noInl)) = true ∧
      (LNull.resolveWith (undefEnv "w") noInl).syms = [⟨none, "main"⟩] := by decide

/-- When the environment defines `w`, it is an ordinary external symbol. -/
theorem weak_env_defines :
    (LNull.resolveWith LinkEnv.plain noInl).syms = [⟨none, "w"⟩, ⟨none, "main"⟩] ∧
      refsOf (mainBodyOf (LNull.resolveWith LinkEnv.plain noInl)) = ["w"] := by decide

def wDef : GlobalVar := gv "w" .external .definition

/-- When another unit defines `w`, it is not null. -/
theorem weak_unit_defines :
    let L := LOf [unitOf #[wDecl] #[useW], unitOf #[wDef] #[]]
    refsOf (mainBodyOf (L.resolveWith (undefEnv "w") noInl)) = ["w"] := by decide

def nullCtx : Ctx := ⟨LNull, actA⟩

/-- **`if (&w)` takes the false branch**: the operations of `&*(int *)0`
give a null pointer (`Red.conv`, `Red.deref`, `Red.addrOf`), which is
false (C17 6.5.3.2p3, 6.3.2.3p3). -/
theorem weak_null_addr_false (m : Mem) :
    Red nullCtx (.op (.conv .nullToPointer (ex (.intConst 0)) false false []) ptrTy [.val (.int 0) []]) m
        (.val (.ptr (.addr 0)) []) m ∧
      Red nullCtx (.op (.deref (.mk (.conv .nullToPointer (ex (.intConst 0)) false false []) ptrTy .rvalue default) false)
        intTy [.val (.ptr (.addr 0)) []]) m (.loc (.addr 0) []) m ∧
      Red nullCtx (.op (.addrOf (nullDesig intTy .lvalue default)) ptrTy [.loc (.addr 0) []]) m
        (.val (.ptr (.addr 0)) []) m ∧
      truth m (.ptr (.addr 0)) = some false :=
  ⟨.conv .nullInt, .deref, .addrOf, by simp [truth, Mem.norm, Mem.ptrTruth]⟩

def callNullNode : ExprNode := .call (nullDesig intTy .lvalue default) #[] voidFty false

/-- **Calling an undefined weak function is undefined**: the callee is a
null pointer, so no call is made, internal or external, and the call is
`Step.callUB`. -/
theorem weak_null_call_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (l : Option Event) (s' : State) :
    ¬ CallStep LNull E [] (.op callNullNode intTy [.val (.ptr (.addr 0)) []]) c k a stk m l s' := by
  intro h
  cases h with
  | internal hp hv _ hn | internalVol hp hv _ hn | internalVa hp hv _ hn | internalMem hp hv _ hn
    | internalMemVol hp hv _ hn | external hp hv _ hn
    | placeRefused hp hv _ hn | externalMem hp hv _ hn | placeMemRefused hp hv _ hn =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, -⟩, -⟩ := hv
      simp [Mem.norm] at hn
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'

/-- A null callee: no call is made. -/
theorem null_callee_no_call (fn : Ast.Expr) (L : Linked) (E : EnvSpec) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) (l : Option Event) (s' : State) :
    ¬ CallStep L E [] (.op (.call fn #[] voidFty false) intTy [.val (.ptr (.addr 0)) []]) c k a stk m l s' := by
  intro h
  cases h with
  | internal hp hv _ hn | internalVol hp hv _ hn | internalVa hp hv _ hn | internalMem hp hv _ hn
    | internalMemVol hp hv _ hn | external hp hv _ hn
    | placeRefused hp hv _ hn | externalMem hp hv _ hn | placeMemRefused hp hv _ hn =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, -⟩, -⟩ := hv
      simp [Mem.norm] at hn
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'

def fnTyW : QualType := .mk (.function voidFty) {} none
def fnPtrTyW : QualType := .mk (.pointer fnTyW) {} none

/-- `w()` for `int w(void) __attribute__((weak));` -/
def callW : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "w")) fnTyW .lvalue default) false false []) fnPtrTyW .rvalue
    default) #[] voidFty false)

def wFun : FunctionDecl := { fd "w" .external .none none with type := voidFty, attrs := weakA }

def LCallW : Linked := LOf [unitOf #[] #[wFun, mainFd { mainRet0 with body := .expr callW }]]

/-- The callee after resolution: `*(int (*)(void))0`, decayed. -/
def calleeNull : Ast.Expr :=
  .mk (.conv .functionDecay (nullDesig fnTyW .lvalue default) false false []) fnPtrTyW .rvalue default

/-- `callW`, a synthetic node with `ExprNode.call`'s `generated` flag set
(lean-c-frontend#228), to check that the link rewrite keeps it. The
frontend itself would not flag a call of `w` (its `GeneratedCallOK` asks a
libatomic helper). -/
def callWGen : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "w")) fnTyW .lvalue default) false false []) fnPtrTyW .rvalue
    default) #[] voidFty true)

/-- Link resolution (`Linked.resolveWith`) rewrites the callee of a
flagged call to an undefined weak function and keeps the flag. (The
intake's `slice.atomic` refusal runs on the elaborated unit, before any
resolution; this checks only that the rewrite does not erase the flag.) -/
theorem weak_call_resolved_keeps_generated :
    mainBodyOf ((LOf [unitOf #[] #[wFun, mainFd { mainRet0 with body := .expr callWGen }]]).resolveWith
      (undefEnv "w") noInl) = some (.expr (ex (.call calleeNull #[] voidFty true))) :=
  rfl

/-- **Calling an undefined weak function, resolved, is undefined**: the
resolved call's callee is `*(int (*)(void))0` decayed, which evaluates
to a null pointer (`Red.conv`, `Red.deref`, `Red.funDecay`), and the
call with a null callee is `Step.callUB`. -/
theorem weak_call_resolved_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    mainBodyOf (LCallW.resolveWith (undefEnv "w") noInl) = some (.expr (ex (.call calleeNull #[] voidFty false))) ∧
      Red ⟨LCallW, actA⟩ (.op (.deref (.mk (.conv .nullToPointer (ex (.intConst 0)) false false []) fnPtrTyW .rvalue
        default) false) fnTyW [.val (.ptr (.addr 0)) []]) m (.loc (.addr 0) []) m ∧
      Red ⟨LCallW, actA⟩ (.op (.conv .functionDecay (nullDesig fnTyW .lvalue default) false false []) fnPtrTyW
        [.loc (.addr 0) []]) m (.val (.ptr (.addr 0)) []) m ∧
      Step (LCallW.resolveWith (undefEnv "w") noInl) E []
        (.expr (.op (.call calleeNull #[] voidFty false) intTy [.val (.ptr (.addr 0)) []]) c k a stk m) none .wrong := by
  refine ⟨rfl, .deref, .funDecay, .callUB (Plug.here (r' := .val .void [])) ?_ ?_
    ⟨.inl ⟨fun t ht => by simp at ht, ?_, ?_⟩, ?_⟩ ?_
    (fun ⟨l, s, h⟩ => null_callee_no_call _ _ _ _ _ _ _ _ _ _ h) rfl⟩
  · rintro ⟨p, vs, fps, b, _, blk, hv, -, hn, -⟩
    simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn
  · rintro ⟨p, vs, fps, b, _, blk, u, sym, d, body, hv, -, hn, -⟩
    simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn
  · rintro ⟨p, vs, fps, b, _, blk, sym, -, t, knr, hv, hn, -⟩
    simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn
  · refine ⟨?_, ?_⟩ <;> rintro ⟨p, vs, fps, b, _, blk, u, sym, d, body, hv, hn, -⟩ <;>
    simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv <;>
    obtain ⟨⟨rfl, -⟩, -⟩ := hv <;>
    simp [Mem.norm] at hn
  · rintro ⟨p, vs, fps, b, _, blk, u, sym, d, body, hv, -, hn, -⟩
    simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn
  · intro k hk; simp at hk; subst hk; rfl

/-- An undefined weak array `xs` (declared `int xs[4]` with `weak`, and
not defined; the semantics has no object of incomplete array type,
`DeclTypeOK`): the decay of `xs` is a null
pointer (not a decay of `*(int (*)[4])0`, which designates no array), so
`xs != 0` is false and `int *p = xs;` holds a null pointer. -/
def arrTy : QualType := .mk (.array intTy (.fixed 4)) {} none

def xsDecl : GlobalVar := { gv "xs" .external .declaration with type := arrTy, attrs := weakA }

def decayXs : Ast.Expr := .mk (.conv .arrayDecay (.mk (.var (.global "xs")) arrTy .lvalue default) false false []) ptrTy
  .rvalue default

def LArr : Linked := LOf [unitOf #[xsDecl] #[mainFd { mainRet0 with body := .expr decayXs }]]

def isNullConst : Option Stmt → Bool
  | some (.expr (.mk (.conv .nullToPointer (.mk (.intConst 0) _ _ _) _ _ _) _ _ _)) => true
  | _ => false

theorem weak_array_null (m : Mem) :
    isNullConst (mainBodyOf (LArr.resolveWith (undefEnv "xs") noInl)) = true ∧
      Red ⟨LArr, actA⟩ (.op (.conv .nullToPointer (ex (.intConst 0)) false false []) ptrTy [.val (.int 0) []]) m
        (.val (.ptr (.addr 0)) []) m ∧ truth m (.ptr (.addr 0)) = some false :=
  ⟨by decide, .conv .nullInt, by simp [truth, Mem.norm, Mem.ptrTruth]⟩

/-- The same for `int xs[]` with `weak`, undefined: the decay is null
(`nullArr` rewrites the decay whatever the bound; an unresolved weak
symbol leaves the link, so `DeclTypeOK` never sees the declaration). -/
def arrTyInc : QualType := .mk (.array intTy .incomplete) {} none

def xsDeclInc : GlobalVar := { xsDecl with type := arrTyInc }

def decayXsInc : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.global "xs")) arrTyInc .lvalue default) false false []) ptrTy .rvalue default

theorem weak_array_incomplete_null :
    isNullConst (mainBodyOf ((LOf [unitOf #[xsDeclInc] #[mainFd { mainRet0 with body := .expr decayXsInc }]]).resolveWith
      (undefEnv "xs") noInl)) = true := by
  decide

/-- `*&xs` designates the same array, and decays to a null pointer too. -/
def derefAddrXs : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.deref (.mk (.addrOf (.mk (.var (.global "xs")) arrTy .lvalue default))
    (.mk (.pointer arrTy) {} none) .rvalue default) false) arrTy .lvalue default) false false []) ptrTy .rvalue default

/-- `*(volatile int (*)[4])&xs`: a pointer conversion keeps the address. -/
def castAddrXs : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.deref (.mk (.conv .pointerToPointer
    (.mk (.addrOf (.mk (.var (.global "xs")) arrTy .lvalue default)) (.mk (.pointer arrTy) {} none) .rvalue default)
    false false []) (.mk (.pointer arrTy) {} none) .rvalue default) false) arrTy .lvalue default) false false []) ptrTy
    .rvalue default

/-- `*(int (*)[4])&xs`, a cast to the same pointer type, which the
frontend gives as `.cast`. -/
def sameCastAddrXs : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.deref (.mk (.conv .cast
    (.mk (.addrOf (.mk (.var (.global "xs")) arrTy .lvalue default)) (.mk (.pointer arrTy) {} none) .rvalue default)
    false false []) (.mk (.pointer arrTy) {} none) .rvalue default) false) arrTy .lvalue default) false false []) ptrTy
    .rvalue default

theorem weak_array_same_cast_null :
    isNullConst (mainBodyOf ((LOf [unitOf #[xsDecl] #[mainFd { mainRet0 with body := .expr sameCastAddrXs }]]).resolveWith
      (undefEnv "xs") noInl)) = true := by
  decide

/-- `*(int (*)[1])&w` for an undefined weak *scalar* `w`: not a weak
array, so its decay is not made null (the indirection of the null
address stays, and goes wrong). -/
def castScalarW : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.deref (.mk (.conv .pointerToPointer addrW false false [])
    (.mk (.pointer arrTy) {} none) .rvalue default) false) arrTy .lvalue default) false false []) ptrTy .rvalue default

theorem weak_scalar_cast_not_null :
    isNullConst (mainBodyOf ((LOf [unitOf #[wDecl] #[mainFd { mainRet0 with body := .expr castScalarW }]]).resolveWith
      (undefEnv "w") noInl)) = false := by
  decide

theorem weak_array_cast_null :
    isNullConst (mainBodyOf ((LOf [unitOf #[xsDecl] #[mainFd { mainRet0 with body := .expr castAddrXs }]]).resolveWith
      (undefEnv "xs") noInl)) = true := by
  decide

theorem weak_array_deref_addr_null :
    isNullConst (mainBodyOf ((LOf [unitOf #[xsDecl] #[mainFd { mainRet0 with body := .expr derefAddrXs }]]).resolveWith
      (undefEnv "xs") noInl)) = true := by
  decide

def pInitW : GlobalInit := { typed := .scalar addrW, flat := #[.addr "w" 0] }

def pW : GlobalVar := { gv "p" .external .definition with type := ptrTy, align := 8, init := some pInitW }

def LP : Linked := LOf [unitOf #[wDecl, pW] #[]]

/-- The flat form of `int *ps[2] = { &w, 0 };` for an undefined weak
`w`: the relocation and eight zero bytes (only the flat form matters
here; `frontend_weak_null` runs the well-typed source). -/
def psInit : GlobalInit := { typed := .zero, flat := #[.addr "w" 0, .zeros 8] }

def psW : GlobalVar := { gv "ps" .external .definition with align := 8, init := some psInit }

/-- **The null relocation's zeros merge with the zeros beside it**
(`mergeZeros`): the resolved flat form is one run of 16 zero bytes, as
the frontend's `zerosMerged` requires. -/
theorem weak_null_zeros_merged :
    ((LOf [unitOf #[wDecl, psW] #[]]).resolveWith (undefEnv "w") noInl).units.map (fun Q =>
      Q.globals.toList.filterMap fun g => if g.symbol == "ps" then g.init.map (·.flat.toList) else none) =
      [[[.zeros 16]]] := by
  decide

/-- A unit declaring `EXT int s __attribute__((weak));` and, if
`use`, a function reading it. -/
def LWeakSym (s : String) (use : Bool) : Linked :=
  LOf [unitOf #[{ wDecl with name := s, symbol := s }]
    (if use then #[mainFd { mainRet0 with body := .expr (ex (.var (.global s))) }] else #[])]

/-- `int *p = &w + 1;` for an undefined weak `w`: refused (the address
would be null plus 4). -/
theorem weak_null_offset_refused :
    ¬ ∃ ch, (LOf [unitOf #[wDecl, { pW with init := some { pInitW with flat := #[.addr "w" 4] } }] #[]]).ResolveOK
      (undefEnv "w") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.nullItems _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) _ rfl "w" 4
    List.mem_cons_self (by decide)) (by decide)

/-- An undefined weak `w` declared `int` in one unit and `long` in
another is refused: resolution removes `w`, so `Linked.WF` would no
longer compare the declarations (6.2.7p2). -/
def wLong : GlobalVar := { wDecl with type := .mk (.int .long) {} none }

/-- A function `g` evaluating `w` (only for its use of `w`). -/
def useWg : FunctionDecl := { fd "g" .external .external (some { mainRet0 with body := .expr (ex (.var (.global "w"))) }) with
  type := mainTy }

def LNullDecls : Linked := LOf [unitOf #[wDecl] #[useW], unitOf #[wLong] #[useWg]]

theorem null_decls_refused : ¬ ∃ ch, LNullDecls.ResolveOK (undefEnv "w") ch := by
  rintro ⟨ch, h⟩
  have hd : LNullDecls.objDecls ⟨none, "w"⟩ = [(0, wDecl), (1, wLong)] := rfl
  have := (h.goneDecls "w" (by decide) (of_decide_eq_true rfl)).1 (0, wDecl) (by rw [hd]; simp) (1, wLong) (by rw [hd]; simp)
  obtain ⟨R, -, -, h⟩ := this.2.1
  change tyCompatIn R _ (.int .int) (.int .long) = true at h
  simp only [tyCompatIn] at h
  exact absurd h (by decide)

/-- An undefined weak `w` declared `int` in one unit and through
`typedef int AI __attribute__((aligned(8)))` in another: the alignment is
no qualifier (`Quals.cvr`, as `Linked.WF.sameObjType`), so the removed
declarations are compatible and the link resolves; GCC links it with
both addresses null. -/
def wAligned : GlobalVar := { wDecl with type := .mk (.int .int) { align := 8 } none }

def LNullAl : Linked := LOf [unitOf #[wDecl] #[useW], unitOf #[wAligned] #[useWg]]

theorem null_aligned_resolves : LNullAl.ResolveOK (undefEnv "w") noInl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro P hP; simp only [LNullAl, LOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hP
       rcases hP with rfl | rfl <;> decide; done)
    | (intro u P hP; rcases u with _ | _ | u <;> simp [LNullAl, LOf] at hP <;> subst hP <;> decide; done)
    | exact deadInit_of (by decide)
    | skip
  · intro s ⟨_, h2⟩; simp [undefEnv] at h2
  · intro u P hP g hg t ht; rcases u with _ | _ | u <;> simp [LNullAl, LOf] at hP <;> subst hP <;>
      simp [unitOf] at hg <;> subst hg <;> simp [wDecl, wAligned, gv, weakA] at ht
  · intro u P hP f hf t ht; rcases u with _ | _ | u <;> simp [LNullAl, LOf] at hP <;> subst hP <;>
      simp [unitOf] at hf <;> subst hf <;> simp [useW, useWg, mainFd, fd] at ht
  · intro s h; simp [undefEnv] at h
  · intro P hP g hg _ i hi; simp only [LNullAl, LOf, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hP
    rcases hP with rfl | rfl <;> simp [unitOf] at hg <;> subst hg <;> simp [wDecl, wAligned, gv] at hi
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LNullAl.resolveWith (undefEnv "w") noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have key : ∀ x ∈ LNullAl.syms, x.unit = none → x ∉ (LNullAl.resolveWith (undefEnv "w") noInl).syms →
        LNullAl.objDecls x = [] ∨ LNullAl.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LNullAl) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LNullAl.syms, x.unit = none → x ∉ (LNullAl.resolveWith (undefEnv "w") noInl).syms →
        (∀ d ∈ LNullAl.objDecls x, ∀ d' ∈ LNullAl.objDecls x, d.2.type.quals.cvr = d'.2.type.quals.cvr ∧
          tyCompatIn (fun _ _ => false) (LNullAl.enumRel d.1 d'.1) d.2.type.ty d'.2.type.ty = true ∧
          d.2.threadLocal = d'.2.threadLocal) ∧
        (∀ d ∈ LNullAl.funDecls x, ∀ d' ∈ LNullAl.funDecls x,
          tyCompatIn (fun _ _ => false) (LNullAl.enumRel d.1 d'.1) (.function d.2.type) (.function d'.2.type) = true) := by
      decide
    intro s h1 h2; rcases h1 with h1 | h1
    · obtain ⟨ho, hf⟩ := key _ h1 rfl h2
      exact ⟨fun d hd d' hd' => ⟨(ho d hd d' hd').1, Linked.compatTy_none (ho d hd d' hd').2.1, (ho d hd d' hd').2.2⟩,
        fun d hd d' hd' => Linked.compatTy_none (hf d hd d' hd')⟩
    · rw [funAliasDef_false (L := LNullAl) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LNullAl.syms, x.unit = none →
        (LNullAl.anyDef x.name = true ∨ LNullAl.usedExt x.name = true) →
        Linked.nullSym (undefEnv "w") LNullAl x.name = false →
        Linked.aliasOf? (undefEnv "w") LNullAl x.name = none →
        x ∈ (LNullAl.resolveWith (undefEnv "w") noInl).syms := by decide
    intro s h1 hu hn ha; rcases h1 with h1 | h1
    · exact key _ h1 rfl hu hn ha
    · rw [funAliasDef_false (L := LNullAl) (by decide) s] at h1; cases h1
  · intro P hP f hf hi; simp only [LNullAl, LOf, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hP
    rcases hP with rfl | rfl <;> simp [unitOf] at hf <;> subst hf <;> simp [useW, useWg, mainFd, fd] at hi


/-- A symbol `x` referred to only in dropped weak bodies, declared
`_Thread_local` in one unit and not in the other, is refused: resolution
removes `x`, so `Linked.WF.tlsAgree` would no longer compare the
declarations (6.7.1p3). -/
def xTls : GlobalVar := { gv "x" .external .declaration with threadLocal := true }

def xPlain : GlobalVar := gv "x" .external .declaration

def weakUsesX : FunctionDecl :=
  { fd "f" .external .external (some { mainRet0 with body := .expr (ex (.var (.global "x"))) }) with
    type := mainTy, attrs := weakA }

def LGoneTls : Linked :=
  LOf [unitOf #[xTls] #[weakUsesX], unitOf #[xPlain] #[weakUsesX],
    unitOf #[] #[{ fd "f" .external .external (some mainRet0) with type := mainTy }]]

theorem gone_tls_refused : ¬ ∃ ch, LGoneTls.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have hd : LGoneTls.objDecls ⟨none, "x"⟩ = [(0, xTls), (1, xPlain)] := rfl
  have := (h.goneDecls "x" (by decide) (of_decide_eq_true rfl)).1 (0, xTls) (by rw [hd]; simp) (1, xPlain)
    (by rw [hd]; simp)
  exact absurd this.2.2 (by decide)

/-- An undefined weak `w` declared an object in one unit and a function
in another is refused (`Linked.WF.oneKind` would no longer see it). -/
theorem null_kind_refused :
    ¬ ∃ ch, (LOf [unitOf #[wDecl] #[useW],
      unitOf #[] #[{ fd "w" .external .none none with type := mainTy, attrs := weakA }, useWg]]).ResolveOK
      (undefEnv "w") ch := by
  rintro ⟨ch, h⟩
  rcases h.goneKind "w" (by decide) (of_decide_eq_true rfl) with e | e
  · exact absurd (congrArg List.length e) (by decide)
  · exact absurd (congrArg List.length e) (by decide)

/-- A weak block-scope `static` (which the frontend records, and GCC
rejects: a weak symbol must be public) is refused. -/
theorem weak_static_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gv "k.0" .none .definition with attrs := weakA }] #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.weakExt 0 _ rfl).1 _ List.mem_cons_self (by decide) rfl) (by decide)

/-- `(int *)&w`, with the frontend's same-type `.cast`. -/
def castAddrW : Ast.Expr := .mk (.conv .cast addrW false false []) ptrTy .rvalue default

/-- `int *p = ((int *)&w) + 0;`: refused (arithmetic on the null pointer;
only `&w`, a weak array's decay, or a pointer conversion of one of them
may refer to a null symbol in a typed initialiser). -/
theorem null_typed_refused :
    ¬ ∃ ch, (LOf [unitOf #[wDecl, { pW with init := some { pInitW with
      typed := .scalar (.mk (.ptrAdd castAddrW (ex (.intConst 0)) 4 false) ptrTy .rvalue default) } }] #[]]).ResolveOK
      (undefEnv "w") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.nullTyped 0 _ rfl _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) _ rfl _ List.mem_cons_self
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

/-- `int *p = &w;` holds a null pointer: eight zero bytes. -/
theorem weak_flat_null :
    (((LP.resolveWith (undefEnv "w") noInl).units[0]?).bind fun P =>
        (P.globals.toList.find? (·.symbol == "p")).bind fun g => g.init.map (·.flat.toList)) = some [.zeros 8] := by
  decide

def sDecl : GlobalVar := gv "s" .external .declaration

/-- An undefined strong reference does not link: only a weak one may stay
undefined. -/
theorem strong_undef_refused :
    ¬ ∃ ch, (LOf [unitOf #[sDecl] #[mainFd { mainRet0 with body := .expr (ex (.var (.global "s"))) }]]).ResolveOK
      (undefEnv "s") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.weakRefs 0 _ rfl "s" (by decide) (by decide) (by decide)) (by decide)

/-- The environment cannot both define `w` and leave it undefined. -/
theorem env_conflict_refused : ¬ ∃ ch, LNull.ResolveOK ⟨fun _ => true, fun _ => true, fun _ => false⟩ ch := by
  rintro ⟨ch, h⟩; exact h.env "w" ⟨rfl, rfl⟩

/-! ### Aliases -/

def tDef : GlobalVar := { gv "t" .external .definition with
  init := some { typed := .scalar (ex (.intConst 1)), flat := #[.int 4 1] } }

def aAlias : GlobalVar := { gv "a" .external .definition with attrs := { aliasOf := some "t" } }

def aDecl : GlobalVar := gv "a" .external .declaration

def useA : FunctionDecl := mainFd { mainRet0 with body := .expr (ex (.var (.global "a"))) }

/-- `int t = 1; EXT int a __attribute__((alias("t")));`, and a unit
that uses `a`. -/
def LAl : Linked := LOf [unitOf #[aAlias, tDef] #[], unitOf #[aDecl] #[useA]]

def LAl' : Linked := LAl.resolveWith LinkEnv.plain noInl

/-- **An alias and its target are one entity**: `a` in unit 1 is `t`'s
block, `t` has one definition, and `a` is no symbol of its own. -/
theorem alias_shared :
    LAl'.resolve 1 "t" = LAl'.resolve 0 "t" ∧ (LAl'.resolve 0 "t").isSome ∧
      (LAl'.objDefs ⟨none, "t"⟩).map (·.1) = [0] ∧ (LAl'.objDecls ⟨none, "t"⟩).map (·.1) = [0, 0, 1] ∧
      ⟨none, "a"⟩ ∉ LAl'.syms := by
  decide

theorem al_unit {P : Program} (h : P ∈ LAl.units) : P = unitOf #[aAlias, tDef] #[] ∨ P = unitOf #[aDecl] #[useA] := by
  simpa [LAl, LOf] using h
theorem al_unit' {u : Nat} {P : Program} (h : LAl.units[u]? = some P) :
    P = unitOf #[aAlias, tDef] #[] ∨ P = unitOf #[aDecl] #[useA] :=
  al_unit (List.mem_of_getElem? h)

/-- **A valid cross-unit alias is admitted**: `LAl` meets every
requirement, so `LAl'` is a resolution of it (`Linked.Resolves`). -/
theorem alias_resolves : LAl.Resolves LinkEnv.plain LAl' := by
  refine ⟨noInl, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro _ P hP; rcases al_unit hP with rfl | rfl <;> decide; done)
    | (intro P hP; rcases al_unit hP with rfl | rfl <;> decide; done)
    | (intro u P hP; rcases al_unit' hP with rfl | rfl <;> decide; done)
    | (intro u P hP; rcases u with _ | _ | u <;> simp only [LAl, LOf, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hP <;> subst hP <;> decide; done)
    | (intro P hP; rcases al_unit hP with rfl | rfl <;> intro g hg <;> simp [unitOf] at hg <;>
        (try rcases hg with rfl | rfl) <;> (try subst hg) <;> decide; done)
    | (intro s h; cases h; done)
    | (intro s ⟨h, _⟩; cases h; done)
    | exact deadInit_of (by decide)
    | skip
  · intro u P hP g hg t ht
    rcases u with _ | _ | u <;> simp only [LAl, LOf, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hP <;> subst hP <;> simp [unitOf] at hg
    · rcases hg with rfl | rfl <;> simp [aAlias, tDef, gv] at ht
      subst ht; unfold Linked.aliasable; decide
    · subst hg; simp [aDecl, gv] at ht
  · intro u P hP f hf t ht
    rcases u with _ | _ | u <;> simp only [LAl, LOf, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hP <;> subst hP <;> simp [unitOf] at hf
    subst hf; simp [useA, mainFd, fd] at ht
  · intro P hP g hg _ i hi s off hs _ _
    rcases al_unit hP with rfl | rfl <;> simp [unitOf] at hg
    · rcases hg with rfl | rfl
      · simp [aAlias, gv] at hi
      · simp [tDef] at hi; subst hi; simp at hs
    · subst hg; simp [aDecl, gv] at hi
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LAl.resolveWith LinkEnv.plain noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have key : ∀ x ∈ LAl.syms, x.unit = none → x ∉ (LAl.resolveWith LinkEnv.plain noInl).syms →
        LAl.objDecls x = [] ∨ LAl.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LAl) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LAl.syms, x.unit = none → x ∉ (LAl.resolveWith LinkEnv.plain noInl).syms →
        (∀ d ∈ LAl.objDecls x, ∀ d' ∈ LAl.objDecls x, d.2.type.quals.cvr = d'.2.type.quals.cvr ∧
          tyCompatIn (fun _ _ => false) (LAl.enumRel d.1 d'.1) d.2.type.ty d'.2.type.ty = true ∧
          d.2.threadLocal = d'.2.threadLocal) ∧
        LAl.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · obtain ⟨ho, hf⟩ := key _ h1 rfl h2
      refine ⟨fun d hd d' hd' => ⟨(ho d hd d' hd').1, Linked.compatTy_none (ho d hd d' hd').2.1, (ho d hd d' hd').2.2⟩, ?_⟩
      rw [hf]; intro d hd; cases hd
    · rw [funAliasDef_false (L := LAl) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LAl.syms, x.unit = none → Linked.nullSym LinkEnv.plain LAl x.name = false →
        Linked.aliasOf? LinkEnv.plain LAl x.name = none → x ∈ (LAl.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 _ hn ha; rcases h1 with h1 | h1
    · exact key _ h1 rfl hn ha
    · rw [funAliasDef_false (L := LAl) (by decide) s] at h1; cases h1
  · intro P hP f hf hi
    rcases al_unit hP with rfl | rfl <;> simp [unitOf] at hf
    subst hf; cases hi

/-- `long t = 1; EXT int a __attribute__((alias("t")));`: the alias's
type is not compatible with its target's. -/
def LAlLong : Linked :=
  LOf [unitOf #[aAlias, { tDef with type := .mk (.int .long) {} none, align := 8 }] #[useA]]

/-- `float t = 1; EXT int a __attribute__((alias("t")));`: the same size
and alignment, incompatible types. -/
def LAlFloat : Linked :=
  LOf [unitOf #[aAlias, { tDef with type := .mk (.float .float) {} none }] #[useA]]

/-- An alias of an incompatible type of the same size does not link
either (`Linked.WF.sameObjType`, C17 6.2.7p2). -/
theorem alias_float_mismatch_unlinkable : ¬ (LAlFloat.resolveWith LinkEnv.plain noInl).WF := by
  intro h
  have hl : 1 < ((LAlFloat.resolveWith LinkEnv.plain noInl).objDecls ⟨none, "t"⟩).length := by decide
  have h0 : (((LAlFloat.resolveWith LinkEnv.plain noInl).objDecls ⟨none, "t"⟩)[0]'(by omega)).2.type.ty =
      .float .float := rfl
  have h1 : (((LAlFloat.resolveWith LinkEnv.plain noInl).objDecls ⟨none, "t"⟩)[1]'hl).2.type.ty = .int .int := rfl
  obtain ⟨R, -, -, hc⟩ := (h.sameObjType ⟨none, "t"⟩ (by decide)
    (((LAlFloat.resolveWith LinkEnv.plain noInl).objDecls ⟨none, "t"⟩)[0]'(by omega)) (List.getElem_mem (by omega))
    (((LAlFloat.resolveWith LinkEnv.plain noInl).objDecls ⟨none, "t"⟩)[1]'hl) (List.getElem_mem hl)).2
  rw [h0, h1] at hc
  simp [tyCompatIn] at hc

/-- An alias of an incompatible type does not link (C17 6.2.7p2: the
alias is a declaration of its target's entity). -/
theorem alias_type_mismatch_unlinkable : ¬ (LAlLong.resolveWith LinkEnv.plain noInl).WF := by
  intro h
  have hm : ((LAlLong.resolveWith LinkEnv.plain noInl).objDecls ⟨none, "t"⟩).map
      (fun d => objSize T ((LAlLong.resolveWith LinkEnv.plain noInl).comps d.1) ((LAlLong.resolveWith LinkEnv.plain noInl).enums d.1) d.2.type.ty) = [some 8, some 4] := by
    decide
  obtain ⟨d, hd, hdt⟩ := List.mem_map.1 (hm ▸ List.mem_cons_self : some 8 ∈ _)
  obtain ⟨d', hd', hdt'⟩ := List.mem_map.1 (hm ▸ List.mem_cons_of_mem _ List.mem_cons_self : some 4 ∈ _)
  exact absurd (h.sameSize ⟨none, "t"⟩ (by decide) d hd d' hd' 8 4 hdt hdt') (by decide)

def gFun : FunctionDecl := { fDef 1 false with name := "g", symbol := "g" }

def hAlias : FunctionDecl := { fd "h" .external .external none with type := mainTy, attrs := { aliasOf := some "g" } }

/-- `int h(void) __attribute__((alias("g")));` declared before `g`'s
definition: after resolution `g` is still defined (the alias's entry,
now a declaration of `g`, comes after the definition). -/
theorem alias_fun_order :
    let L := LOf [unitOf #[] #[hAlias, gFun]]
    ((L.resolveWith LinkEnv.plain noInl).funDefIn 0 "g").isSome = true ∧
      ((L.resolveWith LinkEnv.plain noInl).funDecls ⟨none, "g"⟩).length = 2 := by decide

def underF : FunctionDecl := { fDef 1 false with name := "__f", symbol := "__f" }

def fwA : SymbolAttrs := { weak := true, aliasOf := some "__f" }

def fWeakAlias : FunctionDecl := { fd "f" .external .external none with type := mainTy, attrs := fwA }

def callf : FunctionDecl := mainFd { mainRet0 with body := .expr (ex (.call (ex (.var (.global "f"))) #[] mainTy false)) }

/-- glibc's `weak_alias (__f, f)`, overridden by a strong `f` in another
unit: `f` is that unit's, from both units, and `__f` stays unit 0's. -/
theorem alias_weak_overridden :
    let L := LOf [unitOf #[] #[underF, fWeakAlias, callf], unitOf #[] #[fDef 2 false]]
    defUnits LinkEnv.plain noInl L ⟨none, "f"⟩ = [1] ∧ defUnits LinkEnv.plain noInl L ⟨none, "__f"⟩ = [0] ∧
      ((L.resolveWith LinkEnv.plain noInl).funDefIn 0 "main").map (stmtRefs ·.2.body) = some ["f"] := by
  decide

/-- An alias with its own section is refused (GCC: an alias has its
target's placement). -/
theorem alias_section_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ aAlias with attrs := { aAlias.attrs with sectionName := some "b" } }, tDef] #[]]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.objAlias 0 _ rfl _ List.mem_cons_self "t" rfl).2.1 (by decide)

/-- An attribute on a declaration nothing refers to has no effect: such
units are `Linked.plain`, so they resolve to themselves
(`resolves_plain`). -/
theorem inert_attrs_plain :
    (LOf [unitOf #[{ gv "x" .external .declaration with attrs := { visibility := some .hidden, sectionName := some ".init_array" } }]
      #[mainFd mainRet0]]).plain = true := by
  decide

/-- An unused weak declaration in one unit of a symbol that another
unit defines is a declaration of a symbol of the link: the units are
not plain, and resolution drops the attribute (`Linked.WF` checks the
attributes of every declaration of a symbol of the link). -/
theorem live_decl_attrs_stripped :
    let L := LOf [unitOf #[] #[{ fd "f" .external .none none with type := mainTy, attrs := weakA }],
      unitOf #[] #[fDef 1 false]]
    L.plain = false ∧ ((L.resolveWith LinkEnv.plain noInl).funDecls ⟨none, "f"⟩).all
      (fun d => decide (d.2.attrs = {})) = true := by
  decide

def aWeakDef : GlobalVar := { gv "a" .external .definition with attrs := weakA }

def bTypedA : GlobalVar :=
  { gv "b" .external .definition with init := some { typed := .scalar (ex (.var (.global "a"))), flat := #[.int 1 1] } }

/-- A weak definition that the environment overrides, referred to only
by a typed initialiser (`_Bool b = a;`), keeps its block after
resolution: the typed reference is a use (`usedSyms`, #922), so `a`
stays a symbol of the link, now the environment's, and `typedKept`
holds of it. -/
theorem typed_dropped_resolves :
    (LOf [unitOf #[aWeakDef, bTypedA] #[]]).resolve 0 "a" ≠ none ∧
      ((LOf [unitOf #[aWeakDef, bTypedA] #[]]).resolveWith (overEnv "a") noInl).resolve 0 "a" ≠ none := by
  decide

/-- `int f(void) { return a; }`, weak. -/
def fWeakA : FunctionDecl :=
  { fd "f" .external .external (some { mainRet0 with body := .ret (some (ex (.var (.global "a")))) }) with
    type := mainTy, attrs := weakA }

/-- Unit 0 declares `a` (defined by the environment), initialises `b`
from it by a typed initialiser only, and defines `f` weakly reading
`a`; unit 1 defines `f` strongly. -/
def LTypedKept : Linked :=
  LOf [unitOf #[gv "a" .external .declaration, bTypedA] #[fWeakA], unitOf #[] #[fDef 2 false]]

/-- Resolution drops the weak `f`, leaving `b`'s typed reference to
`a`, which `usedSyms` counts (#922): `a` keeps its block, and
`typedKept` holds of it. -/
theorem typed_kept_resolves :
    LTypedKept.resolve 0 "a" ≠ none ∧ (LTypedKept.resolveWith LinkEnv.plain noInl).resolve 0 "a" ≠ none := by
  decide

/-- A foreign `main` overriding the units' weak one: the closed semantics
has no initial state (the program's entry would be the environment's). -/
theorem main_overridden_no_closed_start (L : Linked) (c : Linked × CState) : ¬ closedInitA (overEnv "main") L c :=
  fun h => absurd h.1 (by decide)

/-- Units none of which defines `main`, here one weak `int w = 0;`, have
no closed start: GCC 11 links and runs such a non-PIE executable with a
shared library's `main`, the program's entry, which the closed semantics,
booting a unit's `main`, does not model (`Linked.mainDefined`). -/
theorem foreign_main_no_closed_start (c : Linked × CState) :
    ¬ closedInitA LinkEnv.plain (LOf [unitOf #[{ wDef with attrs := weakA }] #[]]) c :=
  fun h => absurd h.2.2.1 (by decide)

/-- A component of the environment that refers to `__start_my_sec`, the
start of a section of the units, is refused. -/
theorem env_bounds_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gv "c" .internal .definition with attrs := { sectionName := some "my_sec" } }] #[]]).ResolveOK
      ⟨fun _ => false, fun _ => false, fun n => n == "my_sec"⟩ ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.envBounds _ List.mem_cons_self "my_sec" (by decide)) (by decide)

/-- A dropped weak old-style definition (`int f() { return 1; }`, weak,
against a strong `int f(int x)`) is refused. -/
theorem weak_knr_dropped_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ fDef 1 true with type := .mk intTy [] false false }],
      unitOf #[] #[{ fDef 2 false with type := .mk intTy [intTy] false true }]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.weakProto 0 _ rfl _ List.mem_cons_self (by decide) (by decide)).1 (by decide)

/-- An undefined weak `w` used in unit 0, and declared `_Thread_local`
(unused) in unit 1: refused, since resolution removes `w` with that
declaration (6.7.1p3: the declarations must agree on `_Thread_local`). -/
theorem null_tls_other_refused :
    ¬ ∃ ch, (LOf [unitOf #[wDecl] #[useW], unitOf #[{ wDecl with threadLocal := true }] #[]]).ResolveOK
      (undefEnv "w") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.nullTls _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self rfl rfl
    (by decide)) (by decide)

/-- `int (*p)(void) = f;` for an undefined weak function `f`: the decay
is allowed in a typed initialiser (`nullInitOK`), as `&f` is. -/
theorem weak_fun_decay_typed_ok :
    nullInitOK ((LOf [unitOf #[] #[{ fd "f" .external .none none with type := mainTy, attrs := weakA }]]).refMap
      (undefEnv "f") noInl 0 (unitOf #[] #[{ fd "f" .external .none none with type := mainTy, attrs := weakA }]))
      (.mk (.conv .functionDecay (.mk (.var (.global "f")) (.mk (.function mainTy) {} none) .lvalue default) false false [])
        (.mk (.pointer (.mk (.function mainTy) {} none)) {} none) .rvalue default) = true := by
  decide

/-- `int *p = (int *)&w;`, `void *q = &w;` and `int *r = &*&w;` for an
undefined weak `w`, `long q = (long)&w;` (6.3.2.3p6: zero on x86-64),
and `int (*p)(void) = *f;` for an undefined weak `f`:
a conversion to a pointer type keeps the null pointer (6.3.2.3p4), `&*E`
is `E` (6.5.3.2p3), and `*f` decays to the null address as GCC folds it
(an extension: 6.5.3.2p4 makes the indirection undefined), so all are
allowed (`nullInitOK`), as `&w` is. -/
theorem weak_conv_typed_ok :
    nullInitOK (LNull.refMap (undefEnv "w") noInl 0 (unitOf #[wDecl] #[useW])) castAddrW = true ∧
    nullInitOK (LNull.refMap (undefEnv "w") noInl 0 (unitOf #[wDecl] #[useW]))
      (.mk (.conv .pointerToPointer addrW false false []) (.mk (.pointer (.mk .void {} none)) {} none) .rvalue default)
      = true ∧
    nullInitOK (LNull.refMap (undefEnv "w") noInl 0 (unitOf #[wDecl] #[useW]))
      (.mk (.addrOf (.mk (.deref addrW false) intTy .lvalue default)) ptrTy .rvalue default) = true ∧
    nullInitOK ((LOf [unitOf #[] #[{ fd "f" .external .none none with type := mainTy, attrs := weakA }]]).refMap
      (undefEnv "f") noInl 0 (unitOf #[] #[{ fd "f" .external .none none with type := mainTy, attrs := weakA }]))
      (.mk (.conv .functionDecay (.mk (.deref (.mk (.conv .functionDecay
          (.mk (.var (.global "f")) (.mk (.function mainTy) {} none) .lvalue default) false false [])
          (.mk (.pointer (.mk (.function mainTy) {} none)) {} none) .rvalue default) false)
        (.mk (.function mainTy) {} none) .lvalue default) false false [])
        (.mk (.pointer (.mk (.function mainTy) {} none)) {} none) .rvalue default) = true ∧
    nullInitOK (LNull.refMap (undefEnv "w") noInl 0 (unitOf #[wDecl] #[useW]))
      (.mk (.conv .pointerToInt addrW false false []) (.mk (.int .long) {} none) .rvalue default) = true := by
  decide

/-- An undefined weak thread-local reference is refused (GCC does not
make it null). -/
theorem weak_tls_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ xsDecl with type := intTy, symbol := "w", name := "w", threadLocal := true }]
      #[useW]]).ResolveOK (undefEnv "w") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.nullTls _ List.mem_cons_self _ List.mem_cons_self rfl rfl (by decide)) (by decide)

/-- An alias of a target with internal linkage is refused. -/
theorem alias_internal_refused :
    ¬ ∃ ch, (LOf [unitOf #[aAlias, { tDef with linkage := .internal }] #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := ((h.objAlias 0 _ rfl aAlias List.mem_cons_self "t" rfl).2.2 (by decide)).2.1
  exact absurd this (by decide)

/-- An alias with internal linkage is refused. -/
theorem alias_fun_internal_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ hAlias with linkage := .internal }, gFun]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.funAlias 0 _ rfl { hAlias with linkage := .internal } List.mem_cons_self "g" rfl).1 (by decide)

/-- An alias and another strong definition of the same symbol do not
link (resolution would otherwise make the alias a declaration). -/
theorem alias_dup_refused :
    ¬ ∃ ch, (LOf [unitOf #[aAlias, tDef] #[], unitOf #[gv "a" .external .definition] #[]]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.objAlias 0 _ rfl aAlias List.mem_cons_self "t" rfl).2.2 (by decide)).2.2.2.2 (by decide)

/-- An alias whose target the unit only declares is refused (the
frontend rejects it too, `decl.alias-undefined`). -/
theorem alias_undefined_target_refused :
    ¬ ∃ ch, (LOf [unitOf #[aAlias, gv "t" .external .declaration] #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  rcases ((h.objAlias 0 _ rfl aAlias List.mem_cons_self "t" rfl).2.2 (by decide)).2.2.1 with
    ⟨g, hg, -, hs, hst, -⟩ | ⟨f, hf, -⟩
  · simp only [unitOf, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact absurd hs (by decide)
    · exact hst rfl
  · simp [unitOf] at hf

/-- `int t __attribute__((weak)) = 1; EXT int a __attribute__((alias("t")));`
with `int t = 2;` in another unit is refused: the alias's target is
defined in its unit, but weakly, and that definition is overridden, so
the redirection of `a` to `t` would reach the other unit's object,
whereas the ELF linker keeps the original definition under `a`. -/
theorem alias_overridden_target_refused :
    ¬ ∃ ch, (LOf [unitOf #[aAlias, tWeak] #[], unitOf #[tStrong2] #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  rcases ((h.objAlias 0 _ rfl aAlias List.mem_cons_self "t" rfl).2.2 (by decide)).2.2.1 with
    ⟨g, hg, -, hs, -, -, hd⟩ | ⟨f, hf, -⟩
  · simp only [unitOf, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact absurd hs (by decide)
    · exact absurd hd (by decide)
  · simp [unitOf] at hf

/-- An alias whose target's name is, in a unit that refers to the alias,
an identifier with internal linkage of that unit (`static int t = 2;`)
is refused: the renamed references would denote that unit's `t`. -/
theorem alias_static_clash_refused :
    ¬ ∃ ch, (LOf [unitOf #[aAlias, tDef] #[], unitOf #[aDecl, { tDef with linkage := .internal }] #[useA]]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := ((h.objAlias 0 _ rfl aAlias List.mem_cons_self "t" rfl).2.2 (by decide)).2.2.2.2.2.2 _
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)
  exact absurd this (by decide)

/-- `int main(void) __attribute__((alias("entry")));` is refused: startup
finds `main` by name (`MainDef`). -/
theorem alias_main_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ hAlias with name := "main", symbol := "main" }, gFun]]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.funAlias 0 _ rfl _ List.mem_cons_self "g" rfl).2.2 (by decide)).2.2.2.2.2.1 (by decide)

/-- An alias whose target's assembler name is `.str.0`, declared in a
unit with a string literal of that symbol, is refused: renaming the
alias would make that unit's relocation to its literal resolve to the
target. -/
theorem alias_string_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ aAlias with attrs := { aliasOf := some ".str.0" } },
        { tDef with symbol := ".str.0" }] #[],
      { unitOf #[aDecl] #[] with strings := #[{ symbol := ".str.0", elem := .char, units := #[120, 0] }] }]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.aliasStrings _ List.mem_cons_self).1 _ List.mem_cons_self ".str.0" rfl _
    (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self) (by decide)

/-- A weak `f` whose body names `static int g(void);`, never defined,
against a strong `f` in another unit: refused (C17 6.9p3), although
resolution drops the only reference to `g`. -/
theorem local_kept_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ fd "g" .internal .none none with type := mainTy },
        { fDef 1 true with body := some { mainRet0 with body := .expr (ex (.var (.global "g"))) } }],
      unitOf #[] #[fDef 2 false]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.localKept ⟨some 0, "g"⟩ (by decide) rfl (by decide)) (of_decide_eq_true rfl)

/-- A weak `f` that the environment overrides and no unit names after
resolution is refused: the environment's `f` would have no block, and
a foreign pointer to it none to point to. -/
theorem env_kept_refused : ¬ ∃ ch, (LOf [unitOf #[] #[fDef 1 true]]).ResolveOK (overEnv "f") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.extKept "f" (by decide) (.inl (by decide)) (by decide) (by decide)) (of_decide_eq_true rfl)

/-- A weak `w` naming a foreign `f`, against a strong `w` in another
unit: resolution drops the only reference to `f`, so the environment's
`f` would have no block (a foreign `int (*p)(void) = f;` none to point
to): refused. -/
theorem foreign_kept_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ fd "f" .external .none none with type := mainTy },
        { fd "w" .external .external (some { mainRet0 with body := .expr (ex (.var (.global "f"))) }) with
          type := mainTy, attrs := weakA }],
      unitOf #[] #[{ fDef 2 false with name := "w", symbol := "w" }]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.extKept "f" (by decide) (.inr (by decide)) (by decide) (by decide)) (of_decide_eq_true rfl)

/-- `int h(int);` in one unit, and in another a weak, unreferenced
alias `int h(void)` that the environment overrides: the alias puts `h`
in no unit's symbols (it has no body), yet the declarations must be
compatible (6.2.7p2): refused. -/
def hDeclInt : FunctionDecl := { fd "h" .external .none none with type := .mk intTy [intTy] false true }

def hAliasW : FunctionDecl := { hAlias with attrs := { aliasOf := some "g", weak := true } }

def LAliasGone : Linked := LOf [unitOf #[] #[hAliasW, gFun], unitOf #[] #[hDeclInt]]

theorem alias_gone_decls_refused : ¬ ∃ ch, LAliasGone.ResolveOK (overEnv "h") ch := by
  rintro ⟨ch, h⟩
  have hd : LAliasGone.funDecls ⟨none, "h"⟩ = [(0, hAliasW), (1, hDeclInt)] := rfl
  have := (h.goneDecls "h" (.inr (by decide)) (of_decide_eq_true rfl)).2 (0, hAliasW) (by rw [hd]; simp)
    (1, hDeclInt) (by rw [hd]; simp)
  obtain ⟨R, -, -, h⟩ := this
  change tyCompatIn R _ (.function mainTy) (.function (.mk intTy [intTy] false true)) = true at h
  simp [tyCompatIn, funCompatIn, paramsCompatIn, mainTy, intTy] at h

/-- A weak alias `h` of `g` that the environment overrides, and that no
unit names: refused (the environment's `h` would have no block). -/
theorem env_alias_kept_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[hAliasW, gFun]]).ResolveOK (overEnv "h") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.extKept "h" (.inr (by decide)) (.inl (by decide)) (by decide) (by decide)) (of_decide_eq_true rfl)

/-- A `static inline` helper whose assembler name is `main`, beside the
external `main` of another unit: not the startup symbol, so the closed
start is not refused for it. -/
def mainHelper : FunctionDecl :=
  { fd "f" .internal .external (some mainRet0) with symbol := "main", type := mainTy, isInline := true }

theorem static_main_helper_allowed :
    (LOf [unitOf #[] #[mainHelper], unitOf #[] #[mainFd mainRet0]]).noInlineMain = true := by
  decide

/-! ### Inline-only definitions -/

def fnTy : QualType := .mk (.function mainTy) {} none
def fnPtrTy : QualType := .mk (.pointer fnTy) {} none

/-- `sq()`, a direct call. -/
def callSq : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "sq")) fnTy .lvalue default) false false []) fnPtrTy .rvalue
    default) #[] mainTy false)

/-- `inline int sq(void) { return 3; }` -/
def sqInl (body : Stmt := .ret (some (ex (.intConst 3)))) : FunctionDecl :=
  { fd "sq" .external .inlineOnly (some { mainRet0 with body }) with type := mainTy, isInline := true }

def LInl (sq : FunctionDecl := sqInl) (gs : Array GlobalVar := #[]) : Linked :=
  LOf [unitOf gs #[sq, mainFd { mainRet0 with body := .expr callSq }]]

/-- **A call that chooses the inline definition calls its internal copy**:
`sq()` calls `sq@inline`, a definition with internal linkage, and the
unit no longer defines `sq`. -/
theorem inline_copy_called :
    let L' := (LInl).resolveWith LinkEnv.plain allInl
    refsOf ((L'.funDefIn 0 "main").map (·.2.body)) = ["sq@inline"] ∧ (L'.funDefIn 0 "sq@inline").isSome = true ∧
      L'.resolve 0 "sq@inline" = L'.blockOf ⟨some 0, "sq@inline"⟩ ∧ L'.funDefs ⟨none, "sq"⟩ = [] := by
  decide

/-- **A call that does not calls the external definition**, which no
unit has here (the environment's). -/
theorem inline_external_called :
    let L' := (LInl).resolveWith LinkEnv.plain noInl
    refsOf ((L'.funDefIn 0 "main").map (·.2.body)) = ["sq"] ∧ L'.funDefs ⟨none, "sq"⟩ = [] ∧
      ⟨none, "sq"⟩ ∈ L'.syms := by
  decide

/-- `return __builtin_va_arg_pack_len();`. -/
def packBody : Stmt := .ret (some (ex (.builtin .vaArgPackLen #[] "" false)))

/-- `int (int, ...)`. -/
def varTy : FunType := .mk intTy [intTy] true true

/-- A variadic inline-only `sq(int n, ...)`, using `__builtin_va_arg_pack_len()` or not. -/
def sqVar (pack : Bool) : FunctionDecl :=
  let b : FunctionBody :=
    { params := #[param "n"], locals := #[], body := if pack then packBody else .ret (some (ex (.intConst 3))) }
  { sqInl with type := varTy, body := some b }

/-- C17 6.7.4p3: an inline definition referring to an identifier with
internal linkage is refused. -/
theorem inline_static_ref_refused :
    ¬ ∃ ch, (LInl (sqInl (.expr (ex (.var (.global "s"))))) #[gv "s" .internal .tentative]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := h.inlineRefs _ List.mem_cons_self (sqInl (.expr (ex (.var (.global "s"))))) List.mem_cons_self rfl
  exact absurd ((this _ rfl).1 "s" (by decide)).1 (by decide)

/-- C17 6.7.4p3: an inline definition defining a modifiable static
object (`static int k;` in its body, lifted as `k.0` with no linkage) is
refused; a `const` one is not. -/
theorem inline_static_modifiable_refused :
    (¬ ∃ ch, (LInl (sqInl (.expr (ex (.var (.global "k.0"))))) #[gv "k.0" .none .definition]).ResolveOK
      LinkEnv.plain ch) ∧
    InlineRefsOK (unitOf #[{ gv "k.0" .none .definition with type := constInt }] #[]) "sq"
      { mainRet0 with body := .expr (ex (.var (.global "k.0"))) } := by
  refine ⟨?_, fun s hs => ?_, fun g hg ho => ?_⟩
  · rintro ⟨ch, h⟩
    obtain ⟨g, hg, hgs, hc⟩ :=
      ((h.inlineRefs _ List.mem_cons_self (sqInl (.expr (ex (.var (.global "k.0"))))) List.mem_cons_self rfl _
        rfl).1 "k.0" (by decide)).2 (by decide)
    have hg' : g = gv "k.0" .none .definition := by simpa [LInl, LOf, unitOf] using hg
    subst hg'; exact absurd hc (by decide)
  · have : s = "k.0" := by simpa [stmtRefs, exprRefs, nodeRefs, ex] using hs
    subst this
    exact ⟨by decide, fun _ => ⟨_, List.mem_cons_self, rfl, rfl⟩⟩
  · have hg' : g = { gv "k.0" .none .definition with type := constInt } := by simpa [unitOf] using hg
    subst hg'; exact absurd ho (by decide)

def kLoc : DeclLoc := { loc := default, scope := .block, status := .tentative, storage := .static }
def posAt (o : Nat) : SrcPos := { file := "t.c", line := 1, col := o + 1, offset := o }
def sqAt : FunctionDecl := { sqInl with loc := posAt 11 }
def kStatic : GlobalVar := { gv "k.0" .none .tentative with loc := posAt 35, declLocs := #[kLoc] }

/-- **A block-scope `static` of an inline-only definition nothing refers
to is not emitted** (`bodyDead`, `deadStatic`): GCC 11.5 at `-O0` emits
neither the body nor `k` (so a `section` on `k` meets no other object of
its section, `frontend_uncalled_inline_static_dead`). Once a call refers
to the definition, `k` counts. -/
theorem uncalled_inline_static_dead :
    deadStatic (unitOf #[kStatic] #[sqAt]) kStatic = true ∧
      deadStatic (unitOf #[kStatic] #[sqAt, mainFd { mainRet0 with body := .expr callSq }]) kStatic = false := by
  decide

/-- C17 6.7.4p3 also forbids an unused modifiable static: `inline int
sq(void) { static int k; return 3; }` (the lifted `k.0` is inside `sq`'s
body by position) is refused, though the body never refers to it. -/
theorem inline_unused_static_refused :
    ¬ ∃ ch, (LInl sqAt #[kStatic]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := (h.inlineRefs _ List.mem_cons_self _ List.mem_cons_self rfl _ rfl).2 _ List.mem_cons_self (by decide)
  exact absurd this.1 (by decide)

/-- C17 6.7.4p3: a `const` block-scope static of an inline definition
whose initialiser refers to an internal identifier (`static int s;
inline int *const *sq(void) { static int *const k = &s; ... }`) is
refused, used or not. -/
theorem inline_owned_init_refused :
    ¬ ∃ ch, (LInl sqAt #[gv "s" .internal .tentative,
      { kStatic with type := constInt, init := some { typed := .scalar addrW, flat := #[.addr "s" 0] } }]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := (h.inlineRefs _ List.mem_cons_self _ List.mem_cons_self rfl _ rfl).2 _
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)
  exact absurd ((this.2 _ rfl).1 "s" 0 List.mem_cons_self) (by decide)

/-- The same when only the typed initialiser refers to `s` (`static const
_Bool k = (_Bool)&s;`, whose flat form is a constant). -/
theorem inline_owned_typed_refused :
    ¬ ∃ ch, (LInl sqAt #[gv "s" .internal .tentative,
      { kStatic with type := constInt, init := some { typed := .scalar (ex (.var (.global "s"))), flat := #[.int 4 1] } }]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := (h.inlineRefs _ List.mem_cons_self _ List.mem_cons_self rfl _ rfl).2 _
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)
  exact absurd ((this.2 _ rfl).2 _ List.mem_cons_self "s" List.mem_cons_self) (by decide)

/-- An old-style inline-only definition is refused: without a prototype,
and with a K&R body under a prototype (`inline int sq(int); inline int
sq(x) int x; { ... }`). -/
theorem inline_knr_refused :
    (¬ ∃ ch, (LInl { sqInl with type := .mk intTy [] false false }).ResolveOK LinkEnv.plain ch) ∧
    ¬ ∃ ch, (LInl { sqInl with body := some { mainRet0 with body := .ret (some (ex (.intConst 3))), knr := true } }).ResolveOK
      LinkEnv.plain ch := by
  refine ⟨fun ⟨ch, h⟩ => ?_, fun ⟨ch, h⟩ => ?_⟩
  · exact absurd (h.inlineProto _ List.mem_cons_self _ List.mem_cons_self rfl).1 (by decide)
  · exact absurd ((h.inlineProto _ List.mem_cons_self _ List.mem_cons_self rfl).2 _ rfl) (by decide)

/-- An inline-only function that is called needs an external definition
(C17 6.9p5), even if every call could use the copy: with none in the
units or the environment, the units are refused. -/
theorem inline_no_external_refused : ¬ ∃ ch, (LInl).ResolveOK (undefEnv "sq") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.weakRefs 0 _ rfl "sq" (by decide) (by decide) (by decide)) (by decide)

/-- An `inline` `main` (C17 6.7.4p4) has no closed start, inline-only
(`inline int main(void)`) or an external definition (`EXT inline int
main(void)`). -/
theorem inline_main_refused (c : Linked × CState) :
    (¬ closedInitA LinkEnv.plain (LOf [unitOf #[] #[{ sqInl with name := "main", symbol := "main" }]]) c) ∧
    ¬ closedInitA LinkEnv.plain
      (LOf [unitOf #[] #[{ sqInl with name := "main", symbol := "main", definition := .external }]]) c :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.2.1 (by decide)⟩

/-- A function `entry` whose assembler name is `main`: the frontend keeps
only it, dropping a `_Noreturn int main(void);` declaration's specifier,
so the closed start refuses it. -/
theorem main_asm_refused (c : Linked × CState) :
    ¬ closedInitA LinkEnv.plain (LOf [unitOf #[] #[{ mainFd mainRet0 with name := "entry" }]]) c :=
  fun h => absurd h.2.1 (by decide)

/-- `static inline int main(void)` in one unit, beside another unit's
external `main`: 6.7.4p4 is about the identifier `main`, whatever its
linkage, so the closed start refuses it. -/
def staticInlineMain : FunctionDecl :=
  { sqInl with name := "main", symbol := "main", linkage := .internal, definition := .internal }

theorem static_inline_main_refused (c : Linked × CState) :
    ¬ closedInitA LinkEnv.plain (LOf [unitOf #[] #[staticInlineMain], unitOf #[] #[mainFd mainRet0]]) c :=
  fun h => absurd h.2.1 (by decide)

/-- So does a `_Noreturn` `main` (C17 6.7.4p4). -/
theorem noreturn_main_refused (c : Linked × CState) :
    ¬ closedInitA LinkEnv.plain (LOf [unitOf #[] #[{ mainFd mainRet0 with noreturn := true }]]) c :=
  fun h => absurd h.2.1 (by decide)

/-- `int sq(void) { return 4; }`, the external definition, in another unit. -/
def sqExt : FunctionDecl :=
  { fd "sq" .external .external (some { mainRet0 with body := .ret (some (ex (.intConst 4))) }) with type := mainTy }

def mainSq : FunctionDecl := mainFd { mainRet0 with body := .ret (some callSq) }

def U0 : Program := unitOf #[] #[sqInl, mainSq]
def U1 : Program := unitOf #[] #[sqExt]

/-- `static const int k = ...;` in a body, lifted as `k.0` with no linkage. -/
def kConst : GlobalVar := { gv "k.0" .none .definition with type := constInt }

/-- Two units each with a `static const` object `k` in their `sq`:
unit 0's inline-only `sq` (and `main` calling it), unit 1's external
`sq`. -/
def LStatics : Linked :=
  LOf [unitOf #[kConst] #[sqInl (.expr (ex (.var (.global "k.0")))), mainSq],
    unitOf #[kConst] #[{ sqExt with body := some { mainRet0 with body := .expr (ex (.var (.global "k.0"))) } }]]

/-- **The inline copy and the external definition keep their own
statics** (6.7.4p7: an inline definition is an alternative to the
external one, with its own objects): the copy `sq@inline` refers to
unit 0's `k.0` and the external `sq` to unit 1's, two symbols with one
definition each, so two blocks at startup. -/
theorem inline_statics_distinct :
    refsOf (((LStatics.resolveWith LinkEnv.plain allInl).funDefIn 0 "main").map (·.2.body)) = ["sq@inline"] ∧
      refsOf (((LStatics.resolveWith LinkEnv.plain allInl).funDefIn 0 "sq@inline").map (·.2.body)) = ["k.0"] ∧
      refsOf (((LStatics.resolveWith LinkEnv.plain allInl).funDefIn 1 "sq").map (·.2.body)) = ["k.0"] ∧
      ((LStatics.resolveWith LinkEnv.plain allInl).objDefs (symOf 0 "k.0" .none)).map (·.1) = [0] ∧
      ((LStatics.resolveWith LinkEnv.plain allInl).objDefs (symOf 1 "k.0" .none)).map (·.1) = [1] ∧
      symOf 0 "k.0" .none ≠ symOf 1 "k.0" .none := by
  decide

/-- `sq(1, 2)`, a direct call of `int sq(int, ...)`. -/
def callSqVar : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "sq")) (.mk (.function varTy) {} none) .lvalue default)
    false false []) (.mk (.pointer (.mk (.function varTy) {} none)) {} none) .rvalue default)
    #[ex (.intConst 1), ex (.intConst 2)] varTy false)

/-- `int sq(int n, ...) { return 4; }` -/
def sqExtVar : FunctionDecl :=
  let b : FunctionBody := { params := #[param "n"], locals := #[], body := .ret (some (ex (.intConst 4))) }
  { sqExt with type := varTy, body := some b }

/-- `int main(void) { return sq(1, 2); }`. -/
def mainCallVar : FunctionDecl := mainFd { mainRet0 with body := .ret (some callSqVar) }

/-- A unit with a variadic inline-only `sq(int, ...)` (without the pack
builtins) and `main` calling `sq(1, 2)`, and a unit with the external
definition `int sq(int, ...)`. -/
def LVar : Linked :=
  LOf [unitOf #[] #[sqVar false, mainCallVar], unitOf #[] #[sqExtVar]]

/-- **An inline-only definition using `__builtin_va_arg_pack_len()` is
never called**: every call is the external definition's. A variadic one
without it is called as any other (6.7.4p7 makes no exception): in
`LVar` the choice of the copy calls `sq@inline`, which returns 3 where
the other unit's `sq` returns 4, and the copy is variadic, as the
call `sq(1, 2)` is, with the one named parameter `n` (so `1` binds to
`n` and `2` is the variadic argument, `CallStep.internalVa`). -/
theorem inline_variadic_never :
    refsOf ((((LInl (sqVar true)).resolveWith LinkEnv.plain allInl).funDefIn 0 "main").map (·.2.body)) = ["sq"] ∧
      refsOf (((LVar.resolveWith LinkEnv.plain allInl).funDefIn 0 "main").map (·.2.body)) = ["sq@inline"] ∧
      refsOf (((LVar.resolveWith LinkEnv.plain noInl).funDefIn 0 "main").map (·.2.body)) = ["sq"] ∧
      ((LVar.resolveWith LinkEnv.plain allInl).funDefIn 0 "sq@inline").map (·.1.type.variadic) = some true ∧
      ((LVar.resolveWith LinkEnv.plain allInl).funDefIn 0 "sq@inline").map (·.2.params.size) = some 1 ∧
      ((LVar.resolveWith LinkEnv.plain noInl).funDefIn 1 "sq").map (·.2.params.size) = some 1 := by
  decide
def LMix : Linked := LOf [U0, U1]

theorem mix_unit {P : Program} (h : P ∈ LMix.units) : P = U0 ∨ P = U1 := by
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · exact .inr (List.mem_singleton.1 h)

theorem mix_unit' {u : Nat} {P : Program} (h : LMix.units[u]? = some P) : P = U0 ∨ P = U1 :=
  mix_unit (List.mem_of_getElem? h)

theorem mix_glob {P : Program} {g : GlobalVar} (hP : P = U0 ∨ P = U1) (h : g ∈ P.globals.toList) : False := by
  rcases hP with rfl | rfl <;> exact List.not_mem_nil h

theorem mix_fun {P : Program} {f : FunctionDecl} (hP : P = U0 ∨ P = U1) (h : f ∈ P.functions.toList) :
    f = sqInl ∨ f = mainSq ∨ f = sqExt := by
  rcases hP with rfl | rfl
  · rcases List.mem_cons.1 h with h | h
    · exact .inl h
    · exact .inr (.inl (List.mem_singleton.1 h))
  · exact .inr (.inr (List.mem_singleton.1 h))

/-- The two units meet the requirements for every choice with these
copies. -/
theorem mix_ok (ch : LinkChoice) (hch : ch = allInl ∨ ch = noInl) : LMix.ResolveOK LinkEnv.plain ch := by
  have hc : ch.copy = fun _ f => f ++ "@inline" := by rcases hch with rfl | rfl <;> rfl
  refine ⟨fun _ h => Bool.false_ne_true h.1, fun P hP g hg _ => (mix_glob (mix_unit hP) hg).elim,
    fun P hP g hg => (mix_glob (mix_unit hP) hg).elim, ?_, ?_, ?_, ?_, fun u P hP g hg => (mix_glob (mix_unit' hP) hg).elim,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro P hP f hf _ n hn; rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl <;> cases hn
  · intro u P hP
    refine ⟨fun g hg => (mix_glob (mix_unit' hP) hg).elim, fun f hf _ _ => ?_⟩
    rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | rfl
  · intro P hP; rcases mix_unit hP with rfl | rfl <;> decide
  · intro P hP; rcases mix_unit hP with rfl | rfl <;> decide
  · intro u P hP f hf t ht; rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> cases ht
  · intro P hP
    exact ⟨fun g hg => (mix_glob (mix_unit hP) hg).elim, fun f hf t ht => (by
      rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl <;> cases ht)⟩
  · intro u P hP f hf t ht; rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> cases ht
  · intro s hs; cases hs
  · intro u P hP s _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro P hP; rcases mix_unit hP with rfl | rfl <;> decide
  · first | (intro h; exact absurd h (by decide)) | trivial
  · intro u P hP; rcases mix_unit' hP with rfl | rfl <;> exact visOK_of (by decide) (by decide)
  · intro P hP g hg _ _ _; exact (mix_glob (mix_unit hP) hg).elim
  · intro P hP
    exact ⟨fun g hg => (mix_glob (mix_unit hP) hg).elim, fun f hf t ht => by
      rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl <;> cases ht⟩
  · intro P hP g hg; exact (mix_glob (mix_unit hP) hg).elim
  · intro u P _ g _ _ i _ e _ hn; simp [Linked.refMap, Linked.nullSym, LinkEnv.plain] at hn
  · intro Q hQ n hn; rcases mix_unit hQ with rfl | rfl <;> revert n <;> decide
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LMix.resolveWith LinkEnv.plain ch).units, typedRefs Q = [] := by
      rcases hch with rfl | rfl <;> decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have : ∀ x ∈ LMix.syms, x ∈ (LMix.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LMix) (by decide) s] at h1; cases h1
  · have : ∀ x ∈ LMix.syms, x ∈ (LMix.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LMix) (by decide) s] at h1; cases h1
  · intro u P hP
    exact ⟨fun g hg => (mix_glob (mix_unit' hP) hg).elim, fun f hf _ hw => by
      rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> exact absurd hw (by decide)⟩
  · have : ∀ x ∈ LMix.syms, x ∈ (LMix.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 _ _; exact this _ h1
  · have : ∀ x ∈ LMix.syms, x ∈ (LMix.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 _ _ _; rcases h1 with h1 | h1
    · exact this _ h1
    · first | (rw [funAliasDef_false (L := LMix) (by decide) s] at h1; cases h1) | exact h1.elim
  · intro P hP f hf hi; rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl <;>
      first
        | (exact fun Q hQ g hg _ => (by rcases mix_fun (mix_unit hQ) hg with rfl | rfl | rfl <;> rfl))
        | cases hi
  · intro u P hP f hf hi _ _
    rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> first | exact ⟨by decide, rfl⟩ | cases hi | trivial
  · intro u P hP f hf _ _; rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> first | rfl | trivial
  · intro u P hP f hf _ hdr
    rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> simp [Linked.dropped, sqInl, mainSq, sqExt, mainFd, fd] at hdr
  · intro P hP f hf hi; rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl <;> first | rfl | cases hi
  · intro P hP f hf hi; rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl <;> first | rfl | cases hi
  · intro P hP f hf hi b hb
    rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl
    · cases hb; rcases mix_unit hP with rfl | rfl
      · exact ⟨fun s hs => (List.not_mem_nil hs).elim, fun g hg _ => (mix_glob (.inl rfl) hg).elim⟩
      · exact ⟨fun s hs => (List.not_mem_nil hs).elim, fun g hg _ => (mix_glob (.inr rfl) hg).elim⟩
    all_goals cases hi
  · intro P hP f hf hi; rcases mix_fun (mix_unit hP) hf with rfl | rfl | rfl
    · exact ⟨rfl, fun b hb => by cases hb; rfl⟩
    all_goals cases hi
  · intro u P hP f hf hi Q hQ; rw [hc]; rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl
    · rcases mix_unit hQ with rfl | rfl <;> dsimp only <;> decide
    all_goals cases hi
  · intro u P hP f hf f' hf' hi hi' _
    rcases mix_fun (mix_unit' hP) hf with rfl | rfl | rfl <;> (try cases hi) <;>
      rcases mix_fun (mix_unit' hP) hf' with rfl | rfl | rfl <;> first | rfl | cases hi'
  · intro _ P hP; rcases mix_unit hP with rfl | rfl <;> decide
  · intro _ P hP; rcases mix_unit hP with rfl | rfl <;> decide
  · unfold Linked.LdEnvOK; intros; rfl
  · intro _ P hP; rcases mix_unit hP with rfl | rfl <;> decide
  · intro u P hP g hg; exact (mix_glob (mix_unit' hP) hg).elim
  · exact deadInit_of (by decide)

theorem var_unit {P : Program} (h : P ∈ LVar.units) :
    P = unitOf #[] #[sqVar false, mainCallVar] ∨ P = unitOf #[] #[sqExtVar] := by
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · exact .inr (List.mem_singleton.1 h)

theorem var_unit' {u : Nat} {P : Program} (h : LVar.units[u]? = some P) :
    P = unitOf #[] #[sqVar false, mainCallVar] ∨ P = unitOf #[] #[sqExtVar] :=
  var_unit (List.mem_of_getElem? h)

theorem var_glob {P : Program} {g : GlobalVar}
    (hP : P = unitOf #[] #[sqVar false, mainCallVar] ∨ P = unitOf #[] #[sqExtVar]) (h : g ∈ P.globals.toList) :
    False := by
  rcases hP with rfl | rfl <;> exact List.not_mem_nil h

theorem var_fun {P : Program} {f : FunctionDecl}
    (hP : P = unitOf #[] #[sqVar false, mainCallVar] ∨ P = unitOf #[] #[sqExtVar]) (h : f ∈ P.functions.toList) :
    f = sqVar false ∨ f = mainCallVar ∨ f = sqExtVar := by
  rcases hP with rfl | rfl
  · rcases List.mem_cons.1 h with h | h
    · exact .inl h
    · exact .inr (.inl (List.mem_singleton.1 h))
  · exact .inr (.inr (List.mem_singleton.1 h))

/-- `LVar` meets the requirements for both choices. -/
theorem var_ok (ch : LinkChoice) (hch : ch = allInl ∨ ch = noInl) : LVar.ResolveOK LinkEnv.plain ch := by
  have hc : ch.copy = fun _ f => f ++ "@inline" := by rcases hch with rfl | rfl <;> rfl
  refine ⟨fun _ h => Bool.false_ne_true h.1, fun P hP g hg _ => (var_glob (var_unit hP) hg).elim,
    fun P hP g hg => (var_glob (var_unit hP) hg).elim, ?_, ?_, ?_, ?_, fun u P hP g hg => (var_glob (var_unit' hP) hg).elim,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro P hP f hf _ n hn; rcases var_fun (var_unit hP) hf with rfl | rfl | rfl <;> cases hn
  · intro u P hP
    refine ⟨fun g hg => (var_glob (var_unit' hP) hg).elim, fun f hf _ _ => ?_⟩
    rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | rfl
  · intro P hP; rcases var_unit hP with rfl | rfl <;> decide
  · intro P hP; rcases var_unit hP with rfl | rfl <;> decide
  · intro u P hP f hf t ht; rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> cases ht
  · intro P hP
    exact ⟨fun g hg => (var_glob (var_unit hP) hg).elim, fun f hf t ht => (by
      rcases var_fun (var_unit hP) hf with rfl | rfl | rfl <;> cases ht)⟩
  · intro u P hP f hf t ht; rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> cases ht
  · intro s hs; cases hs
  · intro u P hP s _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro P hP; rcases var_unit hP with rfl | rfl <;> decide
  · first | (intro h; exact absurd h (by decide)) | trivial
  · intro u P hP; rcases var_unit' hP with rfl | rfl <;> exact visOK_of (by decide) (by decide)
  · intro P hP g hg _ _ _; exact (var_glob (var_unit hP) hg).elim
  · intro P hP
    exact ⟨fun g hg => (var_glob (var_unit hP) hg).elim, fun f hf t ht => by
      rcases var_fun (var_unit hP) hf with rfl | rfl | rfl <;> cases ht⟩
  · intro P hP g hg; exact (var_glob (var_unit hP) hg).elim
  · intro u P _ g _ _ i _ e _ hn; simp [Linked.refMap, Linked.nullSym, LinkEnv.plain] at hn
  · intro Q hQ n hn; rcases var_unit hQ with rfl | rfl <;> revert n <;> decide
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LVar.resolveWith LinkEnv.plain ch).units, typedRefs Q = [] := by
      rcases hch with rfl | rfl <;> decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have : ∀ x ∈ LVar.syms, x ∈ (LVar.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LVar) (by decide) s] at h1; cases h1
  · have : ∀ x ∈ LVar.syms, x ∈ (LVar.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LVar) (by decide) s] at h1; cases h1
  · intro u P hP
    exact ⟨fun g hg => (var_glob (var_unit' hP) hg).elim, fun f hf _ hw => by
      rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> exact absurd hw (by decide)⟩
  · have : ∀ x ∈ LVar.syms, x ∈ (LVar.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 _ _; exact this _ h1
  · have : ∀ x ∈ LVar.syms, x ∈ (LVar.resolveWith LinkEnv.plain ch).syms := by
      rcases hch with rfl | rfl <;> decide
    intro s h1 _ _ _; rcases h1 with h1 | h1
    · exact this _ h1
    · first | (rw [funAliasDef_false (L := LVar) (by decide) s] at h1; cases h1) | exact h1.elim
  · intro P hP f hf hi; rcases var_fun (var_unit hP) hf with rfl | rfl | rfl <;>
      first
        | (exact fun Q hQ g hg _ => (by rcases var_fun (var_unit hQ) hg with rfl | rfl | rfl <;> rfl))
        | cases hi
  · intro u P hP f hf hi _ _
    rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> first | exact ⟨by decide, rfl⟩ | cases hi | trivial
  · intro u P hP f hf _ _; rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> first | rfl | trivial
  · intro u P hP f hf _ hdr
    rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> simp [Linked.dropped, sqVar, sqInl, mainCallVar, sqExtVar, sqExt, mainFd, fd] at hdr
  · intro P hP f hf hi; rcases var_fun (var_unit hP) hf with rfl | rfl | rfl <;> first | rfl | cases hi
  · intro P hP f hf hi; rcases var_fun (var_unit hP) hf with rfl | rfl | rfl <;> first | rfl | cases hi
  · intro P hP f hf hi b hb
    rcases var_fun (var_unit hP) hf with rfl | rfl | rfl
    · cases hb; rcases var_unit hP with rfl | rfl
      · exact ⟨fun s hs => (List.not_mem_nil hs).elim, fun g hg _ => (var_glob (.inl rfl) hg).elim⟩
      · exact ⟨fun s hs => (List.not_mem_nil hs).elim, fun g hg _ => (var_glob (.inr rfl) hg).elim⟩
    all_goals cases hi
  · intro P hP f hf hi; rcases var_fun (var_unit hP) hf with rfl | rfl | rfl
    · exact ⟨rfl, fun b hb => by cases hb; rfl⟩
    all_goals cases hi
  · intro u P hP f hf hi Q hQ; rw [hc]; rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl
    · rcases var_unit hQ with rfl | rfl <;> dsimp only <;> decide
    all_goals cases hi
  · intro u P hP f hf f' hf' hi hi' _
    rcases var_fun (var_unit' hP) hf with rfl | rfl | rfl <;> (try cases hi) <;>
      rcases var_fun (var_unit' hP) hf' with rfl | rfl | rfl <;> first | rfl | cases hi'
  · intro _ P hP; rcases var_unit hP with rfl | rfl <;> decide
  · intro _ P hP; rcases var_unit hP with rfl | rfl <;> decide
  · unfold Linked.LdEnvOK; intros; rfl
  · intro _ P hP; rcases var_unit hP with rfl | rfl <;> decide
  · intro u P hP g hg; exact (var_glob (var_unit' hP) hg).elim
  · exact deadInit_of (by decide)

/-- **Both resolutions of `LVar` are resolutions of the units**
(`Linked.Resolves`): the variadic inline-only `sq` without the pack is
admitted (6.7.4p7 makes no exception for variadic definitions), whether
`main`'s call uses the copy or the external definition. -/
theorem var_resolves :
    LVar.Resolves LinkEnv.plain (LVar.resolveWith LinkEnv.plain allInl) ∧
      LVar.Resolves LinkEnv.plain (LVar.resolveWith LinkEnv.plain noInl) :=
  ⟨⟨_, var_ok _ (.inl rfl), rfl⟩, ⟨_, var_ok _ (.inr rfl), rfl⟩⟩

/-- An inline-only function whose external definition is the
environment's, declared (unused) in another unit: the choice of the copy
at every call leaves `sq` no symbol of the link, so the environment's
`sq` would have no block, and `Linked.WF` would not compare the other
unit's declaration with it: that choice is refused (`extKept`). -/
theorem inline_env_decl_refused :
    ¬ (LOf [U0, unitOf #[] #[{ fd "sq" .external .none none with type := mainTy }]]).ResolveOK
      LinkEnv.plain allInl := by
  intro h
  exact absurd (h.extKept "sq" (.inl (by decide)) (.inr (by decide)) (by decide) (by decide)) (by decide)

/-- The same when the units' only external definition is a weak one that
the environment overrides. -/
theorem inline_env_weak_refused :
    ¬ (LOf [U0, unitOf #[] #[{ sqExt with attrs := weakA }]]).ResolveOK (overEnv "sq") allInl := by
  intro h
  exact absurd (h.extKept "sq" (.inl (by decide)) (.inl (by decide)) (by decide) (by decide)) (by decide)

/-- `inline _Noreturn int sq(void)` is refused: a call of its copy that
returned would resume the caller (6.7.4p8 makes it undefined). -/
theorem inline_noreturn_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ sqInl with noreturn := true }, mainSq], U1]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.inlineNoreturn _ List.mem_cons_self _ List.mem_cons_self rfl _ List.mem_cons_self _
    List.mem_cons_self (of_decide_eq_true rfl)) (by decide)

/-- An unused inline-only `sq` with no external definition anywhere
(6.9p5 asks for none) does not fall under `extKept`: `sq` has no
external definition and no reference. -/
theorem inline_unused_not_kept :
    (LOf [unitOf #[] #[sqInl]]).anyDef "sq" = false ∧ ∀ Q ∈ (LOf [unitOf #[] #[sqInl]]).units, "sq" ∉ usedSyms Q := by
  decide

/-- A weak `f` that the environment overrides, with a call of it that
survives (`g` returns `f()`): `f` stays a symbol, and no unit defines
it, so it is the environment's. -/
def LEnvF : Linked := LOf [unitOf #[] #[fDef 1 true,
  { fd "g" .external .external (some { mainRet0 with body := .ret (some (ex (.var (.global "f")))) }) with type := mainTy }]]

theorem weak_env_override_kept :
    ⟨none, "f"⟩ ∈ (LEnvF.resolveWith (overEnv "f") noInl).syms ∧
      defUnits (overEnv "f") noInl LEnvF ⟨none, "f"⟩ = [] := by
  decide

/-- An inline-only definition with an assembler name
(`inline int sq(void) __asm__("sq2")`) is refused. -/
theorem inline_asm_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ sqInl with symbol := "sq2" }, mainSq]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.inlineAsm _ List.mem_cons_self _ List.mem_cons_self rfl) (by decide)

/-- Both resolutions of `LMix` link (`Linked.WF`). -/
theorem mix_links (ch : LinkChoice) (hch : ch = allInl ∨ ch = noInl) : (LMix.resolveWith LinkEnv.plain ch).WF := by
  have ho : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms, (LMix.resolveWith LinkEnv.plain ch).objDecls s = [] := by
    have : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms,
        ((LMix.resolveWith LinkEnv.plain ch).objDecls s).isEmpty = true := by
      rcases hch with rfl | rfl <;> decide
    exact fun s hs => List.isEmpty_iff.1 (this s hs)
  have hod : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms, (LMix.resolveWith LinkEnv.plain ch).objDefs s = [] := by
    intro s hs; simp only [Linked.objDefs, ho s hs, List.filter_nil, keepFirstCommon_nil]
  refine ⟨?_, ?_, fun s hs => .inl (ho s hs), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rcases hch with rfl | rfl <;> decide, fun _ _ _ _ => by unfold Linked.resolveWith; split <;> rfl⟩
  · rcases hch with rfl | rfl <;> decide
  · rcases hch with rfl | rfl <;> decide
  · intro s hs d hd; rw [ho s hs] at hd; cases hd
  · have : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms, ∀ d ∈ (LMix.resolveWith LinkEnv.plain ch).funDecls s,
        ∀ d' ∈ (LMix.resolveWith LinkEnv.plain ch).funDecls s,
        tyCompatIn (fun _ _ => false) ((LMix.resolveWith LinkEnv.plain ch).enumRel d.1 d'.1) (.function d.2.type)
          (.function d'.2.type) = true := by
      rcases hch with rfl | rfl <;> decide
    exact fun s hs d hd d' hd' => Linked.compatTy_none (this s hs d hd d' hd')
  · have : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms, ∀ d ∈ (LMix.resolveWith LinkEnv.plain ch).funDefs s,
        (d.2.2.knr = false ∧ d.2.1.type.prototyped = true) := by
      rcases hch with rfl | rfl <;> decide
    intro s hs d hd h; have := this s hs d hd; rcases h with h | h <;> simp [h] at this
  · rcases hch with rfl | rfl <;> decide
  all_goals first
    | (intro s hs d hd; rw [ho s hs] at hd; cases hd)
    | (intro s hs d hd; rw [hod s hs] at hd; cases hd)
    | (rcases hch with rfl | rfl <;> decide)
    | (apply tlsNoRef_of; rcases hch with rfl | rfl <;> decide)

/-- Both resolutions of `LVar` link (`Linked.WF`): the variadic copy and
the external `int sq(int, ...)` are compatible with every declaration.
Running the call `sq(1, 2)` through the copy (`CallStep.internalVa`) is
for the executable stepper. -/
theorem var_links (ch : LinkChoice) (hch : ch = allInl ∨ ch = noInl) : (LVar.resolveWith LinkEnv.plain ch).WF := by
  have ho : ∀ s ∈ (LVar.resolveWith LinkEnv.plain ch).syms, (LVar.resolveWith LinkEnv.plain ch).objDecls s = [] := by
    have : ∀ s ∈ (LVar.resolveWith LinkEnv.plain ch).syms,
        ((LVar.resolveWith LinkEnv.plain ch).objDecls s).isEmpty = true := by
      rcases hch with rfl | rfl <;> decide
    exact fun s hs => List.isEmpty_iff.1 (this s hs)
  have hod : ∀ s ∈ (LVar.resolveWith LinkEnv.plain ch).syms, (LVar.resolveWith LinkEnv.plain ch).objDefs s = [] := by
    intro s hs; simp only [Linked.objDefs, ho s hs, List.filter_nil, keepFirstCommon_nil]
  refine ⟨?_, ?_, fun s hs => .inl (ho s hs), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rcases hch with rfl | rfl <;> decide, fun _ _ _ _ => by unfold Linked.resolveWith; split <;> rfl⟩
  · rcases hch with rfl | rfl <;> decide
  · rcases hch with rfl | rfl <;> decide
  · intro s hs d hd; rw [ho s hs] at hd; cases hd
  · have : ∀ s ∈ (LVar.resolveWith LinkEnv.plain ch).syms, ∀ d ∈ (LVar.resolveWith LinkEnv.plain ch).funDecls s,
        ∀ d' ∈ (LVar.resolveWith LinkEnv.plain ch).funDecls s,
        tyCompatIn (fun _ _ => false) ((LVar.resolveWith LinkEnv.plain ch).enumRel d.1 d'.1) (.function d.2.type)
          (.function d'.2.type) = true := by
      rcases hch with rfl | rfl <;> decide
    exact fun s hs d hd d' hd' => Linked.compatTy_none (this s hs d hd d' hd')
  · have : ∀ s ∈ (LVar.resolveWith LinkEnv.plain ch).syms, ∀ d ∈ (LVar.resolveWith LinkEnv.plain ch).funDefs s,
        (d.2.2.knr = false ∧ d.2.1.type.prototyped = true) := by
      rcases hch with rfl | rfl <;> decide
    intro s hs d hd h; have := this s hs d hd; rcases h with h | h <;> simp [h] at this
  · rcases hch with rfl | rfl <;> decide
  all_goals first
    | (intro s hs d hd; rw [ho s hs] at hd; cases hd)
    | (intro s hs d hd; rw [hod s hs] at hd; cases hd)
    | (rcases hch with rfl | rfl <;> decide)
    | (apply tlsNoRef_of; rcases hch with rfl | rfl <;> decide)

/-- **Each call position's choice is a resolution, and the choices
differ**: with the inline definition `sq` (returning 3) in unit 0 and
the external one (returning 4) in unit 1, both the resolution calling
the copy and the one calling the external definition are resolutions of
the units (`closedInitA` admits each, with `closedInit` of it), and
`main`'s call is of the copy, whose body returns 3, in one and of the
external definition (unit 1's, returning 4) in the other. This is a
statement about the resolutions; `mix_links` shows that both
resolutions link (`Linked.WF`), and `mix_boots` that each starts and
boots in the closed semantics. -/
theorem inline_mixed_resolves :
    LMix.Resolves LinkEnv.plain (LMix.resolveWith LinkEnv.plain allInl) ∧
    LMix.Resolves LinkEnv.plain (LMix.resolveWith LinkEnv.plain noInl) ∧
    refsOf (((LMix.resolveWith LinkEnv.plain allInl).funDefIn 0 "main").map (·.2.body)) = ["sq@inline"] ∧
    refsOf (((LMix.resolveWith LinkEnv.plain noInl).funDefIn 0 "main").map (·.2.body)) = ["sq"] ∧
    ((LMix.resolveWith LinkEnv.plain noInl).funDefs ⟨none, "sq"⟩).map (·.1) = [1] ∧
    ((LMix.resolveWith LinkEnv.plain allInl).funDefIn 0 "sq@inline").map (·.2.body) =
      some (.ret (some (ex (.intConst 3)))) := by
  refine ⟨⟨_, mix_ok _ (.inl rfl), rfl⟩, ⟨_, mix_ok _ (.inr rfl), rfl⟩, by decide, by decide, by decide, ?_⟩
  rfl

/-- `_Bool b = sq;` beside the inline-only `sq` and `main` calling it,
with the external `sq` in another unit: calling the copy leaves `b`'s
reference the unit's only one to `sq`, which `usedSyms` counts (#922),
and it still resolves (unit 1 defines `sq`), so `typedKept` allows that
choice. -/
def boolQT : QualType := .mk (.int .bool) {} none

/-- `(_Bool)sq`: the decay of `sq` converted to `_Bool`. -/
def sqToBool : Ast.Expr :=
  .mk (.conv .toBool (.mk (.conv .functionDecay (.mk (.var (.global "sq")) (.mk (.function mainTy) {} none) .lvalue default)
    false false []) (.mk (.pointer (.mk (.function mainTy) {} none)) {} none) .rvalue default) false false []) boolQT .rvalue default

def bSq : GlobalVar :=
  { gv "b" .external .definition with
    type := boolQT, align := 1, init := some { typed := .scalar sqToBool, flat := #[.int 1 1] } }

def UTypedSq : Program := unitOf #[bSq] #[sqInl, mainSq]

def LTypedSq : Linked := LOf [UTypedSq, U1]

theorem tsq_unit {P : Program} (h : P ∈ LTypedSq.units) : P = UTypedSq ∨ P = U1 := by
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · exact .inr (List.mem_singleton.1 h)

theorem tsq_unit' {u : Nat} {P : Program} (h : LTypedSq.units[u]? = some P) : P = UTypedSq ∨ P = U1 :=
  tsq_unit (List.mem_of_getElem? h)

theorem typed_kept_inline_resolves :
    "sq" ∈ typedRefs UTypedSq ∧
    ((LTypedSq.resolveWith LinkEnv.plain allInl).units[0]?.map fun P => (usedSyms P).contains "sq") = some true ∧
    (LTypedSq.resolveWith LinkEnv.plain allInl).resolve 0 "sq" ≠ none ∧
    LTypedSq.Resolves LinkEnv.plain (LTypedSq.resolveWith LinkEnv.plain allInl) := by
  refine ⟨by decide, by decide, by decide, allInl, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro _ P hP; rcases tsq_unit hP with rfl | rfl <;> decide; done)
    | (intro P hP; rcases tsq_unit hP with rfl | rfl <;> decide; done)
    | (intro u P hP; rcases u with _ | _ | u <;> simp only [LTypedSq, LOf, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hP <;> subst hP <;> decide; done)
    | (intro P hP; rcases tsq_unit hP with rfl | rfl <;> intro g hg <;> simp [UTypedSq, U1, unitOf] at hg <;>
        (try subst hg) <;> decide; done)
    | (intro s h; cases h; done)
    | (intro s ⟨h, _⟩; cases h; done)
    | exact deadInit_of (by decide)
    | skip
  · intro u P hP g hg t ht
    rcases tsq_unit' hP with rfl | rfl <;> simp [UTypedSq, U1, unitOf] at hg
    subst hg; simp [bSq, gv] at ht
  · intro u P hP f hf t ht
    rcases tsq_unit' hP with rfl | rfl <;> simp [UTypedSq, U1, unitOf] at hf
    · rcases hf with rfl | rfl <;> simp [sqInl, mainSq, mainFd, fd] at ht
    · subst hf; simp [sqExt, fd] at ht
  · intro P hP g hg _ i hi s off hs _ hn; simp [Linked.nullSym, LinkEnv.plain] at hn
  · intro u P' hP' s hs hr
    have key : ∀ v < 2, ∀ s ∈ (((LTypedSq.resolveWith LinkEnv.plain allInl).units[v]?).map typedRefs).getD [],
        LTypedSq.resolve v s ≠ none → (LTypedSq.resolveWith LinkEnv.plain allInl).resolve v s ≠ none := by decide
    have hl : (LTypedSq.resolveWith LinkEnv.plain allInl).units.length = 2 := by decide
    have hv : u < 2 := hl ▸ (List.getElem?_eq_some_iff.1 hP').1
    exact key u hv s (by rw [hP']; exact hs) hr
  · have key : ∀ x ∈ LTypedSq.syms, x.unit = none → x ∉ (LTypedSq.resolveWith LinkEnv.plain allInl).syms →
        LTypedSq.objDecls x = [] ∨ LTypedSq.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LTypedSq) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LTypedSq.syms, x.unit = none → x ∉ (LTypedSq.resolveWith LinkEnv.plain allInl).syms →
        (∀ d ∈ LTypedSq.objDecls x, ∀ d' ∈ LTypedSq.objDecls x, d.2.type.quals.cvr = d'.2.type.quals.cvr ∧
          tyCompatIn (fun _ _ => false) (LTypedSq.enumRel d.1 d'.1) d.2.type.ty d'.2.type.ty = true ∧
          d.2.threadLocal = d'.2.threadLocal) ∧
        (∀ d ∈ LTypedSq.funDecls x, ∀ d' ∈ LTypedSq.funDecls x,
          tyCompatIn (fun _ _ => false) (LTypedSq.enumRel d.1 d'.1) (.function d.2.type) (.function d'.2.type) = true) := by
      decide
    intro s h1 h2; rcases h1 with h1 | h1
    · obtain ⟨ho, hf⟩ := key _ h1 rfl h2
      exact ⟨fun d hd d' hd' => ⟨(ho d hd d' hd').1, Linked.compatTy_none (ho d hd d' hd').2.1, (ho d hd d' hd').2.2⟩,
        fun d hd d' hd' => Linked.compatTy_none (hf d hd d' hd')⟩
    · rw [funAliasDef_false (L := LTypedSq) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LTypedSq.syms, x.unit = none →
        (LTypedSq.anyDef x.name = true ∨ LTypedSq.usedExt x.name = true) →
        Linked.nullSym LinkEnv.plain LTypedSq x.name = false →
        Linked.aliasOf? LinkEnv.plain LTypedSq x.name = none →
        x ∈ (LTypedSq.resolveWith LinkEnv.plain allInl).syms := by decide
    intro s h1 hu hn ha; rcases h1 with h1 | h1
    · exact key _ h1 rfl hu hn ha
    · rw [funAliasDef_false (L := LTypedSq) (by decide) s] at h1; cases h1
  · intro P hP f hf hi b hb
    rcases tsq_unit hP with rfl | rfl <;> simp [UTypedSq, U1, unitOf] at hf
    · rcases hf with rfl | rfl
      · cases hb
        refine ⟨by decide, fun g hg ho => ?_⟩
        simp [UTypedSq, unitOf] at hg; subst hg; exact absurd ho (by decide)
      · cases hi
    · subst hf; cases hi

/-- The copy's name must be fresh. -/
theorem inline_fresh_refused : ¬ ∃ ch, (LInl).ResolveOK LinkEnv.plain ch ∧ ch.copy 0 "sq" = "main" := by
  rintro ⟨ch, h, hc⟩
  exact (h.fresh 0 _ rfl sqInl List.mem_cons_self rfl _ List.mem_cons_self).2.1 _
    (List.mem_cons_of_mem _ List.mem_cons_self) (show "main" = ch.copy 0 "sq" from hc.symm)

/-- The copy's name is not a string literal's symbol either. -/
theorem inline_fresh_string_refused :
    ¬ ∃ ch, (LOf [{ unitOf #[] #[sqInl, mainFd { mainRet0 with body := .expr callSq }] with
      strings := #[{ symbol := ".str.0", elem := .char, units := #[120, 0] }] }]).ResolveOK LinkEnv.plain ch ∧
      ch.copy 0 "sq" = ".str.0" := by
  rintro ⟨ch, h, hc⟩
  exact (h.fresh 0 _ rfl sqInl List.mem_cons_self rfl _ List.mem_cons_self).2.2 _ List.mem_cons_self
    (show ".str.0" = ch.copy 0 "sq" from hc.symm)

/-- Two inline-only definitions of one unit have two copies. -/
theorem inline_copy_inj_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[sqInl, { sqInl with name := "cu", symbol := "cu" }]]).ResolveOK LinkEnv.plain ch ∧
      ch.copy 0 "sq" = "x" ∧ ch.copy 0 "cu" = "x" := by
  rintro ⟨ch, h, h1, h2⟩
  exact absurd (h.copyInj 0 _ rfl _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
    (h1.trans h2.symm)) (by decide)

/-- An inline-only definition with a symbol attribute is refused. -/
theorem inline_attrs_refused :
    ¬ ∃ ch, (LInl { sqInl with attrs := weakA }).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.inlineAttrs _ List.mem_cons_self { sqInl with attrs := weakA } List.mem_cons_self rfl) (by decide)

/-! ### Other attributes -/

/-- The section names modelled: code sections for functions, data
sections for objects (read-only ones only for `const` objects), and user
sections; not the sections the runtime interprets. -/
theorem section_names :
    sectionOK true false ".text.hot" = true ∧ sectionOK true false ".data" = false ∧
      sectionOK false false ".data.rel" = true ∧ sectionOK false false ".rodata" = false ∧
      sectionOK false true ".rodata.foo" = true ∧ sectionOK false false "my_sec1" = true ∧
      sectionOK false false ".init_array" = false ∧ sectionOK true false ".init" = false ∧
      sectionOK false false "" = false ∧ sectionOK false false ".data.rel.ro" = false ∧
      sectionOK false false ".data.rel.ro.local" = false ∧ sectionOK false true ".data.rel.ro" = true ∧
      sectionOK false false ".data.relx" = true ∧ sectionOK false false ".data.rel.ro.localfoo" = false ∧
      sectionOK false true ".data.rel.ro.localfoo" = true ∧ sectionOK true false ".text.foo bar" = false ∧
      sectionOK false false ".data.x-y" = false ∧ sectionOK false true ".rodata.str1.1" = false ∧
      sectionOK false true ".rodata.cst8" = false ∧ sectionOK false true ".rodata.strong" = false ∧
      sectionOK true false "COMMON" = false ∧ sectionOK false false "LARGE_COMMON" = false ∧
      sectionOK false false "COMMONX" = true := by
  decide

/-- An object in `.init_array` is refused. -/
theorem obj_section_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some ".init_array" } }]
      #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.objSection _ List.mem_cons_self _ List.mem_cons_self (by decide) (by decide) _ rfl) (by decide)

/-- A thread-local object in a user section (`my_sec`, which `sectionOK`
allows for an ordinary object) is refused: GCC makes `my_sec` a TLS
section. -/
theorem section_tls_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gv "t" .external .definition with
                              attrs := { sectionName := some "my_sec" }, threadLocal := true }]
      #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.objSection _ List.mem_cons_self _ List.mem_cons_self (by decide) (by decide) _ rfl).1 (by decide)

/-- **A section named after a function the compiler may call is
refused** (`sectionLib`, `compilerCalls`): with `int x
__attribute__((section("puts"))) = 1;`, GCC 11.5 at `-O0` turns
`printf("hello\n")` into `puts("hello")`, which GNU as binds to the
section, and the program crashes. -/
theorem section_puts_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gv "x" .external .definition with attrs := { sectionName := some "puts" } }]
      #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.sectionLib _ List.mem_cons_self "puts" (by decide)) (by decide)

/-- The names `compilerCalls` covers: the reserved identifiers and the
library functions GCC synthesises calls to, by their spelling; not a user section named like `my_sec`. -/
theorem compiler_call_names :
    compilerCalls "__stack_chk_fail" = true ∧ compilerCalls "_Foo" = true ∧ compilerCalls "memcpy" = true ∧
      compilerCalls "roundf" = true ∧ compilerCalls "sec" = true ∧ compilerCalls "my_sec" = false ∧ compilerCalls ".data.x" = false := by
  decide

/-- A function in a data section is refused. -/
theorem fun_section_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[{ fDef 1 false with attrs := { sectionName := some ".data" } }]]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.funSection _ List.mem_cons_self _ List.mem_cons_self (by decide) _ rfl) (by decide)

def LBounds : Linked :=
  LOf [unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } },
    gv "__start_my_sec" .external .declaration]
    #[mainFd { mainRet0 with body := .expr (ex (.var (.global "__start_my_sec"))) }]]

/-- `__start_my_sec`, the linker's start of the units' section `my_sec`,
is refused: the semantics does not place the section's contents. -/
theorem section_bounds_refused : ¬ ∃ ch, LBounds.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.noBounds _ List.mem_cons_self) (by decide)

/-- A hidden reference to a symbol no unit defines is refused: whether it
binds to the environment's definition depends on which component has it. -/
theorem hidden_undefined_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gv "w" .external .declaration with attrs := { weak := true, visibility := some .hidden } }]
      #[useW]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.visDef 0 _ rfl) (by decide)

/-- A hidden declaration of `w` (no weak attribute) that its unit uses,
which no unit defines. -/
def LHidUse : Linked :=
  LOf [unitOf #[{ gv "w" .external .declaration with attrs := { visibility := some .hidden } }] #[useW]]

/-- **`Linked.WF.visDef` itself** (#245): units that use a hidden
declaration no unit defines do not link, by the proposition, not only by
the checker that decides it (`CLinkCheck.visDefB`). -/
theorem hidden_use_not_wf : ¬ LHidUse.WF := fun h =>
  absurd (h.visDef ⟨none, "w"⟩ (by decide) rfl (by decide)) (by decide)

/-- GCC ignores the visibility of an internal symbol: a hidden `static`
definition needs no external definition (the units meet the
requirements). -/
def xHidden : GlobalVar := { gv "x" .internal .definition with attrs := { visibility := some .hidden } }

def LHidden : Linked := LOf [unitOf #[xHidden] #[]]

theorem hidden_unit {P : Program} (h : P ∈ LHidden.units) : P = unitOf #[xHidden] #[] := List.mem_singleton.1 h

theorem hidden_static_ok : LHidden.ResolveOK LinkEnv.plain noInl := by
  have hg : ∀ {P : Program} {g : GlobalVar}, P ∈ LHidden.units → g ∈ P.globals.toList → g = xHidden :=
    fun hP h => by obtain rfl := hidden_unit hP; exact List.mem_singleton.1 h
  have hf : ∀ {P : Program} {f : FunctionDecl}, P ∈ LHidden.units → f ∈ P.functions.toList → False :=
    fun hP h => by obtain rfl := hidden_unit hP; exact List.not_mem_nil h
  have hu : ∀ {u : Nat} {P : Program}, LHidden.units[u]? = some P → P ∈ LHidden.units :=
    fun h => List.mem_of_getElem? h
  refine ⟨fun _ h => Bool.false_ne_true h.1, ?_, ?_, fun P hP f h => (hf hP h).elim,
    fun u P hP => ⟨fun g h _ _ hb => (by obtain rfl := hg (hu hP) h; exact absurd hb (by decide)),
      fun f h => (hf (hu hP) h).elim⟩, ?_, ?_, ?_,
    fun u P hP f h => (hf (hu hP) h).elim,
    fun P hP => ⟨fun g h t ht => (by obtain rfl := hg hP h; cases ht), fun f h => (hf hP h).elim⟩,
    fun u P hP f h => (hf (hu hP) h).elim,
    fun s hs => (by cases hs), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun u P hP f h => (hf (hu hP) h).elim, fun u P hP f h => (hf (hu hP) h).elim,
    fun u P hP f h => (hf (hu hP) h).elim,
    fun P hP f h => (hf hP h).elim, fun P hP f h => (hf hP h).elim, fun P hP f h => (hf hP h).elim,
    fun P hP f h => (hf hP h).elim, fun u P hP f h => (hf (hu hP) h).elim,
    fun u P hP f h => (hf (hu hP) h).elim,
    fun _ P hP => ⟨fun g h _ => by obtain rfl := hg hP h; decide, fun f h => (hf hP h).elim⟩,
    fun _ P hP => ⟨fun g h _ => by obtain rfl := hg hP h; decide, fun f h => (hf hP h).elim⟩, by unfold Linked.LdEnvOK; intros; rfl,
    fun _ P hP => ⟨fun g h _ => by obtain rfl := hg hP h; decide, fun f h => (hf hP h).elim⟩,
    fun u P hP g h _ hdr => by obtain rfl := hg (hu hP) h; simp [Linked.dropped, xHidden, gv] at hdr,
    deadInit_of (by decide), by decide, by decide, by decide⟩
  · intro P hP g h hc; obtain rfl := hg hP h; exact absurd hc (by decide)
  · intro P hP g h _ _ n hn; obtain rfl := hg hP h; cases hn
  · intro P hP; obtain rfl := hidden_unit hP; decide
  · intro P hP; obtain rfl := hidden_unit hP; decide
  · intro u P hP g h t ht; obtain rfl := hg (hu hP) h; cases ht
  · intro u P hP s _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro P hP; obtain rfl := hidden_unit hP; decide
  · first | (intro h; exact absurd h (by decide)) | trivial
  · intro u P hP; obtain rfl := hidden_unit (hu hP)
    simp only [Linked.visOK, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun g h => ?_, fun f h => (hf (hu hP) h).elim⟩
    obtain rfl := hg (hu hP) h
    have e1 : (xHidden.linkage != .external) = true := by decide
    have e2 : (!(liveUsedSyms (unitOf #[xHidden] #[]) ++ typedRefs (unitOf #[xHidden] #[])).contains
      xHidden.symbol) = true := by decide
    first
      | simp only [e1, Bool.or_true, Bool.true_or]
      | simp only [e2, Bool.or_true, Bool.true_or]
  · intro P hP g h _ _ _; simp [Linked.nullSym, LinkEnv.plain]
  · intro P hP
    exact ⟨fun g hg' t ht => (by obtain rfl := hg hP hg'; cases ht), fun f h => (hf hP h).elim⟩
  · intro P _ g _ _ i _ s off _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro u P _ g _ _ i _ e _ hn; simp [Linked.refMap, Linked.nullSym, LinkEnv.plain] at hn
  · intro Q hQ n hn; obtain rfl := hidden_unit hQ; revert n; decide
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LHidden.resolveWith LinkEnv.plain noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have : ∀ x ∈ LHidden.syms, x ∈ (LHidden.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LHidden) (by decide) s] at h1; cases h1
  · have : ∀ x ∈ LHidden.syms, x ∈ (LHidden.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LHidden) (by decide) s] at h1; cases h1
  · intro u P hP
    exact ⟨fun g hg' _ hw => absurd hw (by obtain rfl := hg (hu hP) hg'; decide), fun f h => (hf (hu hP) h).elim⟩
  · have : ∀ x ∈ LHidden.syms, x ∈ (LHidden.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 _ _; exact this _ h1
  · have : ∀ x ∈ LHidden.syms, x ∈ (LHidden.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 _ _ _; rcases h1 with h1 | h1
    · exact this _ h1
    · first | (rw [funAliasDef_false (L := LHidden) (by decide) s] at h1; cases h1) | exact h1.elim
  · intro P hP f h; exact (hf hP h).elim

/-- Only definitions are a section's contents, and a `const volatile`
object is modifiable data: neither of these is a conflict (GCC accepts
both). -/
theorem section_uses_defs :
    sectionUses (unitOf #[{ gv "x" .external .declaration with type := constInt, attrs := { sectionName := some "S" } },
      { gv "y" .external .definition with attrs := { sectionName := some "S" } }] #[]) = [("S", 1)] ∧
    roObj (.mk (.int .int) { const := true, volatile := true } none) = false := by
  decide

def LConflict : Linked :=
  LOf [unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "mysec" } }]
    #[{ fDef 1 false with attrs := { sectionName := some "mysec" } }]]

/-- A modifiable object and a function in one section of a unit (GCC: a
section type conflict) are refused. -/
theorem section_conflict_refused : ¬ ∃ ch, LConflict.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.sectionKinds _ List.mem_cons_self _ List.mem_cons_self _
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl) (by decide)

def bTyped : GlobalVar :=
  { gv "b" .external .definition with init := some { typed := .scalar (ex (.var (.global "s"))), flat := #[.int 1 1] } }

/-- A reference only in a typed initialiser (`_Bool b = s;`, whose flat
form is the byte 1) still needs a definition of `s`. -/
theorem typed_ref_undef_refused :
    ¬ ∃ ch, (LOf [unitOf #[sDecl, bTyped] #[]]).ResolveOK (undefEnv "s") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.weakRefs 0 _ rfl "s" (by decide) (by decide) (by decide)) (by decide)

def bBounds : GlobalVar :=
  { bTyped with init := some { typed := .scalar (ex (.var (.global "__start_my_sec"))), flat := #[.int 1 1] } }

def LTypedBounds : Linked :=
  LOf [unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } },
    gv "__start_my_sec" .external .declaration, bBounds] #[]]

/-- The same for a section's bounds (`_Bool b = __start_my_sec;`). -/
theorem typed_bounds_refused : ¬ ∃ ch, LTypedBounds.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.noBounds _ List.mem_cons_self) (by decide)

def noopA : SymbolAttrs := { sectionName := some "my_sec", used := true, visibility := some .hidden }

def dNoop : GlobalVar := { gv "d" .external .tentative with attrs := noopA }

def mainD : FunctionDecl := mainFd { mainRet0 with body := .expr (ex (.var (.global "d"))) }

def unitNoop : Program := unitOf #[dNoop] #[mainD]

def LNoop : Linked := LOf [unitNoop]

theorem noop_unit {P : Program} (h : P ∈ LNoop.units) : P = unitNoop := List.mem_singleton.1 h

theorem noop_unit' {u : Nat} {P : Program} (h : LNoop.units[u]? = some P) : P = unitNoop :=
  noop_unit (List.mem_of_getElem? h)

theorem noop_glob {g : GlobalVar} (h : g ∈ unitNoop.globals.toList) : g = dNoop := List.mem_singleton.1 h

theorem noop_fun {f : FunctionDecl} (h : f ∈ unitNoop.functions.toList) : f = mainD := List.mem_singleton.1 h

/-- `section`, `used` and `visibility` have no effect: the units resolve
(the requirements hold) to the same definitions, without attributes. -/
theorem noop_attrs_dropped :
    LNoop.ResolveOK LinkEnv.plain noInl ∧
      ((LNoop.resolveWith LinkEnv.plain noInl).objDefs ⟨none, "d"⟩).map (·.1) = [0] ∧
      ((LNoop.resolveWith LinkEnv.plain noInl).objDecls ⟨none, "d"⟩).all (fun d => decide (d.2.attrs = {})) := by
  refine ⟨⟨fun _ h => Bool.false_ne_true h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩,
    by decide, by decide⟩
  · intro P hP g hg hc; obtain rfl := noop_unit hP; obtain rfl := noop_glob hg; exact absurd hc (by decide)
  · intro P hP g hg _ _ n hn; obtain rfl := noop_unit hP; obtain rfl := noop_glob hg
    cases hn; decide
  · intro P hP f hf _ n hn; obtain rfl := noop_unit hP; obtain rfl := noop_fun hf; cases hn
  · intro u P hP; obtain rfl := noop_unit' hP
    exact ⟨fun g hg _ _ hb => by obtain rfl := noop_glob hg; exact absurd hb (by decide),
      fun f hf _ hb => by obtain rfl := noop_fun hf; exact absurd hb (by decide)⟩
  · intro P hP; obtain rfl := noop_unit hP; decide
  · intro P hP; obtain rfl := noop_unit hP; decide
  · intro u P hP g hg t ht; obtain rfl := noop_unit' hP; obtain rfl := noop_glob hg; cases ht
  · intro u P hP f hf t ht; obtain rfl := noop_unit' hP; obtain rfl := noop_fun hf; cases ht
  · intro P hP; obtain rfl := noop_unit hP
    exact ⟨fun g hg t ht => (by obtain rfl := noop_glob hg; cases ht),
      fun f hf t ht => (by obtain rfl := noop_fun hf; cases ht)⟩
  · intro u P hP f hf t ht; obtain rfl := noop_unit' hP; obtain rfl := noop_fun hf; cases ht
  · intro s hs; cases hs
  · intro u P hP s _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro P hP; obtain rfl := noop_unit hP; decide
  · first | (intro h; exact absurd h (by decide)) | trivial
  · intro u P hP; obtain rfl := noop_unit' hP; exact visOK_of (by decide) (by decide)
  · intro P hP g hg _ _ _; simp [Linked.nullSym, LinkEnv.plain]
  · intro P hP; obtain rfl := noop_unit hP
    exact ⟨fun g hg t ht => (by obtain rfl := noop_glob hg; cases ht),
      fun f hf t ht => (by obtain rfl := noop_fun hf; cases ht)⟩
  · intro P _ g _ _ i _ s off _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro u P _ g _ _ i _ e _ hn; simp [Linked.refMap, Linked.nullSym, LinkEnv.plain] at hn
  · intro Q hQ n hn; obtain rfl := noop_unit hQ; revert n; decide
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LNoop.resolveWith LinkEnv.plain noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have : ∀ x ∈ LNoop.syms, x ∈ (LNoop.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LNoop) (by decide) s] at h1; cases h1
  · have : ∀ x ∈ LNoop.syms, x ∈ (LNoop.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact absurd (this _ h1) h2
    · rw [funAliasDef_false (L := LNoop) (by decide) s] at h1; cases h1
  · intro u P hP; obtain rfl := noop_unit' hP
    exact ⟨fun g hg _ hw => absurd hw (by obtain rfl := noop_glob hg; decide),
      fun f hf _ hw => absurd hw (by obtain rfl := noop_fun hf; decide)⟩
  · have : ∀ x ∈ LNoop.syms, x ∈ (LNoop.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 _ _; exact this _ h1
  · have : ∀ x ∈ LNoop.syms, x ∈ (LNoop.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 _ _ _; rcases h1 with h1 | h1
    · exact this _ h1
    · first | (rw [funAliasDef_false (L := LNoop) (by decide) s] at h1; cases h1) | exact h1.elim
  · intro P hP f hf hi; obtain rfl := noop_unit hP; obtain rfl := noop_fun hf; cases hi
  · intro u P hP f hf hi; obtain rfl := noop_unit' hP; obtain rfl := noop_fun hf; cases hi
  · intro u P hP f hf _ _; obtain rfl := noop_unit' hP; obtain rfl := noop_fun hf; first | rfl | trivial
  · intro u P hP f hf _ hdr; obtain rfl := noop_unit' hP; obtain rfl := noop_fun hf
    simp [Linked.dropped, mainD, mainFd, fd] at hdr
  · intro P hP f hf hi; obtain rfl := noop_unit hP; obtain rfl := noop_fun hf; cases hi
  · intro P hP f hf hi; obtain rfl := noop_unit hP; obtain rfl := noop_fun hf; cases hi
  · intro P hP f hf hi; obtain rfl := noop_unit hP; obtain rfl := noop_fun hf; cases hi
  · intro P hP f hf hi; obtain rfl := noop_unit hP; obtain rfl := noop_fun hf; cases hi
  · intro u P hP f hf hi; obtain rfl := noop_unit' hP; obtain rfl := noop_fun hf; cases hi
  · intro u P hP f hf _ _ hi; obtain rfl := noop_unit' hP; obtain rfl := noop_fun hf; cases hi
  · intro _ P hP; obtain rfl := noop_unit hP; decide
  · intro _ P hP; obtain rfl := noop_unit hP; decide
  · unfold Linked.LdEnvOK; intros; rfl
  · intro _ P hP; obtain rfl := noop_unit hP; decide
  · intro u P hP g hg _ hdr; obtain rfl := noop_unit' hP; obtain rfl := noop_glob hg; cases hdr
  · exact deadInit_of (by decide)

/-! ### Unit-local alias checks, external references, bounds, and the
resolution the state carries -/

/-- `int t = 1; int f(void) __attribute__((weak, alias("t")));`, with a
strong `f` in another unit. -/
def fAlT : FunctionDecl :=
  { fd "f" .external .external none with type := mainTy, attrs := { weak := true, aliasOf := some "t" } }

def LCross : Linked := LOf [unitOf #[tDef] #[fAlT], unitOf #[] #[fDef 2 false]]

/-- **An alias between a function and an object is refused, even when
resolution drops it**: the weak alias `f` loses to unit 1's `f`, yet
GCC rejects the unit ("alias between function and variable"). -/
theorem alias_cross_kind_refused :
    LCross.dropped LinkEnv.plain 0 "f" .external fAlT.attrs = true ∧
      ¬ ∃ ch, LCross.ResolveOK LinkEnv.plain ch := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ch, h⟩
  exact absurd ((h.aliasLocal _ List.mem_cons_self).2 fAlT List.mem_cons_self "t" rfl) (by decide)

/-- `EXT int t; int a __attribute__((weak, alias("t")));`, with a
strong `int a = 2;` in another unit. -/
def aWeakUndef : GlobalVar := { gv "a" .external .definition with attrs := { weak := true, aliasOf := some "t" } }

def LUndefAl : Linked :=
  LOf [unitOf #[aWeakUndef, gv "t" .external .declaration] #[], unitOf #[{ tStrong2 with name := "a", symbol := "a" }] #[]]

/-- **An alias of a target its unit does not define is refused, even
when resolution drops it** (GCC: "aliased to undefined symbol"). -/
theorem alias_undefined_dropped_refused :
    LUndefAl.dropped LinkEnv.plain 0 "a" .external aWeakUndef.attrs = true ∧
      ¬ ∃ ch, LUndefAl.ResolveOK LinkEnv.plain ch := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ch, h⟩
  exact absurd ((h.aliasLocal _ List.mem_cons_self).1 aWeakUndef List.mem_cons_self "t" rfl) (by decide)

/-- An unused inline-only `sq` in one unit, and in another a `static sq`
that its `main` calls. -/
def LStaticRef : Linked :=
  LOf [unitOf #[] #[sqInl], unitOf #[] #[{ sqExt with linkage := .internal, definition := .internal }, mainSq]]

/-- **A call of a unit's `static` is no reference to the external
symbol of that name** (6.2.2: they are distinct entities), so it does
not make `extKept` keep the unused inline-only `sq`: `Linked.usedExt`
is false although `sq` is a used name of unit 1. -/
theorem static_ref_not_ext :
    LStaticRef.usedExt "sq" = false ∧ LStaticRef.units.any (fun Q => (usedSyms Q).contains "sq") = true := by
  decide

/-- `EXT _Thread_local int w;` in one unit; `static int w; _Bool b = &w;`
in another. -/
def LTlsStatic : Linked :=
  LOf [unitOf #[{ gv "w" .external .declaration with threadLocal := true }] #[],
    unitOf #[gv "w" .internal .tentative, { gv "b" .external .definition with
      init := some { typed := .scalar addrW, flat := #[.addr "w" 0] } }] #[]]

/-- **A typed initialiser's reference to a unit's `static` is no
reference to the external thread-local `w`** (`Linked.typedRefExt`), so
`nullTls` does not require that `w` be defined. -/
theorem static_typed_ref_not_ext :
    LTlsStatic.typedRefExt "w" = false ∧ LTlsStatic.units.any (fun Q => (typedRefs Q).contains "w") = true := by
  decide

/-- **The linker makes bounds only for a section named by the
characters of C identifiers**: none for `.data`, whose `__start_.data`
is an ordinary symbol; `__start_my_sec` and `__stop_my_sec` for
`my_sec`, and `__start_9x` for `9x` (a leading digit too, with GNU ld). -/
theorem bound_syms_ident :
    boundSyms (unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some ".data" } }] #[]) = [] ∧
      boundSyms (unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } }] #[]) =
        ["__start_my_sec", "__stop_my_sec"] ∧
      cIdent "9x" = true ∧ cIdent "" = false ∧ cIdent "_x9" = true ∧ cIdent "a.b" = false ∧
      boundSyms (unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "9x" } }] #[]) =
        ["__start_9x", "__stop_9x"] := by
  decide

/-- **The steps of the closed semantics are those of the resolution the
state carries, which they keep.** -/
theorem closed_step_carries (E : EnvSpec) (L L' : Linked) (s s' : CState) (l : Option Event) :
    (closedLTSA E).step (L, s) l (L', s') ↔ L' = L ∧ CStep L E s l s' := Iff.rfl

/-- The open semantics' environment violations, undefined behaviour,
final states and traps are those of the resolution it carries: an
`.envWrong` state is an environment violation. -/
theorem open_env_bad (E : EnvSpec) (L : Linked) (log : List Event) (c : State × List Event) :
    (openLTSA E).envBad (L, (.envWrong, log)) ∧
      ((openLTSA E).ub (L, c) ↔ (openLTS L E).ub c) ∧ ((openLTSA E).final (L, c) ↔ (openLTS L E).final c) ∧
      ((openLTSA E).trap (L, c) ↔ (openLTS L E).trap c) :=
  ⟨trivial, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The same for the open semantics. -/
theorem open_step_carries (E : EnvSpec) (L L' : Linked) (c c' : State × List Event) (l : Option Event) :
    (openLTSA E).step (L, c) l (L', c') ↔ L' = L ∧ (openLTS L E).step c l c' := Iff.rfl

/-- From a state of either resolution of `LMix`, the closed semantics
takes a step (the end of a compound statement), keeping the resolution. -/
theorem mix_closed_steps (E : EnvSpec) (ch : LinkChoice) (a : Act) (stk : List Frame) (m : Mem) :
    (closedLTSA E).step (LMix.resolveWith LinkEnv.plain ch, .run (.stmt .null (.seq [] .stop) a stk m) []) none
      (LMix.resolveWith LinkEnv.plain ch, .run (.stmt .null .stop a stk m) []) :=
  ⟨rfl, .step .nullSeqEnd (by simp) (by simp) (by simp) (by simp) (by simp)⟩

/-- No step of either semantics changes the resolution: in particular
none goes from the one calling the copy to the one calling the external
`sq`. -/
theorem mix_resolution_kept (E : EnvSpec) :
    (∀ s l s', ¬ (closedLTSA E).step (LMix.resolveWith LinkEnv.plain allInl, s) l
      (LMix.resolveWith LinkEnv.plain noInl, s')) ∧
    (∀ c l c', ¬ (openLTSA E).step (LMix.resolveWith LinkEnv.plain allInl, c) l
      (LMix.resolveWith LinkEnv.plain noInl, c')) := by
  have h1 : refsOf (((LMix.resolveWith LinkEnv.plain noInl).funDefIn 0 "main").map (·.2.body)) = ["sq"] := by
    decide
  have h2 : refsOf (((LMix.resolveWith LinkEnv.plain allInl).funDefIn 0 "main").map (·.2.body)) = ["sq@inline"] := by
    decide
  refine ⟨fun s l s' h => ?_, fun c l c' h => ?_⟩ <;>
    · have e : LMix.resolveWith LinkEnv.plain noInl = LMix.resolveWith LinkEnv.plain allInl := h.1
      rw [e, h2] at h1; exact absurd h1 (by decide)

/-- `EXT inline __attribute__((weak)) int f(void) { return 1; }`
against a strong `f` in another unit. -/
def LWeakInl : Linked := LOf [unitOf #[] #[{ fDef 1 true with isInline := true }], unitOf #[] #[fDef 2 false]]

/-- **A weak inline definition is refused**: GCC ignores `weak` on an
inline function and emits a strong `f`, so the two units do not link,
whereas resolution would drop unit 0's body. -/
theorem weak_inline_refused :
    defUnits LinkEnv.plain noInl LWeakInl ⟨none, "f"⟩ = [1] ∧ ¬ ∃ ch, LWeakInl.ResolveOK LinkEnv.plain ch := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ch, h⟩
  exact absurd (h.weakInline 0 _ rfl _ List.mem_cons_self (by decide) rfl) (by decide)

/-- **An inline-only definition whose external function another unit
declares `_Noreturn` is refused**: the copy, an alternative definition
of that function (6.7.4p7), returns. -/
theorem inline_noreturn_other_refused :
    ¬ ∃ ch, (LOf [U0, unitOf #[] #[{ sqExt with noreturn := true }]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.inlineNoreturn _ List.mem_cons_self _ List.mem_cons_self rfl _
    (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self (of_decide_eq_true rfl)) (by decide)

/-- `int sq(void) __attribute__((alias("g")));` with `_Noreturn int g(void)`
in unit 1, against unit 0's inline-only `sq`. -/
def UAliasNoret : Program :=
  unitOf #[] #[{ fd "sq" .external .external none with type := mainTy, attrs := { aliasOf := some "g" } },
    { sqExt with symbol := "g", name := "g", noreturn := true }]

/-- **An inline-only definition whose external function is an alias of a
`_Noreturn` function is refused**: resolution makes `sq` the target `g`,
whose `_Noreturn` the copy would not have. -/
theorem inline_noreturn_alias_refused :
    ¬ ∃ ch, (LOf [U0, UAliasNoret]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.inlineNoreturn _ List.mem_cons_self _ List.mem_cons_self rfl _
    (List.mem_cons_of_mem _ List.mem_cons_self) _ (List.mem_cons_of_mem _ List.mem_cons_self)
    (of_decide_eq_true rfl)) (by decide)

/-- `int g(void) { return 4; }`. -/
def gExt : FunctionDecl := { sqExt with symbol := "g", name := "g" }

/-- `sq` an alias of a `g` that is not `_Noreturn` (unit 1), and an
unrelated `static _Noreturn int g(void)` in unit 2. -/
def LNamesake : Linked :=
  LOf [U0, unitOf #[] #[UAliasNoret.functions[0]!, gExt],
    unitOf #[] #[{ gExt with linkage := .internal, noreturn := true }]]

/-- **An unrelated `static` namesake of the alias target does not count**
(6.2.2p3: another function): the condition of `inlineNoreturn` does not
hold of unit 2's `static _Noreturn g`. -/
theorem inline_noreturn_static_namesake :
    LNamesake.inlineSameFn LinkEnv.plain sqInl { gExt with linkage := .internal, noreturn := true } = false ∧
      LNamesake.inlineSameFn LinkEnv.plain sqInl gExt = true := by
  decide

/-- `int sq(void)` and `_Noreturn int g(void)`, both aliases of
`int t(void) { return 4; }` in unit 1, against unit 0's inline-only `sq`. -/
def USibNoret : Program :=
  unitOf #[] #[{ fd "sq" .external .external none with type := mainTy, attrs := { aliasOf := some "t" } },
    { fd "g" .external .external none with type := mainTy, attrs := { aliasOf := some "t" }, noreturn := true },
    { sqExt with symbol := "t", name := "t" }]

/-- **An inline-only definition whose function a sibling alias declares
`_Noreturn` is refused**: resolution makes `sq` and `g` both `t`, which
`Linked.NoreturnFn` then makes `_Noreturn`, unlike the copy. -/
theorem inline_noreturn_sibling_refused :
    ¬ ∃ ch, (LOf [U0, USibNoret]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.inlineNoreturn _ List.mem_cons_self _ List.mem_cons_self rfl _
    (List.mem_cons_of_mem _ List.mem_cons_self) _ (List.mem_cons_of_mem _ List.mem_cons_self)
    (of_decide_eq_true rfl)) (by decide)

/-- `__attribute__((noreturn)) int f(void);`, a declaration. -/
def nrDeclF : FunctionDecl := { fd "f" .external .none none with type := mainTy, noreturn := true }

/-- `int r(void) __asm__("f"); int r(void) { return 4; }`. -/
def rAsmF : FunctionDecl := { sqExt with name := "r", symbol := "f" }

/-- `int f(void) { return 4; }`. -/
def fSame : FunctionDecl := { sqExt with name := "f", symbol := "f" }

/-- **A `_Noreturn` symbol with two C names in the link does not link**
(`Linked.WF.noreturnNames`): unit 0 declares `f` `noreturn`, unit 1
defines `r` with the assembler name `f`. A return of `r` called as `r`
is defined in GNU C (the promise is on the identifier `f`, C17 6.2.2p2),
and `Linked.NoreturnFn` would make it undefined. Both orders of the
units, and the promise on the assembler-named definition instead, in
both orders. -/
theorem noreturn_two_names_refused :
    ¬ (LOf [unitOf #[] #[nrDeclF], unitOf #[] #[rAsmF]]).WF ∧
    ¬ (LOf [unitOf #[] #[rAsmF], unitOf #[] #[nrDeclF]]).WF ∧
    ¬ (LOf [unitOf #[] #[{ nrDeclF with noreturn := false }], unitOf #[] #[{ rAsmF with noreturn := true }]]).WF ∧
    ¬ (LOf [unitOf #[] #[{ rAsmF with noreturn := true }], unitOf #[] #[{ nrDeclF with noreturn := false }]]).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd h.noreturnNames (by decide)

/-- The other C names of a symbol (`sharedFunctions`) count too: unit 1
(`int r(void) __asm__("f"); int f(void) { return 4; }`) keeps `r` there,
beside its entry `f`, whose C name is unit 0's; and a mark held only on
the `sharedFunctions` entry, against unit 0's unmarked `f`. -/
theorem noreturn_two_names_shared_refused :
    ¬ (LOf [unitOf #[] #[nrDeclF], { unitOf #[] #[fSame] with
      sharedFunctions := #[{ rAsmF with body := none, definition := .none }] }]).WF ∧
    ¬ (LOf [unitOf #[] #[{ nrDeclF with noreturn := false }], { unitOf #[] #[fSame] with
      sharedFunctions := #[{ rAsmF with body := none, definition := .none, noreturn := true }] }]).WF := by
  refine ⟨?_, ?_⟩ <;> intro h <;> exact absurd h.noreturnNames (by decide)

/-- **Not refused**: the same pair without the attribute, and a
`noreturn` declaration of `f` with a definition of the same identifier
in another unit (one function, 6.2.2p2). -/
theorem noreturn_names_admitted :
    (LOf [unitOf #[] #[{ nrDeclF with noreturn := false }], unitOf #[] #[rAsmF]]).noreturnNamesOK = true ∧
    (LOf [unitOf #[] #[nrDeclF], unitOf #[] #[fSame]]).noreturnNamesOK = true := by
  decide

/-- Declarations only count too: unit 0's `noreturn` prototype of `f`
and unit 1's unused `int r(void) __asm__("f");` do not link; and only
external names do: a marked `static f` beside another unit's external
`r` with the assembler name `f` (C17 6.2.2p3: two functions) passes the
name guard. -/
theorem noreturn_names_decls_and_statics :
    (LOf [unitOf #[] #[nrDeclF], unitOf #[] #[{ rAsmF with body := none, definition := .none }]]).noreturnNamesOK
      = false ∧
    (LOf [unitOf #[] #[{ fSame with linkage := .internal, definition := .internal, noreturn := true }],
      unitOf #[] #[rAsmF]]).noreturnNamesOK
      = true := by
  decide

/-- `_Noreturn int stop(void) { ... }`. -/
def stopDef : FunctionDecl := { gFun with name := "stop", symbol := "stop", noreturn := true }

/-- `int stop_alias(void) __attribute__((alias("stop")));`. -/
def stopAlias : FunctionDecl :=
  { hAlias with name := "stop_alias", symbol := "stop_alias", attrs := { aliasOf := some "stop" } }

/-- **An alias of a `_Noreturn` target links** (`Linked.resolveFun`: the
redirected alias takes the C name of the target's definition): the resolved
link, which `openInitA` and `closedInitA` ask to be `WF`, passes
`noreturnNamesOK`, with the promise on the target alone or on both; the
assembler-name collision is still refused after resolution. -/
theorem noreturn_alias_resolved :
    ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK = true ∧
    ((LOf [unitOf #[] #[stopDef, { stopAlias with noreturn := true }]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK
      = true ∧
    ((LOf [unitOf #[] #[nrDeclF], unitOf #[] #[rAsmF]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK = false := by
  decide

/-- The plain alias's resolved link is well formed (`Linked.WF`), not
only through the name guard. -/
theorem noreturn_alias_links : ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).WF := by
  have ho : ∀ s ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).syms,
      ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).objDecls s = [] := by
    have : ∀ s ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).syms,
        (((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).objDecls s).isEmpty = true := by
      decide
    exact fun s hs => List.isEmpty_iff.1 (this s hs)
  have hod : ∀ s ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).syms,
      ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).objDefs s = [] := by
    intro s hs; simp only [Linked.objDefs, ho s hs, List.filter_nil, keepFirstCommon_nil]
  refine ⟨?_, ?_, fun s hs => .inl (ho s hs), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => by unfold Linked.resolveWith; split <;> rfl⟩
  · decide
  · decide
  · intro s hs d hd; rw [ho s hs] at hd; cases hd
  · have : ∀ s ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).syms,
        ∀ d ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).funDecls s,
        ∀ d' ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).funDecls s,
        tyCompatIn (fun _ _ => false)
          (((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).enumRel d.1 d'.1)
          (.function d.2.type) (.function d'.2.type) = true := by
      decide
    exact fun s hs d hd d' hd' => Linked.compatTy_none (this s hs d hd d' hd')
  · have : ∀ s ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).syms,
        ∀ d ∈ ((LOf [unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).funDefs s,
        (d.2.2.knr = false ∧ d.2.1.type.prototyped = true) := by
      decide
    intro s hs d hd h; have := this s hs d hd; rcases h with h | h <;> simp [h] at this
  · decide
  all_goals first
    | (intro s hs d hd; rw [ho s hs] at hd; cases hd)
    | (intro s hs d hd; rw [hod s hs] at hd; cases hd)
    | decide
    | (apply tlsNoRef_of; decide)

/-- `int stop_alias(void);`, an ordinary prototype of the alias. -/
def stopAliasDecl : FunctionDecl :=
  { stopDef with name := "stop_alias", symbol := "stop_alias", noreturn := false, body := none, definition := .none }

/-- `_Noreturn int stop(void) __asm__("t");` followed by its definition
`_Noreturn int stop(void) { ... }` (GCC takes the assembler name only
on a declaration without a body), and its alias by the assembler name,
`int stop_alias(void) __attribute__((alias("t")));`. -/
def stopAsmDef : FunctionDecl := { stopDef with symbol := "t" }
def stopAsmAlias : FunctionDecl := { stopAlias with attrs := { aliasOf := some "t" } }

/-- An ordinary prototype of the alias in another unit is the alias too
(C17 6.2.2p2): the resolved link passes; and an alias of a target whose
C name is not its symbol takes the target's C name (`Linked.defCName`).
An identifier declared with the alias's symbol as its assembler name is
still another C name (`int r(void) __asm__("stop_alias")`, marked). -/
theorem noreturn_alias_decls_resolved :
    ((LOf [unitOf #[] #[stopDef, stopAlias], unitOf #[] #[stopAliasDecl]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK
      = true ∧
    ((LOf [unitOf #[] #[stopAliasDecl], unitOf #[] #[stopDef, stopAlias]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK
      = true ∧
    ((LOf [unitOf #[] #[stopAsmDef, stopAsmAlias]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK = true ∧
    ((LOf [unitOf #[] #[stopDef, stopAlias],
      unitOf #[] #[{ stopAliasDecl with name := "r", noreturn := true }]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK
      = false := by
  decide

/-- `int a(void) __asm__("b") __attribute__((alias("stop")));`, beside
`stop`. -/
def UAsmAlias : Program := unitOf #[] #[stopDef, { stopAlias with name := "a", symbol := "b" }]

/-- **The identifier of the alias is what takes the target's C name**
(`Linked.aliasCName`, C17 6.2.2p2), under any assembler name: another
unit's `int a(void) __asm__("b");` is the alias and links, whereas
`int b(void) __asm__("b");`, marked or not, is another identifier with
the alias's symbol and stays a second C name of `stop`. -/
theorem noreturn_alias_identifier :
    ((LOf [UAsmAlias, unitOf #[] #[{ stopAliasDecl with name := "a", symbol := "b" }]]).resolveWith LinkEnv.plain
      noInl).noreturnNamesOK = true ∧
    ((LOf [UAsmAlias, unitOf #[] #[{ stopAliasDecl with name := "b", symbol := "b" }]]).resolveWith LinkEnv.plain
      noInl).noreturnNamesOK = false ∧
    ((LOf [unitOf #[] #[{ stopAliasDecl with name := "b", symbol := "b" }], UAsmAlias]).resolveWith LinkEnv.plain
      noInl).noreturnNamesOK = false ∧
    ((LOf [UAsmAlias, unitOf #[] #[{ stopAliasDecl with name := "b", symbol := "b", noreturn := true }]]).resolveWith
      LinkEnv.plain noInl).noreturnNamesOK = false := by
  decide

/-- `int other(void) { return 1; }`. -/
def otherDef : FunctionDecl := { gFun with name := "other", symbol := "other" }

/-- A unit's `int r(void) __asm__("a") __attribute__((weak,
alias("other")));` beside `other`, which a later unit's strong
`int a(void) __attribute__((alias("stop")));`, beside `stop`, overrides. -/
def LWeakAliasR : Linked :=
  LOf [unitOf #[] #[otherDef, { stopAlias with name := "r", symbol := "a", attrs := { aliasOf := some "other", weak := true } }],
    unitOf #[] #[stopDef, { stopAlias with name := "a", symbol := "a" }]]

/-- **Two alias definitions of one symbol under different C names give
it two**: the overridden weak alias `r` and the strong `a` are both
redirected to `stop`, and one of them stays a second C name of it, so the
resolved link fails the name guard, in both orders; a weak alias `r` of
`stop` alone passes it. -/
theorem noreturn_alias_overridden :
    (LWeakAliasR.resolveWith LinkEnv.plain noInl).noreturnNamesOK = false ∧
    ((LOf LWeakAliasR.units.reverse).resolveWith LinkEnv.plain noInl).noreturnNamesOK = false ∧
    ((LOf [unitOf #[] #[stopDef,
      { stopAlias with name := "r", symbol := "a", attrs := { aliasOf := some "stop", weak := true } }]]).resolveWith
      LinkEnv.plain noInl).noreturnNamesOK = true := by
  decide

/-- `int stop(void) __asm__("b");`, a declaration of the target's
identifier with the alias `a`'s symbol. -/
def stopAsB : FunctionDecl := { stopAliasDecl with name := "stop", symbol := "b" }

/-- A unit's `int a(void) __asm__("b");` with, as another C name of `b`
(`sharedFunctions`), `int stop(void) __asm__("b");`: `stop` is the
alias's symbol under the target's identifier, in its own unit (the
frontend refuses a `sharedFunctions` entry with the C name of one of the
unit's functions, `Check.sharedFunctionOK`). -/
def LSharedStopAsB : Program :=
  { unitOf #[] #[{ stopAliasDecl with name := "a", symbol := "b" }] with sharedFunctions := #[stopAsB] }

/-- **An identifier spelled as the target's is the target's** (C17
6.2.2p2), whatever its assembler name: beside the asm-named alias `a` of
`stop`, another unit's `int stop(void) __asm__("b");`, in either order,
or in another unit's `sharedFunctions` (`LSharedStopAsB`, whose shared
entry resolves to the symbol `stop`), is no second C name. A weak alias spelled so,
`int stop(void) __asm__("b") __attribute__((weak, alias("other")));`,
which `a` overrides, passes after `a`'s unit, and is refused,
conservatively, before it (`Linked.aliasCName` picks the first alias
definition). -/
theorem noreturn_alias_target_spelling :
    ((LOf [UAsmAlias, unitOf #[] #[stopAsB]]).resolveWith LinkEnv.plain noInl).noreturnNamesOK = true ∧
    ((LOf [unitOf #[] #[stopAsB], UAsmAlias]).resolveWith LinkEnv.plain noInl).noreturnNamesOK = true ∧
    ((LOf [UAsmAlias, LSharedStopAsB]).resolveWith LinkEnv.plain noInl).noreturnNamesOK = true ∧
    (((LOf [UAsmAlias, LSharedStopAsB]).resolveWith LinkEnv.plain noInl).units.map
      (·.sharedFunctions.toList.map (·.symbol))) = [[], ["stop"]] ∧
    ((LOf [UAsmAlias, unitOf #[] #[otherDef,
      { stopAsB with attrs := { aliasOf := some "other", weak := true }, definition := .external }]]).resolveWith
      LinkEnv.plain noInl).noreturnNamesOK = true ∧
    ((LOf [unitOf #[] #[otherDef,
      { stopAsB with attrs := { aliasOf := some "other", weak := true }, definition := .external }], UAsmAlias]).resolveWith
      LinkEnv.plain noInl).noreturnNamesOK = false := by
  decide

/-- **The other C names of a symbol are resolved too**
(`Linked.resolveShared`): a unit declaring the alias `a` and, in
`sharedFunctions`, `int r(void) __asm__("a");` gives `stop` the C name
`r` after resolution, refused; without the `sharedFunctions` entry, it
passes. -/
theorem noreturn_alias_shared :
    ((LOf [unitOf #[] #[stopDef, { stopAlias with name := "a", symbol := "a" }],
      { unitOf #[] #[{ stopAliasDecl with name := "a", symbol := "a" }] with
        sharedFunctions := #[{ stopAliasDecl with name := "r", symbol := "a" }] }]).resolveWith LinkEnv.plain
      noInl).noreturnNamesOK = false ∧
    ((LOf [unitOf #[] #[stopDef, { stopAlias with name := "a", symbol := "a" }],
      unitOf #[] #[{ stopAliasDecl with name := "a", symbol := "a" }]]).resolveWith LinkEnv.plain
      noInl).noreturnNamesOK = true := by
  decide

/-- `int c __attribute__((section("my_sec")));` and an object named
`__start_my_sec` by an assembler name, `static` or not. -/
def boundUnit (l : Linkage) : Program :=
  unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } },
    { gv "x" l .definition with symbol := "__start_my_sec" }] #[]

/-- The same with `x` an external declaration only. -/
def boundDeclUnit : Program :=
  unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } },
    { gv "x" .external .declaration with symbol := "__start_my_sec" }] #[]

/-- **A `static` spelled like a section bound is the unit's own
object**, not the linker's bound (`Linked.boundRef`); an external
declaration is the bound. -/
theorem bound_static_not_ref :
    (LOf [boundUnit .internal]).boundRef LinkEnv.plain (boundUnit .internal) "__start_my_sec" = false ∧
      (LOf [boundDeclUnit]).boundRef LinkEnv.plain boundDeclUnit "__start_my_sec" = true := by
  decide

/-- **A bound name that a unit defines is that definition**
(`int __start_my_sec = 7;`: GNU ld makes no bound then, and a reference
reads 7), not the linker's bound, in the defining unit and in another. -/
theorem bound_defined_not_ref :
    (LOf [boundUnit .external]).boundRef LinkEnv.plain (boundUnit .external) "__start_my_sec" = false ∧
      (LOf [boundUnit .external, boundDeclUnit]).boundRef LinkEnv.plain boundDeclUnit "__start_my_sec" = false ∧
      (LOf [boundDeclUnit]).boundRef (overEnv "__start_my_sec") boundDeclUnit "__start_my_sec" = false := by
  decide

/-- `int c __attribute__((section("my_sec")));` and a `main` whose
`asm volatile("movl __start_my_sec(%rip), %eax" ::: "eax")` names the
section's bound in its template, as `t`. -/
def asmBoundUnit (t : String) : Program :=
  unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } }]
    #[mainFd { mainRet0 with body := .asm { template := t, volatile := true, clobbers := #["eax"] } #[] #[] }]

/-- **A non-empty `asm` template is refused when the units have
something to resolve** (`asmPlain`; here a section): one naming
`__start_my_sec`, one forming it in a GNU assembler macro
(`__start_\s`), and any other, since the template's text cannot show
which symbols it reaches. -/
theorem asm_bound_refused :
    (¬ ∃ ch, (LOf [asmBoundUnit "movl __start_my_sec(%rip), %eax"]).ResolveOK LinkEnv.plain ch) ∧
      ¬ ∃ ch, (LOf [asmBoundUnit "nop"]).ResolveOK LinkEnv.plain ch := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨ch, h⟩ <;> exact absurd (h.asmPlain (by decide)) (by decide)

/-- `int f(void) { return 1; }`, weak, and a unit with `__asm__(".weak f");`
and an ordinary `int f(void) { return 2; }`: GNU ld keeps the first
unit's `f` (both are weak), whereas the AST shows the second as strong. -/
def LAsmWeak : Linked :=
  LOf [unitOf #[] #[fDef 1 true],
    { unitOf #[] #[fDef 2 false] with fileAsms := #[{ template := ".weak f", loc := default }] }]

/-- **A file-scope `asm` is refused with attributes** (`asmPlain`): the
directive changes a binding the AST does not show. -/
theorem asm_weak_refused : ¬ ∃ ch, LAsmWeak.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.asmPlain (by decide)) (by decide)

/-- The macro case of `asm_bound_refused`: GNU as expands `__start_\s`
with the argument `my_sec` to `__start_my_sec`. -/
def macroTpl : String := ".macro sz s\n.quad __stop_\\s - __start_\\s\n.endm\nsz my_sec"

theorem asm_macro_bound_refused :
    ¬ ∃ ch, (LOf [asmBoundUnit macroTpl]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.asmPlain (by decide)) (by decide)

/-- **An entity named like a section of its unit is refused**
(`sectionSyms`): with `int x __attribute__((section("s"))) = 1;` GNU as
makes a local symbol `s`, so the unit's external `s` would bind to the
start of the section, not to another unit's `int s = 7;`. -/
def LSecSym : Linked :=
  LOf [unitOf #[{ gv "x" .external .definition with attrs := { sectionName := some "s" } },
    gv "s" .external .declaration] #[], unitOf #[gv "s" .external .definition] #[]]

/-- `LSecSym` is refused (`sectionSyms`). -/
theorem section_sym_refused : ¬ ∃ ch, LSecSym.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.sectionSyms _ List.mem_cons_self "s" (by decide)).1 _
    (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-- **An entity whose symbol begins with `.` is refused** (`symSpell`):
`int h(void) __asm__(".text") __attribute__((alias("g")));` names the
section symbol GNU as predefines, so it does not assemble, though
resolution would erase the alias. -/
def LDotSym : Linked := LOf [unitOf #[] #[{ hAlias with symbol := ".text" }, gFun]]

/-- `LDotSym` is refused (`symSpell`). -/
theorem dot_sym_refused : ¬ ∃ ch, LDotSym.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.symSpell (by decide) _ List.mem_cons_self).2 _ List.mem_cons_self) (by decide)

/-- **A quoted assembler name is refused** (`symSpell`): GNU as reads
`EXT int a __asm__("\"x\"") __attribute__((alias("t")));` as an
alias `x`, so another unit's `int x = 4;` is a second strong definition
GNU ld rejects, where the AST's symbol `"x"` (with its quotes) differs
from `x`. -/
def LQuoteSym : Linked :=
  LOf [unitOf #[{ aAlias with symbol := "\"x\"" }, tDef] #[], unitOf #[gv "x" .external .definition] #[]]

/-- **An assembler name with a trailing space is refused** (`symSpell`):
GNU as reads `__asm__("x ")` as `x`, so the alias is a second strong
definition of `x` with another unit's `int x = 4;`. -/
def LSpaceSym : Linked :=
  LOf [unitOf #[{ aAlias with symbol := "x " }, tDef] #[], unitOf #[gv "x" .external .definition] #[]]

/-- **An assembler name beginning with a digit is refused** (`symSpell`):
GNU as rejects an alias named `9f` (a local label reference). -/
def LDigitSym : Linked := LOf [unitOf #[{ aAlias with symbol := "9f" }, tDef] #[]]

/-- `LDigitSym` is refused (`symSpell`). -/
theorem digit_sym_refused : ¬ ∃ ch, LDigitSym.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.symSpell (by decide) _ List.mem_cons_self).1 _ List.mem_cons_self) (by decide)

/-- An environment leaving `__GNU_EH_FRAME_HDR` undefined is refused
(`ldEnv`): GNU ld makes it with `--eh-frame-hdr`. -/
theorem ld_eh_frame_refused :
    ¬ ∃ ch, (LWeakSym "__GNU_EH_FRAME_HDR" true).ResolveOK (undefEnv "__GNU_EH_FRAME_HDR") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.ldEnv "__GNU_EH_FRAME_HDR" (by decide) (by decide)) (by decide)

/-- **A reference to a boundary GNU ld makes is refused** (`ldRefs`):
with `EXT int end(void) __attribute__((weak));`, a call `end()`, and
no unit defining `end`, GNU ld's `end` is the end of the image (a `NOTYPE` symbol), not a
function the environment defines. -/
def callEnd : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "end")) fnTyW .lvalue default) false false []) fnPtrTyW
    .rvalue default) #[] voidFty false)

def LLdRef : Linked :=
  LOf [unitOf #[] #[{ wFun with name := "end", symbol := "end" }, mainFd { mainRet0 with body := .expr callEnd }]]

/-- `LLdRef` is refused (`ldRefs`). -/
theorem ld_ref_refused : ¬ ∃ ch, LLdRef.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.ldRefs (by decide) _ List.mem_cons_self).2 _ List.mem_cons_self rfl) (by decide)

/-- **A reference to a section bound of a foreign object is refused**
(`ldRefs`): with no unit's section `data_custom`, GNU ld makes
`__start_data_custom` at a foreign object's data in that section, which
the environment's blocks do not overlap. -/
def LBoundForeign : Linked :=
  LOf [unitOf #[gv "__start_data_custom" .external .declaration, aAlias, tDef] #[]]

/-- `LBoundForeign` is refused (`ldRefs`). -/
theorem bound_foreign_refused : ¬ ∃ ch, LBoundForeign.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.ldRefs (by decide) _ List.mem_cons_self).1 _ List.mem_cons_self rfl) (by decide)

/-- A `PROVIDE` name that the environment strongly defines (a foreign
`int end = 7;`, which GNU ld uses instead of its own) may be referred
to; one it does not may not, nor may an `ldAssigned` name either way. -/
theorem ld_ref_foreign_def :
    LLdRef.ldRefOK (overEnv "end") "end" = true ∧ LLdRef.ldRefOK LinkEnv.plain "end" = false ∧
      LLdRef.ldRefOK (overEnv "_end") "_end" = false := by
  decide

/-- **An assembler name with a `.` on an entity with linkage is refused**
(`symSpell`, `symLinkOK`): with `EXT int a __asm__("x.0")
__attribute__((alias("t")));` and a block-scope `static int x = 7;`, GCC
names both `x.0` (`x + a` is 8 with `t` 4), where the frontend renames
the `static` `x.0.1`, keeping two objects (11). -/
def LDotLink : Linked :=
  LOf [unitOf #[{ aAlias with symbol := "x.0" }, tDef, gv "x.0.1" .none .definition] #[]]

/-- `LDotLink` is refused (`symSpell`); the block-scope `static`'s own
`x.0.1` is not. -/
theorem dot_link_refused : (¬ ∃ ch, LDotLink.ResolveOK LinkEnv.plain ch) ∧ symLinkOK .none "x.0.1" = true := by
  refine ⟨?_, by decide⟩
  rintro ⟨ch, h⟩
  exact absurd ((h.symSpell (by decide) _ List.mem_cons_self).1 _ List.mem_cons_self) (by decide)

/-- `symSpellOK` alone, apart from `symLinkOK`'s ban on `.` for entities
with linkage: a leading `.`, a leading digit, an inner space, and the
empty symbol are refused, an inner `.` is not. -/
theorem sym_spell_cases :
    symSpellOK ".text" = false ∧ symSpellOK "9f" = false ∧ symSpellOK "x y" = false ∧ symSpellOK "" = false ∧
      symSpellOK "x.0" = true ∧ symSpellOK "_f$1" = true := by
  decide

/-- `a + 3` for `static int a[2]`, outside `a` (C17 6.5.6p8). -/
def aPlus3 : Ast.Expr := ex (.ptrAdd (ex (.var (.global "a"))) (ex (.intConst 3)) 4 false)

/-- `int *w __attribute__((weak)) = a + 3;` with `static int a[2];` in one
unit, and a strong `int *w = 0;` in another, which drops the weak one. -/
def LDroppedInit : Linked :=
  LOf [unitOf #[gv "a" .internal .tentative,
      { gv "w" .external .definition with attrs := weakA, init := some { typed := .scalar aPlus3, flat := #[] } }] #[],
    unitOf #[gv "w" .external .definition] #[]]

/-- **A dropped weak definition's initialiser must be one that cannot be
undefined** (`droppedInit`, `litInit`): resolution removes the
definition and with it `InitExprsOK`'s check of `a + 3`, which C17 makes
undefined whichever definition prevails. A literal and an address are
such initialisers; `a + 3` is not, nor is `(int *)&base`, whose
conversion is undefined for a `char base` not aligned for `int`
(6.3.2.3p7), nor `(int *)(char *)1`, misaligned; a null pointer constant
is. -/
theorem dropped_init_refused :
    (¬ ∃ ch, LDroppedInit.ResolveOK LinkEnv.plain ch) ∧
      litInit (ex (.intConst 1)) = true ∧ litInit (ex (.addrOf (ex (.var (.global "a"))))) = true ∧
      litInit aPlus3 = false ∧
      litInit (ex (.conv .pointerToPointer (ex (.addrOf (ex (.var (.global "base"))))) false false [])) = false ∧
      litInit (.mk (.conv .cast (.mk (.conv .cast (ex (.intConst 1)) false false []) (.mk (.pointer SemTestsMainArgv.charTy) {} none) .rvalue
        default) false false []) ptrTy .rvalue default) = false ∧
      litInit (.mk (.conv .nullToPointer (ex (.intConst 0)) false false []) ptrTy .rvalue default) = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rintro ⟨ch, h⟩
  exact absurd (h.droppedInit 0 _ rfl _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide) _ rfl
    aPlus3 (by simp [staticScalars])) (by decide)

/-- An inline-only `sq(int n, ...)` using the pack whose body also reads
`missing`, which nothing defines. -/
def sqPackMissing : FunctionDecl :=
  let b : FunctionBody :=
    { params := #[param "n"], locals := #[], body := .ite (ex (.var (.global "missing"))) packBody packBody }
  { sqInl with type := varTy, body := some b }

/-- **The uses of an inline-only body no call uses do not count**
(`liveUsedSyms`, `weakRefs`): GCC 11 emits no relocation for the
`missing` such a body reads, so its link needs no `missing`; and no copy
of it is made. -/
theorem pack_refs_not_live :
    "missing" ∈ usedSyms (unitOf #[] #[sqPackMissing]) ∧ "missing" ∉ liveUsedSyms (unitOf #[] #[sqPackMissing]) ∧
      ((LOf [unitOf #[] #[sqPackMissing]]).resolveWith LinkEnv.plain allInl).funDefIn 0 "sq@inline" = none ∧
      (LOf [unitOf #[gv "missing" .external .declaration] #[sqPackMissing]]).usedExt "missing" = false := by
  decide

/-- An inline-only `sq(int n, ...)` using the pack whose body also reads
`__start_my_sec`, beside a definition in section `my_sec`. -/
def sqPackBounds : FunctionDecl :=
  let b : FunctionBody :=
    { params := #[param "n"], locals := #[], body := .ite (ex (.var (.global "__start_my_sec"))) packBody packBody }
  { sqInl with type := varTy, body := some b }

def UPackBounds : Program :=
  unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } },
    gv "__start_my_sec" .external .declaration] #[sqPackBounds]

/-- **A section bound read only by an inline-only body no call uses is no
reference** (`noBounds`, `Linked.boundsFree`): GCC emits nothing for the
body. -/
theorem pack_bounds_not_live :
    (LOf [UPackBounds]).boundRef LinkEnv.plain UPackBounds "__start_my_sec" = true ∧
      (LOf [UPackBounds]).boundsFree LinkEnv.plain UPackBounds = true := by
  decide

/-- An inline-only `sq(int n, ...)` using the pack whose body reads an
undefined weak thread-local `w`. -/
def sqPackTls : FunctionDecl :=
  let b : FunctionBody :=
    { params := #[param "n"], locals := #[], body := .ite (ex (.var (.global "w"))) packBody packBody }
  { sqInl with type := varTy, body := some b }

def LPackTls : Linked :=
  LOf [unitOf #[{ wDecl with threadLocal := true }] #[sqPackTls, mainFd mainRet0]]

/-- **A weak thread-local reference of an inline-only body no call uses
is no reference** (`nullTls`, `Linked.liveExtRef`): GCC 11 emits nothing
for the body, so the link needs no `w`, although `w` is a symbol of the
units (`Linked.syms` counts every body). -/
theorem pack_tls_not_live :
    ⟨none, "w"⟩ ∈ LPackTls.syms ∧ LPackTls.nullSym (undefEnv "w") "w" = true ∧
      LPackTls.liveExtRef "w" = false := by
  decide

theorem lpt_unit {P : Program} (h : P ∈ LPackTls.units) :
    P = unitOf #[{ wDecl with threadLocal := true }] #[sqPackTls, mainFd mainRet0] :=
  List.mem_singleton.1 h

/-- **`LPackTls` resolves with `w` undefined** (`Linked.Resolves`):
`nullTls` counts only what GCC emits (`Linked.liveExtRef`). -/
theorem pack_tls_resolves :
    LPackTls.Resolves (undefEnv "w") (LPackTls.resolveWith (undefEnv "w") noInl) := by
  refine ⟨noInl, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro _ P hP; obtain rfl := lpt_unit hP; decide; done)
    | (intro P hP; obtain rfl := lpt_unit hP; decide; done)
    | (intro u P hP; rcases u with _ | u <;> simp only [LPackTls, LOf, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hP <;> subst hP <;> decide; done)
    | (intro P hP; obtain rfl := lpt_unit hP; intro g hg; simp [unitOf] at hg;
        (try rcases hg with rfl | rfl) <;> (try subst hg) <;> decide; done)
    | (intro s h; cases h; done)
    | (intro s ⟨h, _⟩; cases h; done)
    | exact deadInit_of (by decide)
    | skip
  · intro s ⟨_, h2⟩; simp [undefEnv] at h2
  · intro u P hP; rcases u with _ | u
    · simp only [LPackTls, LOf, List.getElem?_cons_zero, Option.some.injEq] at hP; subst hP
      intro g hg t ht; simp [unitOf] at hg; subst hg; simp [wDecl, gv, weakA] at ht
    · simp [LPackTls, LOf] at hP
  · intro u P hP; rcases u with _ | u
    · simp only [LPackTls, LOf, List.getElem?_cons_zero, Option.some.injEq] at hP; subst hP
      intro f hf t ht; simp [unitOf] at hf; rcases hf with rfl | rfl <;> simp [sqPackTls, sqInl, mainFd, fd] at ht
    · simp [LPackTls, LOf] at hP
  · intro P hP g hg _ i hi; obtain rfl := lpt_unit hP; simp [unitOf] at hg; subst hg; simp [wDecl, gv] at hi
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LPackTls.resolveWith (undefEnv "w") noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have key : ∀ x ∈ LPackTls.syms, x.unit = none → x ∉ (LPackTls.resolveWith (undefEnv "w") noInl).syms →
        LPackTls.objDecls x = [] ∨ LPackTls.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LPackTls) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LPackTls.syms, x.unit = none → x ∉ (LPackTls.resolveWith (undefEnv "w") noInl).syms →
        (∀ d ∈ LPackTls.objDecls x, ∀ d' ∈ LPackTls.objDecls x, d.2.type.quals.cvr = d'.2.type.quals.cvr ∧
          tyCompatIn (fun _ _ => false) (LPackTls.enumRel d.1 d'.1) d.2.type.ty d'.2.type.ty = true ∧
          d.2.threadLocal = d'.2.threadLocal) ∧
        (∀ d ∈ LPackTls.funDecls x, ∀ d' ∈ LPackTls.funDecls x,
          tyCompatIn (fun _ _ => false) (LPackTls.enumRel d.1 d'.1) (.function d.2.type) (.function d'.2.type) = true) := by
      decide
    intro s h1 h2; rcases h1 with h1 | h1
    · obtain ⟨ho, hf⟩ := key _ h1 rfl h2
      exact ⟨fun d hd d' hd' => ⟨(ho d hd d' hd').1, Linked.compatTy_none (ho d hd d' hd').2.1, (ho d hd d' hd').2.2⟩,
        fun d hd d' hd' => Linked.compatTy_none (hf d hd d' hd')⟩
    · rw [funAliasDef_false (L := LPackTls) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LPackTls.syms, x.unit = none →
        (LPackTls.anyDef x.name = true ∨ LPackTls.usedExt x.name = true) →
        Linked.nullSym (undefEnv "w") LPackTls x.name = false →
        Linked.aliasOf? (undefEnv "w") LPackTls x.name = none →
        x ∈ (LPackTls.resolveWith (undefEnv "w") noInl).syms := by decide
    intro s h1 hu hn ha; rcases h1 with h1 | h1
    · exact key _ h1 rfl hu hn ha
    · rw [funAliasDef_false (L := LPackTls) (by decide) s] at h1; cases h1
  · intro P hP f hf hi b hb; obtain rfl := lpt_unit hP; simp [unitOf] at hf
    rcases hf with rfl | rfl
    · cases hb
      refine ⟨by decide, fun g hg ho => ?_⟩
      simp [unitOf] at hg; subst hg; exact absurd ho (by decide)
    · cases hi

/-- Unit 0 defines `t` and its alias `a`; unit 1 declares both without
the attribute and reads both. -/
def useAT : FunctionDecl :=
  mainFd { mainRet0 with body := .ite (ex (.var (.global "a"))) (.expr (ex (.var (.global "t")))) (.expr (ex (.intConst 0))) }

def LAlBoth : Linked := LOf [unitOf #[aAlias, tDef] #[], unitOf #[aDecl, gv "t" .external .declaration] #[useAT]]

/-- **A unit naming an alias and its target without the attribute is
refused** (`aliasSeen`): GCC assumes distinct declarations denote
distinct objects there (GCC 11 at `-O2`, `-no-pie`, returns 3 for
`a = 3; t = 2; return a;`), while resolution makes them one object. -/
theorem alias_unseen_refused : ¬ ∃ ch, LAlBoth.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.aliasSeen _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-- Unit 0's weak `a` aliases `u`; unit 1's strong `a` aliases `t` and
prevails. Unit 0 reads `a` and `t`: its attribute names `u`, so it does
not see that `a` is `t` (GCC 11 at `-O2` keeps them distinct there). -/
def LAlOther : Linked :=
  LOf [unitOf #[{ gv "a" .external .definition with attrs := { aliasOf := some "u", weak := true } },
      gv "u" .external .definition, gv "t" .external .declaration] #[useAT],
    unitOf #[aAlias, tDef] #[]]

theorem alias_seen_other_refused : ¬ ∃ ch, LAlOther.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.aliasSeen _ List.mem_cons_self) (by decide)

/-- Unit 0's weak ordinary `a` aliases its thread-local `x`; unit 1
defines an ordinary `int a`. GCC emits unit 0's `a` as `STT_TLS`, and
GNU ld refuses the pair; refused (`aliasTls`). -/
def LAlTls : Linked :=
  LOf [unitOf #[{ gv "a" .external .definition with attrs := { aliasOf := some "x", weak := true } },
      { gv "x" .external .definition with threadLocal := true }] #[],
    unitOf #[gv "a" .external .definition] #[mainFd mainRet0]]

theorem alias_tls_refused : ¬ ∃ ch, LAlTls.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.aliasTls _ List.mem_cons_self _ List.mem_cons_self "x" rfl _
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl) (by decide)

/-- Unit A declares `w` hidden and does not use it; unit B uses `w`
through a default-visibility declaration, and no unit defines it. -/
def UHiddenUnused : Program :=
  unitOf #[{ gv "w" .external .declaration with attrs := { visibility := some .hidden } }] #[]

def LHiddenUnused : Linked := LOf [UHiddenUnused, unitOf #[gv "w" .external .declaration] #[useW]]

/-- **Visibility binds only the unit's own references** (`visDef`,
`Linked.visOK`): GCC emits no symbol for A's unused hidden `w`, so B's
reference may bind to a shared library's `w`; A's declaration is not
inert (B's use is a symbol of the link). -/
theorem hidden_unused_ok :
    LHiddenUnused.inertObj 0 UHiddenUnused (gv "w" .external .declaration) = false ∧
      LHiddenUnused.visOK 0 UHiddenUnused = true := by
  decide

/-- A unit whose `main` reads its hidden `static int x`. -/
def UHiddenUsed : Program :=
  unitOf #[xHidden] #[mainFd { mainRet0 with body := .expr (ex (.var (.global "x"))) }]

/-- **The visibility of an internal symbol is ignored**, even where its
unit uses it (`Linked.visOK`): no unit defines an external `x`. -/
theorem hidden_static_used_ok :
    (LOf [UHiddenUsed]).anyDef "x" = false ∧ (LOf [UHiddenUsed]).visOK 0 UHiddenUsed = true := by
  decide

/-- `inline int sq(int n, ...) { static int *const p = &w; ... }` using
the pack (`sqVar true`): the lifted `p.0`, inside `sq`'s body by
position, with a strong `w` nothing defines. -/
def pDead : GlobalVar :=
  { pW with
    name := "p.0", symbol := "p.0", linkage := .none, loc := posAt 35, type := .mk (.pointer intTy) { const := true } none,
    declLocs := #[{ kLoc with status := .definition }] }

def UPackStatic : Program :=
  unitOf #[gv "w" .external .declaration, pDead] #[{ sqVar true with loc := posAt 11 }]

/-- **The block-scope statics of an uncalled inline-only body using the
pack are not emitted** (`deadStatic`, `liveProg`): GCC 11 emits neither the body
nor `p`, so neither `liveUsedSyms` nor `liveTypedRefs` has `w`, and
resolution drops `p.0`. -/
theorem pack_static_dead :
    deadStatic UPackStatic pDead = true ∧ deadStatic UPackStatic (gv "w" .external .declaration) = false ∧
      "w" ∈ usedSyms UPackStatic ∧ "w" ∉ liveUsedSyms UPackStatic ∧
      "w" ∈ typedRefs UPackStatic ∧ "w" ∉ liveTypedRefs UPackStatic ∧
      ((LOf [UPackStatic]).resolveWith LinkEnv.plain noInl).units.all
        (fun Q => Q.globals.toList.all (·.symbol != "p.0")) = true := by
  decide

/-- `UPackStatic` with a `main`: GCC 11 links it with no `w`. -/
def LPackStatic : Linked :=
  LOf [unitOf #[gv "w" .external .declaration, pDead] #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0]]

theorem ps_unit {P : Program} (h : P ∈ LPackStatic.units) :
    P = unitOf #[gv "w" .external .declaration, pDead] #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0] :=
  List.mem_singleton.1 h

theorem ps_unit' {u : Nat} {P : Program} (h : LPackStatic.units[u]? = some P) :
    P = unitOf #[gv "w" .external .declaration, pDead] #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0] :=
  ps_unit (List.mem_of_getElem? h)

/-- **`LPackStatic` resolves** (`Linked.Resolves`): `localKept` lets
resolution drop the dead static `p.0` (`Linked.deadSym`). -/
theorem pack_static_resolves :
    LPackStatic.Resolves LinkEnv.plain (LPackStatic.resolveWith LinkEnv.plain noInl) := by
  refine ⟨noInl, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro _ P hP; obtain rfl := ps_unit hP; decide; done)
    | (intro P hP; obtain rfl := ps_unit hP; decide; done)
    | (intro u P hP; rcases u with _ | u <;> simp only [LPackStatic, LOf, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hP <;> subst hP <;> decide; done)
    | (intro P hP; obtain rfl := ps_unit hP; intro g hg; simp [unitOf] at hg;
        (try rcases hg with rfl | rfl) <;> (try subst hg) <;> decide; done)
    | (intro s h; cases h; done)
    | (intro s ⟨h, _⟩; cases h; done)
    | exact deadInit_of (by decide)
    | skip
  · intro u P hP g hg t ht; obtain rfl := ps_unit' hP; simp [unitOf] at hg
    rcases hg with rfl | rfl <;> simp [gv, pDead, pW] at ht
  · intro u P hP f hf t ht; obtain rfl := ps_unit' hP; simp [unitOf] at hf
    rcases hf with rfl | rfl <;> simp [sqVar, sqInl, mainFd, fd] at ht
  · intro P hP g hg _ i hi s off hs _ hn; simp [Linked.nullSym, LinkEnv.plain] at hn
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LPackStatic.resolveWith LinkEnv.plain noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have key : ∀ x ∈ LPackStatic.syms, x.unit = none → x ∉ (LPackStatic.resolveWith LinkEnv.plain noInl).syms →
        LPackStatic.objDecls x = [] ∨ LPackStatic.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LPackStatic) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LPackStatic.syms, x.unit = none → x ∉ (LPackStatic.resolveWith LinkEnv.plain noInl).syms →
        (∀ d ∈ LPackStatic.objDecls x, ∀ d' ∈ LPackStatic.objDecls x, d.2.type.quals.cvr = d'.2.type.quals.cvr ∧
          tyCompatIn (fun _ _ => false) (LPackStatic.enumRel d.1 d'.1) d.2.type.ty d'.2.type.ty = true ∧
          d.2.threadLocal = d'.2.threadLocal) ∧
        (∀ d ∈ LPackStatic.funDecls x, ∀ d' ∈ LPackStatic.funDecls x,
          tyCompatIn (fun _ _ => false) (LPackStatic.enumRel d.1 d'.1) (.function d.2.type) (.function d'.2.type) = true) := by
      decide
    intro s h1 h2; rcases h1 with h1 | h1
    · obtain ⟨ho, hf⟩ := key _ h1 rfl h2
      exact ⟨fun d hd d' hd' => ⟨(ho d hd d' hd').1, Linked.compatTy_none (ho d hd d' hd').2.1, (ho d hd d' hd').2.2⟩,
        fun d hd d' hd' => Linked.compatTy_none (hf d hd d' hd')⟩
    · rw [funAliasDef_false (L := LPackStatic) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LPackStatic.syms, x.unit = none →
        (LPackStatic.anyDef x.name = true ∨ LPackStatic.usedExt x.name = true) →
        Linked.nullSym LinkEnv.plain LPackStatic x.name = false →
        Linked.aliasOf? LinkEnv.plain LPackStatic x.name = none →
        x ∈ (LPackStatic.resolveWith LinkEnv.plain noInl).syms := by decide
    intro s h1 hu hn ha; rcases h1 with h1 | h1
    · exact key _ h1 rfl hu hn ha
    · rw [funAliasDef_false (L := LPackStatic) (by decide) s] at h1; cases h1
  · intro P hP f hf hi b hb; obtain rfl := ps_unit hP; simp [unitOf] at hf
    rcases hf with rfl | rfl
    · cases hb
      refine ⟨by decide, fun g hg ho => ?_⟩
      simp [unitOf] at hg; rcases hg with rfl | rfl
      · exact absurd ho (by decide)
      · refine ⟨by decide, fun i hi => ?_⟩
        simp [pDead, pW] at hi; subst hi
        refine ⟨fun s off h => ?_, by decide⟩
        simp [pInitW] at h; obtain ⟨rfl, rfl⟩ := h; decide
    · cases hi

/-- `EXT int w[] __attribute__((weak));` and, in the unused pack body,
`static int *const p = w + 1;`: the flat initialiser has `w` with
addend 4. GCC 11 links it with `w` undefined, emitting neither `p` nor a
relocation for `w`. -/
def wArr : GlobalVar := { gv "w" .external .declaration with attrs := weakA }

def pDeadOff : GlobalVar :=
  { pDead with init := some { typed := .scalar (.mk (.ptrAdd addrW (ex (.intConst 1)) 4 false) ptrTy .rvalue default),
                              flat := #[.addr "w" 4] } }

def LPackNull : Linked :=
  LOf [unitOf #[wArr, pDeadOff] #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0]]

theorem pn_unit {P : Program} (h : P ∈ LPackNull.units) :
    P = unitOf #[wArr, pDeadOff] #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0] :=
  List.mem_singleton.1 h

theorem pn_unit' {u : Nat} {P : Program} (h : LPackNull.units[u]? = some P) :
    P = unitOf #[wArr, pDeadOff] #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0] :=
  pn_unit (List.mem_of_getElem? h)

/-- **A dead static's initialiser is still checked** (`deadInit`): `w + 1`
for the null `w` is arithmetic on a null pointer, so `LPackNull` has no
resolution with `w` undefined, although GCC 11 links it (it emits no
`p`). -/
theorem pack_static_null_refused : ¬ ∃ ch, LPackNull.ResolveOK (undefEnv "w") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.deadInit _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) _ rfl _
    List.mem_cons_self) (by decide)

/-- `static int *const p = (a + 3) - 2;` for an external `int a[2]` in the
unused pack body: the flat form is `a + 4` bytes, inside `a`, but `a + 3`
is undefined (6.5.6p8). -/
def pDeadA : GlobalVar :=
  { pDead with
    init := some {
      typed := .scalar (ex (.ptrAdd aPlus3 (ex (.intConst (-2))) 4 false))
      flat := #[.addr "a" 4] } }

def LDeadA : Linked :=
  LOf [unitOf #[{ gv "a" .external .definition with type := .mk (.array intTy (.fixed 2)) {} none, align := 4 }, pDeadA]
    #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0]]

/-- **Refused** (`deadInit`): the intermediate `a + 3` is undefined though
the final relocation is in bounds, and resolution would drop `p` before
`InitExprsOK` sees it. -/
theorem dead_init_refused : ¬ ∃ ch, LDeadA.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.deadInit _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) _ rfl _
    List.mem_cons_self) (by decide)

/-! ### Dead statics: every check of the emitted objects

An unused inline-only body using the pack, `sq(int n, ...)`, with one
block-scope `static` per check of what an object file holds
(`emittedObj`). Were it emitted, each static would be refused by its
check (`dead_matrix_triggers`; nor is one an alias target,
`aliasDefIn`); GCC 11 at `-O0` emits none of them and
links the unit with `w` and `m` undefined, so resolution accepts it
(`dead_matrix_resolves`). -/

/-- `w` (weak) and `m` (strong) are undefined. -/
def envWM : LinkEnv := ⟨fun x => x == "w" || x == "m", fun _ => false, fun _ => false⟩

def deadAt (name sym : String) (o : Nat) (init : Option GlobalInit) (attrs : SymbolAttrs := {}) : GlobalVar :=
  { gv name .none .definition with
    symbol := sym, type := .mk (.pointer intTy) { const := true } none, align := 8, init, attrs,
    loc := posAt o, declLocs := #[{ kLoc with status := .definition }] }

def addrOfG (s : String) : Ast.Expr :=
  .mk (.addrOf (.mk (.var (.global s)) intTy .lvalue default)) ptrTy .rvalue default

/-- `static int *const p __attribute__((section(".bss"))) = &w;`:
`objSection` (`.bss`). Its initialiser meets `deadInit`, which refuses
any that `nullItems` or `nullTyped` would (`pack_static_null_refused`). -/
def dmSec : GlobalVar :=
  deadAt "p" "p.0" 35 (some { typed := .scalar addrW, flat := #[.addr "w" 0] }) { sectionName := some ".bss" }

/-- `static int *const k __asm__("_end");`: `ldAssign`. -/
def dmEnd : GlobalVar := deadAt "k" "_end" 40 none

/-- `static int *const j __asm__("a b");`: `symSpell`. -/
def dmSpace : GlobalVar := deadAt "j" "a b" 45 none

/-- `static int *const q = &m;`: `weakRefs`, with `m` strong and undefined. -/
def dmRef : GlobalVar := deadAt "q" "q.1" 50 (some { typed := .scalar (addrOfG "m"), flat := #[.addr "m" 0] })

/-- `static int *const r = &__start_my_sec;`: `noBounds`. -/
def dmBound : GlobalVar :=
  deadAt "r" "r.2" 55 (some { typed := .scalar (addrOfG "__start_my_sec"), flat := #[.addr "__start_my_sec" 0] })

/-- `static int *const s __asm__("my_sec");`: `sectionSyms`. -/
def dmSecName : GlobalVar := deadAt "s" "my_sec" 60 none

def UDead : Program :=
  unitOf #[wArr, gv "m" .external .declaration, gv "__start_my_sec" .external .declaration,
      { gv "c" .external .definition with attrs := { sectionName := some "my_sec" } },
      dmSec, dmEnd, dmSpace, dmRef, dmBound, dmSecName]
    #[{ sqVar true with loc := posAt 11 }, mainFd mainRet0]

def LDead : Linked := LOf [UDead]

/-- Each static is dead, and would fail its check were it emitted. -/
theorem dead_matrix_triggers :
    [dmSec, dmEnd, dmSpace, dmRef, dmBound, dmSecName].all (fun g => deadStatic UDead g) = true ∧
      sectionOK false (constObj dmSec.type) ".bss" = false ∧
      Linked.nullSym envWM LDead "w" = true ∧
      ldAssigned.contains dmEnd.symbol = true ∧ symLinkOK dmSpace.linkage dmSpace.symbol = false ∧
      (Linked.nullSym envWM LDead "m" = true ∧ declAttrs UDead "m" = some {}) ∧
      LDead.boundRef envWM UDead "__start_my_sec" = true ∧
      (sectionNames UDead).contains dmSecName.symbol = true ∧
      aliasDefIn UDead dmSec.symbol false = false := by
  decide

theorem dead_unit {P : Program} (h : P ∈ LDead.units) : P = UDead := List.mem_singleton.1 h
theorem dead_unit' {u : Nat} {P : Program} (h : LDead.units[u]? = some P) : P = UDead :=
  dead_unit (List.mem_of_getElem? h)

/-- **The unit resolves** with `w` and `m` undefined (`Linked.Resolves`):
no check sees the dead statics, which resolution drops. -/
theorem dead_matrix_resolves : LDead.Resolves envWM (LDead.resolveWith envWM noInl) := by
  refine ⟨noInl, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro _ P hP; obtain rfl := dead_unit hP; decide; done)
    | (intro P hP; obtain rfl := dead_unit hP; decide; done)
    | (intro u P hP; rcases u with _ | u <;> simp only [LDead, LOf, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hP <;> subst hP <;> decide; done)
    | (intro P hP; obtain rfl := dead_unit hP; intro g hg; simp [UDead, unitOf] at hg;
        (try rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide; done)
    | (intro s h; cases h; done)
    | (intro s ⟨h, _⟩; cases h; done)
    | exact deadInit_of (by decide)
    | skip
  · intro s ⟨_, h2⟩; simp [envWM] at h2
  · intro u P hP g hg t ht; obtain rfl := dead_unit' hP; simp [UDead, unitOf] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wArr, gv, weakA, dmSec, dmEnd, dmSpace, dmRef, dmBound, dmSecName, deadAt] at ht
  · intro u P hP f hf t ht; obtain rfl := dead_unit' hP; simp [UDead, unitOf] at hf
    rcases hf with rfl | rfl <;> simp [sqVar, sqInl, mainFd, fd] at ht
  · intro P hP g hg he i hi s off hs _ _; obtain rfl := dead_unit hP; simp [UDead, unitOf] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact absurd he (by decide)
      | (simp [wArr, gv, weakA, dmSec, dmEnd, dmSpace, dmRef, dmBound, dmSecName, deadAt] at hi; done)
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LDead.resolveWith envWM noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have key : ∀ x ∈ LDead.syms, x.unit = none → x ∉ (LDead.resolveWith envWM noInl).syms →
        LDead.objDecls x = [] ∨ LDead.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LDead) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LDead.syms, x.unit = none → x ∉ (LDead.resolveWith envWM noInl).syms →
        (∀ d ∈ LDead.objDecls x, ∀ d' ∈ LDead.objDecls x, d.2.type.quals.cvr = d'.2.type.quals.cvr ∧
          tyCompatIn (fun _ _ => false) (LDead.enumRel d.1 d'.1) d.2.type.ty d'.2.type.ty = true ∧
          d.2.threadLocal = d'.2.threadLocal) ∧
        (∀ d ∈ LDead.funDecls x, ∀ d' ∈ LDead.funDecls x,
          tyCompatIn (fun _ _ => false) (LDead.enumRel d.1 d'.1) (.function d.2.type) (.function d'.2.type) = true) := by
      decide
    intro s h1 h2; rcases h1 with h1 | h1
    · obtain ⟨ho, hf⟩ := key _ h1 rfl h2
      exact ⟨fun d hd d' hd' => ⟨(ho d hd d' hd').1, Linked.compatTy_none (ho d hd d' hd').2.1, (ho d hd d' hd').2.2⟩,
        fun d hd d' hd' => Linked.compatTy_none (hf d hd d' hd')⟩
    · rw [funAliasDef_false (L := LDead) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LDead.syms, x.unit = none →
        (LDead.anyDef x.name = true ∨ LDead.usedExt x.name = true) →
        Linked.nullSym envWM LDead x.name = false →
        Linked.aliasOf? envWM LDead x.name = none →
        x ∈ (LDead.resolveWith envWM noInl).syms := by decide
    intro s h1 hu hn ha; rcases h1 with h1 | h1
    · exact key _ h1 rfl hu hn ha
    · rw [funAliasDef_false (L := LDead) (by decide) s] at h1; cases h1
  · intro P hP f hf hi b hb; obtain rfl := dead_unit hP; simp [UDead, unitOf] at hf
    rcases hf with rfl | rfl
    · cases hb
      refine ⟨by decide, fun g hg ho => ?_⟩
      simp [UDead, unitOf] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd ho (by decide)
        | (refine ⟨by decide, fun i hi => ?_⟩
           simp [wArr, gv, weakA, dmSec, dmEnd, dmSpace, dmRef, dmBound, dmSecName, deadAt] at hi
           first
             | done
             | (subst hi; refine ⟨fun s off h => ?_, by decide⟩; simp at h; obtain ⟨rfl, rfl⟩ := h; decide))
    · cases hi

/-- A dead `static const int` in section `my_sec` (`deadStatic`) beside a
modifiable `int c` there: GCC 11 emits only `c`, so `my_sec` holds
modifiable data only (`sectionUses`). -/
theorem section_dead_static :
    sectionUses (unitOf #[{ gv "c" .external .definition with attrs := { sectionName := some "my_sec" } },
      { pDead with type := constInt, init := none, attrs := { sectionName := some "my_sec" } }]
      #[{ sqVar true with loc := posAt 11 }]) = [("my_sec", 1)] := by
  decide

/-- A function alias named `main` has no body (`int main(void)
__attribute__((alias("entry")));`): `Linked.mainDefined` does not count it. -/
theorem main_alias_not_defined :
    (LOf [unitOf #[] #[{ mainFd mainRet0 with body := none, attrs := { aliasOf := some "entry" } }]]).mainDefined = false := by
  decide

/-- `LSpaceSym` is refused (`symSpell`). -/
theorem space_sym_refused : ¬ ∃ ch, LSpaceSym.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.symSpell (by decide) _ List.mem_cons_self).1 _ List.mem_cons_self) (by decide)

/-- `LQuoteSym` is refused (`symSpell`). -/
theorem quote_sym_refused : ¬ ∃ ch, LQuoteSym.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.symSpell (by decide) _ List.mem_cons_self).1 _ List.mem_cons_self) (by decide)

/-- **An alias named like a symbol GNU ld assigns is refused**
(`ldAssign`): with `EXT int _end __attribute__((alias("t")));` ld
gives `_end` the end of `.bss`, so another unit's `&_end` is not `&t`. -/
def LLdAssign : Linked := LOf [unitOf #[{ aAlias with symbol := "_end" }, tDef] #[]]

/-- An alias with the assembler name `_DYNAMIC`, which GNU ld makes in
a dynamically linked executable, and another unit comparing it with
its target: GCC's `&a != &t` there is 1, resolution's would be 0. -/
def LLdDynamic : Linked :=
  LOf [unitOf #[{ aAlias with symbol := "_DYNAMIC" }, tDef] #[], unitOf #[aDecl, gv "t" .external .declaration] #[]]

/-- `LLdDynamic` is refused (`ldAssign`). -/
theorem ld_dynamic_refused : ¬ ∃ ch, LLdDynamic.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.ldAssign (by decide) _ List.mem_cons_self).1 _ List.mem_cons_self) (by decide)

/-- `LLdAssign` is refused (`ldAssign`). -/
theorem ld_assign_refused : ¬ ∃ ch, LLdAssign.ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd ((h.ldAssign (by decide) _ List.mem_cons_self).1 _ List.mem_cons_self) (by decide)

/-- **An environment leaving `end` undefined is refused** (`ldEnv`) when
a unit refers to it: GNU ld defines it (`PROVIDE (end = .)`), so a weak
reference to it is not null. With nothing referring to `end`, declared
(`EXT int end __attribute__((weak));` alone) or not (`LP`), GNU ld
emits none, and the environment may leave it undefined; so it may when
a unit defines it (`int end __attribute__((weak)) = 7;`, which GNU ld
keeps). -/
theorem ld_env_refused :
    (¬ ∃ ch, (LWeakSym "end" true).ResolveOK (undefEnv "end") ch) ∧
      (LWeakSym "end" false).LdEnvOK (undefEnv "end") ∧ LP.LdEnvOK (undefEnv "end") ∧
      (LOf [unitOf #[{ gv "end" .external .definition with attrs := weakA }]
        #[mainFd { mainRet0 with body := .expr (ex (.var (.global "end"))) }]]).LdEnvOK (undefEnv "end") := by
  refine ⟨?_, by unfold Linked.LdEnvOK; decide, by unfold Linked.LdEnvOK; decide, by unfold Linked.LdEnvOK; decide⟩
  rintro ⟨ch, h⟩
  exact absurd (h.ldEnv "end" (by decide) (by decide)) (by decide)

/-- A block-scope declaration (storage class as written: none recorded
here, `default`). -/
def blkLoc : DeclLoc := { loc := default, scope := .block, status := .declaration, storage := default }

/-- `int t = 3;` with a block-scope declaration of `t` that the frontend
gave a section (`section("us")`), merged into `t`. -/
def tBlockSec : GlobalVar :=
  { gv "t" .external .definition with attrs := { sectionName := some "us" }, declLocs := #[blkLoc] }

/-- `int t(void) { ... }` and a block-scope declaration
`a(void) __attribute__((alias("t")))` in `main`, which the frontend
records as an alias definition of `a`. -/
def aBlockAlias : FunctionDecl :=
  { fd "a" .external .external none with type := mainTy, attrs := { aliasOf := some "t" }, declLocs := #[blkLoc] }

/-- **A section or an alias on an entity with a block-scope declaration
is refused** (`blockAttrs`): GCC rejects the section there and ignores
the alias, and the AST does not say which declaration supplied it. -/
theorem block_attrs_refused :
    (¬ ∃ ch, (LOf [unitOf #[tBlockSec] #[]]).ResolveOK LinkEnv.plain ch) ∧
      ¬ ∃ ch, (LOf [unitOf #[] #[{ sqExt with symbol := "t", name := "t" }, aBlockAlias]]).ResolveOK
        LinkEnv.plain ch := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨ch, h⟩
  · exact absurd ((h.blockAttrs 0 _ rfl).1 _ List.mem_cons_self (by decide) (by decide) (by decide)).2
      (by decide)
  · exact absurd ((h.blockAttrs 0 _ rfl).2 _ (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)
      (by decide)).1 (by decide)

/-- `int t(void) { return 4; }` and `_Noreturn int a(void)
__attribute__((alias("t")));`. -/
def UNoretAlias : Program :=
  unitOf #[] #[{ sqExt with symbol := "t", name := "t" },
    { fd "a" .external .external none with type := mainTy, attrs := { aliasOf := some "t" }, noreturn := true }]

/-- **A `_Noreturn` alias of a target not declared so is refused**:
resolution would make every call of `t`, a direct one too, a call of a
`_Noreturn` function, whose return GCC does not make undefined. -/
theorem alias_noreturn_refused : ¬ ∃ ch, (LOf [UNoretAlias]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.aliasNoreturn 0 _ rfl _ (List.mem_cons_of_mem _ List.mem_cons_self) "t" rfl (by decide)
    (by decide)) (by decide)

/-- `const int x[2][2]` (the frontend puts `const` on the innermost
element) and a modifiable `int y` in one section. -/
def x2d : QualType :=
  .mk (.array (.mk (.array (.mk (.int .int) { const := true } none) (.fixed 2)) {} none) (.fixed 2)) {} none

def LSec2d : Linked :=
  LOf [unitOf #[{ gv "x" .external .definition with type := x2d, align := 4, attrs := { sectionName := some "S" } },
    { gv "y" .external .definition with attrs := { sectionName := some "S" } }] #[]]

/-- **A two-dimensional `const` array is read-only data**, through every
dimension, so with a modifiable object in its section it is a section
type conflict (GCC rejects it): refused. -/
theorem section_2d_const_refused : roObj x2d = true ∧ ¬ ∃ ch, LSec2d.ResolveOK LinkEnv.plain ch := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ch, h⟩
  exact absurd (h.sectionKinds _ List.mem_cons_self _ List.mem_cons_self _
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl) (by decide)

/-- An inline-only `sq` that `main` calls, whose external definition is
the environment's (no unit defines it). -/
def LInlForeign : Linked := LOf [U0]

/-- **An inline-only definition whose external definition is foreign is
refused** when a unit may call it: a call of the copy would skip the
checks a call of the environment's `sq` makes (its type, 6.2.7p2; its
contract, a `_Noreturn` one). The same when a unit's weak `sq` is
overridden by the environment. -/
theorem inline_foreign_refused :
    (¬ ∃ ch, LInlForeign.ResolveOK LinkEnv.plain ch) ∧
      ¬ ∃ ch, (LOf [U0, unitOf #[] #[{ sqExt with attrs := weakA }]]).ResolveOK (overEnv "sq") ch := by
  constructor
  · rintro ⟨ch, h⟩
    exact absurd (h.inlineExt 0 _ rfl _ List.mem_cons_self rfl (by decide) (by decide)).1 (by decide)
  · rintro ⟨ch, h⟩
    exact absurd (h.inlineExt 0 _ rfl _ List.mem_cons_self rfl (by decide) (by decide)).2 (by decide)

/-! ### An undefined weak reference at startup -/

/-- The one unit of `LP`. -/
theorem lp_unit {P : Program} (h : P ∈ LP.units) : P = unitOf #[wDecl, pW] #[] := List.mem_singleton.1 h
theorem lp_unit' {u : Nat} {P : Program} (h : LP.units[u]? = some P) : P = unitOf #[wDecl, pW] #[] :=
  lp_unit (List.mem_of_getElem? h)

/-- `int *p = &w;` with `w` weak and undefined resolves. -/
theorem weak_p_ok : LP.ResolveOK (undefEnv "w") noInl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro _ P hP; obtain rfl := lp_unit hP; decide; done)
    | (intro P hP; obtain rfl := lp_unit hP; decide; done)
    | (intro u P hP; obtain rfl := lp_unit' hP; decide; done)
    | (intro u P hP f hf; obtain rfl := lp_unit' hP; simp [unitOf] at hf; done)
    | (intro P hP f hf; obtain rfl := lp_unit hP; simp [unitOf] at hf; done)
    | exact deadInit_of (by decide)
    | skip
  · intro s ⟨_, h2⟩; simp [undefEnv] at h2
  · intro u P hP; obtain rfl := lp_unit' hP
    refine ⟨fun g hg _ _ hb => ?_, fun f hf => by simp [unitOf] at hf⟩
    simp [unitOf] at hg; rcases hg with rfl | rfl <;> exact absurd hb (by decide)
  · intro u P hP g hg t ht; obtain rfl := lp_unit' hP
    simp [unitOf] at hg; rcases hg with rfl | rfl <;> simp [wDecl, pW, gv, weakA] at ht
  · intro s h; simp [undefEnv] at h
  · intro u P hP; obtain rfl := lp_unit' hP; exact visOK_of (by decide) (by decide)
  · intro P hP g hg _ i hi s off hs _ _; obtain rfl := lp_unit hP
    simp [unitOf] at hg; rcases hg with rfl | rfl
    · simp [wDecl, gv] at hi
    · simp [pW] at hi; subst hi; simp [pInitW] at hs; exact hs.2
  · intro u P hP g hg _ i hi e he _; obtain rfl := lp_unit' hP
    simp [unitOf] at hg; rcases hg with rfl | rfl
    · simp [wDecl, gv] at hi
    · simp [pW] at hi; subst hi; simp [pInitW, staticScalars] at he; subst he; rfl
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LP.resolveWith (undefEnv "w") noInl).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have key : ∀ x ∈ LP.syms, x.unit = none → x ∉ (LP.resolveWith (undefEnv "w") noInl).syms →
        LP.objDecls x = [] ∨ LP.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LP) (by decide) s] at h1; cases h1
  · have hs : LP.syms = [⟨none, "w"⟩, ⟨none, "p"⟩] := by decide
    have hk : ⟨none, "p"⟩ ∈ (LP.resolveWith (undefEnv "w") noInl).syms := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · rw [hs] at h1; simp at h1; rcases h1 with rfl | rfl
      · have ho : LP.objDecls ⟨none, "w"⟩ = [(0, wDecl)] := rfl
        have hf : LP.funDecls ⟨none, "w"⟩ = [] := rfl
        rw [ho, hf]
        refine ⟨fun d hd d' hd' => ?_, fun d hd => by cases hd⟩
        simp at hd hd'; subst hd hd'
        exact ⟨rfl, Linked.compatTy_none (by decide), rfl⟩
      · exact absurd hk h2
    · rw [funAliasDef_false (L := LP) (by decide) s] at h1; cases h1
  · intro u P hP; obtain rfl := lp_unit' hP
    refine ⟨fun g hg _ hw => ?_, fun f hf => by simp [unitOf] at hf⟩
    simp [unitOf] at hg; rcases hg with rfl | rfl <;> simp [wDecl, pW, gv, weakA] at hw ⊢
  · have key : ∀ x ∈ LP.syms, x.unit = none → Linked.nullSym (undefEnv "w") LP x.name = false →
        x ∈ (LP.resolveWith (undefEnv "w") noInl).syms := by decide
    intro s h1 _ hn _; rcases h1 with h1 | h1
    · exact key _ h1 rfl hn
    · rw [funAliasDef_false (L := LP) (by decide) s] at h1; cases h1
  · intro u P hP g hg hd hdr; obtain rfl := lp_unit' hP
    simp [unitOf] at hg; rcases hg with rfl | rfl <;> simp_all [Linked.dropped, wDecl, pW, gv, weakA]

/-- Its resolution: `w` is gone, `p` holds eight zero bytes. -/
def LP' : Linked := LP.resolveWith (undefEnv "w") noInl

theorem lp'_wf : LP'.WF := by
  have hs : LP'.syms = [⟨none, "p"⟩] := by decide
  have hfd : (LP'.funDecls ⟨none, "p"⟩).isEmpty = true := by decide
  have hfD : (LP'.funDefs ⟨none, "p"⟩).isEmpty = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => by unfold LP' Linked.resolveWith; split <;> rfl⟩
  · decide
  all_goals first
    | (apply tlsNoRef_of; decide)
    | (intro s hs'; rw [hs, List.mem_singleton] at hs'; subst hs')
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro d hd; simp [List.isEmpty_iff.1 hfd] at hd; done)
    | (intro d hd; simp [List.isEmpty_iff.1 hfD] at hd; done)
    | (have key : ∀ d ∈ LP'.objDecls ⟨none, "p"⟩, ∀ d' ∈ LP'.objDecls ⟨none, "p"⟩,
          d.2.type.quals.cvr = d'.2.type.quals.cvr ∧ tyCompatIn (fun _ _ => false) (LP'.enumRel d.1 d'.1) d.2.type.ty d'.2.type.ty = true := by
        decide
       intro d hd d' hd'; exact ⟨(key d hd d' hd').1, Linked.compatTy_none (key d hd d' hd').2⟩)
    | (intro d hd _
       have key : ∀ d ∈ LP'.objDecls ⟨none, "p"⟩, (objSize LP'.target (LP'.comps d.1) (LP'.enums d.1) d.2.type.ty).isSome := by
         decide
       exact key d hd)
    | (have key : ∀ d ∈ LP'.objDecls ⟨none, "p"⟩, ∀ d' ∈ LP'.objDecls ⟨none, "p"⟩,
          objSize LP'.target (LP'.comps d.1) (LP'.enums d.1) d.2.type.ty = objSize LP'.target (LP'.comps d'.1) (LP'.enums d'.1) d'.2.type.ty := by
        decide
       intro d hd d' hd' n n' h1 h2; rw [key d hd d' hd', h2] at h1; exact (Option.some.inj h1).symm)
    | (intro d _ i _ sym off _ b s' _ hb d' hd'
       have key : ∀ s' ∈ LP'.syms, ∀ d' ∈ LP'.objDecls s', d'.2.threadLocal = false := by decide
       exact key s' (List.mem_of_getElem? hb) d' hd')
    | exact deadInit_of (by decide)
    | skip

/-- `p`'s startup block: the eight zero bytes of its resolved
initialiser, shared at `0x1000`. -/
def pBlk : Block :=
  { size := 8, align := 8, contents := fun i => (List.replicate 8 (.int 0 : AByte)).getD i .undef, alive := true,
    addr := some 4096, exposed := true, born := 0, died := none, shared := true, kind := .object true,
    owner := .unit, ty := LP'.declTy 0 pW.type }

def mP₀ : Mem :=
  { blocks := fun b => if b = 0 then some pBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none,
    ambRep := id, vaLive := fun _ _ => false }

/-- ... with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def mP : Mem := { mP₀ with handoffViews := [mP₀.sharedView] }

theorem mP_init : InitMem LP' mP := by
  have hs : LP'.syms = [⟨none, "p"⟩] := by decide
  have hst : LP'.strs = [] := by decide
  have hg : SemTestsMainArgv.Grid mP := by
    intro b blk hb
    rcases b with _ | b <;> simp [mP, mP₀, pBlk] at hb <;> subst hb <;> simp
  refine ⟨by rw [hs, hst]; decide, rfl, ?_, fun i x h => by simp [hst] at h, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, ⟨_, SemTestsMainArgv.consistent_grid _ hg rfl⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_,
    fun b blk h => by
      rcases b with _ | b <;> simp [mP, mP₀] at h <;> subst h <;>
        exact (Linked.loaderDataOf_nil (by unfold LP' Linked.resolveWith; split <;> rfl) _).symm,
    rfl, rfl, fun b blk h ho _ => by
      rcases b with _ | b <;> simp [mP, mP₀] at h <;> subst h <;> simp [pBlk, Block.isObject] at ho,
    fun b blk h => by rcases b with _ | b <;> simp [mP, mP₀] at h <;> subst h <;> rfl⟩
  · intro b s h
    rw [hs] at h
    rcases b with _ | b
    · cases h
      exact ⟨pBlk, rfl, .objUnit rfl rfl rfl rfl rfl rfl rfl (fun _ => by simp [pBlk]) rfl, rfl, rfl, rfl⟩
    · simp at h
  · intro b h1 h2; rw [hs, hst] at h1; rcases b with _ | b <;> simp [mP, mP₀] at h1 h2
  · intro b h; rcases b with _ | b <;> simp [mP, mP₀] at h ⊢
  · intro b blk h; rcases b with _ | b <;> simp [mP, mP₀, pBlk] at h <;> subst h <;> intro h <;> cases h
  · intro b blk h
    rcases b with _ | b <;> simp [mP, mP₀] at h
    subst h; simp only [pBlk, true_iff]; exact .sym (s := ⟨none, "p"⟩) (by rw [hs]; rfl) rfl (Linked.loaderDataOf_nil rfl _)
  · intro b blk h; rcases b with _ | b <;> simp [mP, mP₀] at h <;> subst h <;> rfl
  · intro b blk h; rcases b with _ | b <;> simp [mP, mP₀] at h <;> subst h <;> rfl
  · intro b blk h; rcases b with _ | b <;> simp [mP, mP₀] at h <;> subst h <;> rfl
  · intro b blk h; rcases b with _ | b <;> simp [mP, mP₀] at h <;> subst h <;> rfl

/-- **An undefined weak reference starts, and is null**: the units of
`int *p = &w;` with `w` weak and undefined resolve (`weak_p_ok`), the
resolution links, `mP` is a startup memory of it (so the open semantics
has an initial state, `openInitA`), and `p` loads there as the null
pointer (C17 6.3.2.3p3). The initial state is `.wait` when the typed
initialiser is defined (`StartupOK`) and `.wrong` otherwise; which one
is not shown here (it needs every evaluation of the typed initialiser,
which belongs with the executable stepper), only that the memory is
built and holds the null pointer. -/
theorem weak_p_starts_null :
    (∃ c, openInitA (undefEnv "w") LP c ∧ c.1 = LP') ∧ LP'.blockOf ⟨none, "p"⟩ = some 0 ∧
      ∃ m', mP.Load .ptr 8 (.blk 0 0 .whole) 0 0 m' (.ptr (.addr 0)) := by
  refine ⟨?_, by decide, ?_⟩
  · by_cases hs : StartupOK LP' mP
    · exact ⟨(LP', .wait [] mP, []), ⟨⟨noInl, weak_p_ok, rfl⟩, lp'_wf, rfl, mP, mP_init, .inl ⟨hs, rfl⟩⟩, rfl⟩
    · exact ⟨(LP', .wrong, []), ⟨⟨noInl, weak_p_ok, rfl⟩, lp'_wf, rfl, mP, mP_init, .inr ⟨hs, rfl⟩⟩, rfl⟩
  · refine ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide)
      (Nat.dvd_zero 8))) rfl (.ptrInts (m' := mP) rfl ?_ rfl ?_)⟩
    · iterate 8 (refine .other (fun p i h => by cases h) ?_)
      exact .nil
    · show Mem.IntToPtr _ 0 _
      refine .none ?_
      rintro b blk a ⟨hb, -, -, -, ha, h0, -⟩
      rcases b with _ | b <;> simp [mP, mP₀, pBlk] at hb <;> subst hb
      simp at ha; subst ha; simp at h0

/-- `main` naming the inline-only `sq` without calling it (`(void) sq;`, the
designator decayed). -/
def sqDecay : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "sq")) fnTy .lvalue default) false false []) fnPtrTy .rvalue default

def mainNamesSq : FunctionDecl := mainFd { mainRet0 with body := .expr sqDecay }

/-- **Only a direct call may use the copy** (`directlyCalled`): `main`
calling `sq()` is one; `main` naming `sq` (as `int (*p)(void) = sq;`
would) is not, though `sq` is a reference of its body, so `inlineExt`
does not refuse that unit for a foreign `sq`. -/
theorem addr_only_not_called :
    LMix.directlyCalled LinkEnv.plain 0 U0 "sq" = true ∧
      (LOf [unitOf #[] #[sqInl, mainNamesSq]]).directlyCalled LinkEnv.plain 0 (unitOf #[] #[sqInl, mainNamesSq]) "sq" =
        false ∧
      (usedSyms (unitOf #[] #[sqInl, mainNamesSq])).contains "sq" = true := by
  decide

/-- `inline int v(int n, ...) { sq(); return __builtin_va_arg_pack_len(); }`,
variadic and inline-only, the only caller of the inline-only `sq`, with
the builtin or without it. -/
def vInl (pack : Bool) : FunctionDecl :=
  { sqInl (.block #[] #[.expr callSq, if pack then packBody else .ret (some (ex (.intConst 0)))]) with
    symbol := "v", name := "v", type := .mk intTy [] true true }

def UVar (pack : Bool) : Program := unitOf #[] #[sqInl, vInl pack]

/-- `UVar` with a `main` calling `v`. -/
def UVarCalled (pack : Bool) : Program :=
  unitOf #[] #[sqInl, vInl pack, mainFd { mainRet0 with body := .expr (ex (.call (.mk (.conv .functionDecay
    (.mk (.var (.global "v")) fnTy .lvalue default) false false []) fnPtrTy .rvalue default) #[] mainTy false)) }]

/-- **The body of an inline-only definition GCC emits nothing for calls
nothing** (`directlyCalled`, `bodyDead`), so `inlineExt` does not refuse
a foreign `sq` that only it calls: one nothing calls, with
`__builtin_va_arg_pack_len()` or without it (an unused `helper`; GCC
11.5 emits no reference to `sq`). Once `main` calls `v`, `v` calls `sq`,
with the builtin too: no call of the model uses that body
(`inlineUsable`), but GCC inlines it (`always_inline`) and at `-O0`
the inlined body refers to `sq` (`U sq`). -/
theorem variadic_inline_not_caller :
    (LOf [UVar true]).directlyCalled LinkEnv.plain 0 (UVar true) "sq" = false ∧
      (LOf [UVar false]).directlyCalled LinkEnv.plain 0 (UVar false) "sq" = false ∧
      (LOf [UVarCalled true]).directlyCalled LinkEnv.plain 0 (UVarCalled true) "sq" = true ∧
      (LOf [UVarCalled false]).directlyCalled LinkEnv.plain 0 (UVarCalled false) "sq" = true := by
  decide

/-- `inline int helper(void) { return sq(); }`, inline-only. -/
def helperInl : FunctionDecl := { sqInl (.ret (some callSq)) with symbol := "helper", name := "helper", loc := posAt 60 }

def callHelper : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "helper")) fnTy .lvalue default) false false [])
    fnPtrTy .rvalue default) #[] mainTy false)

/-- An inline-only `sq` that only calls itself. -/
def sqRec : FunctionDecl := { sqInl (.ret (some callSq)) with loc := posAt 11 }

/-- `helper` as an unreferenced `static inline` function. -/
def helperStatic : FunctionDecl := { helperInl with linkage := .internal, definition := .internal }

/-- **Liveness follows reference chains from what GCC emits** (`liveFns`):
`sq`'s only caller is an uncalled inline-only `helper`, so neither body
is emitted and `sq`'s `k` is dead (GCC 11.5 at `-O0` and `-O2`); once
`main` calls `helper`, both are live. An unreferenced `static` (here
`static inline`) `helper` counts as emitted (`rootFn`: the frontend
merges `isInline` over the declarations), so `k` is live, the
conservative direction. A call of `sq` in its own body keeps nothing. -/
theorem inline_chain_dead :
    deadStatic (unitOf #[kStatic] #[sqAt, helperInl]) kStatic = true ∧
      deadStatic (unitOf #[kStatic] #[sqAt, helperStatic]) kStatic = false ∧
      deadStatic (unitOf #[kStatic] #[sqAt, helperInl, mainFd { mainRet0 with body := .expr callHelper }])
        kStatic = false ∧
      deadStatic (unitOf #[kStatic] #[sqAt, helperStatic, mainFd { mainRet0 with body := .expr callHelper }])
        kStatic = false ∧
      deadStatic (unitOf #[kStatic] #[sqRec]) kStatic = true := by
  decide

/-- `static int (*const p)(void) = helper;` in the uncalled inline-only
`sq` (`p.0`, at offset 35), and `static const int k2` in the inline-only
`helper` (at offset 70; `helper` at 60). -/
def pHelperInit : GlobalInit :=
  { typed := .scalar (.mk (.conv .functionDecay (.mk (.var (.global "helper")) fnTy .lvalue default) false false [])
      fnPtrTy .rvalue default),
    flat := #[.addr "helper" 0] }

def pHelper : GlobalVar := { pDead with type := fnPtrTy, init := some pHelperInit }

def k2Static : GlobalVar := { kStatic with name := "k2.0", symbol := "k2.0", loc := posAt 70 }

def helperAt : FunctionDecl := { sqInl with symbol := "helper", name := "helper", loc := posAt 60 }

/-- **A static of a body GCC does not emit refers to nothing**
(`liveFns`): `sq` is uncalled, so its `p` is not emitted and its
reference to `helper` keeps nothing; `helper`'s `k2` is dead. -/
theorem owner_static_dead :
    deadStatic (unitOf #[pHelper, k2Static] #[sqAt, helperAt]) k2Static = true ∧
      deadStatic (unitOf #[pHelper, k2Static] #[sqAt, helperAt, mainFd { mainRet0 with body := .expr callSq }])
        k2Static = false := by
  decide

/-- `int (*p)(void) = sq;` -/
def pSqInit : GlobalInit :=
  { typed := .scalar (.mk (.conv .functionDecay (.mk (.var (.global "sq")) fnTy .lvalue default) false false [])
      fnPtrTy .rvalue default),
    flat := #[.addr "sq" 0] }

/-- `sq` decayed to a pointer, in a body: `p = sq` without a call. -/
def addrSq : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "sq")) fnTy .lvalue default) false false []) fnPtrTy .rvalue default

def pSq : GlobalVar := { gv "p" .external .definition with type := fnPtrTy, align := 8, init := some pSqInit }

/-- **An address-only use keeps the inline body's statics** (`liveFns`,
`bodyDead`): GCC 11.5 at `-O2 -fno-pie` may emit the block-scope statics
of an inline-only `sq` for `int (*p)(void) = sq;` alone, so `k` counts,
as for a call. It emits no definition of `sq`: `p` holds a relocation
to the external `sq`, which the link must define (C17 6.9p5,
`weakRefs`). This test checks the statics' liveness only, and the
address is no direct call (`directlyCalled`, `addr_only_not_called`). -/
theorem address_use_inline_live :
    deadStatic (unitOf #[kStatic, pSq] #[sqAt]) kStatic = false ∧
      deadStatic (unitOf #[kStatic] #[sqAt, mainFd { mainRet0 with body := .expr addrSq }]) kStatic = false ∧
      deadStatic (unitOf #[kStatic] #[sqAt, mainFd { mainRet0 with body := .expr callSq }]) kStatic = false := by
  decide

/-- `int *p = &a;` in a unit declaring the alias `a` of `t`. -/
def addrA : Ast.Expr := .mk (.addrOf (.mk (.var (.global "a")) intTy .lvalue default)) ptrTy .rvalue default

def pAInit : GlobalInit := { typed := .scalar addrA, flat := #[.addr "a" 0] }

def pA : GlobalVar := { gv "p" .external .definition with type := ptrTy, align := 8, init := some pAInit }

/-- **An alias in a static initialiser is renamed in both forms**: unit
1's `p = &a` becomes `&t`, typed and flattened, so the relocation and the
typed initialiser agree. -/
theorem alias_static_init_renamed :
    (((LOf [unitOf #[aAlias, tDef] #[], unitOf #[aDecl, pA] #[]]).resolveWith LinkEnv.plain noInl).units[1]?.bind
      fun P => (P.globals.toList.find? (·.symbol == "p")).bind fun g => g.init.map fun i =>
        (i.flat.toList, (staticScalars i.typed).flatMap exprRefs)) = some ([.addr "t" 0], ["t"]) := by
  decide

/-- `inline int g(void) { return 2; }` and `sq` calling it. -/
def gInl : FunctionDecl := { sqInl (.ret (some (ex (.intConst 2)))) with name := "g", symbol := "g" }

def callG : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "g")) fnTy .lvalue default) false false []) fnPtrTy .rvalue
    default) #[] mainTy false)

/-- **The references in a copy are resolved too** (`inlineCopy`): with
every call using the copies, `sq@inline` calls `g@inline`. -/
theorem copy_refs_mapped :
    refsOf ((((LOf [unitOf #[] #[gInl, sqInl (.ret (some callG)), mainSq]]).resolveWith LinkEnv.plain
      allInl).funDefIn 0 "sq@inline").map (·.2.body)) = ["g@inline"] := by
  decide

/-- `inline __attribute__((weak)) int f(void);`, a declaration only, that
`main` calls. -/
def fWeakInlDecl : FunctionDecl :=
  { fd "f" .external .none none with type := mainTy, isInline := true, attrs := weakA }

def callF : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global "f")) fnTy .lvalue default) false false []) fnPtrTy .rvalue
    default) #[] mainTy false)

/-- **A referenced weak inline declaration is refused too**: GCC ignores
`weak` on it, so with no definition the reference is strong and does not
link, whereas resolution would make it null. -/
theorem weak_inline_decl_refused :
    ¬ ∃ ch, (LOf [unitOf #[] #[fWeakInlDecl, mainFd { mainRet0 with body := .ret (some callF) }]]).ResolveOK
      (undefEnv "f") ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.weakInline 0 _ rfl _ List.mem_cons_self (by decide) rfl) (by decide)

/-- A weak `g` calling the inline-only `sq`, overridden by unit 1's `g`. -/
def gCallsSq (weak : Bool) : FunctionDecl :=
  { fd "g" .external .external (some { mainRet0 with body := .ret (some callSq) }) with
    type := mainTy, attrs := { weak := weak } }

def UDropCall : Program := unitOf #[] #[sqInl, gCallsSq true]

/-- **A call in a dropped weak body is no direct call** (`directlyCalled`):
resolution removes that body, so no call can use the copy. -/
theorem dropped_caller_not_called :
    (LOf [UDropCall]).directlyCalled LinkEnv.plain 0 UDropCall "sq" = true ∧
      (LOf [UDropCall, unitOf #[] #[gCallsSq false]]).directlyCalled LinkEnv.plain 0 UDropCall "sq" = false := by
  decide

/-! ### Startup of both resolutions -/

/-- The startup block of the `b`-th symbol `s` of units whose symbols are
all functions they define: shared, exposed and at `0x1000 * (b + 1)`
when external. -/
def symBlk (L : Linked) (b : Nat) (s : Sym) : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true,
    addr := if s.unit.isNone then some (4096 * (b + 1)) else none, exposed := s.unit.isNone, born := 0,
    died := none, shared := s.unit.isNone, kind := .function ((L.funDefs s).head?.map (·.1)) s.name, owner := .unit,
    ty := .untyped }

/-- A startup memory of such units: one block per symbol. -/
def startMem₀ (L : Linked) : Mem :=
  { blocks := fun b => (L.syms[b]?).map (symBlk L b), next := L.syms.length, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none,
    ambRep := id, vaLive := fun _ _ => false }

/-- ... with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def startMem (L : Linked) : Mem := { startMem₀ L with handoffViews := [(startMem₀ L).sharedView] }

theorem startMem_grid (L : Linked) (hl : L.syms.length < 999) : SemTestsMainArgv.Grid (startMem L) := by
  intro b blk hb
  simp only [startMem, startMem₀, Option.map_eq_some_iff] at hb
  obtain ⟨s, hs, rfl⟩ := hb
  have := (List.getElem?_eq_some_iff.1 hs).1
  refine ⟨?_, by simp [symBlk], by simp [symBlk], fun a ha => ?_⟩
  · exact Nat.lt_of_lt_of_le this (by omega)
  simp only [symBlk] at ha
  split at ha <;> simp_all

theorem startMem_init (L : Linked) (hf : ∀ s ∈ L.syms, ∃ u f body, L.funDefs s = [(u, f, body)])
    (hstr : L.strs = []) (hl : L.syms.length < 999) (hlo : L.loaderObjs = []) : InitMem L (startMem L) := by
  refine ⟨by simp [startMem, startMem₀, hstr], rfl, ?_, fun i x h => by simp [hstr] at h, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, ⟨_, SemTestsMainArgv.consistent_grid _ (startMem_grid L hl) rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, fun b blk h => by
      simp only [startMem, startMem₀, Option.map_eq_some_iff] at h
      obtain ⟨s, -, rfl⟩ := h
      exact (Linked.loaderDataOf_nil hlo b).symm, rfl, by rw [hlo]; rfl, fun b blk h _ _ => by
      simp only [startMem, startMem₀, Option.map_eq_some_iff] at h
      obtain ⟨s, -, rfl⟩ := h
      exact trivial, fun b blk h => by
      simp only [startMem, startMem₀, Option.map_eq_some_iff] at h
      obtain ⟨s, -, rfl⟩ := h
      rfl⟩
  · intro b s h
    obtain ⟨u, f, body, hd⟩ := hf s (List.mem_of_getElem? h)
    exact ⟨symBlk L b s, by simp [startMem, startMem₀, h], .fnUnit hd (by simp [symBlk, hd]) rfl rfl rfl rfl, rfl, rfl, rfl⟩
  · intro b h1 h2; simp [startMem, startMem₀, hstr] at h1 h2; omega
  · intro b h; simp only [startMem, startMem₀] at h ⊢; simp [List.getElem?_eq_none (by omega : L.syms.length ≤ b)]
  · intro b blk h; simp only [startMem, startMem₀, Option.map_eq_some_iff] at h; obtain ⟨s, -, rfl⟩ := h; intro h; cases h
  · intro b blk h
    simp only [startMem, startMem₀, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    constructor
    · intro hsh; simp only [symBlk, Option.isNone_iff_eq_none] at hsh; exact .sym hs hsh (Linked.loaderDataOf_nil hlo _)
    · intro hr
      cases hr with
      | sym h' hu _ => rw [hs] at h'; cases h'; simp [symBlk, hu]
      | env h' ho => simp [startMem, startMem₀, hs] at h'; subst h'; cases ho
      | word _ h' _ hw =>
        simp only [startMem, startMem₀, Option.map_eq_some_iff] at h'
        obtain ⟨s', -, rfl⟩ := h'
        obtain ⟨p, hp, -⟩ := hw
        simp [Mem.getBytes, symBlk, List.range_succ, Mem.wholePtr] at hp
  · intro b blk h; simp only [startMem, startMem₀, Option.map_eq_some_iff] at h; obtain ⟨s, -, rfl⟩ := h; rfl
  · intro b blk h; simp only [startMem, startMem₀, Option.map_eq_some_iff] at h; obtain ⟨s, -, rfl⟩ := h
    simp only [symBlk]; cases s.unit <;> rfl
  · intro b blk h; simp only [startMem, startMem₀, Option.map_eq_some_iff] at h; obtain ⟨s, -, rfl⟩ := h
    simp only [symBlk]
  · intro b blk h; simp only [startMem, startMem₀, Option.map_eq_some_iff] at h; obtain ⟨s, -, rfl⟩ := h; rfl

theorem grid_allocArg (m : Mem) (n al : Nat) (c : Nat → AByte) (a : Nat) (h : SemTestsMainArgv.Grid m)
    (hn : m.next < 1000) (hs : n ≤ 4096) (ha : 4096 % al = 0) (hA : a = 4096 * (m.next + 1)) :
    SemTestsMainArgv.Grid (m.allocArg n al c a).1 := by
  intro b blk hb
  simp only [Mem.allocArg, Mem.update] at hb
  by_cases hb' : b = m.next
  · subst hb'; simp only [↓reduceIte] at hb; cases hb; simp [hn, hs, ha, hA]
  · simp only [hb', ↓reduceIte] at hb; exact h b blk hb

/-- The argument memory of `startMem L` with no arguments: `argv` after
the symbols' blocks. -/
def argMem (L : Linked) : Mem := ((startMem L).allocArg 8 8 (argvBytes []) (4096 * (L.syms.length + 1))).1

/-- **Both resolutions of `LMix` start and boot**: from the startup
memory `startMem` with no arguments, each is an initial state of the
closed semantics of the units (`closedInitA`, with the resolution it
carries), and the closed semantics boots `main` from it. -/
theorem mix_boots (E : EnvSpec) (ch : LinkChoice) (hch : ch = allInl ∨ ch = noInl) :
    closedInitA LinkEnv.plain LMix (LMix.resolveWith LinkEnv.plain ch, .start (startMem (LMix.resolveWith LinkEnv.plain ch)) []) ∧
      ∃ c', (closedLTSA E).step (LMix.resolveWith LinkEnv.plain ch, .start (startMem (LMix.resolveWith LinkEnv.plain ch)) [])
        none c' := by
  have hf : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms,
      ∃ u f body, (LMix.resolveWith LinkEnv.plain ch).funDefs s = [(u, f, body)] := by
    have h1 : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms, ((LMix.resolveWith LinkEnv.plain ch).funDefs s).length = 1 := by
      rcases hch with rfl | rfl <;> decide
    intro s hs
    have := h1 s hs
    rcases hd : (LMix.resolveWith LinkEnv.plain ch).funDefs s with _ | ⟨⟨u, f, b⟩, _ | _⟩ <;> simp_all
  have hstr : (LMix.resolveWith LinkEnv.plain ch).strs = [] := by rcases hch with rfl | rfl <;> decide
  have hl : (LMix.resolveWith LinkEnv.plain ch).syms.length = 3 := by rcases hch with rfl | rfl <;> decide
  have ho : ∀ s ∈ (LMix.resolveWith LinkEnv.plain ch).syms, (LMix.resolveWith LinkEnv.plain ch).objDefs s = [] := by
    rcases hch with rfl | rfl <;> decide
  have hg := grid_allocArg (startMem (LMix.resolveWith LinkEnv.plain ch)) 8 8 (argvBytes []) _
    (startMem_grid _ (by omega)) (by simp [startMem, startMem₀, hl]) (by decide) (by decide) rfl
  have hm : ArgsMem (startMem (LMix.resolveWith LinkEnv.plain ch)) [] (argMem (LMix.resolveWith LinkEnv.plain ch))
      ((startMem (LMix.resolveWith LinkEnv.plain ch)).next) :=
    .mk .nil ⟨_, SemTestsMainArgv.consistent_grid _ hg rfl⟩ (SemTestsMainArgv.keeps_grid _ _ hg rfl)
  have hs : StartupOK (LMix.resolveWith LinkEnv.plain ch) (argMem (LMix.resolveWith LinkEnv.plain ch)) :=
    ⟨fun s hs d hd => by simp [ho s hs] at hd, fun s hs d hd => by simp [ho s hs] at hd⟩
  refine ⟨⟨rfl, by decide, by decide, ⟨ch, mix_ok ch hch, rfl⟩, mix_links ch hch, _, [],
    startMem_init (LMix.resolveWith LinkEnv.plain ch) hf hstr (by omega) (by rcases hch with rfl | rfl <;> rfl), by unfold ProgArgs.OK; decide,
    ⟨_, _, hm⟩, rfl⟩, ?_⟩
  rcases hch with rfl | rfl
  all_goals
    exact ⟨(_, .run _ []), rfl, (CStep.boot (E := E) hm hs ⟨_, _, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl⟩ .nil :)⟩

/-- Rewriting a unit's references keeps the `erasedVM` marker of
`sizeofType` and `alignofType` (lean-c-frontend#386), which the intake
refuses (`slice.vla`), so that no linked unit loses it. -/
theorem mapNode_keeps_erasedVM (r : RefMap) (loc : SrcPos) (t : QualType) (v : Nat) :
    mapNode r loc (.sizeofType t v true) = .sizeofType t v true ∧
      mapNode r loc (.alignofType t v true) = .alignofType t v true := ⟨rfl, rfl⟩

end VerifiedCC.C.SemTestsLinkAttrs
