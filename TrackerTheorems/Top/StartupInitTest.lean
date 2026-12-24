/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# The startup class: the addresses an exported initialiser may hold

`Common.StartupClass` admits a pointer fragment in the initial bytes of
an object with external linkage only when its pointer is to the block of
a symbol with external linkage that no unit declares as an object (a
function, the units' or the environment's), at offset 0 and with no
subobject (the admitted cases, and the decision procedure's refusals of
these, are `StartupClassTest`'s). Six relocations are refused here, from
the class's definition alone (this module imports no proof about the
startup memory): to an object with internal linkage
(`exported_pointer_refused`), with external linkage defined by the unit
(`exported_ext_pointer_refused`) or only declared, the environment's
(`exported_env_pointer_refused`), to a string literal
(`exported_string_refused`), to a function with internal linkage
(`exported_static_fn_refused`), and to a function at offset 1
(`exported_fn_offset_refused`). The fixtures are flattened data only:
their typed initialisers (`.zero`) do not match the relocations, which is
all the class reads (`initBytes`).
-/

namespace TrackerTheorems.Top.StartupInitTest

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTests
  VerifiedCC.C.SemTestsLinkAttrs VerifiedCC.C.SemTestsR1 TrackerTheorems.Common

/-- The eight fragments of the pointer to block `b` at offset `o`. -/
def frags (b o : Nat) : List AByte := (List.range 8).map fun i => .frag (.blk b o .whole) i

/-- `static int w; int *p = &w;` -/
def wDef : GlobalVar := gv "w" .internal .tentative
def pTy : QualType := .mk (.pointer intTy) default none
def pInit : GlobalInit := { typed := .zero, flat := #[.addr "w" 0] }
def pDef : GlobalVar := { gv "p" .external .definition with type := pTy, align := 8, init := some pInit }
def LPtr : Linked := LOf [unitOf #[wDef, pDef] #[]]

theorem exported_pointer_refused : ¬ StartupClass LPtr := by
  intro h
  have H := h.2.1 ⟨none, "p"⟩ (by decide) rfl (0, pDef) (List.mem_singleton_self _) 8 _
    (by decide) (by decide : initBytes LPtr 0 pDef 8 = some (frags 0 0)) _ (by decide) (.blk 0 0 .whole) 0 rfl
  simp [show LPtr.syms[0]? = some ⟨some 0, "w"⟩ by decide] at H
  all_goals (revert H; decide)

/-- `int w; int *p = &w;`: the address of an object with external linkage, a block the
environment reaches anyway, is refused too (only functions' addresses are admitted). -/
def wExt : GlobalVar := gv "w" .external .tentative
def LPtrExt : Linked := LOf [unitOf #[wExt, pDef] #[]]

theorem exported_ext_pointer_refused : ¬ StartupClass LPtrExt := by
  intro h
  have H := h.2.1 ⟨none, "p"⟩ (by decide) rfl (0, pDef) (List.mem_singleton_self _) 8 _
    (by decide) (by decide : initBytes LPtrExt 0 pDef 8 = some (frags 0 0)) _ (by decide) (.blk 0 0 .whole) 0 rfl
  simp [show LPtrExt.syms[0]? = some ⟨none, "w"⟩ by decide] at H
  all_goals (revert H; decide)

/-- `int w;` declared only (a declaration with external linkage that is no definition), and
`int *p = &w;`: the address of an object no unit defines, the environment's. -/
def wDecl : GlobalVar := gv "w" .external .declaration
def LPtrEnv : Linked := LOf [unitOf #[wDecl, pDef] #[]]

theorem exported_env_pointer_refused : ¬ StartupClass LPtrEnv := by
  intro h
  have H := h.2.1 ⟨none, "p"⟩ (by decide) rfl (0, pDef) (List.mem_singleton_self _) 8 _
    (by decide) (by decide : initBytes LPtrEnv 0 pDef 8 = some (frags 0 0)) _ (by decide) (.blk 0 0 .whole) 0 rfl
  simp [show LPtrEnv.syms[0]? = some ⟨none, "w"⟩ by decide] at H
  all_goals (revert H; decide)

/-- `char *p = "";`: the address of the unit's string literal `s`, whose block follows the
symbols'. -/
def cpTy : QualType := .mk (.pointer (.mk (.int .char) default none)) default none
def spDef : GlobalVar :=
  { gv "p" .external .definition with type := cpTy, align := 8, init := some { typed := .zero, flat := #[.addr "s" 0] } }
def LStrPtr : Linked :=
  LOf [{ unitOf #[spDef] #[] with strings := #[{ symbol := "s", elem := .char, units := #[0] }] }]

theorem exported_string_refused : ¬ StartupClass LStrPtr := by
  intro h
  have H := h.2.1 ⟨none, "p"⟩ (by decide) rfl (0, spDef) (List.mem_singleton_self _) 8 _
    (by decide) (by decide : initBytes LStrPtr 0 spDef 8 = some (frags 1 0)) _ (by decide) (.blk 1 0 .whole) 0 rfl
  simp [show LStrPtr.syms[1]? = none by decide] at H
  all_goals (revert H; decide)

/-- `int f(void) { return 0; }`, with the linkage `l`, of symbol `n`. -/
def fnDef (n : String) (l : Linkage) : FunctionDecl :=
  { fd n l (if l = .internal then .internal else .external) (some mainRet0) with type := mainTy }

/-- `int (*)(void)`. -/
def fpTy : QualType := .mk (.pointer (.mk (.function mainTy) {} none)) default none

/-- `int (*tab[k])(void) = { … }`, with external linkage and the flattened initialiser `items`. -/
def tabTy (k : Nat) : QualType := .mk (.array fpTy (.fixed k)) default none
def tabInit (items : Array DataItem) : GlobalInit := { typed := .zero, flat := items }
def tabDef (k : Nat) (items : Array DataItem) : GlobalVar :=
  { gv "tab" .external .definition with type := tabTy k, align := 8, init := some (tabInit items) }

/-- `static int h(void) { return 0; } int (*tab[1])(void) = { h };`: a function with internal
linkage, whose block the environment would not otherwise reach at startup. -/
def LStaticFn : Linked := LOf [unitOf #[tabDef 1 #[.addr "h" 0]] #[fnDef "h" .internal]]

theorem exported_static_fn_refused : ¬ StartupClass LStaticFn := by
  intro h
  have H := h.2.1 ⟨none, "tab"⟩ (by decide) rfl (0, tabDef 1 #[.addr "h" 0])
    (List.mem_singleton_self _) 8 _ (by decide)
    (by decide : initBytes LStaticFn 0 (tabDef 1 #[.addr "h" 0]) 8 = some (frags 1 0)) _ (by decide)
    (.blk 1 0 .whole) 0 rfl
  simp [show LStaticFn.syms[1]? = some ⟨some 0, "h"⟩ by decide] at H
  all_goals (revert H; decide)

/-- The synthetic flattened item `.addr "f" 1`: a function with external linkage, at offset 1. -/
def LFnOff : Linked := LOf [unitOf #[tabDef 1 #[.addr "f" 1]] #[fnDef "f" .external]]

theorem exported_fn_offset_refused : ¬ StartupClass LFnOff := by
  intro h
  have H := h.2.1 ⟨none, "tab"⟩ (by decide) rfl (0, tabDef 1 #[.addr "f" 1])
    (List.mem_singleton_self _) 8 _ (by decide)
    (by decide : initBytes LFnOff 0 (tabDef 1 #[.addr "f" 1]) 8 = some (frags 1 1)) _ (by decide)
    (.blk 1 1 .whole) 0 rfl
  simp at H
  all_goals (revert H; decide)

end TrackerTheorems.Top.StartupInitTest
