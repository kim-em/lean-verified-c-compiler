/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness

/-!
# The retained declarations change nothing for the units as elaborated

`C.Linked.retained` (docs/design/COMMONS.md, section 3) is empty for the
units as elaborated (`Main.srcOf`'s structure literal leaves it at its
default). With no retained declaration, `unitSyms`' keep list is empty,
and `Linked.syms` is the old definition: the symbols a unit defines, or
declares and uses.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- An empty keep list is `unitSyms`' default: the symbols a unit
defines, or declares and uses. -/
theorem unitSyms_nil (u : Nat) (P : Ast.Program) : unitSyms u P [] = unitSyms u P := rfl

/-- With no retained declaration, `unitSyms` keeps exactly the
definitions and the used declarations (the definition before
`Linked.retained`). -/
theorem unitSyms_nil_eq (u : Nat) (P : Ast.Program) : unitSyms u P [] =
    (P.globals.toList.filter fun g => g.status != .declaration || (usedSyms P).contains g.symbol).map
        (fun g => symOf u g.symbol g.linkage) ++
      (P.functions.toList.filter fun f => f.body.isSome || (usedSyms P).contains f.symbol).map
        (fun f => symOf u f.symbol f.linkage) := by
  simp [unitSyms]

/-- **A link that retains no declaration has the old symbols**:
`Linked.syms` with `retained` empty is the deduplicated symbols each
unit defines, or declares and uses. -/
theorem syms_of_retained_nil (L : Linked) (h : L.retained = fun _ => []) :
    L.syms = dedup (L.units.zipIdx.flatMap fun (P, u) => unitSyms u P) := by
  simp only [Linked.syms, h]

/-- The units as elaborated retain nothing: a `Linked` built without the
field (as `Main.srcOf` builds it) has the old symbols, by `rfl`. -/
theorem syms_mk (T : Target) (units : List Ast.Program) (prof : Nat → Profile) :
    (Linked.mk T units prof (fun _ => [])).syms =
      dedup (units.zipIdx.flatMap fun (P, u) => unitSyms u P) := rfl

end VerifiedCC.C

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Compile

/-- `srcOf` retains nothing, so its symbols are the old ones (`rfl`). -/
theorem srcOf_syms (T : Target) (units : List (Opts × Ast.Program)) :
    (srcOf T units).syms = C.dedup ((units.map (·.2)).zipIdx.flatMap fun (P, u) => C.unitSyms u P) := rfl

end VerifiedCC.Main

