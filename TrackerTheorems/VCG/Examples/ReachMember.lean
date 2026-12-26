/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachMember

/-! # `c_val` on member designators: `g.f` and `p->f` (`locVal_memberV`) -/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
namespace VerifiedCC.Logic.VCG.Examples
/-- `g.f` for a variable `g`. -/
example {X : Ctx} {m : Mem} {r : VarRef} {b : BlockId} {c : CompositeId} {i : Nat} {mb : Member} {sz : Nat}
    {t t' : QualType} {l l' : SrcPos}
    (hb : refBlock X r = some b) (hmb : memberOf (X.L.comps X.act.unit) c i = some mb)
    (hsz : compSize (X.L.comps X.act.unit) c = some sz) (hle : mb.offset ≤ sz)
    (hadd : (addPtr m (.blk b 0 .whole) sz).isSome) :
    locVal X m (.mk (.member (.mk (.var r) t .lvalue l) c i) t' .lvalue l') = some (.blk b (0 + mb.offset) .whole) := by
  c_val
/-- `p->f`. -/
example {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {b : BlockId} {off : Nat} {c : CompositeId} {i : Nat} {mb : Member} {sz : Nat}
    {t t' : QualType} {l l' : SrcPos}
    (hp : ptrVal X m p = some (.blk b off .whole)) (hmb : memberOf (X.L.comps X.act.unit) c i = some mb)
    (hsz : compSize (X.L.comps X.act.unit) c = some sz) (hle : mb.offset ≤ sz)
    (hadd : (addPtr m (.blk b off .whole) sz).isSome) :
    locVal X m (.mk (.member (.mk (.deref p sb) t .lvalue l) c i) t' .lvalue l') = some (.blk b (off + mb.offset) .whole) := by
  c_val
end VerifiedCC.Logic.VCG.Examples
