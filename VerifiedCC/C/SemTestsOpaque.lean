/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsStructs
import VerifiedCC.C.OpaqueFacts
import VerifiedCC.C.SemTestsAsm

/-!
# Accesses whose union member the semantics cannot determine (`C.TouchKind.opaque`)

An access through an lvalue that is not rooted (`C.rootedLv`), on a byte
two members of a union share in the block's declared layout
(`C.SharedBytes`), is `opaque` (`C.touchKindAt`, `C.aggKindAt`), and
`C.Touch.Same` matches no opaque access (docs/C-SEMANTICS.md,
`c17-1519-1`). With `union u { int i; char c; } u` (`uMem`) and pointers
`p` (`int *`) and `q` (`char *`, at byte 0, the byte `u.c` shares; bytes
1 to 3 are `u.i`'s alone) read from objects:

* `*p` and `*q` are opaque on `u`'s bytes (`deref_p_opaque`,
  `deref_q_opaque`), so `(*p = 1) + (*p = 2)`, `(*p = 1) + *q` and
  `(*p = 1) + (u.i = 2)` do not conflict (`opaque_no_conflict`,
  `opaque_byte_no_conflict`, `opaque_rooted_no_conflict`): the first is
  the *more defined* case of the row, the second the 6.2.5p20 case it
  exists for;
* rooted accesses keep their kind: `u.i` and `*&u.i`
  (`rooted_member_plain`, `rooted_addr_plain`), and two
  unsequenced writes of `u.i` still conflict (`rooted_same_member_ub`);
* in a structure, no byte is shared, so `*p` keeps its kind and a write
  of `s.x` through `*p` still conflicts with one through `s.x`
  (`struct_deref_plain`, `struct_conflict_ub`), and a byte through `*q`
  still meets a wider access (`struct_repr_conflict_ub`);
* in storage with no declared type the classification stays syntactic
  (`untyped_not_shared`);
* aggregate accesses are opaque byte by byte through a pointer, on the
  shared bytes only (`agg_deref_opaque`), and plain through the union's
  name (`agg_rooted_plain`);
* an inline-asm operand records whether it is rooted (`asm_items_rooted`:
  the output `*p` is not, the output `u.i` is, a register input never
  is), and the kind of the block's entry touches for a register output
  that is not rooted is opaque on the shared bytes (`asm_deref_opaque`,
  `asm_rooted_plain`), so a touch of that kind beside an unsequenced
  write of `u.i` does not conflict (`asm_opaque_no_conflict`, on
  hand-built touches).
-/

namespace VerifiedCC.C.SemTestsOpaque

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy blk0 mem1)
open VerifiedCC.C.SemTestsStructs (X ex uMem uTy charTy ptObj ptTy)

def pTy (t : QualType) : QualType := .mk (.pointer t) {} none
def rv (n : ExprNode) (t : QualType) : Ast.Expr := .mk n t .rvalue default

/-- `*p`, `p` an `int *` read from its object. -/
def derefP : Ast.Expr :=
  ex (.deref (rv (.conv .lvalue (ex (.var (.local "p")) (pTy intTy)) false false []) (pTy intTy)) false) intTy

/-- `*q`, `q` a `char *` read from its object. -/
def derefQ : Ast.Expr :=
  ex (.deref (rv (.conv .lvalue (ex (.var (.local "q")) (pTy charTy)) false false []) (pTy charTy)) false) charTy

/-- `u.i`. -/
def uI : Ast.Expr := ex (.member (ex (.var (.local "u")) uTy) 3 0) intTy

/-- `*&u.i`. -/
def derefAddrUI : Ast.Expr := ex (.deref (rv (.addrOf uI) (pTy intTy)) false) intTy

/-- `*pu`, `pu` a `union u *` read from its object. -/
def derefPU : Ast.Expr :=
  ex (.deref (rv (.conv .lvalue (ex (.var (.local "pu")) (pTy uTy)) false false []) (pTy uTy)) false) uTy

def intC : Chunk := .int 4 true

theorem deref_p_opaque : touchKindAt uMem 0 0 intC derefP = .opaque .plain := by decide
theorem deref_q_opaque : touchKindAt uMem 0 0 (.int 1 true) derefQ = .opaque .plain := by decide
theorem rooted_member_plain : touchKindAt uMem 0 0 intC uI = .plain := by decide
theorem rooted_addr_plain : touchKindAt uMem 0 0 intC derefAddrUI = .plain := by decide

/-- `(*p = 1) + (*p = 2)`: no conflict on `u`'s shared bytes. -/
theorem opaque_no_conflict :
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC derefP⟩]
      [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC derefP⟩] := by
  rw [deref_p_opaque]; unfold Conflict Touch.Same; decide

/-- `(*p = 1) + *q`, `q` a `char *` (the representation flag set): no
conflict, `u.i` and `u.c` being distinct objects. -/
theorem opaque_byte_no_conflict :
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC derefP⟩]
      [⟨false, 0, 0, 1, false, false, true, touchKindAt uMem 0 0 (.int 1 true) derefQ⟩] := by
  rw [deref_p_opaque, deref_q_opaque]; unfold Conflict Touch.Same; decide

/-- `(*p = 1) + (u.i = 2)`: no conflict, one of the two being opaque. -/
theorem opaque_rooted_no_conflict :
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC derefP⟩]
      [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC uI⟩] := by
  rw [deref_p_opaque, rooted_member_plain]; unfold Conflict Touch.Same; decide

/-- `(u.i = 1) + (u.i = 2)` stays undefined (6.5p2). -/
theorem rooted_same_member_ub :
    Conflict [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC uI⟩]
      [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC uI⟩] := by
  rw [rooted_member_plain]; unfold Conflict Touch.Same; decide

/-- In `struct pt { char c; int x; long y; } s`, `*p` at `s.x`'s bytes
is plain: no union shares them. -/
theorem struct_deref_plain : touchKindAt (ptObj 16) 0 4 intC derefP = .plain := by decide

/-- `(*p = 1) + (s.x = 2)` with `p = &s.x` stays undefined. -/
theorem struct_conflict_ub :
    Conflict [⟨true, 0, 4, 4, false, false, false, touchKindAt (ptObj 16) 0 4 intC derefP⟩]
      [⟨true, 0, 4, 4, false, false, false, .plain⟩] := by
  rw [struct_deref_plain]; unfold Conflict Touch.Same; decide

/-- `(*q = 1) + (s.x = 2)` with `q = (char *)&s.x`: the byte through `q`
may be `s.x`'s representation, and stays undefined. -/
theorem struct_repr_conflict_ub :
    Conflict [⟨true, 0, 4, 1, false, false, true, touchKindAt (ptObj 16) 0 4 (.int 1 true) derefQ⟩]
      [⟨true, 0, 4, 4, false, false, false, .plain⟩] := by
  have : touchKindAt (ptObj 16) 0 4 (.int 1 true) derefQ = .plain := by decide
  rw [this]; unfold Conflict Touch.Same; decide

/-- Storage with no declared type: no byte counts as shared. -/
theorem untyped_not_shared :
    SharedBytes (mem1 (blk0 .untyped 4 4 (.object true) .unit none false)) 0 0 4 = false := by decide

/-- `g(*pu)` reads `u`'s byte 0, which `i` and `c` share, opaquely, and
its other bytes, `i`'s alone, plainly; `g(u)` reads them all plainly. -/
theorem agg_deref_opaque :
    (aggTouchesAt uMem derefPU false 0 0 4).map (·.kind) = [.opaque .plain, .plain, .plain, .plain] := by decide
theorem agg_rooted_plain :
    aggTouchesAt uMem (ex (.var (.local "u")) uTy) false 0 0 4 = aggTouches false 0 0 4 := by decide

/-- `u.i` read as a register input (an lvalue conversion, as the
frontend elaborates `"r"(u.i)`). -/
def uIval : Ast.Expr := rv (.conv .lvalue uI false false []) intTy

/-- `asm ("" : "+r"(*p) : "r"(u.i))`: the output `*p` is not rooted;
`asm ("" : "+r"(u.i) : "r"(u.i))`: the output `u.i` is. A register
input is an rvalue, never rooted (its own evaluation records its read). -/
theorem asm_items_rooted :
    (asmItems SemTestsAsm.addInfo #[derefP] #[uIval] [.loc (.blk 0 0 .whole) [], .val (.int 1) []]).map (·.rooted) =
        [false, false] ∧
      (asmItems SemTestsAsm.addInfo #[uI] #[uIval] [.loc (.blk 0 0 .whole) [], .val (.int 1) []]).map (·.rooted) =
        [true, false] := by decide

theorem asm_deref_opaque : asmKindAt uMem 0 0 4 false = .opaque .plain := by decide
theorem asm_rooted_plain : asmKindAt uMem 0 0 4 true = .plain := by decide

/-- A touch with the kind the block's entry gives the write of `"+r"(*p)`
on `u`'s bytes (`asmKindAt`, built by hand here, not derived from
`AsmArgs`) and an unsequenced `u.i = 2`: no conflict, the operand's touch
being opaque. -/
theorem asm_opaque_no_conflict :
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false, asmKindAt uMem 0 0 4 false⟩]
      [⟨true, 0, 0, 4, false, false, false, touchKindAt uMem 0 0 intC uI⟩] := by
  rw [asm_deref_opaque, rooted_member_plain]; unfold Conflict Touch.Same; decide

end VerifiedCC.C.SemTestsOpaque
