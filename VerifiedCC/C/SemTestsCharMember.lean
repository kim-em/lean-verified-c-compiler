/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsStructs
import VerifiedCC.C.SemTestsFloatFrontend
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.SemTestsFltCompound
import VerifiedCC.C.SemTestsAsm
import VerifiedCC.C.SemTestsBitfields

/-!
# Byte members of a union and unsequenced accesses (C17 6.5p2)

A byte access is to the same scalar object as an overlapping wider access
only if its lvalue may access the representation of another object
(`Touch.repr`, `lvRepr`; docs/C-SEMANTICS.md, *Byte accesses through a
member*). A member of a union designates that member, an object distinct
from the other members it overlaps (C17 6.2.5p20, 6.5.2.3p3), so with
`union u { unsigned i; unsigned char b[4]; char c; } g;`:

* the frontend's lvalues: `g.c`, `g.b[1]`, `*g.b`, `p->c` and `*&g.c` are member
  accesses (`lvRepr` false), `*(unsigned char *)&g.i` and `*q` are not
  (`frontend_member_lvalues`, `frontend_pointer_lvalues`);
* `((g.i = 2) != 0) + g.c`, `... + g.b[1]` and `(g.c = 1) + g.i` are
  defined: the sum is computed (`member_byte_read_step`,
  `member_byte_index_step`, `member_byte_write_step`), and so is
  `g.i = (g.c = 1)` (`member_byte_no_clash`);
* `((g.i = 2) != 0) + *((unsigned char *)&g.i + 1)` stays undefined
  (`repr_byte_read_ub`), as does `g.i = (*q = 1)` with `q` pointing to
  `g` (`repr_byte_clash`), and `(g.c = 1) + g.c`, the same byte through
  the same member (`same_member_byte_ub`);
* the loads of `g.c` and `g.b[1]` record member accesses, that of `*q`
  one that may be to a representation (`load_member_touch`,
  `load_index_touch`, `load_deref_touch`), and
  so does the store to `g.c` (`assign_member_touch`): `g.c = (g.i = 2)`
  steps, `*q = (g.i = 2)` clashes (`assign_member_over_wide_ok`,
  `assign_repr_over_wide_ub`), and `(*q)++` reads and writes as
  representation accesses (`incdec_deref_touch`); `*q += (g.i = 2, 1)`
  has no step, while the read of `g.c += (g.i = 2, 1)` does not conflict
  (`compound_repr_over_wide_ub`, `compound_member_over_wide_ok`), also
  for a volatile byte (`vol_compound_repr_over_wide_ub`); volatile and
  floating byte accesses through `q` record the flag too
  (`vol_deref_load_touch`, `vol_deref_store_touch`,
  `fcompound_deref_touch`, `vol_compound_deref_touch`), and clash with a
  pending wider store (`vol_deref_clash_ub`), while `g.b[g.i++]` reads
  through the member past the pending store (`load_member_pending_wide_ok`;
  the orders of that store, `SemTestsEvalOrder`);
* `asm("" : "+r"(g.c) : "r"(g.i = 2))` enters the block
  (`asm_rw_byte_member_enter`), while `"+r"(*q)` with `q` pointing to `g`
  is undefined (`asm_rw_byte_repr_conflict_ub`).
-/

namespace VerifiedCC.C.SemTestsCharMember

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy ctxA plusNode)
open VerifiedCC.C.SemTestsFloatFrontend (parse)

/-! ### The frontend's lvalues -/

/-- The accesses of `e`, in evaluation order of each operand: `w` for a
store, `r` for a read, marked `*` when `lvRepr` flags the lvalue. -/
partial def accs (e : Ast.Expr) : List String :=
  let kids := ((kidsOf e.node).getD []).flatMap accs
  let mark (x : Ast.Expr) := if lvRepr x then "*" else ""
  match e.node with
  | .conv .lvalue x _ _ _ => kids ++ [s!"r{mark x}"]
  | .assign l _ => kids ++ [s!"w{mark l}"]
  | _ => kids

def src : String :=
  "union u { unsigned i; unsigned char b[4]; char c; }; union u g;\n" ++
  "struct s { union u m; }; struct t { union u a[1]; }; unsigned x;\n" ++
  "void *v; char *cp;\n" ++
  "void f(union u *p, unsigned char *q, int k) {\n" ++
  "  ((g.i = 2) != 0) + g.c;\n" ++
  "  ((g.i = 2) != 0) + g.b[1];\n" ++
  "  ((g.i = 2) != 0) + *g.b;\n" ++
  "  ((p->i = 2) != 0) + p->c;\n" ++
  "  (g.c = 1) + g.i;\n" ++
  "  ((g.i = 2) != 0) + *(unsigned char *)&g.i;\n" ++
  "  ((g.i = 2) != 0) + *q;\n" ++
  "  ((g.i = 2) != 0) + q[1];\n" ++
  "  ((g.i = 2) != 0) + *&g.c;\n" ++
  "  ((g.i = 2) != 0) + *&*(unsigned char *)&g.i;\n" ++
  "  ((g.i = 2) != 0) + *(k ? g.b : g.b + 1);\n" ++
  "  ((g.i = 2) != 0) + *(k ? g.b : q);\n" ++
  "  ((g.i = 2) != 0) + *(&g.c + 1);\n" ++
  "  ((g.i = 2) != 0) + *((k ? g.b : g.b) + 1);\n" ++
  "  ((g.i = 2) != 0) + (g.b + 1)[1];\n" ++
  "  ((g.i = 2) != 0) + *((k ? g.b : q) + 1);\n" ++
  "  ((g.i = 2) != 0) + *(&g.b[0] + 1);\n" ++
  "  ((g.i = 2) != 0) + *(const unsigned char *)&g.b[1];\n" ++
  "  ((g.i = 2) != 0) + *((const unsigned char *)g.b + 1);\n" ++
  "  ((g.i = 2) != 0) + *(const char *)&g.b[1];\n" ++
  "  ((g.i = 2) != 0) + *((const char *)g.b + 1);\n" ++
  "  ((g.i = 2) != 0) + *(&*(unsigned char *)&g.i + 1);\n" ++
  "  ((g.i = 2) != 0) + *(&g.c + 0);\n" ++
  "  ((g.i = 2) != 0) + *((&g.c + 0) + 0);\n" ++
  "  ((g.i = 2) != 0) + *((&g.c + 1) + 0);\n" ++
  "  ((g.i = 2) != 0) + *((void)0, &g.c);\n" ++
  "  ((g.i = 2) != 0) + *((void)0, (unsigned char *)&g.i);\n" ++
  "  ((g.i = 2) != 0) + *(((void)0, g.b) + 1);\n" ++
  "  ((x = 2) != 0) + ((union u *)&x)->c;\n" ++
  "  ((x = 2) != 0) + ((union u *)&x)->b[1];\n" ++
  "  ((x = 2) != 0) + (*(union u *)&x).c;\n" ++
  "  ((x = 2) != 0) + ((union u *)&x + 0)->c;\n" ++
  "  ((x = 2) != 0) + (k ? (union u *)&x : p)->c;\n" ++
  "  ((x = 2) != 0) + ((void)0, (union u *)&x)->c;\n" ++
  "  ((x = 2) != 0) + ((struct s *)&x)->m.c;\n" ++
  "  ((x = 2) != 0) + (&*(union u *)&x)->c;\n" ++
  "  ((g.i = 2) != 0) + ((const union u *)&g)->c;\n" ++
  "  ((g.i = 2) != 0) + ((const union u *)p)->c;\n" ++
  "  ((x = 2) != 0) + ((struct t *)&x)->a[0].c;\n" ++
  "  ((x = 2) != 0) + (&((struct s *)&x)->m)->c;\n" ++
  "  ((g.i = 2) != 0) + ((union u *)&g.i)->c;\n" ++
  "  ((x = 2) != 0) + (p = (union u *)&x)->c;\n" ++
  "  ((x = 2) != 0) + ((union u *)(union u *)&x)->c;\n" ++
  "  ((g.i = 2) != 0) + *(unsigned char *)g.b;\n" ++
  "  ((g.i = 2) != 0) + ((unsigned char *)g.b)[1];\n" ++
  "  ((x = 2) != 0) + ((union u *)(unsigned long)&x)->c;\n" ++
  "  ((g.i = 2) != 0) + ((union u *)(void *)&g)->c;\n" ++
  "  ((g.i = 2) != 0) + *(unsigned char *)(void *)&g.i;\n" ++
  "  ((g.i = 2) != 0) + *(char *)(void *)&g.c;\n" ++
  "  ((g.i = 2) != 0) + ((unsigned char *)(void *)g.b)[1];\n" ++
  "  ((x = 2) != 0) + ((union u *)(void *)&x)->c;\n" ++
  "  ((g.i = 2) != 0) + ((union u *)(char *)(void *)&g)->c;\n" ++
  "  ((g.i = 2) != 0) + *(char *)(const void *)(const char *)&g.c;\n" ++
  "  ((g.i = 2) != 0) + ((union u *)(0, (void *)&g))->c;\n" ++
  "  ((g.i = 2) != 0) + *(char *)(0, (void *)&g.c);\n" ++
  "  ((g.i = 2) != 0) + ((unsigned char *)(0, (void *)g.b))[1];\n" ++
  "  ((g.i = 2) != 0) + *(unsigned char *)(0, (void *)&g.i);\n" ++
  "  ((g.i = 2) != 0) + *(char *)(k ? (void *)&g.c : (void *)&g.c);\n" ++
  "  ((g.i = 2) != 0) + *(char *)(k ? (void *)&g.c : (void *)&g.i);\n" ++
  "  ((g.i = 2) != 0) + ((union u *)(k ? (void *)&g : (void *)&g))->c;\n" ++
  "  ((g.i = 2) != 0) + ((unsigned char *)(k ? (void *)g.b : (void *)g.b))[1];\n" ++
  "  ((g.i = 2) != 0) + *(char *)(v = &g.c);\n" ++
  "  ((g.i = 2) != 0) + *(cp = &g.c);\n" ++
  "  ((g.i = 2) != 0) + ((unsigned char *)(v = g.b))[1];\n" ++
  "  ((g.i = 2) != 0) + ((union u *)(v = &g))->c;\n" ++
  "  ((g.i = 2) != 0) + *(unsigned char *)(v = &g.i);\n" ++
  "  ((g.i = 2) != 0) + ((union u *)&*(unsigned char *)(void *)&g)->c;\n" ++
  "  ((g.i = 2) != 0) + *(char *)&*(unsigned char *)(void *)&g.c;\n" ++
  "  ((g.i = 2) != 0) + ((unsigned char *)&*(char *)(void *)g.b)[1];\n" ++
  "  ((g.i = 2) != 0) + *(unsigned char *)&*(char *)(void *)&g.i;\n" ++
  "  ((g.i = 2) != 0) + *(char *)((unsigned char *)&g.c + 0);\n" ++
  "  ((g.i = 2) != 0) + ((union u *)((unsigned char *)&g + 0))->c;\n" ++
  "  ((g.i = 2) != 0) + ((unsigned char *)((char *)g.b + 0))[1];\n" ++
  "  ((g.i = 2) != 0) + *(unsigned char *)((char *)&g.i + 0);\n" ++
  "  ((g.i = 2) != 0) + (q = g.b)[1];\n" ++
  "  ((g.i = 2) != 0) + ((union u *)(void *)(&g - 0))->c;\n" ++
  "}\n"

/-- The accesses of each expression statement of `f`. -/
def stmtAccs : Except String (List (List String)) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some (accs e) | _ => none)
    | _ => .error "no function f with a block body"

def expectStmt (i : Nat) (want : List String) : TacticM Unit :=
  match stmtAccs with
  | .ok ss => match ss[i]? with
    | some got => unless got == want do throwError m!"statement {i}: got {got}, want {want}"
    | none => throwError m!"no statement {i}"
  | .error e => throwError m!"{e}"

/-- `g.c`, `g.b[1]`, `*g.b`, `p->c` with `p` read, `*&g.c`, and
`(g.b + 1)[1]`, and `*(k ? g.b : g.b + 1)` and `*((k ? g.b : g.b) + 1)`
with `k` read, `*(&g.b[0] + 1)`, `*(const unsigned char *)&g.b[1]` and
`*((const unsigned char *)g.b + 1)` (qualifiers only), `*(&g.c + 0)`, `*((&g.c + 0) + 0)` and
`*((void)0, &g.c)`, `*(((void)0, g.b) + 1)`, `((const union u *)&g)->c` and
`((const union u *)p)->c` (qualifiers only), `*(unsigned char *)g.b` and
`((unsigned char *)g.b)[1]` (identity casts): member accesses, not flagged; nor
are the stores to `g.i`, `p->i` and `g.c`. (`kidsOf` lists only the
condition of `?:`, so its arms' reads are not shown.) -/
theorem frontend_member_lvalues : True := by
  run_tac do
    expectStmt 0 ["w", "r"]
    expectStmt 1 ["w", "r"]
    expectStmt 2 ["w", "r"]
    expectStmt 3 ["r", "w", "r", "r"]
    expectStmt 4 ["w", "r"]
    expectStmt 8 ["w", "r"]
    expectStmt 10 ["w", "r", "r"]
    expectStmt 13 ["w", "r", "r"]
    expectStmt 14 ["w", "r"]
    expectStmt 16 ["w", "r"]
    expectStmt 17 ["w", "r"]
    expectStmt 18 ["w", "r"]
    expectStmt 22 ["w", "r"]
    expectStmt 23 ["w", "r"]
    expectStmt 25 ["w", "r"]
    expectStmt 27 ["w", "r"]
    expectStmt 36 ["w", "r"]
    expectStmt 37 ["w", "r", "r"]
    expectStmt 43 ["w", "r"]
    expectStmt 44 ["w", "r"]
  trivial

/-- `*(unsigned char *)&g.i`, `*q`, `q[1]`, `*&*(unsigned char *)&g.i`,
`*(k ? g.b : q)`, `*((k ? g.b : q) + 1)`, `*(&g.c + 1)` (past `g.c`,
6.5.6p8), `*(const char *)&g.b[1]` and `*((const char *)g.b + 1)` (another
type), `*(&*(unsigned char *)&g.i + 1)`, `*((&g.c + 1) + 0)` and
`*((void)0, (unsigned char *)&g.i)`: through a
pointer, flagged (the reads of `q` and `k` are not); and so are a member
of a union reached through a pointer converted from another type,
`((union u *)&x)->c`, `->b[1]`, `(*(union u *)&x).c`, through `+ 0`,
a conditional and a comma, and a member of a member of a converted
pointer, `((struct s *)&x)->m.c`, through `&*`, `(&*(union u *)&x)->c`,
through a decayed member array, `((struct t *)&x)->a[0].c`, and the
address of a member, `(&((struct s *)&x)->m)->c`, an assignment's value,
`(p = (union u *)&x)->c`, and through an identity cast,
`((union u *)(union u *)&x)->c`, and a pointer made from an integer,
`((union u *)(unsigned long)&x)->c` (`memberBaseCast`, a
model rule: C17 makes these undefined unless such an object is there,
6.5.2.3p4); and, conservatively, the cast back to the enclosing union,
`((union u *)&g.i)->c` (6.7.2.1p16; *Known imprecisions*). -/
theorem frontend_pointer_lvalues : True := by
  run_tac do
    expectStmt 5 ["w", "r*"]
    expectStmt 6 ["w", "r", "r*"]
    expectStmt 7 ["w", "r", "r*"]
    expectStmt 9 ["w", "r*"]
    expectStmt 11 ["w", "r", "r*"]
    expectStmt 12 ["w", "r*"]
    expectStmt 15 ["w", "r", "r*"]
    expectStmt 19 ["w", "r*"]
    expectStmt 20 ["w", "r*"]
    expectStmt 21 ["w", "r*"]
    expectStmt 24 ["w", "r*"]
    expectStmt 26 ["w", "r*"]
    expectStmt 28 ["w", "r*"]
    expectStmt 29 ["w", "r*"]
    expectStmt 30 ["w", "r*"]
    expectStmt 31 ["w", "r*"]
    expectStmt 32 ["w", "r", "r*"]
    expectStmt 33 ["w", "r*"]
    expectStmt 34 ["w", "r*"]
    expectStmt 35 ["w", "r*"]
    expectStmt 38 ["w", "r*"]
    expectStmt 39 ["w", "r*"]
    expectStmt 40 ["w", "r*"]
    expectStmt 41 ["w", "w", "r*"]
    expectStmt 42 ["w", "r*"]
    expectStmt 45 ["w", "r*"]
  trivial

/-- **Through `void *` and back** (the void-pointer intake, #221): a chain of
pointer conversions is judged by the pointer it starts from
(`ptrConvQualOnly`; C17 6.3.2.3p1, p7: the round trip compares equal to
the original, and in this model it is the same pointer value,
`Conv.ptrToPtr` and `Conv.castPtr` keeping it). So `((union u *)(void *)&g)->c`, `*(char *)(void *)&g.c`,
`((unsigned char *)(void *)g.b)[1]`, `((union u *)(char *)(void *)&g)->c`
and `*(char *)(const void *)(const char *)&g.c` are member accesses, and
so are these through a comma expression, whose value is its right
operand's (6.5.17p2: `((union u *)(0, (void *)&g))->c`,
`*(char *)(0, (void *)&g.c)`, `((unsigned char *)(0, (void *)g.b))[1]`),
and through a conditional both of whose arms are such chains (6.5.15p4:
`*(char *)(k ? (void *)&g.c : (void *)&g.c)`, and so for `&g` and
`g.b`), and through an assignment, whose value is the pointer it stores
(6.5.16p3: `*(char *)(v = &g.c)`, `*(cp = &g.c)`, and so for `g.b` and
`&g`; `(q = g.b)[1]`, by `C.arrRepr`, with no conversion), and through
`&*q`, which is `q` (6.5.3.2p3:
`((union u *)&*(unsigned char *)(void *)&g)->c`,
`*(char *)&*(unsigned char *)(void *)&g.c`,
`((unsigned char *)&*(char *)(void *)g.b)[1]`), and through `q + 0`,
which, when defined, is `q` (6.5.6p8, for `q` pointing into an object
or one past it;
the classifier looks through the literal 0 whatever `q` is:
`*(char *)((unsigned char *)&g.c + 0)`,
`((union u *)((unsigned char *)&g + 0))->c`,
`((unsigned char *)((char *)g.b + 0))[1]`),
as `g.c` and `g.b[1]` are (their reads do not conflict with the store to
`g.i`: `member_byte_read_step`), while `*(unsigned char *)(void *)&g.i`
(and `*(unsigned char *)(0, (void *)&g.i)`, and
`*(unsigned char *)(v = &g.i)`, and `*(unsigned char *)&*(char *)(void
*)&g.i`, and `*(unsigned char *)((char *)&g.i + 0)`) is still a character view of `g.i`,
`*(char *)(k ? (void *)&g.c : (void *)&g.i)` is flagged conservatively
because one of its arms points into `g.i` (whichever arm is chosen; the
intake refuses it, `Slice.checkCondArms`), and `((union u *)(void *)&x)->c`
reaches a union through a pointer converted from another type (both
flagged: `repr_byte_read_ub`). -/
theorem void_roundtrip_lvalues : True := by
  run_tac do
    expectStmt 46 ["w", "r"]
    expectStmt 47 ["w", "r*"]
    expectStmt 48 ["w", "r"]
    expectStmt 49 ["w", "r"]
    expectStmt 50 ["w", "r*"]
    expectStmt 51 ["w", "r"]
    expectStmt 52 ["w", "r"]
    expectStmt 53 ["w", "r"]
    expectStmt 54 ["w", "r"]
    expectStmt 55 ["w", "r"]
    expectStmt 56 ["w", "r*"]
    expectStmt 57 ["w", "r", "r"]
    expectStmt 58 ["w", "r", "r*"]
    expectStmt 59 ["w", "r", "r"]
    expectStmt 60 ["w", "r", "r"]
    expectStmt 61 ["w", "w", "r"]
    expectStmt 62 ["w", "w", "r"]
    expectStmt 63 ["w", "w", "r"]
    expectStmt 64 ["w", "w", "r"]
    expectStmt 65 ["w", "w", "r*"]
    expectStmt 66 ["w", "r"]
    expectStmt 67 ["w", "r"]
    expectStmt 68 ["w", "r"]
    expectStmt 69 ["w", "r*"]
    expectStmt 70 ["w", "r"]
    expectStmt 71 ["w", "r"]
    expectStmt 72 ["w", "r"]
    expectStmt 73 ["w", "r*"]
    expectStmt 74 ["w", "w", "r"]
    expectStmt 75 ["w", "r"]
  trivial

/-! ### Unsequenced accesses -/

/-- The store of `g.i` (4 bytes at offset 0) and the read of `g.c` (the
byte at offset 0, through the member): different objects, the sum is
computed. -/
theorem member_byte_read_step (m : Mem) :
    Red ctxA (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩],
      .val (.int 2) [⟨false, 0, 0, 1, false, false, false, .plain⟩]]) m
      (.val (.int 3) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 1, false, false, false, .plain⟩]) m := by
  refine .arith rfl ?_ (by decide)
  intro i j f g hij hf hg hc
  match i, j with
  | 0, 1 | 1, 0 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
    subst hf hg; revert hc; unfold Conflict Touch.Same; decide
  | 0, 0 | 1, 1 => exact hij rfl
  | _ + 2, _ | _, _ + 2 => simp at hf hg

/-- The store of `g.i` and the read of `g.b[1]` (the byte at offset 1). -/
theorem member_byte_index_step (m : Mem) :
    Red ctxA (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩],
      .val (.int 2) [⟨false, 0, 1, 1, false, false, false, .plain⟩]]) m
      (.val (.int 3) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 1, 1, false, false, false, .plain⟩]) m := by
  refine .arith rfl ?_ (by decide)
  intro i j f g hij hf hg hc
  match i, j with
  | 0, 1 | 1, 0 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
    subst hf hg; revert hc; unfold Conflict Touch.Same; decide
  | 0, 0 | 1, 1 => exact hij rfl
  | _ + 2, _ | _, _ + 2 => simp at hf hg

/-- `(g.c = 1) + g.i`: the store of the byte member and the read of the
wider one. -/
theorem member_byte_write_step (m : Mem) :
    Red ctxA (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 1, false, false, false, .plain⟩],
      .val (.int 2) [⟨false, 0, 0, 4, false, false, false, .plain⟩]]) m
      (.val (.int 3) [⟨true, 0, 0, 1, false, false, false, .plain⟩, ⟨false, 0, 0, 4, false, false, false, .plain⟩]) m := by
  refine .arith rfl ?_ (by decide)
  intro i j f g hij hf hg hc
  match i, j with
  | 0, 1 | 1, 0 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
    subst hf hg; revert hc; unfold Conflict Touch.Same; decide
  | 0, 0 | 1, 1 => exact hij rfl
  | _ + 2, _ | _, _ + 2 => simp at hf hg

/-- `((g.i = 2) != 0) + *((unsigned char *)&g.i + 1)`: the byte read
through a pointer (at offset 1) may be of the representation of `g.i`, so
it conflicts with the store: no step, and the redex is in the slice, so
it is undefined. -/
theorem repr_byte_read_ub (m : Mem) :
    RedInSlice T #[] (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩],
      .val (.int 2) [⟨false, 0, 1, 1, false, false, true, .plain⟩]]) ∧
    ¬ ∃ r' m', Red ctxA (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩],
      .val (.int 2) [⟨false, 0, 1, 1, false, false, true, .plain⟩]]) m r' m' := by
  refine ⟨⟨by simp [RExpr.done], by simp [NodeInSlice, plusNode, arithIntOf]⟩, ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | vmStride hk => simp_all [vmStride, plusNode]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arith _ hnc _ => exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | farith hk => simp [arithFltOf] at hk
  | carith hk => simp [cplxArithOf] at hk

/-- `(g.c = 1) + g.c`: the same byte through the same member, written
and read unsequenced, is undefined. -/
theorem same_member_byte_ub (m : Mem) :
    ¬ ∃ r' m', Red ctxA (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 1, false, false, false, .plain⟩],
      .val (.int 2) [⟨false, 0, 0, 1, false, false, false, .plain⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | vmStride hk => simp_all [vmStride, plusNode]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arith _ hnc _ => exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | farith hk => simp [arithFltOf] at hk
  | carith hk => simp [cplxArithOf] at hk

/-- `g.i = (g.c = 1)`: the store to `g.i` does not clash with the
pending store to the byte member; `g.i = (*q = 1)`, with `q` pointing to
`g`, does (`WriteClash`). -/
theorem member_byte_no_clash :
    ¬ WriteClash [⟨true, 0, 0, 1, false, false, false, .plain⟩] ⟨true, 0, 0, 4, false, false, false, .plain⟩ := by
  unfold WriteClash Touch.Same; decide

theorem repr_byte_clash :
    WriteClash [⟨true, 0, 0, 1, false, false, true, .plain⟩] ⟨true, 0, 0, 4, false, false, false, .plain⟩ := by
  unfold WriteClash Touch.Same; decide

/-! ### The load records the lvalue's kind -/

open VerifiedCC.C.SemTestsStructs (X ex unionObj union_pun_low_byte charTy uTy)

def gMemberC : Ast.Expr := ex (.member (ex (.var (.global "g")) uTy) 3 1) charTy
def derefQ : Ast.Expr := ex (.deref (.mk (.var (.local "q")) (.mk (.pointer charTy) {} none) .rvalue default) false) charTy

/-! The non-volatile representation-access cases through `q` below that use
`unionObjU` are pinned in storage with no declared type: in a declared union they are
`TouchKind.opaque` on the shared bytes and conflict with nothing
(`SemTestsOpaque`, docs/C-SEMANTICS.md `c17-1519-1`). -/

def gObjU : Block := SemTests.blk0 .untyped 4 4 (.object true) .unit none false .undef
def unionObjU : Mem :=
  (SemTests.mem1 gObjU).update 0 (Mem.setBytes gObjU 0 ((bytesOfInt 4 0x01020304).map .int))

theorem union_pun_low_byte_u :
    Mem.Load unionObjU (.int 1 true) 1 (.blk 0 0 .whole) 0 0 unionObjU (.int 4) := by
  refine .mk (blk := Mem.setBytes gObjU 0 ((bytesOfInt 4 0x01020304).map .int))
    (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  have hb : Mem.getBytes (Mem.setBytes gObjU 0 ((bytesOfInt 4 0x01020304).map .int)) 0 (Chunk.int 1 true).size =
      [.int 4] := by decide
  have hv : (Val.int 4) = .int (intOfBytes true [4]) := by decide
  rw [hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) .nil) rfl

/-- Reading `g.c` (after `g.i = 0x01020304`) records a read of the byte
at offset 0 that is a member access. -/
theorem load_member_touch :
    Red X (.op (.conv .lvalue gMemberC false false []) intTy [.loc (.blk 0 0 .whole) []]) unionObj
      (.val (.int 4) [⟨false, 0, 0, 1, false, false, false, .plain⟩]) unionObj :=
  .load rfl rfl (.ofLoad union_pun_low_byte (by simp)) (by simp [WriteClash])

/-- Reading `*q` at the same place records one that may be of a
representation. -/
theorem load_deref_touch :
    Red X (.op (.conv .lvalue derefQ false false []) intTy [.loc (.blk 0 0 .whole) []]) unionObjU
      (.val (.int 4) [⟨false, 0, 0, 1, false, false, true, .plain⟩]) unionObjU :=
  .load rfl rfl (.ofLoad union_pun_low_byte_u (by simp)) (by simp [WriteClash])

/-- `*(char *)(void *)&g.c`, a round trip through `void *` (#221): the
load records a member access, as for `g.c` (`load_member_touch`), so the
unsequenced store to `g.i` in `((g.i = 2) != 0) + *(char *)(void *)&g.c`
does not conflict with it (`member_byte_read_step`). -/
def derefRoundTrip : Ast.Expr :=
  let pc : QualType := .mk (.pointer charTy) {} none
  let pv : QualType := .mk (.pointer (.mk .void {} none)) {} none
  ex (.deref (.mk (.conv .pointerToPointer (.mk (.conv .pointerToPointer
    (.mk (.addrOf gMemberC) pc .rvalue default) true false []) pv .rvalue default) true false [])
    pc .rvalue default) false) charTy

theorem load_roundtrip_touch :
    Red X (.op (.conv .lvalue derefRoundTrip false false []) charTy [.loc (.blk 0 0 .whole) []]) unionObjU
      (.val (.int 4) [⟨false, 0, 0, 1, false, false, false, .plain⟩]) unionObjU :=
  .load rfl rfl (.ofLoad union_pun_low_byte_u (by simp)) (by simp [WriteClash])

/-- The same round trip in the declared union: the byte is shared by `g.i`
and the lvalue is not rooted, so its kind is `TouchKind.opaque`
(`touchKindAt`); its representation flag is still cleared. -/
theorem load_roundtrip_touch_decl :
    Red X (.op (.conv .lvalue derefRoundTrip false false []) charTy [.loc (.blk 0 0 .whole) []]) unionObj
      (.val (.int 4) [⟨false, 0, 0, 1, false, false, false, .opaque .plain⟩]) unionObj :=
  .load rfl rfl (.ofLoad union_pun_low_byte (by simp)) (by simp [WriteClash])

/-- The shape of the frontend's `g.b[1]` (`frontend_member_lvalues`):
the subscript of a decayed member array. `Red.load` classifies the
lvalue by its syntax only (`lvRepr`), so the member's composite and type
here are nominal, and the load is of the designated location, offset 1
of `unionObj`, where the stored `0x01020304` has 3: the read is recorded
as a member access. Evaluating the subscript itself is not exercised. -/
def gB1 : Ast.Expr :=
  let pc : QualType := .mk (.pointer charTy) {} none
  ex (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (ex (.member (ex (.var (.global "g")) uTy) 3 1)
    (.mk (.array charTy (.fixed 4)) {} none)) false false []) pc .rvalue default)
    (.mk (.intConst 1) intTy .rvalue default) 1 false) pc .rvalue default) true) charTy

theorem load_index_byte : Mem.Load unionObj (.int 1 true) 1 (.blk 0 1 .whole) 0 1 unionObj (.int 3) := by
  refine .mk (blk := Mem.setBytes (SemTests.blk0 SemTestsStructs.uDecl 4 4 (.object true) .unit none false .undef) 0
    ((bytesOfInt 4 0x01020304).map .int)) (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  have hb : Mem.getBytes (Mem.setBytes (SemTests.blk0 SemTestsStructs.uDecl 4 4 (.object true) .unit none false .undef) 0
      ((bytesOfInt 4 0x01020304).map .int)) 1 (Chunk.int 1 true).size = [.int 3] := by decide
  have hv : (Val.int 3) = .int (intOfBytes true [3]) := by decide
  rw [hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) .nil) rfl

theorem load_index_touch :
    Red X (.op (.conv .lvalue gB1 false false []) intTy [.loc (.blk 0 1 .whole) []]) unionObj
      (.val (.int 3) [⟨false, 0, 1, 1, false, false, false, .plain⟩]) unionObj :=
  .load rfl rfl (.ofLoad load_index_byte (by simp)) (by simp [WriteClash])

/-- The load guard for `g.b[g.i++]`: with the increment's write of `g.i`
pending, a read of the byte at offset 0 through a distinct member does
not clash with it (`Red.load`'s `WriteClash`) and steps. (The lvalue is
`gB1`'s shape and the memory `unionObj`, both nominal; with `g.i`
committed to 1 or still 0, see `SemTestsEvalOrder.order_postfix_new`
and `SemTestsEvalOrder.order_postfix_old`.) Through
`((unsigned char *)&x)[x++]` it would not (`SemTestsLoadClash.load_byte_clash_ub`). -/
theorem load_member_pending_wide_ok :
    Red X (.op (.conv .lvalue gB1 false false []) intTy [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 4, false, false, false, .plain⟩]])
      unionObj (.val (.int 4) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 1, false, false, false, .plain⟩]) unionObj :=
  .load rfl rfl (.ofLoad union_pun_low_byte (by simp)) (by unfold WriteClash Touch.Same; decide)

theorem noConflict_nil_left (g : Footprint) : NoConflict [[], g] := by
  intro i j f g' hij hf hg ⟨x, hx, y, hy, _⟩
  match i, j with
  | 0, _ => cases hf; simp at hx
  | 1, 0 => cases hg; simp at hy
  | 1, 1 => exact hij rfl
  | _ + 2, _ => simp at hf
  | 1, _ + 2 => simp at hg

/-- Storing `5` to `g.c` records a store that is a member access. -/
theorem assign_member_touch : ∃ m', Red X (.op (.assign gMemberC (.mk (.intConst 5) charTy .rvalue default)) charTy
    [.loc (.blk 0 0 .whole) [], .val (.int 5) []]) unionObj (.val (.int 5) [⟨true, 0, 0, 1, false, false, false, .plain⟩]) m' :=
  ⟨_, .assign (c := .int 1 true) (al := 1) rfl rfl (noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])⟩

/-- `*q = 5`, with `q` pointing to `g`: the store records a write that may
be to a representation, so it conflicts with an unsequenced store to
`g.i` (`(g.i = 1) + (*q = 5)`, as `(x = 1) + (*(unsigned char *)&x = 2)`,
`SemTestsR4.char_alias_conflicts`). -/
theorem assign_deref_conflicts : ∃ fp m', Red X (.op (.assign derefQ (.mk (.intConst 5) charTy .rvalue default)) charTy
    [.loc (.blk 0 0 .whole) [], .val (.int 5) []]) unionObjU (.val (.int 5) fp) m' ∧
    Conflict [⟨true, 0, 0, 4, false, false, false, .plain⟩] fp :=
  ⟨_, _, .assign (c := .int 1 true) (al := 1) rfl rfl (noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash]),
    by unfold Conflict Touch.Same; decide⟩

/-- `g.c = (g.i = 2)`: the store to the byte member does not clash with
the pending store to `g.i` in the right operand; the assignment steps. -/
theorem assign_member_over_wide_ok : ∃ m', Red X (.op (.assign gMemberC (.mk (.intConst 5) charTy .rvalue default))
    charTy [.loc (.blk 0 0 .whole) [], .val (.int 5) [⟨true, 0, 0, 4, false, false, false, .plain⟩]]) unionObj
    (.val (.int 5) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 1, false, false, false, .plain⟩]) m' :=
  ⟨_, .assign (c := .int 1 true) (al := 1) rfl rfl (noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide)⟩

/-- `*q = (g.i = 2)` with `q` pointing to `g`: the byte store may be to
the representation of `g.i`, unsequenced with the pending store to it,
so there is no step. -/
theorem assign_repr_over_wide_ub (r' : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign derefQ (.mk (.intConst 5) charTy .rvalue default))
      charTy [.loc (.blk 0 0 .whole) [], .val (.int 5) [⟨true, 0, 0, 4, false, false, false, .plain⟩]]) unionObjU r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign _ hacc _ hs hcl =>
    have : accessOf X.L.target (X.L.enums X.act.unit) derefQ.ty = some (.int 1 true, 1) := rfl
    rw [this] at hacc; cases hacc
    cases hs with
    | mk hr _ _ _ =>
      cases hr with
      | blk => exact hcl (by unfold WriteClash Touch.Same; decide)
  | assignNullptr _ hn => cases hn

def kInt : ArithKind := .signed 32

/-- `(*q)++`, `q` pointing to `g`: `Red.incDec` reads and writes the byte
as accesses that may be to a representation, and so its footprint
conflicts with a read of `g.i` unsequenced with it (`(*q)++ + g.i` is
undefined, C17 6.5p2). -/
theorem incdec_deref_touch : ∃ m', Red X (.op (.incDec false true derefQ kInt intTy false) charTy [.loc (.blk 0 0 .whole) []])
    unionObjU (.val (.int 4) [⟨false, 0, 0, 1, false, false, true, .plain⟩, ⟨true, 0, 0, 1, false, false, true, .plain⟩]) m' ∧
    Conflict [⟨false, 0, 0, 1, false, false, true, .plain⟩, ⟨true, 0, 0, 1, false, false, true, .plain⟩]
      [⟨false, 0, 0, 4, false, false, false, .plain⟩] :=
  ⟨_, .incDec (c := .int 1 true) (al := 1) (kl := .char) (kc := .int) (r := 5) rfl rfl rfl rfl rfl (.ofLoad union_pun_low_byte_u (by simp))
    (by decide) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by simp [WriteClash]), by unfold Conflict Touch.Same; decide⟩

/-- `++g.b[g.i++]`'s shape: the increment of the byte member with a pending
store to `g.i` in its designator does not clash with it, and steps
(`Red.incDec`'s `WriteClash`); through `q`, `++((unsigned char *)&g.i)[g.i++]`'s
shape, it clashes and has no step. -/
theorem incdec_member_pending_wide_ok : ∃ m', Red X (.op (.incDec true true gMemberC kInt intTy false) charTy
    [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 4, false, false, false, .plain⟩]]) unionObj
    (.val (.int 5) [⟨true, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 1, false, false, false, .plain⟩,
      ⟨true, 0, 0, 1, false, false, false, .plain⟩]) m' :=
  ⟨_, .incDec (c := .int 1 true) (al := 1) (kl := .char) (kc := .int) (r := 5) rfl rfl rfl rfl rfl (.ofLoad union_pun_low_byte (by simp))
    (by decide) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide)⟩

theorem incdec_repr_pending_wide_ub (r' : RExpr) (m' : Mem) :
    ¬ Red X (.op (.incDec true true derefQ kInt intTy false) charTy
      [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 4, false, false, false, .plain⟩]]) unionObjU r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | incDec _ hacc _ _ _ _ _ hs hc =>
    have : accessOf X.L.target (X.L.enums X.act.unit) derefQ.ty = some (.int 1 true, 1) := rfl
    rw [this] at hacc; cases hacc
    cases hs with
    | mk hr =>
      cases hr with
      | blk => exact hc (by unfold WriteClash Touch.Same; decide)
  | fincDec _ _ hk => simp [kInt, arithFltOf] at hk

/-- `*q += (g.i = 2, 1)`, `q` pointing to `g`: the implicit read of the
byte may be of the representation of `g.i`, and is unsequenced with the
write to it in the right operand (the comma orders it only within that
operand, 6.5.16.2p3), so there is no step (`CompoundNoConflict`). -/
theorem compound_repr_over_wide_ub (r' : RExpr) (m' : Mem) :
    ¬ Red X (.op (.compoundAssign .add kInt derefQ (.mk (.intConst 1) intTy .rvalue default) intTy .intPromotion
      .assign false) charTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) unionObjU r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc hnc hl =>
    have : accessOf X.L.target (X.L.enums X.act.unit) derefQ.ty = some (.int 1 true, 1) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)
  | fcompound _ _ _ _ _ hk => simp [kInt, arithFltOf] at hk

/-- `g.c += (g.i = 2, 1)`: the implicit read through the member does not
conflict with the write to `g.i`. -/
theorem compound_member_over_wide_ok :
    CompoundNoConflict [] ⟨false, 0, 0, 1, false, false, false, .plain⟩ [⟨true, 0, 0, 4, true, false, false, .plain⟩] :=
  ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩

def vcharTy : QualType := .mk (.int .char) { volatile := true } none
def derefQv : Ast.Expr :=
  ex (.deref (.mk (.var (.local "q")) (.mk (.pointer vcharTy) {} none) .rvalue default) false) vcharTy

/-- `*q += (g.i = 2, 1)` with `q` a `volatile char *` pointing to `g`:
the volatile read-modify-write's implicit read of the byte conflicts
with the write to `g.i` as for `compound_repr_over_wide_ub`, so
`VolRMW.compound` has no step. -/
theorem vol_compound_repr_over_wide_ub (evs : List Event) (r' : RExpr) (m' : Mem) :
    ¬ VolRMW X.L.target (X.L.enums X.act.unit) (X.L.prog X.act.unit) (.op (.compoundAssign .add kInt derefQv (.mk (.intConst 1) intTy .rvalue default) intTy
      .intPromotion .assign false) vcharTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 4, true, false, false, .plain⟩]])
      unionObjU evs r' m' := by
  intro h
  cases h with
  | compound _ hacc hnc hl =>
    have : accessOf X.L.target (X.L.enums X.act.unit) derefQv.ty = some (.int 1 true, 1) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)

/-! ### Kernel-checked classification -/

def cCharTy : QualType := .mk (.int .char) { const := true } none
def ucCharTy : QualType := .mk (.int .uchar) { const := true } none
def rv (n : ExprNode) (ty : QualType) : Ast.Expr := .mk n ty .rvalue default
def ptrTo (t : QualType) : QualType := .mk (.pointer t) {} none
/-- `*(T *)&g.c`, the conversion from `char *` to `T *`. -/
def castMember (t : QualType) : Ast.Expr :=
  ex (.deref (rv (.conv .pointerToPointer (rv (.addrOf gMemberC) (ptrTo charTy)) true false []) (ptrTo t)) false) t

/-- The classification reduces in the kernel: `*(const char *)&g.c`
changes only qualifiers, a member access; `*(const unsigned char *)&g.c`
changes the type, flagged. -/
theorem qualconv_kernel : lvRepr (castMember cCharTy) = false ∧ lvRepr (castMember ucCharTy) = true := by
  decide

/-! ### Footprints of successful byte compound assignments -/

/-- `g.c += 1` steps and records its read and write of the byte as
member accesses; `*q += 1` as accesses that may be to a representation. -/
theorem compound_member_touch : ∃ m', Red X (.op (.compoundAssign .add kInt gMemberC (rv (.intConst 1) intTy) intTy
    .intPromotion .assign false) charTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]) unionObj
    (.val (.int 5) [⟨false, 0, 0, 1, false, false, false, .plain⟩, ⟨true, 0, 0, 1, false, false, false, .plain⟩]) m' :=
  ⟨_, .compound (c := .int 1 true) (al := 1) (s := true) (w := 32) (m₁ := unionObj) (m₂ := unionObj) (m₃ := unionObj)
    rfl rfl ⟨noConflict_nil_left _, by simp [Conflict]⟩ (.ofLoad union_pun_low_byte (by simp))
    (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .char) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])⟩

theorem compound_deref_touch : ∃ m', Red X (.op (.compoundAssign .add kInt derefQ (rv (.intConst 1) intTy) intTy
    .intPromotion .assign false) charTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]) unionObjU
    (.val (.int 5) [⟨false, 0, 0, 1, false, false, true, .plain⟩, ⟨true, 0, 0, 1, false, false, true, .plain⟩]) m' :=
  ⟨_, .compound (c := .int 1 true) (al := 1) (s := true) (w := 32) (m₁ := unionObjU) (m₂ := unionObjU) (m₃ := unionObjU)
    rfl rfl ⟨noConflict_nil_left _, by simp [Conflict]⟩ (.ofLoad union_pun_low_byte_u (by simp))
    (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .char) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])⟩

/-! ### Footprints of volatile and floating byte accesses through a pointer -/

/-- A volatile `char` read through `q` at offset 4 of the volatile
tests' object (holding 7). -/
def vqLoad : RExpr := .op (.conv .lvalue derefQv false false []) intTy [.loc (.blk 0 4 .whole) []]
def vqStore : RExpr := .op (.assign derefQv (rv (.intConst 5) vcharTy)) vcharTy [.loc (.blk 0 4 .whole) [], .val (.int 5) []]

/-- The volatile read `*q` records a read that may be of a
representation. -/
theorem vol_deref_load_touch {a : Act} : ∃ ev m', VolStep SemTestsVolatile.L a vqLoad (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) ev
    (.val (.int 7) [⟨false, 0, 4, 1, false, false, true, .plain⟩]) m' :=
  ⟨_, _, .load (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (by simp [WriteClash]) (SemTestsVolatile.reveal16 (off := 4)) (.int rfl)⟩

/-- The volatile store `*q = 5` records a store that may be to a
representation. -/
theorem vol_deref_store_touch {a : Act} : ∃ ev m', VolStep SemTestsVolatile.L a vqStore (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) ev
    (.val (.int 5) [⟨true, 0, 4, 1, false, false, true, .plain⟩]) m' :=
  ⟨_, _, .store (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl (noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])
    (.known rfl rfl rfl) (.int rfl)⟩

/-- The volatile update `*q += 1` with `*q` holding 7: its read and its
write are both recorded as accesses that may be to a representation
(`VolRMW.compound`), so an enclosing expression checks them against an
unsequenced wider access. -/
theorem vol_compound_deref_touch : ∃ evs m', VolRMW SemTestsVolatile.L.target #[] (SemTestsVolatile.L.prog 0)
    (.op (.compoundAssign .add kInt derefQv (rv (.intConst 1) intTy) intTy .intPromotion .assign false) vcharTy
      [.loc (.blk 0 4 .whole) [], .val (.int 1) []]) (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) evs
    (.val (.int 8) [⟨false, 0, 4, 1, false, false, true, .plain⟩, ⟨true, 0, 4, 1, false, false, true, .plain⟩]) m' :=
  ⟨_, _, .compound (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) (s := true) (w := 32) rfl rfl
    ⟨noConflict_nil_left _, by simp [Conflict]⟩
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (SemTestsVolatile.reveal16 (off := 4)) (.int rfl)
    (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .char) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash]) (.int rfl)⟩

/-- A volatile `char` read or store through `q`, pointing into the
representation of a wider object whose store is pending (4 bytes at the
same place), clashes with it: no step (`VolStep`'s `WriteClash`). -/
theorem vol_deref_clash_ub {a : Act} :
    (¬ ∃ ev r' m', VolStep SemTestsVolatile.L a (.op (.conv .lvalue derefQv false false []) intTy
      [.loc (.blk 0 4 .whole) [⟨true, 0, 4, 4, false, false, false, .plain⟩]]) (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) ev r' m') ∧
    (¬ ∃ ev r' m', VolStep SemTestsVolatile.L a (.op (.assign derefQv (rv (.intConst 5) vcharTy)) vcharTy
      [.loc (.blk 0 4 .whole) [⟨true, 0, 4, 4, false, false, false, .plain⟩], .val (.int 5) []])
      (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) ev r' m') := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨ev, r', m', h⟩
  · cases h with
    | load _ hacc hl hc =>
      cases hacc
      obtain ⟨_, _, hl⟩ := hl.toLoad
      cases hl with
      | mk hr _ _ => cases hr with
        | blk => exact hc (by unfold WriteClash Touch.Same; decide)
  · cases h with
    | store _ hacc _ hs hc =>
      cases hacc
      cases hs with
      | mk hr _ _ _ => cases hr with
        | blk => exact hc (by unfold WriteClash Touch.Same; decide)

/-- The volatile `(*q)++`, `q` a `volatile char *` and `*q` holding 7:
its read and write are recorded as accesses that may be to a
representation (`VolRMW.incDec`), so they conflict with a read of a
wider object at the same place (`(*q)++ + g.i`, C17 6.5p2). -/
theorem vol_incdec_deref_touch : ∃ evs m', VolRMW SemTestsVolatile.L.target #[] (SemTestsVolatile.L.prog 0)
    (.op (.incDec false true derefQv kInt intTy false) vcharTy [.loc (.blk 0 4 .whole) []])
    (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) evs
    (.val (.int 7) [⟨false, 0, 4, 1, false, false, true, .plain⟩, ⟨true, 0, 4, 1, false, false, true, .plain⟩]) m' ∧
    Conflict [⟨false, 0, 4, 1, false, false, true, .plain⟩, ⟨true, 0, 4, 1, false, false, true, .plain⟩]
      [⟨false, 0, 4, 4, false, false, false, .plain⟩] :=
  ⟨_, _, .incDec (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) (kl := .char) (kc := .int) (r := 8)
    rfl rfl rfl rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (SemTestsVolatile.reveal16 (off := 4)) (.int rfl) (by decide)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash]) (.int rfl),
    by unfold Conflict Touch.Same; decide⟩

/-- A volatile byte member, `gv.c` of `volatile union u gv`. -/
def gMemberV : Ast.Expr := ex (.member (ex (.var (.global "gv")) uTy) 3 1) vcharTy

/-- A volatile `char` member read or stored with a pending store to a
wider member at the same place: a distinct member, so no clash, and the
access takes its step (`VolStep`'s `WriteClash`; through `q`,
`vol_deref_clash_ub`). -/
theorem vol_member_pending_wide_ok {a : Act} :
    (∃ ev m', VolStep SemTestsVolatile.L a (.op (.conv .lvalue gMemberV false false []) intTy
      [.loc (.blk 0 4 .whole) [⟨true, 0, 4, 4, false, false, false, .plain⟩]]) (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) ev
      (.val (.int 7) [⟨true, 0, 4, 4, false, false, false, .plain⟩, ⟨false, 0, 4, 1, false, false, false, .plain⟩]) m') ∧
    (∃ ev m', VolStep SemTestsVolatile.L a (.op (.assign gMemberV (rv (.intConst 5) vcharTy)) vcharTy
      [.loc (.blk 0 4 .whole) [⟨true, 0, 4, 4, false, false, false, .plain⟩], .val (.int 5) []])
      (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) ev
      (.val (.int 5) [⟨true, 0, 4, 4, false, false, false, .plain⟩, ⟨true, 0, 4, 1, false, false, false, .plain⟩]) m') :=
  ⟨⟨_, _, .load (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
        (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
      (by unfold WriteClash Touch.Same; decide) (SemTestsVolatile.reveal16 (off := 4)) (.int rfl)⟩,
   ⟨_, _, .store (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl
      (by intro i j f g hij hf hg hc
          match i, j with
          | 0, 1 | 1, 0 =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
            subst hf hg; obtain ⟨x, hx, y, hy, -⟩ := hc; simp at hx hy
          | 0, 0 | 1, 1 => exact absurd rfl hij
          | _ + 2, _ | _, _ + 2 => simp at hf hg)
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
      (by unfold WriteClash Touch.Same; decide) (.known rfl rfl rfl) (.int rfl)⟩⟩

/-- The volatile `++*q` through `q` into `g.i`'s representation, with a
store to `g.i` pending in its designator: the update clashes with it,
no step (`VolRMW.incDec`'s `WriteClash`). -/
theorem vol_incdec_repr_pending_wide_ub : ¬ ∃ evs r' m', VolRMW SemTestsVolatile.L.target #[] (SemTestsVolatile.L.prog 0)
    (.op (.incDec true true derefQv kInt intTy false) vcharTy [.loc (.blk 0 4 .whole) [⟨true, 0, 4, 4, false, false, false, .plain⟩]])
    (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) evs r' m' := by
  rintro ⟨evs, r', m', h⟩
  cases h with
  | incDec _ hacc _ _ _ _ _ _ _ hs hc =>
    have : accessOf SemTestsVolatile.L.target #[] derefQv.ty = some (.int 1 true, 1) := rfl
    rw [this] at hacc; cases hacc
    cases hs with
    | mk hr =>
      cases hr with
      | blk => exact hc (by unfold WriteClash Touch.Same; decide)

/-- A whole read of `g` (4 bytes) against a store to a 3-bit field at
the start: the read's one-bit entries are within the field's bits, so
they conflict through `Touch.repr` (`aggBits`), not only by equal
ranges. -/
theorem agg_bits_wide_field_conflict : Conflict (aggBits 0 0 4) (bfFoot SemTestsBitfields.bfA true 0 0) := by
  unfold Conflict Touch.Same; decide

/-- `agg_bits_wide_field_conflict` for the bits `Red.loadAgg` records
(`aggBitsAt`), through the declared `g`. -/
theorem agg_bits_wide_field_conflict_at :
    Conflict (aggBitsAt Mem.empty (.mk (.var (.local "g")) uTy .lvalue default) false 0 0 4)
      (bfFoot SemTestsBitfields.bfA true 0 0) := by
  unfold Conflict Touch.Same; decide

/-- Volatile updates of a byte member, `gv.c += 1` with a settled store to
a wider member in the right operand (`gv.c += (gv.i = 2, 1)`) and
`++gv.c` with one pending in its designator: distinct members, so the
read and store guards pass and each update takes its step
(`VolRMW.compound`, `VolRMW.incDec`; through `q`,
`vol_compound_repr_over_wide_ub`, `vol_incdec_repr_pending_wide_ub`). -/
theorem vol_member_update_pending_wide_ok :
    (∃ evs m', VolRMW SemTestsVolatile.L.target #[] (SemTestsVolatile.L.prog 0)
      (.op (.compoundAssign .add kInt gMemberV (rv (.intConst 1) intTy) intTy .intPromotion .assign false) vcharTy
        [.loc (.blk 0 4 .whole) [], .val (.int 1) [⟨true, 0, 4, 4, true, false, false, .plain⟩]])
      (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) evs
      (.val (.int 8) [⟨true, 0, 4, 4, true, false, false, .plain⟩, ⟨false, 0, 4, 1, false, false, false, .plain⟩,
        ⟨true, 0, 4, 1, false, false, false, .plain⟩]) m') ∧
    (∃ evs m', VolRMW SemTestsVolatile.L.target #[] (SemTestsVolatile.L.prog 0)
      (.op (.incDec true true gMemberV kInt intTy false) vcharTy [.loc (.blk 0 4 .whole) [⟨true, 0, 4, 4, false, false, false, .plain⟩]])
      (SemTestsVolatile.mem 8 SemTestsVolatile.seven SemTestsVolatile.vI2) evs
      (.val (.int 8) [⟨true, 0, 4, 4, false, false, false, .plain⟩, ⟨false, 0, 4, 1, false, false, false, .plain⟩,
        ⟨true, 0, 4, 1, false, false, false, .plain⟩]) m') :=
  ⟨⟨_, _, .compound (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) (s := true) (w := 32) rfl rfl
    ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (SemTestsVolatile.reveal16 (off := 4)) (.int rfl)
    (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .char) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide) (.int rfl)⟩,
   ⟨_, _, .incDec (c := .int 1 true) (al := 1) (b := 0) (off := 4) (base := 16) (kl := .char) (kc := .int) (r := 8)
    rfl rfl rfl rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [7]) (SemTestsVolatile.exposeInts _ [7]) rfl)) (by simp))
    (SemTestsVolatile.reveal16 (off := 4)) (.int rfl) (by decide)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide) (.int rfl)⟩⟩

def fourD : BitVec 64 := 0x4010000000000000      -- 4.0
def fiveHalfD : BitVec 64 := 0x4016000000000000  -- 5.5

/-- `*q += 1.5` with `*q` the byte holding 4: computed in `double`
(5.5) and truncated back to 5; the read and write are recorded as
accesses that may be to a representation (`Red.fcompound`). -/
theorem fcompound_deref_touch : ∃ m', Red X (.op (.compoundAssign .add .double derefQ (SemTestsFltCompound.rvy SemTestsFltCompound.dQT)
    SemTestsFltCompound.dQT .usualArith .assign false) charTy [.loc (.blk 0 0 .whole) [], .val (.f64 SemTestsFltCompound.onePt5d) []])
    unionObjU (.val (.int 5) [⟨false, 0, 0, 1, false, false, true, .plain⟩, ⟨true, 0, 0, 1, false, false, true, .plain⟩]) m' :=
  ⟨_, .fcompound (c := .int 1 true) (al := 1) (a := .f64 fourD) (z := .f64 fiveHalfD) rfl rfl
    ⟨noConflict_nil_left _, by simp [Conflict]⟩ (.ofLoad union_pun_low_byte_u (by simp))
    (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])⟩

/-- A floating compound assignment to a byte through `q` (`*q += 1.5`):
with a settled store to `g.i` in the right operand, the implicit read
conflicts with it; with one pending in the designator, the store clashes
with it. Neither steps (`Red.fcompound`'s two guards). -/
theorem fcompound_repr_pending_wide_ub (r' : RExpr) (m' : Mem) :
    (¬ Red X (.op (.compoundAssign .add .double derefQ (SemTestsFltCompound.rvy SemTestsFltCompound.dQT)
      SemTestsFltCompound.dQT .usualArith .assign false) charTy
      [.loc (.blk 0 0 .whole) [], .val (.f64 SemTestsFltCompound.onePt5d) [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) unionObjU r' m') ∧
    (¬ Red X (.op (.compoundAssign .add .double derefQ (SemTestsFltCompound.rvy SemTestsFltCompound.dQT)
      SemTestsFltCompound.dQT .usualArith .assign false) charTy
      [.loc (.blk 0 0 .whole) [⟨true, 0, 0, 4, false, false, false, .plain⟩], .val (.f64 SemTestsFltCompound.onePt5d) []]) unionObjU r' m') := by
  have : accessOf X.L.target (X.L.enums X.act.unit) derefQ.ty = some (.int 1 true, 1) := rfl
  refine ⟨VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _,
    VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _⟩
  · cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [RExpr.done] at hd
    | fcompound _ hacc hnc hl =>
      rw [this] at hacc; cases hacc
      obtain ⟨_, _, hl⟩ := hl.toLoad
      cases hl with
      | mk hr => cases hr with
        | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)
  · cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [RExpr.done] at hd
    | fcompound _ hacc _ _ _ _ _ _ hs hc =>
      rw [this] at hacc; cases hacc
      cases hs with
      | mk hr => cases hr with
        | blk => exact hc (by unfold WriteClash Touch.Same; decide)

/-- `g.c += (g.i = 2, 1)`: `Red.compound` steps, its implicit read of the
byte member not conflicting with the (settled) write to `g.i`. -/
theorem compound_member_over_wide_step : ∃ m', Red X (.op (.compoundAssign .add kInt gMemberC (rv (.intConst 1) intTy)
    intTy .intPromotion .assign false) charTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 4, true, false, false, .plain⟩]])
    unionObj (.val (.int 5) [⟨true, 0, 0, 4, true, false, false, .plain⟩, ⟨false, 0, 0, 1, false, false, false, .plain⟩,
      ⟨true, 0, 0, 1, false, false, false, .plain⟩]) m' :=
  ⟨_, .compound (c := .int 1 true) (al := 1) (s := true) (w := 32) (m₁ := unionObj) (m₂ := unionObj) (m₃ := unionObj)
    rfl rfl ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩ (.ofLoad union_pun_low_byte (by simp))
    (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .char) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide)⟩

/-! ### `g` holding an `int`

The memories of `SemTestsEvalOrder`'s tests of the evaluation orders of
`g.b[g.i++]` and `g.c += (g.i = 2, 1)`. -/

/-- `union u { unsigned i; unsigned char b[4]; char c; }`, entry 0 of
its table, and the declared type of `g`. -/
def guComp : Composite :=
  { tag := some "u", isUnion := true,
    members := #[{ name := some "i", type := .mk (.int .uint) {} none, offset := 0, align := 4 },
      { name := some "b", type := .mk (.array (.mk (.int .uchar) {} none) (.fixed 4)) {} none, offset := 0, align := 1 },
      { name := some "c", type := .mk (.int .char) {} none, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def guTy : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[guComp], enums := #[], type := .mk (.composite 0) {} none }

/-- `union u g;` holding `n` in `g.i`. -/
def uBlk (n : Int) : Block :=
  Mem.setBytes (SemTests.blk0 guTy 4 4 (.object true) .unit none false .undef) 0 ((bytesOfInt 4 n).map .int)
def uMem (n : Int) : Mem := (SemTests.mem1 (SemTests.blk0 guTy 4 4 (.object true) .unit none false .undef)).update 0 (uBlk n)

theorem uMem_low_byte (n : Int) (k : Int) (hb : Mem.getBytes (uBlk n) 0 (Chunk.int 1 true).size = [.int (BitVec.ofInt 8 k)])
    (hk : intOfBytes true [BitVec.ofInt 8 k] = k) :
    Mem.Load (uMem n) (.int 1 true) 1 (.blk 0 0 .whole) 0 0 (uMem n) (.int k) := by
  refine .mk (blk := uBlk n) (.blk rfl rfl rfl (by show 0 + 1 ≤ 4; decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  rw [hb]
  conv => rhs; rw [← hk]
  exact .int (.other (fun _ _ h => nomatch h) .nil) rfl

/-! ### Inline assembly: a byte read-write output through a pointer -/

/-- `*q`, a `char` through a pointer. -/
def qLv : Ast.Expr := .mk (.deref (.mk (.var (.local "q")) (ptrTo charTy) .rvalue default) false) charTy .lvalue default

theorem addInfoQ_ok (p : Ptr) (fp : Footprint) (v : Val) (fp' : Footprint) :
    AsmItemsOK T #[] #[] (asmItems SemTestsAsm.addInfo #[qLv] #[SemTestsAsm.rv intTy] [.loc p fp, .val v fp']) := by
  intro it hit
  simp [asmItems, SemTestsAsm.addInfo, SemTestsAsm.mkInfo, SemTestsAsm.oR] at hit
  rcases hit with rfl | rfl
  · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => by simp at h,
      fun ⟨h, _⟩ => by simp only [AsmItem.regOut] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by simp [AsmItem.regOut] at h, fun _ => rfl, fun ⟨_, h⟩ => by simp at h⟩

theorem addInfoM_ok (p : Ptr) (fp : Footprint) (v : Val) (fp' : Footprint) :
    AsmItemsOK T #[] #[] (asmItems SemTestsAsm.addInfo #[gMemberC] #[SemTestsAsm.rv intTy] [.loc p fp, .val v fp']) := by
  intro it hit
  simp [asmItems, SemTestsAsm.addInfo, SemTestsAsm.mkInfo, SemTestsAsm.oR] at hit
  rcases hit with rfl | rfl
  · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => by simp at h,
      fun ⟨h, _⟩ => by simp only [AsmItem.regOut] at h; exact absurd h (by decide)⟩
  · exact ⟨fun h => by simp [AsmItem.regOut] at h, fun _ => rfl, fun ⟨_, h⟩ => by simp at h⟩

/-- `asm ("" : "+r"(*q) : "r"(x = 1))` with `q` pointing to the first
byte of the `int` `x`: the block's read of the byte output may be of the
representation of `x`, unsequenced with the input's write to it, so the
block is undefined (C17 6.5p2). -/
theorem asm_rw_byte_repr_conflict_ub (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    Step SemTestsAsm.L .any log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩])
      (.asmOp SemTestsAsm.addInfo #[qLv] #[SemTestsAsm.rv intTy] [some (.loc (.blk 0 0 .whole) []), none] 1) k a stk
      (SemTestsAsm.mem)) none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩]]) rfl rfl
    (addInfoQ_ok _ _ _ _) .refl (SemTestsAsm.mem_placed _ _) (SemTestsAsm.outsDisj_le1 (by decide)) ?_
  · rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, hnc, -⟩
    cases ha with
    | outW _ h => exact absurd h (by decide)
    | outRW _ _ hres _ hacc hl _ ha =>
      simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hacc2 : accessOf T #[] charTy = some (.int 1 true, 1) := rfl
      change accessOf T #[] charTy = _ at hacc; rw [hacc2] at hacc; cases hacc
      cases hl with
      | mk hr =>
        cases hr
        cases ha with
        | inVal _ _ _ ha =>
          cases ha
          refine hnc 0 1 _ _ (by decide) rfl rfl
            ⟨⟨false, 0, 0, 1, false, false, true, .plain⟩, ?_, ⟨true, 0, 0, 4, false, false, false, .plain⟩, ?_,
              ⟨rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl, by decide, by decide⟩)⟩, .inr rfl⟩ <;>
            simp [asmFootprints, asmItems, RExpr.touched, Chunk.size, qLv, lvRepr, elemRepr, asmKindAt, rootedLv, rootedPtr,
              (by decide : SharedBytes SemTestsAsm.mem 0 0 1 = false)]
        | outW h => exact absurd h (by vdecide)
        | outRW h => exact absurd h (by vdecide)
        | outMem h => exact absurd h (by decide)
        | inMem _ h => cases h
    | outMem _ h => exact absurd h (by vdecide)
    | inVal h => exact absurd h (by decide)
    | inMem h => exact absurd h (by decide)

/-- `"+r"(g.c)` against an input writing `g.i` (4 bytes at the same
place): the block's read of the byte member does not conflict, so the
block starts (`Step.asmEnter`), where `"+r"(*q)` with `q` into the
representation is undefined (`asm_rw_byte_repr_conflict_ub`). -/
theorem asm_rw_byte_member_enter (log : List Event) (k : Cont) (a : Act) (stk : List Frame) :
    ∃ ev s', Step SemTestsAsm.L .any log (.expr (.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩])
      (.asmOp SemTestsAsm.addInfo #[gMemberC] #[SemTestsAsm.rv intTy] [some (.loc (.blk 0 0 .whole) []), none] 1) k a stk
      (SemTestsAsm.mem)) ev s' ∧ s' ≠ .wrong := by
  have nc : NoConflict [[⟨false, 0, 0, 1, false, false, false, .plain⟩], [⟨true, 0, 0, 4, false, false, false, .plain⟩]] := by
    intro i j f g hij hf hg hc
    match i, j with
    | 0, 1 | 1, 0 =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hf hg
      subst hf hg; revert hc; unfold Conflict Touch.Same; decide
    | 0, 0 | 1, 1 => exact hij rfl
    | _ + 2, _ | _, _ + 2 => simp at hf hg
  refine ⟨_, _, .asmEnter (rs := [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩]]) rfl rfl
    (addInfoM_ok _ _ _ _) .refl (SemTestsAsm.mem_placed _ _)
    (.outRW (c := .int 1 true) (al := 1) rfl rfl rfl rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
        (.int (ints := [7]) (SemTestsAsm.exposeInts _ [7]) rfl))
      (.int rfl) (.inVal rfl rfl (.int rfl) .nil))
    (by simpa [asmFootprints, asmItems, SemTestsAsm.addInfo, SemTestsAsm.mkInfo, RExpr.touched, Chunk.size,
      gMemberC, ex, lvRepr, memberBaseCast, asmKindAt, rootedLv] using nc)
    (SemTestsAsm.disj_single _) (SemTestsAsm.share_none (by simp [asmMemory, SemTestsAsm.addInfo, SemTestsAsm.mkInfo]))
    trivial, by simp⟩

/-! ### Bit-fields

A bit-field's footprint is its own bits, a member access (`bfTouch`,
`bfFoot`), so a bit-field does not conflict with an overlapping member
of a union, bit-field or not: distinct declared members are distinct
objects (`SemTestsBitFoot` has more cases). -/

open VerifiedCC.C.SemTestsBitfields (bfA) in
/-- `union { unsigned a:3; unsigned e:1; unsigned i; } g;`:
`(g.a = 1) + g.e`, a one-bit field inside the wider one, and
`((g.i = 2) != 0) + g.a`, a wider store over `g.a`'s byte, are defined:
distinct members (C17 6.5p2). -/
theorem bf_union_overlap_members_defined :
    ¬ Conflict (bfFoot bfA true 0 0)
      (bfFoot { unitOffset := 0, unitSize := 4, bitPos := 0, width := 1, «signed» := false } false 0 0) ∧
    ¬ Conflict [⟨true, 0, 0, 4, false, false, false, .plain⟩] (bfFoot bfA false 0 0) := by
  decide

/-- A compound literal's initialisation of a 32-bit field (`bfInitFoot`)
does not conflict with a read of an overlapping union member at the same
place, another object. -/
theorem bf_init_wide_defined :
    ¬ Conflict (bfInitFoot { unitOffset := 0, unitSize := 4, bitPos := 0, width := 32, «signed» := false } 0 0)
      [⟨false, 0, 0, 4, false, false, false, .plain⟩] := by
  decide

/-! ### A VLA type name's bound, `vlaBoundExpr`

The pinned frontend gives a cast to a pointer to a variable length array,
`(char (*)[n])&g.c`, as `vlaBoundExpr x n rest` (`Red.vlaBoundL` saves the
bound, `Red.vlaBoundR` gives `rest`'s value), where it gave a comma expression before. The
classifications follow `rest` as they follow a comma's right operand. -/

/-- `vlaBoundExpr "__vla.0" 1 e`, the bound a constant (its value does not
matter to the classifications). -/
def vlaB (e : Ast.Expr) : Ast.Expr := rv (.vlaBoundExpr "__vla.0" (rv (.intConst 1) intTy) e) e.ty

/-- `&g.c` and `(unsigned char *)&g.c`. -/
def addrGc : Ast.Expr := rv (.addrOf gMemberC) (ptrTo charTy)
def castGc : Ast.Expr := rv (.conv .pointerToPointer addrGc true false []) (ptrTo ucCharTy)
/-- The decay of `g.b`. -/
def decayGb : Ast.Expr :=
  rv (.conv .arrayDecay (ex (.member (ex (.var (.global "g")) uTy) 3 1) (.mk (.array charTy (.fixed 4)) {} none))
    false false []) (ptrTo charTy)

/-- Through the bound: a pointer conversion is seen (`ptrCast`), `*&g.c`
is a member access (`elemRepr`), a pointer into `g.b` points into the
member array (`arrRepr`), and `*&g.c` is followed to `g.c`
(`lvThrough`). -/
theorem vla_bound_transparent :
    ptrCast (vlaB castGc) = true ∧ elemRepr (vlaB addrGc) = false ∧ arrRepr (vlaB decayGb) = false ∧
      lvThrough (fun _ => true) true (vlaB addrGc) = true := by
  decide

/-- The object of a copy from `&g.c` through the bound is `g.c`. -/
theorem vla_bound_addr : addrObj (vlaB addrGc) = some gMemberC := rfl

/-- The object a pointer designates (`ptrObj`) through the bound is the
one `rest` designates. -/
theorem vla_bound_ptrObj (X : Ctx) (acc : Option Int) (pd : Option QualType) (x : String) (n e : Ast.Expr)
    (ty : QualType) (c : ValueCat) (l : SrcPos) :
    ptrObj X acc pd (.mk (.vlaBoundExpr x n e) ty c l) = ptrObj X acc pd e := by
  simp [ptrObj]

/-! ### Through an integer, a copy's pointer names no object

`memcpy((void *)(long)&g, src, n)`: the pointer operand's object
(`addrObj`) is none, so the copy is judged by the bytes it touches, not
by `g`'s designation; `addrObjP` passes a pending conversion only
through nodes of a pointer type (`pendKeeps`), and the integer
`(long)&g` is not one (c-2a-ii settled item 28, suspected 3). -/

def longTy : QualType := .mk (.int .long) {} none
def voidPtrTy : QualType := ptrTo (.mk .void {} none)
def gE : Ast.Expr := ex (.var (.global "g")) uTy
def addrG : Ast.Expr := rv (.addrOf gE) (ptrTo uTy)
/-- `(long)&g`. -/
def longG : Ast.Expr := rv (.conv .pointerToInt addrG false false []) longTy

/-- `(void *)(long)&g` names nothing; `(void *)&g` names `g`. The bare
integer `(long)&g`, which no pointer operand of a well-typed copy is,
would name `g` (the pending conversion is the integer's): so the root
of `addrObj`'s operand needs its pointer type from the typing. -/
theorem addr_through_int_none :
    addrObj (rv (.conv .intToPointer longG false false []) voidPtrTy) = none ∧
      addrObj (rv (.conv .pointerToPointer addrG false false []) voidPtrTy) = some gE ∧
      addrObj longG = some gE :=
  ⟨rfl, rfl, rfl⟩

end VerifiedCC.C.SemTestsCharMember
