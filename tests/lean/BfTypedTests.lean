/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend

/-! Unit tests of `Typed`'s `bf` flag (bit-fields PR BF-3): the accesses
to a bit-field it types at `bf := true`, and the ones it refuses there.

* **Typed at `bf := true`**: the load (lvalue conversion), store
  (assignment, also as a value), compound assignment and `++`/`--` of a
  non-volatile bit-field of an integer type other than `_Bool` and the
  128-bit types (`bfMemberOk`), of a designated structure or union
  (`bfLvalue`): a named object, `*p`/`p->`, a member, an array element.
* **Refused there**: a volatile bit-field or a bit-field of a volatile
  object, a bit-field of an enumerated, `_Bool` or 128-bit type, a
  member of a structure value (a call's, an assignment's, a
  conditional's), the address of a bit-field, a compound assignment
  computed in a floating type, and a compound assignment or `++`/`--`
  of a field whose value has GCC's type of its width (`long c:40`).
* **At `bf := false`** every one of these is refused, as before BF-3.

The source-level tests check the whole unit (`Typed.checkAt true p vla
true true bf`, at both `vla`); the raw-node tests check `bfLvalue` and
`bfMemberOk` on the unit `ctxSrc` and on edits of its layout, for the
layouts the frontend never produces. Each theorem is the named test of
mutations of `scripts/mutation_check.py` (docs/design/MUTATIONS.md,
*Bit-fields BF-3*). This module imports no proof, so that a mutant the
proofs would also reject is still killed by its named test. -/

namespace VerifiedCC.BfTypedTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- Parse and elaborate a C source without preprocessing. -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- Whether the unit is typed by `Typed.checkAt true p vla true true bf`
(floats admitted; `vol` and `atom` passed as `true`, which `Typed.func`
replaces by `false` at `vla := true`) at `bf := true` and at
`bf := false`, at `vla := false` and `vla := true`, in the order
`(false, true) (true, true) (false, false) (true, false)` of
`(vla, bf)`; the frontend's error otherwise. -/
def onlyBf (src : String) : String :=
  match parse src with
  | .ok p =>
    s!"{Typed.checkAt true p false true true true} {Typed.checkAt true p true true true true} " ++
    s!"{Typed.checkAt true p false true true false} {Typed.checkAt true p true true true false}"
  | .error e => e

def S : String :=
  "struct S { int a:3; unsigned b:5; long c:40; unsigned char d:2; short e:9; unsigned long long w:64; } s; "

/-! ### Source-level -/

/-- The loads, of selected widths of both signednesses (up to the 64-bit
boundary), of a named object, through a pointer, of a member, of an
array element (also indexed by a bit-field), of a union. -/
theorem bf_load_typed : True := by
  run_tac do
    for b in ["int f(void) { return s.a; }", "unsigned f(void) { return s.b; }",
        "long f(void) { return s.c; }", "int f(void) { return s.d; }", "int f(void) { return s.e; }",
        "unsigned long long f(void) { return s.w; }", "int f(struct S *p) { return p->a; }",
        "struct T { struct S s; } t; int f(void) { return t.s.a; }",
        "struct S arr[3]; int f(void) { return arr[1].a; }",
        "struct S arr[2]; int f(void) { return arr[s.a].b; }",
        "union U { int a:3; unsigned b:7; } u; int f(void) { return u.a; }",
        "int f(void) { return s.a / 2; }", "double f(void) { return s.a; }"] do
      expectEq (b, onlyBf (S ++ b)) (b, "true true false false")
  trivial

/-- The stores: assignment, also as a value and from a converted value. -/
theorem bf_store_typed : True := by
  run_tac do
    for b in ["void f(void) { s.a = 2; }", "int f(void) { return s.a = 2; }",
        "void f(struct S *p) { p->c = 5; }", "void f(void) { s.a = 1.5; }",
        "int f(void) { struct S l; l.a = 1; return l.a; }"] do
      expectEq (b, onlyBf (S ++ b)) (b, "true true false false")
  trivial

/-- The read-modify-writes: compound assignment and `++`/`--`. -/
theorem bf_rmw_typed : True := by
  run_tac do
    for b in ["int f(void) { return s.a += 1; }", "unsigned f(void) { return s.b |= 2; }",
        "int f(void) { return s.a *= 2; }", "int f(void) { return s.a <<= 2; }",
        "int f(void) { return s.a++; }", "unsigned f(void) { return --s.b; }"] do
      expectEq (b, onlyBf (S ++ b)) (b, "true true false false")
  trivial

/-- End-to-end refusals at `bf := true`. Several of these verdicts are
also forced by checks other than the bit-field ones (`usedDeclsOk` for
the external `g` with a structure result, the structure assignment and
conditional of a structure holding a bit-field, the slice view of the
128-bit load), so the named tests of the bit-field checks' mutations
are the raw-node ones below (`bf_lvalue_shape`, `bf_member_layout`,
`bf_member_types`). -/
theorem bf_refused : True := by
  run_tac do
    for s in ["struct S { int a:3; }; volatile struct S s; int f(void) { return s.a; }",
        "struct S { volatile int a:3; } s; int f(void) { return s.a; }",
        "struct S { volatile int a:3; } s; void f(void) { s.a = 1; }",
        "volatile struct S { int a:3; } s; void f(void) { s.a++; }",
        "enum E { A, B }; struct S { enum E e:2; } s; int f(void) { return s.e; }",
        "struct S { _Bool a:1; } s; _Bool f(void) { return s.a; }",
        "struct S { unsigned __int128 a:5; } s; int f(void) { return s.a; }",
        "struct S { int a:3; }; struct S g(void); int f(void) { return g().a; }",
        "struct S { int a:3; } s; int f(void) { return (s = s).a; }",
        "struct S { int a:3; } s; int f(void) { return (0 ? s : s).a; }",
        "struct S { int a:3; } s; int f(void) { return s.a += 1.5; }"] do
      expectEq (s, onlyBf s) (s, "false false false false")
  trivial

/-- A compound assignment or `++`/`--` of a bit-field whose value has
GCC's type of its width (`IntKind.bits`: a field wider than `int` and
narrower than its declared type, the frontend's `bitFieldKind`) is
refused at `bf := true`: its computation type has no slice view, as
every arithmetic on such a value has none. Its load and its assignment
are typed; a field as wide as `int` or as its declared type is
read-modify-written in that type. -/
theorem bf_bits_rmw_refused : True := by
  run_tac do
    for (d, t, rmw) in [("long c:40", "long", false), ("unsigned long c:33", "unsigned long", false),
        ("long c:63", "long", false), ("long c:64", "long", true), ("unsigned c:32", "unsigned", true),
        ("int c:32", "int", true), ("unsigned long c:32", "unsigned long", true)] do
      let u := s!"struct S \{ {d}; } s; "
      let r := if rmw then "true true false false" else "false false false false"
      expectEq (d, onlyBf (u ++ s!"{t} f(void) \{ return s.c; }"), onlyBf (u ++ s!"void f(void) \{ s.c = 1; }"))
        (d, "true true false false", "true true false false")
      expectEq (d, onlyBf (u ++ s!"{t} f(void) \{ return s.c += 1; }"), onlyBf (u ++ s!"{t} f(void) \{ return ++s.c; }"),
          onlyBf (u ++ s!"{t} f(void) \{ return s.c--; }"))
        (d, r, r, r)
  trivial

/-- `Typed.check` pins `bf := false`: a unit typed at `bf := true` is
not typed by it. -/
theorem bf_check_pinned : True := by
  run_tac do
    let b := "int f(void) { return s.a; }"
    match parse (S ++ b) with
    | .ok p => expectEq (Typed.checkAt true p false true false true, Typed.check p) (true, false)
    | .error e => throwError e
  trivial

/-! ### Raw nodes of the unit `ctxSrc` -/

def ctxSrc : String :=
  "struct S { int a:3; unsigned b:5; long c:40; long z; } s; volatile struct S vs; struct T { int x; } t; " ++
  "struct U { int a:3; } u;"

def P0 : Program := match parse ctxSrc with
  | .ok p => p
  | .error _ => default

def X : Typed.Ctx := { P := P0, vars := [] }

/-- The entries of `S` and `U` in the composite table. -/
def cS : Nat := 1
def cU : Nat := 3

def iInt : QualType := .mk (.int .int) {} none
def uInt : QualType := .mk (.int .uint) {} none
def lInt : QualType := .mk (.int .long) {} none
def vInt : QualType := .mk (.int .int) { volatile := true } none
def sTy : QualType := .mk (.composite cS) {} none
def sE : Expr := .mk (.var (.global "s" none)) sTy .lvalue default
def vsE : Expr := .mk (.var (.global "vs" none)) (.mk (.composite cS) { volatile := true } none) .lvalue default
def bfE (x : Expr) (c i : Nat) (ty : QualType) : Expr := .mk (.bitField x c i) ty .lvalue default

/-- `X` with member `i` of `S` replaced by `f` of it. -/
def withM (i : Nat) (f : Member → Member) : Typed.Ctx :=
  { X with P := { P0 with composites := P0.composites.modify cS fun d => { d with members := d.members.modify i f } } }

/-- `X` with the layout of bit-field `i` of `S` replaced by `f` of it. -/
def withBf (i : Nat) (f : BitFieldLayout → BitFieldLayout) : Typed.Ctx :=
  withM i fun m => { m with bitField := m.bitField.map f }

/-- The table is as `cS`, `cU` say: `S` of 16 bytes, with `a`, `b` in
its first word and `c` in its second byte onwards; `U` with one
bit-field. -/
theorem bf_ctx : True := by
  run_tac do
    expectEq (parse ctxSrc).toOption.isSome true
    expectEq (C.compSize P0.composites cS) (some 16)
    expectEq ((C.memberOf P0.composites cS 0).bind (·.bitField))
      (some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, signed := true })
    expectEq ((C.memberOf P0.composites cS 2).bind (·.bitField))
      (some { unitOffset := 0, unitSize := 8, bitPos := 8, width := 40, signed := true })
    expectEq ((C.memberOf P0.composites cU 0).map (·.bitField.isSome)) (some true)
  trivial

/-- The designator: a non-volatile lvalue of the structure the node
names, a field of the node's type that is not volatile. -/
theorem bf_lvalue_shape : True := by
  run_tac do
    expectEq [Typed.bfLvalue X (bfE sE cS 0 iInt), Typed.bfLvalue X (bfE sE cS 1 uInt),
      Typed.bfLvalue X (bfE sE cS 2 lInt)] [true, true, true]
    -- of another structure's field, of a volatile type, of a volatile
    -- object, of an rvalue, of an undeclared object; a missing field; a
    -- non-bit-field member node
    expectEq [Typed.bfLvalue X (bfE sE cU 0 iInt), Typed.bfLvalue X (bfE sE cS 0 vInt),
      Typed.bfLvalue X (bfE vsE cS 0 iInt), Typed.bfLvalue X (bfE (.mk sE.node sTy .rvalue default) cS 0 iInt),
      Typed.bfLvalue X (bfE (.mk (.var (.global "zz" none)) sTy .lvalue default) cS 0 iInt),
      Typed.bfLvalue X (bfE sE cS 4 iInt), Typed.bfLvalue X (.mk (.member sE cS 0) iInt .lvalue default)]
      [false, false, false, false, false, false, false]
  trivial

/-- A bit-field has no address (C17 6.5.3.2p1): `lvalue` refuses a
bit-field designator, and so `&` of one, at `bf := true`, at both `vla`. -/
theorem bf_no_address : True := by
  run_tac do
    let e := bfE sE cS 0 iInt
    let pTy : QualType := .mk (.pointer iInt) {} none
    expectEq [Typed.lvalue X e true false true true true, Typed.lvalue X e true true false false true,
      Typed.node' X pTy (.addrOf e) true false true true true, Typed.node' X pTy (.addrOf e) true true false false true]
      [false, false, false, false]
  trivial

/-- The layouts: a bit-field of the node's type, of positive width at
most its type's, of its type's signedness, covering at most 8 bytes,
within the structure, at an offset below `2 ^ 62`. -/
theorem bf_member_layout : True := by
  run_tac do
    expectEq [Typed.bfMemberOk X cS 0 iInt, Typed.bfMemberOk X cS 0 uInt, Typed.bfMemberOk X cS 1 iInt]
      [true, false, false]
    expectEq [Typed.bfMemberOk (withBf 0 fun b => { b with width := 0 }) cS 0 iInt,
      Typed.bfMemberOk (withBf 0 fun b => { b with width := 33 }) cS 0 iInt,
      Typed.bfMemberOk (withBf 0 fun b => { b with width := 32 }) cS 0 iInt]
      [false, false, true]
    expectEq [Typed.bfMemberOk (withBf 0 fun b => { b with signed := false }) cS 0 iInt,
      Typed.bfMemberOk (withBf 1 fun b => { b with signed := true }) cS 1 uInt]
      [false, false]
    -- 9 bytes covered, and 8
    expectEq [Typed.bfMemberOk (withBf 2 fun b => { b with bitPos := 1, width := 64 }) cS 2 lInt,
      Typed.bfMemberOk (withBf 2 fun b => { b with bitPos := 0, width := 64 }) cS 2 lInt]
      [false, true]
    -- past the end of the structure, and at its last byte
    expectEq [Typed.bfMemberOk (withBf 0 fun b => { b with unitOffset := 16 }) cS 0 iInt,
      Typed.bfMemberOk (withBf 0 fun b => { b with unitOffset := 15 }) cS 0 iInt,
      Typed.bfMemberOk (withBf 0 fun b => { b with unitOffset := 15, bitPos := 7, width := 5 }) cS 0 iInt]
      [false, true, false]
    expectEq [Typed.bfMemberOk (withM 0 fun m => { m with offset := 2 ^ 62 }) cS 0 iInt,
      Typed.bfMemberOk (withM 0 fun m => { m with offset := 2 ^ 62 - 1 }) cS 0 iInt]
      [false, true]
  trivial

/-- The types: an integer type, not `_Bool` nor a 128-bit type; a
member with no bit-field layout; an enumerated member; an incomplete
structure. -/
theorem bf_member_types : True := by
  run_tac do
    let bTy : QualType := .mk (.int .bool) {} none
    let wTy : QualType := .mk (.int .uint128) {} none
    expectEq [Typed.bfMemberOk (withM 1 fun m => { m with type := bTy, bitField := m.bitField.map fun b => { b with width := 1 } }) cS 1 bTy,
      Typed.bfMemberOk (withM 1 fun m => { m with type := wTy }) cS 1 wTy,
      Typed.bfMemberOk (withM 0 fun m => { m with bitField := none }) cS 0 iInt,
      Typed.bfMemberOk (withM 0 fun m => { m with type := .mk (.enum 0) {} none }) cS 0 (.mk (.enum 0) {} none),
      Typed.bfMemberOk { X with P := { P0 with composites := P0.composites.modify cS fun d => { d with complete := false } } } cS 0 iInt]
      [false, false, false, false, false]
  trivial

end VerifiedCC.BfTypedTests
