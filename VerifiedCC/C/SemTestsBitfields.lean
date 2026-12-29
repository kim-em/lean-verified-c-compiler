/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsR3
import LeanCFrontend.Frontend
import Lean.Elab.Tactic
import VerifiedCC.C.InitOrderFacts

/-!
# Regression tests of the C semantics: bit-fields

Bit-field members (docs/C-SEMANTICS.md, *Bit-fields*): the layout the
frontend gives (System V x86-64, as GCC), the startup state, reads and
read-modify-write stores (`Mem.BFRead`, `Mem.BFWrite`), the value
conversion on store, the redexes (`Red.bfLoad`, `bfAssign`,
`bfAssignIndet`, `bfCompound`, `bfFCompound`, `bfIncDec`), their
undefined cases (`RedUB.bitField`, `bitFieldAt`, `bfFcompoundBack`), the
initialisation of automatic objects (`Step.initStoreBF`, `initZeroBF`,
`initBFV`, `initBFIndet`, `initBFUB`), and the footprint (`bfFoot`: a bit-field is its own scalar
object, C17 6.5p2).

The structure is the frontend's layout of

```c
struct S1 { int a:3; unsigned b:5; _Bool c:1; unsigned long d:40; int :0; char e; unsigned f:4; };
```

checked against the frontend in `frontend_s1_layout`. The bytes the
tests compare with are GCC's (GCC 11.5, x86-64, `-O0`): `gccS1` is the
image of `struct S1 g1 = { -1, 7, 1, 5, 'x', 3 };`, and `gccS1w` that of
a copy of it after `s.a = 5; s.b = 40; s.d = (1UL << 40) + 3; s.c = 0;
s.f = 17;`, printed byte by byte.

The frontend checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsBitfields

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy blk0 mem1 fixTy fxInt fxBytes)

/-! ### The layout -/

def uintTy : QualType := .mk (.int .uint) {} none
def boolTy : QualType := .mk (.int .bool) {} none
def ulongTy : QualType := .mk (.int .ulong) {} none
def charTy : QualType := .mk (.int .char) {} none

def bfA : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := true }
def bfB : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 3, width := 5, «signed» := false }
def bfC : BitFieldLayout := { unitOffset := 1, unitSize := 1, bitPos := 0, width := 1, «signed» := false }
def bfD : BitFieldLayout := { unitOffset := 0, unitSize := 8, bitPos := 9, width := 40, «signed» := false }
def bfZ : BitFieldLayout := { unitOffset := 8, unitSize := 0, bitPos := 0, width := 0, «signed» := true }
def bfF : BitFieldLayout := { unitOffset := 9, unitSize := 1, bitPos := 0, width := 4, «signed» := false }

def s1Members : Array Member :=
  #[{ name := some "a", type := intTy, offset := 0, bitField := some bfA, align := 4 },
    { name := some "b", type := uintTy, offset := 0, bitField := some bfB, align := 4 },
    { name := some "c", type := boolTy, offset := 1, bitField := some bfC, align := 1 },
    { name := some "d", type := ulongTy, offset := 1, bitField := some bfD, align := 8 },
    { name := none, type := intTy, offset := 8, bitField := some bfZ, align := 4 },
    { name := some "e", type := charTy, offset := 8, align := 1 },
    { name := some "f", type := uintTy, offset := 9, bitField := some bfF, align := 4 }]

def s1Comp : Composite :=
  { tag := some "S1", isUnion := false, members := s1Members, size := 16, align := 8, complete := true,
    hasFlexibleArray := false, packed := false }

/-- A copy of `struct S1` whose member `a` is `volatile`. -/
def volIntTy : QualType := .mk (.int .int) { volatile := true } none

def volA : Member := { name := some "a", type := volIntTy, offset := 0, bitField := some bfA, align := 4 }

def s1Vol : Composite := { s1Comp with members := s1Members.set! 0 volA }

/-- `struct Outer { char c; struct S1 inner; }`: `inner` at offset 8. -/
def outerMembers : Array Member :=
  #[{ name := some "c", type := charTy, offset := 0, align := 1 },
    { name := some "inner", type := .mk (.composite 0) {} none, offset := 8, align := 8 }]

def outerComp : Composite := { s1Comp with tag := some "Outer", members := outerMembers, size := 24 }

/-- `union U { unsigned a:3; unsigned char raw; }`: both members at
offset 0, `a` in the low bits of an `unsigned` unit; size 4, alignment 4. -/
def bfU : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := false }

def uMembers : Array Member :=
  #[{ name := some "a", type := uintTy, offset := 0, bitField := some bfU, align := 4 },
    { name := some "raw", type := .mk (.int .uchar) {} none, offset := 0, align := 1 }]

def uComp : Composite :=
  { tag := some "U", isUnion := true, members := uMembers, size := 4, align := 4, complete := true,
    hasFlexibleArray := false, packed := false }

/-- `struct W { unsigned __int128 b:5; }`: the field in the low bits of a
16-byte unit; size 16, alignment 16. -/
def bfW : BitFieldLayout := { unitOffset := 0, unitSize := 16, bitPos := 0, width := 5, «signed» := false }

def u128Ty : QualType := .mk (.int .uint128) {} none

def wMembers : Array Member := #[{ name := some "b", type := u128Ty, offset := 0, bitField := some bfW, align := 16 }]

def wComp : Composite :=
  { tag := some "W", isUnion := false, members := wMembers, size := 16, align := 16, complete := true,
    hasFlexibleArray := false, packed := false }

def cs : Array Composite := #[s1Comp, s1Vol, outerComp, uComp, wComp]

def s1Ty : QualType := .mk (.composite 0) {} none
def s1ArrTy : QualType := .mk (.array s1Ty (.fixed 2)) {} none

/-- GCC's image of `struct S1 g1 = { -1, 7, 1, 5, 'x', 3 };`. -/
def gccS1 : List Nat := [63, 11, 0, 0, 0, 0, 0, 0, 120, 3, 0, 0, 0, 0, 0, 0]

/-- GCC's image after `s.a = 5; s.b = 40; s.d = (1UL << 40) + 3; s.c = 0; s.f = 17;`. -/
def gccS1w : List Nat := [69, 6, 0, 0, 0, 0, 0, 0, 120, 1, 0, 0, 0, 0, 0, 0]

/-! ### The frontend's layouts and startup bytes, against GCC -/

def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def layoutSrc : String :=
  "struct S1 { int a:3; unsigned b:5; _Bool c:1; unsigned long d:40; int :0; char e; unsigned f:4; };
struct S2 { unsigned a:30; unsigned b:4; };
struct S3 { char x; int y:24; };
struct S4 { unsigned a:3; unsigned :5; unsigned b:4; };
struct S5 { char c; int :4; };
union U1 { unsigned a:3; unsigned char b; };
struct S1 g1 = { -1, 7, 1, 5, 'x', 3 };
struct S2 g2 = { 0x3fffffff, 9 };
struct S3 g3 = { 1, -2 };
struct S4 g4 = { 5, 15 };
struct S5 g5 = { 7 };
union U1 g6 = { 5 };
void f(void) { struct S1 s = { .b = 2, .f = 1 }; }"

/-- The program of `layoutSrc`, or an error. -/
def layoutProg : TacticM Ast.Program :=
  match parse layoutSrc with
  | .ok p => pure p
  | .error ids => throwError m!"rejected: {ids}"

/-- The composite with tag `t`. -/
def compNamed (p : Ast.Program) (t : String) : TacticM Composite :=
  match p.composites.toList.find? (·.tag == some t) with
  | some c => pure c
  | none => throwError m!"no composite {t}"

/-- The startup bytes of global `g` (`initBytes`), as numbers. -/
def startBytes (p : Ast.Program) (g : String) : TacticM (List Nat) := do
  let some gv := p.globals.toList.find? (·.name == g) | throwError m!"no global {g}"
  let L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
  match initBytes L 0 gv 0 with
  | some bs => bs.mapM fun | .int v => pure v.toNat | _ => throwError m!"{g}: a byte that is no integer"
  | none => throwError m!"{g}: no initial bytes"

/-- The value of member `i` of `c` in the bytes `bs`, read as the
semantics reads it (`bfBytes`, `bfVal`). -/
def readField (c : Composite) (i : Nat) (bs : List Nat) : TacticM Val := do
  let some { bitField := some bf, .. } := c.members[i]? | throwError m!"member {i} is no bit-field"
  let blk : Block := { (blk0 (fxBytes bs.length) bs.length 1 (.object true) .unit none false) with
    contents := fun j => .int (BitVec.ofNat 8 (bs.getD j 0)) }
  pure (bfVal bf (Mem.empty.intBytes (Mem.bfBytes blk bf 0)))

/-- `bs` after storing `x` to member `i` of `c`, as `Mem.BFWrite` writes
determinate bytes (`bfMerge` of the bytes that hold the field). -/
def storeField (c : Composite) (i : Nat) (x : Int) (bs : List Nat) : TacticM (List Nat) := do
  let some { bitField := some bf, .. } := c.members[i]? | throwError m!"member {i} is no bit-field"
  let o := bfCoverOff bf
  let old := ((bs.drop o).take (bfCoverLen bf)).map (BitVec.ofNat 8)
  pure (bs.take o ++ (bfMerge bf old x).map (·.toNat) ++ bs.drop (o + bfCoverLen bf))

def expectEq {α : Type} [BEq α] [Repr α] (what : String) (got want : α) : TacticM Unit :=
  unless got == want do throwError m!"{what}: got {repr got}, want {repr want}"

/-- **The frontend's layout of `struct S1` is the one these tests use**:
`a` and `b` in the first `int` unit, `c` in its own byte after them, `d`
straddling into the `unsigned long` unit from bit 9 (it fits the 8-byte
unit at offset 0), the zero-width bit-field moving to the next `int`
boundary, `e` after it, `f` in the byte after `e`; size 16, alignment 8.
A plain `int` bit-field is signed (GCC's choice, C17 6.7.2p5), `_Bool`
and `unsigned` ones are not. -/
theorem frontend_s1_layout : True := by
  run_tac do
    let p ← layoutProg
    let c ← compNamed p "S1"
    expectEq "members" c.members s1Members
    expectEq "size, align" (c.size, c.align) (16, 8)
  trivial

/-- **The startup bytes are GCC's** (`initBytes` of the frontend's flat
initialisers, *The startup state*): bit-field storage byte by byte,
unnamed bit-fields and padding zero; a field that straddles its type's
boundary starts the next unit (`S2.b`); a field after a `char` takes the
bytes after it (`S3.y`); an unnamed bit-field is padding (`S4`) and does
not raise the alignment (`S5`: 2 bytes); a union's bit-field is at its
start (`U1`). -/
theorem frontend_startup_bytes : True := by
  run_tac do
    let p ← layoutProg
    expectEq "g1" (← startBytes p "g1") gccS1
    expectEq "g2" (← startBytes p "g2") [255, 255, 255, 63, 9, 0, 0, 0]
    expectEq "g3" (← startBytes p "g3") [1, 254, 255, 255]
    expectEq "g4" (← startBytes p "g4") [5, 15, 0, 0]
    expectEq "g5" (← startBytes p "g5") [7, 0]
    expectEq "g6" (← startBytes p "g6") [5, 0, 0, 0]
    expectEq "S5 align" (← compNamed p "S5").align 1
  trivial

/-- **Reading the startup bytes gives the initialisers' values**, as GCC
prints them: `g1.a` is −1 (a signed 3-bit field holding `111`), `g1.d`
5, `g3.y` −2 (a signed 24-bit field), `g2.a` `0x3fffffff`. -/
theorem frontend_startup_values : True := by
  run_tac do
    let p ← layoutProg
    let s1 ← compNamed p "S1"
    let g1 ← startBytes p "g1"
    expectEq "g1.a" (← readField s1 0 g1) (.int (-1))
    expectEq "g1.b" (← readField s1 1 g1) (.int 7)
    expectEq "g1.c" (← readField s1 2 g1) (.int 1)
    expectEq "g1.d" (← readField s1 3 g1) (.int 5)
    expectEq "g1.f" (← readField s1 6 g1) (.int 3)
    expectEq "g3.y" (← readField (← compNamed p "S3") 1 (← startBytes p "g3")) (.int (-2))
    let s2 ← compNamed p "S2"
    let g2 ← startBytes p "g2"
    expectEq "g2.a" (← readField s2 0 g2) (.int 0x3fffffff)
    expectEq "g2.b" (← readField s2 1 g2) (.int 9)
    let s4 ← compNamed p "S4"
    expectEq "g4.b" (← readField s4 2 (← startBytes p "g4")) (.int 15)
  trivial

/-- **Stores are GCC's read-modify-writes**: storing to `g1`'s bytes as
`Mem.BFWrite` does gives GCC's image (`gccS1w`): the stored values
reduced modulo `2 ^ width` (`a = 5` holds −3, `b = 40` holds 8, `d`
keeps its low 40 bits, `f = 17` holds 1), every other bit kept (`e`,
the neighbours in shared bytes). And `S3.y` and `S2`, likewise. -/
theorem frontend_stores_gcc : True := by
  run_tac do
    let p ← layoutProg
    let s1 ← compNamed p "S1"
    let mut bs ← startBytes p "g1"
    bs ← storeField s1 0 5 bs
    bs ← storeField s1 1 40 bs
    bs ← storeField s1 3 ((2 ^ 40 : Int) + 3) bs
    bs ← storeField s1 2 0 bs
    bs ← storeField s1 6 17 bs
    expectEq "S1 stores" bs gccS1w
    expectEq "S3 store" (← storeField (← compNamed p "S3") 1 0x123456 (← startBytes p "g3")) [1, 86, 52, 18]
    let s2 ← compNamed p "S2"
    let u ← storeField s2 1 6 (← startBytes p "g2")
    expectEq "S2 stores" (← storeField s2 0 1 u) [1, 0, 0, 0, 6, 0, 0, 0]
  trivial

/-- **The initialisation steps of `struct S1 s = { .b = 2, .f = 1 };`**: a
zero step for each named member not initialised, the bit-fields `a`,
`c`, `d` included, and a store for `b` and `f`, in layout order (no
step for the unnamed bit-field, C17 6.7.9p9); each bit-field's step is
found by `bfSubobject` (so `Step.initStoreBF` and `initZeroBF` take it),
the `char` member's by `subobject`. -/
theorem frontend_init_steps : True := by
  run_tac do
    let p ← layoutProg
    let some { body := some { body := .block _ ss, locals, .. }, .. } := p.functions.toList.find? (·.name == "f")
      | throwError "no f"
    let some steps := ss.toList.findSome? (fun | .init _ steps => some steps | _ => none) | throwError "no init"
    let some lv := locals[0]? | throwError "no local"
    let kinds := steps.toList.map fun
      | .store path _ => (true, path.toList.map fun | .member _ i => i | .element i => i)
      | .zero path => (false, path.toList.map fun | .member _ i => i | .element i => i)
      | .string .. => (false, [])
    expectEq "steps" kinds [(false, [0]), (true, [1]), (false, [2]), (false, [3]), (false, [5]), (true, [6])]
    let bfs := steps.toList.map fun
      | .store path _ | .zero path => (bfSubobject T p.composites p.enums lv.type path.toList).map (·.2.width)
      | .string .. => none
    expectEq "bit-fields" bfs [some 3, some 5, some 1, some 40, none, some 4]
  trivial

/-- **`&`, `sizeof` and `offsetof` of a bit-field are rejected** by the
frontend (C17 6.5.3.2p1, 6.5.3.4p1, 7.19p3), so the semantics needs no
rule for them. -/
theorem frontend_bitfield_rejects : True := by
  run_tac do
    let pre := "struct S { int a:3; int b; } s;\n"
    for body in ["int *p = &s.a;", "unsigned long n = sizeof s.a;", "unsigned long n = __builtin_offsetof(struct S, a);"] do
      match parse (pre ++ "void f(void) { " ++ body ++ " }") with
      | .error _ => pure ()
      | .ok _ => throwError m!"accepted: {body}"
    -- The control: the same program with the ordinary member is accepted.
    match parse (pre ++ "void f(void) { int *p = &s.b; unsigned long n = sizeof s.b + __builtin_offsetof(struct S, b); }") with
    | .ok _ => pure ()
    | .error ids => throwError m!"control rejected: {ids}"
  trivial

/-- **The frontend's floating sources are `bfFromFloat`'s**: the right
operand of `s.a = 8.0` and the initialiser of `{ x }` (a `double`) are
implicit conversions from a floating value, so they must fit the field
(C17 6.3.1.4p1); `s.a = (unsigned)8.0` converts by the cast first, and
`s.a = 8` is an integer, so neither is; nor is `s.c = 2.0` for a
`_Bool` field, a conversion to `_Bool` (6.3.1.2: it stores 1). -/
theorem frontend_float_sources : True := by
  run_tac do
    let src := "struct S { unsigned a:3; _Bool c:1; };
void f(double x) { struct S t = { x }; struct S s = { 1 }; s.a = 8.0; s.a = (unsigned)8.0; s.a = 8; s.c = 2.0; }"
    let p ← match parse src with
      | .ok p => pure p
      | .error ids => throwError m!"rejected: {ids}"
    let some { body := some { body := .block _ ss, .. }, .. } := p.functions.toList.find? (·.name == "f")
      | throwError "no f"
    let inits := ss.toList.filterMap fun
      | .init _ steps => steps.toList.findSome? fun | .store _ e => some (bfFromFloat e) | _ => none
      | _ => none
    let assigns := ss.toList.filterMap fun
      | .expr (.mk (.assign _ r) _ _ _) => some (bfFromFloat r)
      | _ => none
    expectEq "initialisers" inits [true, false]
    expectEq "assignments" assigns [true, false, false, false]
  trivial

/-- The comparisons `e < …` of a parsed expression, each with the left
operand as the frontend gives it. -/
partial def cmpLefts : Ast.Expr → List Ast.Expr
  | .mk (.cmp _ _ l r _) _ _ _ => l :: cmpLefts l ++ cmpLefts r
  | .mk (.arith _ _ l r _) _ _ _ => cmpLefts l ++ cmpLefts r
  | .mk (.conv _ e _ _ _) _ _ _ => cmpLefts e
  | _ => []

/-- **The frontend's promotion of a bit-field, as the redexes see it**
(C17 6.3.1.1p2): in `(s.a < -1) + (s.b < -1)` with `unsigned a:31` and
`unsigned b:32`, the left operand of each comparison is (the integer
promotion of) the lvalue conversion of the bit-field designator (the
shape of `Red.bfLoad`'s redex, whose operand `kidsOf` unfolds to the
structure), to `int` for `a`, which `int` represents, and none for `b`,
which it does not: `b` stays `unsigned int`; so `s.a < -1` compares as `int` (0)
and `s.b < -1` as `unsigned` (1). -/
theorem frontend_bitfield_promotion : True := by
  run_tac do
    let src := "struct S { unsigned a:31; unsigned b:32; } s;
int f(void) { return (s.a < -1) + (s.b < -1); }"
    let p ← match parse src with
      | .ok p => pure p
      | .error ids => throwError m!"rejected: {ids}"
    let some { body := some { body := .block _ ss, .. }, .. } := p.functions.toList.find? (·.name == "f")
      | throwError "no f"
    let some e := ss.toList.findSome? (fun | .ret (some e) => some e | _ => none) | throwError "no return"
    let shapes := (cmpLefts e).map fun
      | .mk (.conv .intPromotion (.mk (.conv .lvalue d@(.mk (.bitField _ _ i) _ _ _) _ _ _) _ _ _) _ _ _) ty _ _ =>
          some (i, ty.ty, (kidsOf d.node).map List.length)
      | .mk (.conv .lvalue d@(.mk (.bitField _ _ i) _ _ _) _ _ _) ty _ _ => some (i, ty.ty, (kidsOf d.node).map List.length)
      | _ => none
    expectEq "promotions" shapes [some (0, .int .int, some 1), some (1, .int .uint, some 1)]
  trivial

/-! ### Values: reading and the conversion on store -/

/-- The field's bits read as its type (C17 6.7.2.1p10): `111` in a signed
3-bit field is −1, in an unsigned one 7; the stored value is reduced
modulo `2 ^ width` (6.3.1.3p2; for a signed field GCC's choice under
6.3.1.3p3): 5 in a signed 3-bit field is −3, −1 in an unsigned 5-bit one
31, 4 in a signed 3-bit one −4. -/
theorem bf_values :
    bfValue bfA [7] = -1 ∧ bfValue bfB [0b00111000] = 7 ∧ bfValue bfD [2, 0, 0, 0, 0, 0] = 1 ∧
      bfWrap bfA 5 = -3 ∧ bfWrap bfB (-1) = 31 ∧ bfWrap bfA 4 = -4 ∧ bfWrap bfA (-4) = -4 ∧
      bfWrap bfC 2 = 0 := by decide

/-- A store keeps the other bits of the bytes it writes: `a = 5` in the
byte `0b11111111` leaves `b`'s bits (`0b11111101`), and `b = 0` there
leaves `a`'s (`0b00000111`). Two stores to the bit-fields of one byte
compose in either order. -/
theorem bf_merge_keeps :
    bfMerge bfA [255] 5 = [253] ∧ bfMerge bfB [255] 0 = [7] ∧
      bfMerge bfB (bfMerge bfA [0] 5) 2 = bfMerge bfA (bfMerge bfB [0] 2) 5 := by decide

/-! ### The redexes -/

def P : Program where
  target := "x86_64-linux"
  composites := cs
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def X : Ctx := { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P] }, act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

def ex (n : ExprNode) (ty : QualType) : Ast.Expr := .mk n ty .lvalue default
def sE : Ast.Expr := ex (.var (.local "s")) s1Ty
/-- The source of `s.<i>`, of type `ty`. -/
def fE (c i : Nat) (ty : QualType) : Ast.Expr := ex (.bitField sE c i) ty
/-- The designator of bit-field `i` of entry `c`, at `p`. -/
def bfL (c i : Nat) (ty : QualType) (p : Ptr) (fp : Footprint := []) : RExpr := .op (.bitField sE c i) ty [.loc p fp]

/-- A `struct S1` object holding the bytes `bs` (then zeros), writable or
not (a `const struct S1`). -/
def blkB (bs : List Nat) (w : Bool := true) : Block :=
  { blk0 (X.L.declTy 0 (.mk (.composite 0) { const := !w } none)) 16 8 (.object w) .unit none false with contents := fun j => .int (BitVec.ofNat 8 (bs.getD j 0)) }

def memB (bs : List Nat) (w : Bool := true) : Mem := mem1 (blkB bs w)

/-- No byte is a pointer fragment or indeterminate. -/
def allInts (bs : List AByte) : Bool := bs.all fun | .int _ => true | _ => false

/-- Reading integer bytes exposes nothing. -/
theorem exposeFrags_ints (m : Mem) : ∀ bs : List AByte, allInts bs = true → Mem.ExposeFrags m bs m
  | [], _ => .nil
  | .int _ :: bs, h => .other (fun _ _ h => nomatch h) (exposeFrags_ints m bs (by simpa [allInts] using h))
  | .undef :: _, h | .frag _ _ :: _, h => by simp [allInts] at h

theorem resolve_s1 (bs : List Nat) (w : Bool) : (memB bs w).Resolve (.blk 0 0 .whole) 16 1 0 0 :=
  .blk rfl rfl rfl (by simp [blkB, blk0]) (fun _ _ => Nat.mod_one _)

instance (x y : Touch) : Decidable (x.Same y) := by unfold Touch.Same; infer_instance
instance (f g : Footprint) : Decidable (Conflict f g) := by unfold Conflict; infer_instance
instance (fp : Footprint) (t : Touch) : Decidable (WriteClash fp t) := by unfold WriteClash; infer_instance
instance (fp : Footprint) (bf : BitFieldLayout) (b : BlockId) (o : Nat) : Decidable (BFClash fp bf b o) := by
  unfold BFClash; infer_instance

/-- Reading integer bytes: the value `bfVal` gives them. -/
theorem bfRead_ints {m : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {blk : Block} {v : Val}
    (hb : m.blocks b = some blk) (ha : allInts (Mem.bfBytes blk bf o) = true)
    (hv : bfVal bf (m.intBytes (Mem.bfBytes blk bf o)) = v) : m.BFRead bf b o m v :=
  hv ▸ .mk hb (exposeFrags_ints m _ ha)

/-- Two empty footprints do not conflict. -/
theorem noConflict_nil : NoConflict [[], []] := by
  intro i j f g _ hf _ ⟨x, hx, _⟩
  rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp at hx

theorem bfAt (c i : Nat) (bf : BitFieldLayout) (mb : Member) (k : IntKind) (bs : List Nat) (w : Bool)
    (h₁ : memberOf cs c i = some mb) (h₂ : mb.bitField = some bf) (h₃ : mb.type.ty = .int k) (h₄ : compSize cs c = some 16) :
    BFAt (X.L.comps X.act.unit) (memB bs w) c i (.blk 0 0 .whole) bf 0 0 :=
  ⟨mb, 16, k, h₁, h₂, h₃, h₄, resolve_s1 bs w⟩

/-- **`g1.a` reads −1** (`Red.bfLoad`), with the field's own bits as its
footprint; memory is unchanged. -/
theorem bf_load_value :
    Red X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy [bfL 0 0 intTy (.blk 0 0 .whole)]) (memB gccS1)
      (.val (.int (-1)) (bfFoot bfA false 0 0)) (memB gccS1) :=
  Red.bfLoad (bty := intTy) rfl (bfAt 0 0 bfA s1Members[0]! .int gccS1 true rfl rfl rfl rfl) (by decide)
    (bfRead_ints rfl rfl (by decide))

/-- **`g1.d` (straddling into the next byte) reads 5.** -/
theorem bf_load_straddle :
    Red X (.op (.conv .lvalue (fE 0 3 ulongTy) false false []) ulongTy [bfL 0 3 ulongTy (.blk 0 0 .whole)]) (memB gccS1)
      (.val (.int 5) (bfFoot bfD false 0 0)) (memB gccS1) :=
  Red.bfLoad (bty := ulongTy) rfl (bfAt 0 3 bfD s1Members[3]! .ulong gccS1 true rfl rfl rfl rfl) (by decide)
    (bfRead_ints rfl rfl (by decide))

/-- Two `struct S1` objects, `s[0]` and `s[1]`, in a 32-byte block: `s[0]`
holds GCC's `g1`, `s[1]` starts with the byte 5. -/
def arrBytes : List Nat := gccS1 ++ [5]

def blkArr : Block :=
  { blk0 (X.L.declTy 0 s1ArrTy) 32 8 (.object true) .unit none false with contents := fun j => .int (BitVec.ofNat 8 (arrBytes.getD j 0)) }

def memArr : Mem := mem1 blkArr

/-- **`s[1].a` reads and writes its own element** (the structure at
offset 16): it reads −3 (`101`), and `s[1].a = 1` leaves `s[0].a` (−1)
as it was; the footprints of `s[0].a` and `s[1].a` do not conflict. -/
theorem bf_element_offset :
    ¬ Conflict (bfFoot bfA true 0 0) (bfFoot bfA true 0 16) ∧
    Red X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy [bfL 0 0 intTy (.blk 0 16 .whole)]) memArr
        (.val (.int (-3)) (bfFoot bfA false 0 16)) memArr ∧
      ∃ m', Red X (.op (.assign (fE 0 0 intTy) (ex (.intConst 1) intTy)) intTy [bfL 0 0 intTy (.blk 0 16 .whole), .val (.int 1) []])
          memArr (.val (.int 1) (bfFoot bfA true 0 16)) m' ∧
        Mem.BFRead m' bfA 0 16 m' (.int 1) ∧ Mem.BFRead m' bfA 0 0 m' (.int (-1)) := by
  have hat : BFAt (X.L.comps X.act.unit) memArr 0 0 (.blk 0 16 .whole) bfA 0 16 :=
    ⟨s1Members[0]!, 16, .int, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blkArr, blk0]) (fun _ _ => Nat.mod_one _)⟩
  refine ⟨?_, Red.bfLoad (bty := intTy) rfl hat (by decide) (bfRead_ints rfl rfl (by decide)), ?_⟩
  · decide
  · exact ⟨_, Red.bfAssign (bty := intTy) (r := ex (.intConst 1) intTy) rfl hat rfl (by bf_writable) (by decide) noConflict_nil
      (Mem.BFWrite.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
      bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide)⟩

/-- The memory after storing `x` to `bf` in `memB bs` with `fill`. -/
def afterStore (bs : List Nat) (bf : BitFieldLayout) (x : Int) (fill : List (BitVec 8)) : Mem :=
  (memB bs).update 0 (Mem.setBytes (blkB bs) (0 + bfCoverOff bf)
    ((bfMerge bf (fillIndet ((Mem.bfBytes (blkB bs) bf 0).map (memB bs).intByte) fill) x).map .int))

/-- **`s.a = 5` stores −3 and its value is −3** (C17 6.5.16p3: the value
of the left operand after the assignment), and `b`, in the same byte,
still reads 7 (`Red.bfAssign`). -/
theorem bf_assign_wraps :
    Red X (.op (.assign (fE 0 0 intTy) (ex (.intConst 5) intTy)) intTy [bfL 0 0 intTy (.blk 0 0 .whole), .val (.int 5) []])
        (memB gccS1) (.val (.int (-3)) (bfFoot bfA true 0 0)) (afterStore gccS1 bfA 5 [0]) ∧
      Mem.BFRead (afterStore gccS1 bfA 5 [0]) bfB 0 0 (afterStore gccS1 bfA 5 [0]) (.int 7) := by
  refine ⟨Red.bfAssign (bty := intTy) (blk := blkB gccS1) rfl (bfAt 0 0 bfA s1Members[0]! .int gccS1 true rfl rfl rfl rfl)
    rfl (by bf_writable) (by decide) noConflict_nil (Mem.BFWrite.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) ?_, ?_⟩
  · decide
  · exact bfRead_ints rfl rfl (by decide)

/-- **Postfix `s.a++` with `a` holding 3 stores −4 and yields 3**
(`Red.bfIncDec`: computed in `int`, converted back, reduced to the
field's width). -/
theorem bf_postinc :
    Red X (.op (.incDec false true (fE 0 0 intTy) (.signed 32) intTy false) intTy [bfL 0 0 intTy (.blk 0 0 .whole)])
        (memB [3]) (.val (.int 3) (bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0)) (afterStore [3] bfA 4 [0]) :=
  Red.bfIncDec (bty := intTy) (blk := blkB [3]) (kl := .int) (kc := .int) (s := true) (w := 32) (r := 4) (v := 3) rfl
    (bfAt 0 0 bfA s1Members[0]! .int [3] true rfl rfl rfl rfl) rfl (by bf_writable) rfl rfl rfl
    (bfRead_ints rfl rfl (by decide)) (by decide) (Mem.BFWrite.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl)
    (by decide)

/-- **The prefix form yields the stored value, −4.** -/
theorem bf_preinc :
    Red X (.op (.incDec true true (fE 0 0 intTy) (.signed 32) intTy false) intTy [bfL 0 0 intTy (.blk 0 0 .whole)])
        (memB [3]) (.val (.int (-4)) (bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0)) (afterStore [3] bfA 4 [0]) :=
  Red.bfIncDec (bty := intTy) (blk := blkB [3]) (kl := .int) (kc := .int) (s := true) (w := 32) (r := 4) (v := 3) rfl
    (bfAt 0 0 bfA s1Members[0]! .int [3] true rfl rfl rfl rfl) rfl (by bf_writable) rfl rfl rfl
    (bfRead_ints rfl rfl (by decide)) (by decide) (Mem.BFWrite.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl)
    (by decide)

/-- **Postfix `s.b--` with `unsigned b:5` holding 0 yields 0 and stores
31** (`Red.bfIncDec`: computed in `int` as −1, converted to `unsigned`,
reduced to 5 bits). -/
theorem bf_postdec :
    Red X (.op (.incDec false false (fE 0 1 uintTy) (.signed 32) intTy false) uintTy [bfL 0 1 uintTy (.blk 0 0 .whole)])
        (memB [0]) (.val (.int 0) (bfFoot bfB false 0 0 ++ bfFoot bfB true 0 0)) (afterStore [0] bfB 4294967295 [0]) ∧
      Mem.BFRead (afterStore [0] bfB 4294967295 [0]) bfB 0 0 (afterStore [0] bfB 4294967295 [0]) (.int 31) :=
  ⟨Red.bfIncDec (bty := uintTy) (blk := blkB [0]) (kl := .uint) (kc := .int) (s := true) (w := 32) (r := -1) (v := 0) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [0] true rfl rfl rfl rfl) rfl (by bf_writable) rfl rfl rfl
    (bfRead_ints rfl rfl (by decide)) (by decide) (Mem.BFWrite.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
   bfRead_ints rfl rfl (by decide)⟩

/-- **`s.b += 1` with `b` holding 31 stores 0 and yields 0**
(`Red.bfCompound`: `b` converted to the computation type `int`, 32
converted back to `unsigned`, stored in 5 bits; the value is the stored
one, 6.5.16p3), as GCC computes it; `a`, in the same byte, still reads 0. -/
theorem bf_compound_wraps :
    Red X (.op (.compoundAssign .add (.signed 32) (fE 0 1 uintTy) (ex (.intConst 1) intTy) intTy .usualArith .assign false)
          intTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.int 1) []])
        (memB [248]) (.val (.int 0) (bfFoot bfB false 0 0 ++ bfFoot bfB true 0 0)) (afterStore [248] bfB 32 [0]) ∧
      Mem.BFRead (afterStore [248] bfB 32 [0]) bfA 0 0 (afterStore [248] bfB 32 [0]) (.int 0) :=
  ⟨Red.bfCompound (bty := uintTy) (blk := blkB [248]) (v := .int 31) (a := 31) (z := 32) (z' := 32) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [248] true rfl rfl rfl rfl) rfl (by bf_writable)
    ⟨noConflict_nil, by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .uint) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
   bfRead_ints rfl rfl (by decide)⟩

/-- **`s.b <<= 31` with `b` holding 1 stores 0 and yields 0**
(`Red.bfCompound`): `1 << 31` in the computation type `int` is GCC's
`INT_MIN` (c17-137, undefined in C17 6.5.7p4), converted back to
`unsigned` (2147483648) and stored in 5 bits; the assignment has the
type of `s.b` (6.5.16p3). The byte held 11 (`a` 3, `b` 1): after the
store `b` reads 0 and `a` still reads 3. -/
theorem bf_compound_shl_sign :
    Red X (.op (.compoundAssign .shl (.signed 32) (fE 0 1 uintTy) (.mk (.intConst 31) intTy .rvalue default) intTy .intPromotion .assign false)
          uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.int 31) []])
        (memB [11]) (.val (.int 0) (bfFoot bfB false 0 0 ++ bfFoot bfB true 0 0)) (afterStore [11] bfB 2147483648 [0]) ∧
      Mem.BFRead (afterStore [11] bfB 2147483648 [0]) bfB 0 0 (afterStore [11] bfB 2147483648 [0]) (.int 0) ∧
      Mem.BFRead (afterStore [11] bfB 2147483648 [0]) bfA 0 0 (afterStore [11] bfB 2147483648 [0]) (.int 3) :=
  ⟨Red.bfCompound (bty := uintTy) (blk := blkB [11]) (v := .int 1) (a := 1) (z := -2147483648) (z' := 2147483648) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [11] true rfl rfl rfl rfl) rfl (by bf_writable)
    ⟨noConflict_nil, by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.int (k₂ := .int) (.inl rfl) rfl rfl) rfl rfl (.int (k₂ := .uint) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
   bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide)⟩

/-! ### Floating compound assignment (`Red.bfFCompound`) -/

def dblTy : QualType := .mk (.float .double) {} none
def onePt5 : BitVec 64 := 0x3FF8000000000000       -- 1.5
def thirtyOne : BitVec 64 := 0x403F000000000000    -- 31.0
def thirtyTwoPt5 : BitVec 64 := 0x4040400000000000 -- 32.5

/-- `s.b += 1.5`, `unsigned b:5`, computed in `double`. -/
def bfFC : ExprNode :=
  .compoundAssign .add .double (fE 0 1 uintTy) (ex (.intConst 1) dblTy) dblTy .usualArith .assign false

theorem uint_int64 : IsInt64 T #[] (.int .uint) := by show T.intWidth .uint ≤ 64; decide
theorem dbl_flt : IsFlt T (.float .double) := by unfold IsFlt; decide

/-- The node is of the slice, so a bit-field redex (`BFRedex.fcompound`). -/
theorem bf_fcompound_inSlice : FltCompoundInSlice T #[] .add .double (.int .uint) (.float .double) .usualArith .assign :=
  ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, .inr (.inl ⟨.inl rfl, uint_int64, dbl_flt⟩),
    .inr (.inr (.inl ⟨.inl rfl, dbl_flt, uint_int64, by decide⟩))⟩

/-- The frontend's `struct W` is `wComp`. -/
theorem frontend_w_layout : True := by
  run_tac do
    let p ← match parse "struct W { unsigned __int128 b:5; };" with
      | .ok p => pure p
      | .error ids => throwError m!"rejected: {ids}"
    let w ← compNamed p "W"
    expectEq "W members" w.members wMembers
    expectEq "W size, align" (w.size, w.align) (16, 16)
  trivial

/-- **A field of a 128-bit declared type has floating compound
assignment** (`unsigned __int128 b:5; s.b += 1.5`): its conversions to
and from `double` are of the slice (`Conv.wideToFlt`, `Conv.fltToWide`),
so the node is a bit-field redex. -/
theorem bf_fcompound_int128_inSlice :
    FltCompoundInSlice T #[] .add .double (.int .uint128) (.float .double) .usualArith .assign :=
  ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, by show 64 < T.intWidth .uint128; decide, dbl_flt⟩)))),
    .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, dbl_flt, by show 64 < T.intWidth .uint128; decide⟩)))))⟩

/-- `s.b += 1.5` for `struct W`'s `unsigned __int128 b:5`. -/
def bfFCW : ExprNode :=
  .compoundAssign .add .double (fE 4 0 u128Ty) (ex (.intConst 1) dblTy) dblTy .usualArith .assign false

/-- **And with `b` holding 0 it stores 1 and yields 1**, as for an
`unsigned` field (`bf_fcompound`): `0` converts to `0.0`, `0.0 + 1.5`
truncates back to 1, which fits the 5 bits. -/
theorem bf_fcompound_int128 :
    Red X (.op bfFCW u128Ty [.op (.bitField sE 4 0) u128Ty [.loc (.blk 0 0 .whole) []], .val (.f64 onePt5) []]) (memB [0])
        (.val (.int 1) (bfFoot bfW false 0 0 ++ bfFoot bfW true 0 0)) (afterStore [0] bfW 1 [0]) ∧
      BFRedex X.L.target (X.L.enums X.act.unit) (.op bfFCW u128Ty [.op (.bitField sE 4 0) u128Ty [.loc (.blk 0 0 .whole) []], .val (.f64 onePt5) []]) :=
  ⟨Red.bfFCompound (bty := u128Ty) (blk := blkB [0]) (v := .int 0) (a := .f64 0) (z := .f64 onePt5) (z' := 1) rfl
    (bfAt 4 0 bfW wMembers[0]! .uint128 [0] true rfl rfl rfl rfl) rfl (by bf_writable)
    ⟨noConflict_nil, by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.wideToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl
    (.f64 rfl (by decide +kernel)) (.fltToWide (.inl rfl) rfl rfl rfl (by decide) (by decide +kernel))
    (by decide) (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
   .fcompound rfl rfl bf_fcompound_int128_inSlice⟩

theorem bf_fcompound_redex :
    BFRedex X.L.target (X.L.enums X.act.unit) (.op bfFC uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.f64 onePt5) []]) :=
  .fcompound rfl rfl bf_fcompound_inSlice

/-- **`s.b += 1.5` with `unsigned b:5` holding 0 stores 1 and yields 1**
(`Red.bfFCompound`: `0.0 + 1.5` in `double`, truncated back to
`unsigned`, 6.3.1.4p1, and stored). -/
theorem bf_fcompound :
    Red X (.op bfFC uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.f64 onePt5) []]) (memB [0])
        (.val (.int 1) (bfFoot bfB false 0 0 ++ bfFoot bfB true 0 0)) (afterStore [0] bfB 1 [0]) ∧
      Mem.BFRead (afterStore [0] bfB 1 [0]) bfB 0 0 (afterStore [0] bfB 1 [0]) (.int 1) :=
  ⟨Red.bfFCompound (bty := uintTy) (blk := blkB [0]) (v := .int 0) (a := .f64 0) (z := .f64 onePt5) (z' := 1) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [0] true rfl rfl rfl rfl) rfl (by bf_writable)
    ⟨noConflict_nil, by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl
    (.f64 rfl (by decide +kernel)) (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))
    (by decide) (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
   bfRead_ints rfl rfl (by decide)⟩

/-- **`s.b += 1.5` with `b` holding 31 is undefined**: `31.0 + 1.5` is
`32.5`, truncated to 32, which does not fit 5 bits (6.7.2.1p10,
6.3.1.4p1; `RedUB.bfFcompoundBack`). -/
theorem bf_fcompound_range_ub :
    RedUB X (.op bfFC uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.f64 onePt5) []]) (memB [248]) := by
  refine .bfFcompoundBack (bty := uintTy) (v := .int 31) (a := .f64 thirtyOne) (z := .f64 thirtyTwoPt5)
    bf_fcompound_inSlice rfl (bfAt 0 1 bfB s1Members[1]! .uint [248] true rfl rfl rfl rfl)
    (bfRead_ints rfl rfl (by decide)) (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl
    (.f64 rfl (by decide +kernel)) ?_
  rintro ⟨m₃, z', hc, hw⟩
  cases hc with
  | fltToInt _ hs hf hd _ _ hr =>
    cases hs; cases hd
    rw [show fltFmt X.L.target .double = some .f64 from rfl] at hf; cases hf
    rw [show fltToInt X.L.target .uint .f64 (.f64 thirtyTwoPt5) = some 32 by decide +kernel] at hr; cases hr
    exact absurd hw (by decide)
  | fltToFlt _ _ _ hd => cases hd
  | fltToWide _ _ _ hd hw' => cases hd; exact absurd hw' (by decide)
  | toBoolEnum _ _ hd => cases hd
  | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

theorem exposeFrags_ints_det {m m' : Mem} : ∀ bs : List AByte, allInts bs = true → Mem.ExposeFrags m bs m' → m' = m
  | [], _, h => by cases h; rfl
  | .int _ :: bs, ha, h => by
    cases h with
    | other _ h => exact exposeFrags_ints_det bs (by simpa [allInts] using ha) h
  | .undef :: _, ha, _ | .frag _ _ :: _, ha, _ => by simp [allInts] at ha

/-- A read of bytes that are all integers changes nothing and gives their value. -/
theorem bfRead_det_ints {m : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {blk : Block} {m' : Mem} {v : Val}
    (hb : m.blocks b = some blk) (ha : allInts (Mem.bfBytes blk bf o) = true) (h : m.BFRead bf b o m' v) :
    m' = m ∧ v = bfVal bf (m.intBytes (Mem.bfBytes blk bf o)) := by
  cases h with
  | mk hb' hx =>
    rw [hb] at hb'; cases hb'
    cases exposeFrags_ints_det _ ha hx
    exact ⟨rfl, rfl⟩

/-- **And it has no step** (`Red.bfFCompound` asks that the result fit):
the sum of `31.0` and `1.5` is exactly `32.5` (`BinOp.permitted_iff`),
which truncates to 32. -/
theorem bf_fcompound_range_no_step :
    ¬ ∃ r' m', Red X (.op bfFC uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.f64 onePt5) []]) (memB [248]) r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfFCompound _ hat _ _ _ hrd hc₁ hf ha hc₂ hw =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (X.L.comps X.act.unit) 0 1 = some s1Members[1]! := rfl
    rw [e] at hm; cases hm; cases hbf
    obtain ⟨rfl, rfl⟩ := bfRead_det_ints (blk := blkB [248]) rfl rfl hrd
    rw [show bfVal bfB (((memB [248]).commit (.blk 0 0 .whole) true).intBytes (Mem.bfBytes (blkB [248]) bfB 0)) = .int 31 by
      decide] at hc₁
    rw [show arithFltOf X.L.target .double = some .f64 from rfl] at hf; cases hf
    cases hc₁ with
    | intToFlt _ hs _ hd hf' hr =>
      cases hs; cases hd
      rw [show fltFmt X.L.target .double = some .f64 from rfl] at hf'; cases hf'; subst hr
      cases ha with
      | f64 hop hp =>
        cases hop
        have hp' := (X86Float.C.BinOp.permitted_iff (f := IEEEFloat.Format.binary64) _ _ _ _).1 hp
        rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel)] at hp'
        obtain rfl : _ = thirtyTwoPt5 :=
          hp'.trans (@of_decide_eq_true _ (instDecidableEqBitVec (w := 64) _ _) (by decide +kernel))
        cases hc₂ with
        | fltToInt _ hs hf hd _ _ hr =>
          cases hs; cases hd
          rw [show fltFmt X.L.target .double = some .f64 from rfl] at hf; cases hf
          rw [show fltToInt X.L.target .uint .f64 (.f64 thirtyTwoPt5) = some 32 by decide +kernel] at hr
          cases hr
          exact absurd hw (by decide)
        | fltToFlt _ _ _ hd => cases hd
        | fltToWide _ _ _ hd hw' => cases hd; exact absurd hw' (by decide)
        | toBoolEnum _ _ hd => cases hd
        | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
    | int _ _ hd => cases hd
    | fltToInt _ hs => cases hs
    | fltToFlt _ hs => cases hs
    | wideToFlt _ hs hw' => cases hs; exact absurd hw' (by decide)
    | fltToWide _ hs => cases hs
    | toBoolEnum _ h => rcases h with h | h <;> cases h
    | intToCplx _ _ _ h | wideToCplx _ _ _ h | fltToCplx _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h
    | cplxToWide _ h => cases h

/-- The frontend's `0.5`, a `double` constant. -/
def halfE : Ast.Expr := .mk (.floatConst (.binary64 0x3FE0000000000000)) dblTy .rvalue default

/-- **The frontend's node for `s.c += 0.5`** (`_Bool c:1`) is the one
`bf_fcompound_bool` steps: computed in `double` by the usual arithmetic
conversions, converted back as by assignment, its right operand the
`double` constant `0.5` (`halfE`'s node and type). -/
theorem frontend_fcompound_bool : True := by
  run_tac do
    let src := "struct S { _Bool c:1; };\nvoid f(void) { struct S s = { 0 }; s.c += 0.5; }"
    let p ← match parse src with
      | .ok p => pure p
      | .error ids => throwError m!"rejected: {ids}"
    let some { body := some { body := .block _ ss, .. }, .. } := p.functions.toList.find? (·.name == "f")
      | throwError "no f"
    let ok := ss.toList.any fun
      | .expr (.mk (.compoundAssign o k l (.mk (.floatConst (.binary64 b)) rty _ _) ct tc fc _) _ _ _) =>
        o == .add && k == .double && l.ty == boolTy && ct == dblTy && tc == .usualArith && fc == .assign &&
          b == 0x3FE0000000000000 && rty == dblTy
      | _ => false
    unless ok do throwError "no such compound assignment"
  trivial

/-- **`s.c += 0.5` with `_Bool c:1` holding 0 stores 1 and yields 1**:
the constant evaluates to `0.5` (`Red.floatConst`), and the result
converts back to `_Bool` by comparison with 0 (`fltBack`, 6.3.1.2), not
by truncation, which would give 0; `c` then reads 1. -/
theorem bf_fcompound_bool :
    Red X (.src halfE) (memB [0, 0]) (.val (.f64 0x3FE0000000000000) []) (memB [0, 0]) ∧
    Red X (.op (.compoundAssign .add .double (fE 0 2 boolTy) halfE dblTy .usualArith .assign false) boolTy
        [bfL 0 2 boolTy (.blk 0 0 .whole), .val (.f64 0x3FE0000000000000) []]) (memB [0, 0])
      (.val (.int 1) (bfFoot bfC false 0 0 ++ bfFoot bfC true 0 0)) (afterStore [0, 0] bfC 1 [0]) ∧
    Mem.BFRead (afterStore [0, 0] bfC 1 [0]) bfC 0 0 (afterStore [0, 0] bfC 1 [0]) (.int 1) :=
  ⟨.floatConst rfl rfl rfl,
   Red.bfFCompound (bty := boolTy) (blk := blkB [0, 0]) (v := .int 0) (a := .f64 0) (z := .f64 0x3FE0000000000000)
    (z' := 1) rfl (bfAt 0 2 bfC s1Members[2]! .bool [0, 0] true rfl rfl rfl rfl) rfl (by bf_writable) ⟨noConflict_nil, by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl
    (.f64 rfl (by decide +kernel)) (.toBool (t := true) (by simp only [truth]; decide +kernel))
    (by decide) (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
   bfRead_ints rfl rfl (by decide)⟩

def snan64 : BitVec 64 := 0x7FF0000000000001   -- a signalling NaN
def one64 : BitVec 64 := 0x3FF0000000000000     -- 1.0
def forty64 : BitVec 64 := 0x4044000000000000   -- 40.0

/-- **`s.b += x` with `x` a signalling NaN and `b` holding 0 has both a
step and an undefined one** (`RedUB.bfFcompoundBack`): the sum may be
`1.0` (any result is permitted, F.2.1), stored as 1, but it may also be
`40.0`, which converts to `unsigned` (40) and does not fit 5 bits; the
result of the operation is not angelic. -/
theorem bf_fcompound_snan :
    (∃ m', Red X (.op bfFC uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.f64 snan64) []]) (memB [0])
      (.val (.int 1) (bfFoot bfB false 0 0 ++ bfFoot bfB true 0 0)) m') ∧
    RedUB X (.op bfFC uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.f64 snan64) []]) (memB [0]) := by
  refine ⟨⟨_, Red.bfFCompound (bty := uintTy) (blk := blkB [0]) (v := .int 0) (a := .f64 0) (z := .f64 one64)
    (z' := 1) rfl (bfAt 0 1 bfB s1Members[1]! .uint [0] true rfl rfl rfl rfl) rfl (by bf_writable)
    ⟨noConflict_nil, by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl
    (.f64 rfl (by decide +kernel)) (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))
    (by decide) (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide)⟩, ?_⟩
  refine .bfFcompoundBack (bty := uintTy) (v := .int 0) (a := .f64 0) (z := .f64 forty64)
    bf_fcompound_inSlice rfl (bfAt 0 1 bfB s1Members[1]! .uint [0] true rfl rfl rfl rfl)
    (bfRead_ints rfl rfl (by decide)) (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl
    (.f64 rfl (by decide +kernel)) ?_
  rintro ⟨m₃, z', hc, hw⟩
  cases hc with
  | fltToInt _ hs hf hd _ _ hr =>
    cases hs; cases hd
    rw [show fltFmt X.L.target .double = some .f64 from rfl] at hf; cases hf
    rw [show fltToInt X.L.target .uint .f64 (.f64 forty64) = some 40 by decide +kernel] at hr; cases hr
    exact absurd hw (by decide)
  | fltToFlt _ _ _ hd => cases hd
  | fltToWide _ _ _ hd hw' => cases hd; exact absurd hw' (by decide)
  | toBoolEnum _ _ hd => cases hd
  | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

/-- `s.a = <r>` with `r` the conversion of a `double` to `unsigned`. -/
def fltR : Ast.Expr := ex (.conv .assign (ex (.var (.local "x")) (.mk (.float .double) {} none)) false false []) uintTy

/-- **A floating value assigned to a bit-field must fit it** (C17
6.3.1.4p1, 6.7.2.1p10): `s.b = 8.0` for `unsigned b:5` stores 8, but
`s.a = 8.0` for `int a:3` is undefined, not reduced modulo 8. -/
theorem bf_assign_float :
    Red X (.op (.assign (fE 0 1 uintTy) fltR) uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.int 8) []])
        (memB gccS1) (.val (.int 8) (bfFoot bfB true 0 0)) (afterStore gccS1 bfB 8 [0]) ∧
      RedUB X (.op (.assign (fE 0 0 intTy) fltR) intTy [bfL 0 0 intTy (.blk 0 0 .whole), .val (.int 8) []]) (memB gccS1) := by
  refine ⟨Red.bfAssign (bty := uintTy) (blk := blkB gccS1) rfl (bfAt 0 1 bfB s1Members[1]! .uint gccS1 true rfl rfl rfl rfl)
    rfl (by bf_writable) (by decide) noConflict_nil (Mem.BFWrite.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide), ?_⟩
  refine .bitField .refl (.assign rfl rfl) ?_
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfAssign _ hat _ _ hf =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
    rw [e] at hm; cases hm; cases hbf
    exact absurd (hf rfl) (by decide)
  | bfAssignIndet _ _ _ _ hi => simp [bfIndetVal] at hi

/-- **The read of compound assignment conflicts with the right operand's
store** (C17 6.5.16.2p3, 6.5p2): `s.b += (s.b = 3, 4)` is undefined, the
comma settling the store only within the right operand. -/
theorem bf_compound_read_conflict_ub :
    RedUB X (.op (.compoundAssign .add (.signed 32) (fE 0 1 uintTy) (ex (.intConst 4) intTy) intTy .usualArith .assign false)
      intTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.int 4) [{ bfTouch bfB true 0 0 with settled := true }]]) (memB [248]) := by
  refine .bitField .refl (.compound rfl rfl rfl ⟨_, rfl⟩ ⟨_, rfl⟩) ?_
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfCompound _ hat _ _ hnc =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (X.L.comps X.act.unit) 0 1 = some s1Members[1]! := rfl
    rw [e] at hm; cases hm; cases hbf
    exact hnc.2 (by decide)
  | bfFCompound _ _ _ _ _ _ _ hf => simp [arithFltOf] at hf

/-- **But `s.b += f(s.b = 3)` is defined** (`BFCompoundNoConflict`): the
store in the argument is settled by the call (`byCall`), which precedes
the compound's read and store (C17 6.5.16.2p3, 6.5.2.2p10); with `b`
holding 31 and the call returning 1, `b` becomes 0. -/
theorem bf_compound_call_ok :
    Red X (.op (.compoundAssign .add (.signed 32) (fE 0 1 uintTy) (ex (.intConst 1) intTy) intTy .usualArith .assign false)
          intTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.int 1) [{ bfTouch bfB true 0 0 with settled := true, byCall := true }]])
        (memB [248])
        (.val (.int 0) ([{ bfTouch bfB true 0 0 with settled := true, byCall := true }] ++ bfFoot bfB false 0 0 ++
          bfFoot bfB true 0 0))
        (afterStore [248] bfB 32 [0]) :=
  Red.bfCompound (bty := uintTy) (blk := blkB [248]) (v := .int 31) (a := 31) (z := 32) (z' := 32) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [248] true rfl rfl rfl rfl) rfl (by bf_writable)
    ⟨by
      intro i j f g hij hf hg ⟨x, hx, y, hy, _⟩
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hf hg hij <;> subst hf hg <;> simp at hx hy,
     by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .uint) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide)

/-- `_, _`. -/
def bfComma : ExprNode := .comma (ex (.intConst 0) intTy) (ex (.intConst 0) intTy)

/-- `s.b += r` with `s` at block 0, `r` as far as evaluated. -/
def bfCompE (r : RExpr) : RExpr :=
  .op (.compoundAssign .add (.signed 32) (fE 0 1 uintTy) (ex (.intConst 1) intTy) intTy .usualArith .assign false)
    intTy [bfL 0 1 uintTy (.blk 0 0 .whole), r]

/-- The store of `s.b = 3`, settled by the comma's sequence point. -/
def bfWrSeq : Footprint := [{ bfTouch bfB true 0 0 with settled := true }]

/-- **`s.b += (s.b = 3, f())` is defined** (C17 6.5.17p2, 6.5.2.2p10,
6.5.16.2p3), as `x += (x = 3, f())` is: the comma orders the store before
the call, and `f`'s return settles the comma's first operand as its own
(`PlugRet`, `Step.retInternal`), so the compound's read of `b` does not
conflict with it (`BFCompoundNoConflict` ignores what a call settled).
With `f` returning 4, `b` holding 3 becomes 7. -/
theorem bf_compound_comma_call_ok (E : EnvSpec) (log : List Event) :
    Step X.L E log (.ret (.int 4) .stop X.act [.internal (bfCompE (.seqd bfComma intTy bfWrSeq (.hole []))) .discard .stop X.act]
        (memB [24]))
      none (.expr (bfCompE (.seqd bfComma intTy bfWrSeq.settleCall (.val (.int 4) []))) .discard .stop X.act [] (memB [24])) ∧
    Red X (.seqd bfComma intTy bfWrSeq.settleCall (.val (.int 4) [])) (memB [24]) (.val (.int 4) bfWrSeq.settleCall)
      (memB [24]) ∧
    Red X (bfCompE (.val (.int 4) bfWrSeq.settleCall)) (memB [24])
        (.val (.int 7) (bfWrSeq.settleCall ++ bfFoot bfB false 0 0 ++ bfFoot bfB true 0 0)) (afterStore [24] bfB 7 [0]) := by
  refine ⟨.retInternal rfl (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl (.seqd .here)), .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩), ?_⟩
  exact Red.bfCompound (bty := uintTy) (blk := blkB [24]) (v := .int 3) (a := 3) (z := 7) (z' := 7) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [24] true rfl rfl rfl rfl) rfl (by bf_writable)
    ⟨by
      intro i j f g hij hf hg ⟨x, hx, y, hy, _⟩
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hf hg hij <;> subst hf hg <;> simp at hx hy,
     by decide⟩
    (bfRead_ints rfl rfl (by decide)) (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .uint) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide)

/-- The bit-field nodes unfold to their structure operand (`kidsOf`). -/
theorem bf_unfolds : kidsOf (.bitField sE 0 0) = some [sE] := rfl

/-! ### Undefined behaviour -/

/-- The redexes of these tests are bit-field accesses (`BFRedex`). -/
theorem bf_load_redex (p : Ptr) (fp : Footprint := []) :
    BFRedex X.L.target (X.L.enums X.act.unit) (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy [bfL 0 0 intTy p fp]) := .load rfl rfl

/-- **Reading a bit-field of a null pointer is undefined** (`p->a` with
`p` null: no object, 6.5.2.3p4; `RedUB.bitField`). -/
theorem bf_null_ub (m : Mem) :
    RedUB X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy [bfL 0 0 intTy (.addr 0)]) m := by
  refine .bitField .refl (bf_load_redex _) ?_
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfLoad _ hat _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat
    cases hr

/-- **The designator `p->a` with `p` null is undefined as soon as `p` is
evaluated** (`RedUB.bitFieldAt`, as `Red.member` is), so in `p->a = f()`
the execution is undefined before the right operand is evaluated. -/
theorem bf_null_designator_ub (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (m : Mem) (rhs : Ast.Expr) :
    RedUB X (bfL 0 0 intTy (.addr 0)) m ∧
      Step X.L E log (.expr (.op (.assign (fE 0 0 intTy) rhs) intTy [bfL 0 0 intTy (.addr 0), .src rhs]) c k X.act [] m)
        none .wrong := by
  have h : RedUB X (bfL 0 0 intTy (.addr 0)) m := by
    refine .bitFieldAt (mb := s1Members[0]!) (bf := bfA) (k := .int) .refl rfl rfl rfl rfl ?_
    rintro ⟨_, _, _, _, _, _, _, _, _, hr⟩
    cases hr
  exact ⟨h, .exprUBSome (r' := .val .void []) (.kid (i := 0) rfl .here) h⟩

/-- **A bit-field of a structure that does not fit its object is
undefined**: `p->a` for a `p` into a 16-byte object at offset 8. -/
theorem bf_too_short_ub :
    RedUB X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy [bfL 0 0 intTy (.blk 0 8 .whole)]) (memB gccS1) := by
  refine .bitField .refl (bf_load_redex _) ?_
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfLoad _ hat _ _ =>
    obtain ⟨_, sz, _, _, _, _, hsz, hr⟩ := hat
    have e : compSize (X.L.comps X.act.unit) 0 = some 16 := rfl
    rw [e] at hsz; cases hsz
    cases hr with
    | blk hb _ _ hle => simp only [memB, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkB, blk0] at hle

/-- **Storing to a bit-field of a read-only object is undefined** (C17
6.7.3p6). -/
theorem bf_readonly_ub :
    RedUB X (.op (.assign (fE 0 0 intTy) (ex (.intConst 5) intTy)) intTy [bfL 0 0 intTy (.blk 0 0 .whole), .val (.int 5) []])
      (memB gccS1 false) := by
  refine .bitField .refl (.assign rfl rfl) ?_
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfAssign _ hat hb hw =>
    obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat
    cases hr
    simp only [memB, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkB, blk0, Block.BFWritable, Block.WritableAt, Block.isWritable] at hw
  | bfAssignIndet _ _ _ _ hi => simp [bfIndetVal] at hi

/-- **An indeterminate value copied into a bit-field is not undefined**
(`Red.bfAssignIndet`; `s.b = s.a`, both `unsigned` fields, which the
frontend gives without a conversion): the field takes an arbitrary value
of its width, here 0, and the assignment's value is the field's value
after the store, `0` (6.5.16p3, as `Red.bfAssign`); so for a partly
indeterminate (`mixed`) value. -/
theorem bf_store_indet_copy :
    Red X (.op (.assign (fE 0 1 uintTy) (fE 0 0 uintTy)) uintTy [bfL 0 1 uintTy (.blk 0 0 .whole), .val .undef []])
        (memB [7]) (.val (.int 0) (bfFoot bfB true 0 0)) (afterStore [7] bfB 0 [0]) ∧
      Red X (.op (.assign (fE 0 1 uintTy) (fE 0 0 uintTy)) uintTy
          [bfL 0 1 uintTy (.blk 0 0 .whole), .val (.mixed [.undef, .int 1, .int 0, .int 0]) []])
        (memB [7]) (.val (.int 0) (bfFoot bfB true 0 0)) (afterStore [7] bfB 0 [0]) :=
  ⟨Red.bfAssignIndet (bty := uintTy) (blk := blkB [7]) (x' := 0) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [7] true rfl rfl rfl rfl) rfl (by bf_writable) rfl noConflict_nil (by decide)
    (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
   Red.bfAssignIndet (bty := uintTy) (blk := blkB [7]) (x' := 0) rfl
    (bfAt 0 1 bfB s1Members[1]! .uint [7] true rfl rfl rfl rfl) rfl (by bf_writable) rfl noConflict_nil (by decide)
    (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide)⟩

/-- **The value of an indeterminate copy is the field's value after the
store** (`Red.bfAssignIndet`, 6.5.16p3), not a constant: with `b`
(`unsigned b:5`) taking 31 the byte 7 becomes 255, the assignment's
value is 31 and `b` reads 31, `a` still reading −1; with the signed `a`
(`int a:3`) taking the bits `100` its value is −4, and `a` reads −4.
The right operand is an indeterminate `unsigned u` (an `int u` for `a`),
which the frontend gives without a conversion. -/
theorem bf_store_indet_value :
    (Red X (.op (.assign (fE 0 1 uintTy) (ex (.var (.local "u")) uintTy)) uintTy
          [bfL 0 1 uintTy (.blk 0 0 .whole), .val .undef []])
        (memB [7]) (.val (.int 31) (bfFoot bfB true 0 0)) (afterStore [7] bfB 31 [0]) ∧
      Mem.BFRead (afterStore [7] bfB 31 [0]) bfB 0 0 (afterStore [7] bfB 31 [0]) (.int 31) ∧
      Mem.BFRead (afterStore [7] bfB 31 [0]) bfA 0 0 (afterStore [7] bfB 31 [0]) (.int (-1)) ∧
      ((afterStore [7] bfB 31 [0]).blocks 0).map (·.contents 0) = some (.int 255)) ∧
    (Red X (.op (.assign (fE 0 0 intTy) (ex (.var (.local "u")) intTy)) intTy
          [bfL 0 0 intTy (.blk 0 0 .whole), .val .undef []])
        (memB [7]) (.val (.int (-4)) (bfFoot bfA true 0 0)) (afterStore [7] bfA (-4) [0]) ∧
      Mem.BFRead (afterStore [7] bfA (-4) [0]) bfA 0 0 (afterStore [7] bfA (-4) [0]) (.int (-4))) :=
  ⟨⟨Red.bfAssignIndet (bty := uintTy) (blk := blkB [7]) (x' := 31) rfl
      (bfAt 0 1 bfB s1Members[1]! .uint [7] true rfl rfl rfl rfl) rfl (by bf_writable) rfl noConflict_nil (by decide)
      (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide), by decide⟩,
   ⟨Red.bfAssignIndet (bty := intTy) (blk := blkB [7]) (x' := -4) rfl
      (bfAt 0 0 bfA s1Members[0]! .int [7] true rfl rfl rfl rfl) rfl (by bf_writable) rfl noConflict_nil (by decide)
      (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide),
    bfRead_ints rfl rfl (by decide)⟩⟩

/-- A `struct S1` object of indeterminate bytes. -/
def undefMem : Mem := mem1 (blk0 (X.L.declTy 0 s1Ty) 16 8 (.object true) .unit none false .undef)

/-- **A bit-field whose bytes are indeterminate reads as indeterminate**
(`undef`), and using it is then undefined as for any indeterminate
value. -/
theorem bf_indet_read : Mem.BFRead undefMem bfA 0 0 undefMem .undef :=
  have he : Mem.ExposeFrags undefMem (Mem.bfBytes (blk0 (X.L.declTy 0 s1Ty) 16 8 (.object true) .unit none false .undef) bfA 0) undefMem :=
    .other (fun _ _ h => nomatch h) .nil
  (show bfVal bfA (undefMem.intBytes (Mem.bfBytes (blk0 (X.L.declTy 0 s1Ty) 16 8 (.object true) .unit none false .undef) bfA 0)) = .undef
    by decide) ▸ .mk rfl he

/-- **A store into indeterminate bytes takes any value for their other
bits** (`fill`): with `fill` `0xff` or `0`, `s.a = 2` leaves `b` reading
31 or 0; `a` reads 2 either way. -/
theorem bf_store_indet_fill :
    let blk := blk0 (X.L.declTy 0 s1Ty) 16 8 (.object true) .unit none false .undef
    let m₁ := undefMem.update 0 (Mem.setBytes blk 0 ((bfMerge bfA (fillIndet ((Mem.bfBytes blk bfA 0).map undefMem.intByte) [255]) 2).map .int))
    let m₀ := undefMem.update 0 (Mem.setBytes blk 0 ((bfMerge bfA (fillIndet ((Mem.bfBytes blk bfA 0).map undefMem.intByte) [0]) 2).map .int))
    Mem.BFWrite undefMem bfA 0 0 2 m₁ ∧ Mem.BFWrite undefMem bfA 0 0 2 m₀ ∧
      Mem.BFRead m₁ bfB 0 0 m₁ (.int 31) ∧ Mem.BFRead m₀ bfB 0 0 m₀ (.int 0) ∧
      Mem.BFRead m₁ bfA 0 0 m₁ (.int 2) ∧ Mem.BFRead m₀ bfA 0 0 m₀ (.int 2) := by
  intro blk m₁ m₀
  have he : Mem.ExposeFrags undefMem (bfKept bfA 0 (Mem.bfBytes blk bfA 0)) undefMem := .other (fun _ _ h => nomatch h) .nil
  exact ⟨.mk rfl he rfl rfl, .mk rfl he rfl rfl, bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide),
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide)⟩

/-! ### Pointer bytes

The memory of `SemTestsR3.compound_placement_ub`: block 0's first byte
is the low byte of a pointer to block 1, which is placed at `0x7ffffffc`
(low byte `0xfc`). -/

open SemTestsR3 (fragMem₁ fragMem₂ fragBlk tgtBlk fragMem) in
/-- The bytes that hold `a` and `b`, read as integers, expose block 1. -/
theorem bf_frag_expose (bf : BitFieldLayout) (hc : bfCoverOff bf = 0) (hl : bfCoverLen bf = 1) (m₁ : Mem)
    (h : Mem.ExposeFrags fragMem₁ (Mem.bfBytes fragBlk bf 0) m₁) : m₁ = fragMem₂ := by
  have e : Mem.bfBytes fragBlk bf 0 = [.frag (.blk 1 0 .whole) 0] := by simp [Mem.bfBytes, hc, hl, Mem.getBytes, fragBlk]
  rw [e] at h
  cases h with
  | fragDead hd _ => exact absurd ⟨_, rfl, rfl⟩ hd
  | other hne _ => exact absurd rfl (hne _ _)
  | fragLive _ hp hr =>
    cases hp with
    | blk hb _ he =>
      cases he with
      | mk hrev hb' =>
        cases hrev with
        | fresh hb₁ _ ha => simp [fragMem₁, Mem.update] at hb₁; subst hb₁; cases ha
        | known hb₁ _ _ =>
          simp [fragMem₁, Mem.update] at hb₁ hb'; subst hb₁; subst hb'
          cases hr; rfl

open SemTestsR3 (fragMem₁ fragMem₂ fragBlk tgtBlk fragMem) in
/-- **A bit-field over a pointer's byte reads the bits of its address**
(`Mem.BFRead`, as an integer read of pointer bytes, *Pointers through
bytes*), exposing the pointed-to block: `int a:3` reads `100`, −4, and
`unsigned b:5` reads `11111`, 31. -/
theorem bf_read_frag (m' : Mem) (v : Val) :
    (Mem.BFRead fragMem₁ bfA 0 0 m' v → m' = fragMem₂ ∧ v = .int (-4)) ∧
      (Mem.BFRead fragMem₁ bfB 0 0 m' v → m' = fragMem₂ ∧ v = .int 31) := by
  constructor <;>
  · intro h
    cases h with
    | mk hb he =>
      simp only [fragMem₁, fragMem, Mem.update] at hb
      simp at hb; subst hb
      obtain rfl := bf_frag_expose _ rfl rfl _ he
      exact ⟨rfl, by decide⟩

open SemTestsR3 (fragMem₁ fragMem₂ fragBlk tgtBlk fragMem) in
/-- **A store to a bit-field over a pointer's byte keeps the address's
other bits**: `s.b = 0` leaves `a`'s bits of `0xfc`, so the byte is 4;
the pointer's block is exposed, and its other bytes are kept. -/
theorem bf_write_frag (m' : Mem) (h : Mem.BFWrite fragMem₁ bfB 0 0 0 m') :
    (m'.blocks 0).map (·.contents 0) = some (.int 4) ∧ (m'.blocks 0).map (·.contents 1) = some (.int 0xFF) ∧
      m'.blocks 1 = fragMem₂.blocks 1 := by
  cases h with
  | @mk _ _ _ fill hb he hb₁ hl =>
    simp only [fragMem₁, fragMem, Mem.update] at hb
    simp at hb; subst hb
    rw [show bfKept bfB 0 (Mem.bfBytes fragBlk bfB 0) = Mem.bfBytes fragBlk bfB 0 from rfl] at he
    obtain rfl := bf_frag_expose _ rfl rfl _ he
    simp only [fragMem₂, fragMem₁, fragMem, Mem.update] at hb₁
    simp at hb₁; subst hb₁
    rcases fill with _ | ⟨f, _ | ⟨_, _⟩⟩ <;> simp [bfCoverLen, bfB] at hl
    refine ⟨?_, ?_, ?_⟩ <;> simp [fragMem₂, fragMem₁, fragMem, Mem.update] <;> revert f <;> decide

/-- A field that fills its byte. -/
def bf8 : BitFieldLayout := { unitOffset := 0, unitSize := 1, bitPos := 0, width := 8, «signed» := false }

open SemTestsR3 (fragMem₁ fragMem₂ fragBlk tgtBlk fragMem) in
/-- **A store to a field that fills the pointer's byte reads nothing**,
so it exposes nothing (`bfKept`; GCC stores the byte without reading
it): block 1 stays unexposed, and the byte is the stored one. -/
theorem bf_write_full_no_expose (m' : Mem) (h : Mem.BFWrite fragMem₁ bf8 0 0 0 m') :
    (∃ m'', Mem.BFWrite fragMem₁ bf8 0 0 0 m'') ∧
      m'.blocks 1 = fragMem₁.blocks 1 ∧ (m'.blocks 0).map (·.contents 0) = some (.int 0) := by
  refine ⟨⟨_, .mk (fill := [0]) rfl .nil rfl rfl⟩, ?_⟩
  cases h with
  | @mk _ _ _ fill hb he hb₁ hl =>
    simp only [fragMem₁, fragMem, Mem.update] at hb
    simp at hb; subst hb
    rw [show bfKept bf8 0 (Mem.bfBytes fragBlk bf8 0) = [] from rfl] at he
    cases he
    simp only [fragMem₁, fragMem, Mem.update] at hb₁
    simp at hb₁; subst hb₁
    rcases fill with _ | ⟨f, _ | ⟨_, _⟩⟩ <;> simp [bfCoverLen, bf8] at hl
    refine ⟨?_, ?_⟩ <;> simp [fragMem₁, fragMem, Mem.update] <;> revert f <;> decide

/-- A field of 12 bits from bit 0: it fills byte 0 and keeps the high
half of byte 1. -/
def bf12 : BitFieldLayout := { unitOffset := 0, unitSize := 2, bitPos := 0, width := 12, «signed» := false }

open SemTestsR3 (fragMem₁ fragMem₂ fragBlk tgtBlk fragMem) in
/-- **Only the bytes kept in part are read** (`bfKept`, byte by byte):
storing 0 to a 12-bit field over the pointer's byte (filled) and an
integer byte `0xff` (kept in part) exposes nothing, and keeps `0xf0` of
the second byte. -/
theorem bf_write_mixed_no_expose (m' : Mem) (h : Mem.BFWrite fragMem₁ bf12 0 0 0 m') :
    (∃ m'', Mem.BFWrite fragMem₁ bf12 0 0 0 m'') ∧
      m'.blocks 1 = fragMem₁.blocks 1 ∧ (m'.blocks 0).map (·.contents 0) = some (.int 0) ∧
      (m'.blocks 0).map (·.contents 1) = some (.int 0xF0) := by
  refine ⟨⟨_, .mk (fill := [0, 0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl⟩, ?_⟩
  cases h with
  | @mk _ _ _ fill hb he hb₁ hl =>
    simp only [fragMem₁, fragMem, Mem.update] at hb
    simp at hb; subst hb
    rw [show bfKept bf12 0 (Mem.bfBytes fragBlk bf12 0) = [.int 0xFF] from rfl] at he
    cases he with
    | other _ he =>
      cases he
      simp only [fragMem₁, fragMem, Mem.update] at hb₁
      simp at hb₁; subst hb₁
      rcases fill with _ | ⟨f, _ | ⟨g, _ | ⟨_, _⟩⟩⟩ <;> simp [bfCoverLen, bf12] at hl
      have e : fillIndet ((Mem.bfBytes fragBlk bf12 0).map fragMem₁.intByte) [f, g] =
          fillIndet ((Mem.bfBytes fragBlk bf12 0).map fragMem₁.intByte) [0, 0] := rfl
      rw [e]
      refine ⟨?_, ?_, ?_⟩ <;> simp [fragMem₁, fragMem, Mem.update] <;> decide

/-! ### Unsequenced accesses (C17 6.5p2)

A bit-field is a scalar object of its own: its footprint is its bits
(`bfTouch`, `bfFoot`). Two accesses to the same bit-field conflict;
accesses to two bit-fields, even of one byte or one memory location
(3.14), do not; nor, a model choice, does a character access to a byte
holding a bit-field (more in `SemTestsBitFoot`). -/

/-- A character store to byte `j` of block 0, and a character read,
through a pointer (`*(unsigned char *)&s`: `Touch.repr`). -/
def charW (j : Nat) : Touch := ⟨true, 0, j, 1, false, false, true, .plain⟩
def charR (j : Nat) : Touch := ⟨false, 0, j, 1, false, false, true, .plain⟩

/-- **`(s.a = 1) + s.a` conflicts; `(s.a = 1) + (s.b = 2)` does not**,
though `a` and `b` share a byte; nor do the one-bit `c` and its
neighbour `d`. **Nor does a character access to the byte of `a`**, a
store or a read, with a read or a store of `a` (`(s.a = 1) +
(*(unsigned char *)&s = 2)`, `(s.a = 1) + *(unsigned char *)&s`): a
model choice, more defined than C (docs/C-SEMANTICS.md, *Known
imprecisions*, *Character accesses to a bit-field's bytes*). -/
theorem bf_conflicts :
    Conflict (bfFoot bfA true 0 0) (bfFoot bfA false 0 0) ∧
      ¬ Conflict (bfFoot bfA true 0 0) (bfFoot bfB true 0 0) ∧
      ¬ Conflict (bfFoot bfC true 0 0) (bfFoot bfD true 0 0) ∧
      ¬ Conflict (bfFoot bfA true 0 0) [charW 0] ∧ ¬ Conflict (bfFoot bfA false 0 0) [charW 0] ∧
      ¬ Conflict (bfFoot bfC true 0 0) [charW 1] ∧ ¬ Conflict (bfFoot bfC true 0 0) [charW 2] ∧
      ¬ Conflict (bfFoot bfA true 0 0) [charR 0] := by
  decide

/-- **`s.a = s.b++` is defined**: the increment's side effect is on `b`,
which the store to `a` does not clash with (`BFClash`), though they
share a byte. -/
theorem bf_assign_other_incdec :
    ¬ BFClash (bfFoot bfB false 0 0 ++ bfFoot bfB true 0 0) bfA 0 0 := by decide

/-- **`s.a = s.a++` is undefined**: the store clashes with the pending
increment of the same bit-field; **`s.a = (*(unsigned char *)&s = 2)`
is defined**, a pending character store to its byte (the model choice of
`bf_conflicts`). -/
theorem bf_assign_same_incdec :
    BFClash (bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0) bfA 0 0 ∧ ¬ BFClash [charW 0] bfA 0 0 ∧
      ¬ BFClash [charW 1] bfA 0 0 := by decide

/-- **The store of `s.a = s.a++` is undefined** (`Red.bfAssign` asks no
`WriteClash`): with the increment's unsettled write to `a` in the right
operand's footprint, the assignment has no step. -/
theorem bf_assign_clash_ub :
    RedUB X (.op (.assign (fE 0 0 intTy) (ex (.intConst 1) intTy)) intTy
      [bfL 0 0 intTy (.blk 0 0 .whole), .val (.int 1) (bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0)]) (memB gccS1) := by
  refine .bitField .refl (.assign rfl rfl) ?_
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfAssign _ hat _ _ _ _ _ hc =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
    rw [e] at hm; cases hm; cases hbf
    exact hc (by decide)
  | bfAssignIndet _ _ _ _ hi => simp [bfIndetVal] at hi

/-- **`s[s[0].a++].a` with `s[0].a` zero is undefined** (`Red.bfLoad`
asks no `BFClash`): the designator's footprint has the increment's
unsettled write to `s[0].a`, which the load reads. **`s[(s[0].a++,
0)].a` is defined**: the comma settles the increment. -/
theorem bf_load_clash :
    RedUB X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy
      [bfL 0 0 intTy (.blk 0 0 .whole) (bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0)]) (memB gccS1) ∧
    Red X (.op (.conv .lvalue (fE 0 0 intTy) false false []) intTy
        [bfL 0 0 intTy (.blk 0 0 .whole) (Footprint.settle (bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0))]) (memB gccS1)
      (.val (.int (-1)) (Footprint.settle (bfFoot bfA false 0 0 ++ bfFoot bfA true 0 0) ++ bfFoot bfA false 0 0))
      (memB gccS1) := by
  refine ⟨.bitField .refl (bf_load_redex _ _) ?_, Red.bfLoad (bty := intTy) rfl
    (bfAt 0 0 bfA s1Members[0]! .int gccS1 true rfl rfl rfl rfl) (by decide) (bfRead_ints rfl rfl (by decide))⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])
  | bfLoad _ hat hc _ =>
    obtain ⟨mb, _, _, hm, hbf, _, _, hr⟩ := hat
    cases hr
    have e : memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
    rw [e] at hm; cases hm; cases hbf
    exact hc (by decide)

/-! ### Outside the semantics: volatile and enumerated bit-fields -/

/-- **A volatile bit-field access is not a bit-field redex**, and has no
step: it is stuck (outside the semantics), not undefined. -/
theorem bf_volatile_stuck (m : Mem) (r' : RExpr) (m' : Mem) :
    ¬ BFRedex X.L.target (X.L.enums X.act.unit) (.op (.conv .lvalue (fE 1 0 volIntTy) false false []) volIntTy [bfL 1 0 volIntTy (.blk 0 0 .whole)]) ∧
      ¬ Red X (.op (.conv .lvalue (fE 1 0 volIntTy) false false []) volIntTy [bfL 1 0 volIntTy (.blk 0 0 .whole)]) m r' m' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with | load hv => exact absurd hv (by decide)
  · cases h with
    | bfLoad hv => exact absurd hv (by decide)
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp [bfL])

/-- **Nor is a bit-field of an enumerated type** (outside the semantics,
as an enumerated object is). -/
theorem bf_enum_not_redex (p : Ptr) :
    ¬ BFRedex X.L.target (X.L.enums X.act.unit) (.op (.conv .lvalue (fE 0 0 (.mk (.enum 0) {} none)) false false []) intTy
      [bfL 0 0 (.mk (.enum 0) {} none) p]) := by
  intro h; cases h with | load _ hk => cases hk

/-! ### Initialisation of automatic objects -/

/-- The bit-field at a path, as `Step.initStoreBF` finds it: through an
element of an array of structures (`s[1].b` at 16); not a non-bit-field
member (`e`), not a volatile bit-field, and not a bit-field of a
volatile structure, or of an element of an array of them (`volatile
struct S s = { 1 };` is stuck, as a volatile bit-field's store); an
ordinary member of a volatile structure is still found by `subobject`. -/
theorem bf_subobject :
    bfSubobject T cs #[] s1Ty [.member 0 0] = some (0, bfA) ∧
      bfSubobject T cs #[] s1ArrTy [.element 1, .member 0 1] = some (16, bfB) ∧
      bfSubobject T cs #[] s1Ty [.member 0 5] = none ∧
      bfSubobject T cs #[] (.mk (.composite 1) {} none) [.member 1 0] = none ∧
      bfSubobject T cs #[] s1ArrTy [.element 2, .member 0 1] = none ∧
      bfSubobject T cs #[] (.mk (.composite 0) { volatile := true } none) [.member 0 0] = none ∧
      bfSubobject T cs #[] (.mk (.array (.mk (.composite 0) { volatile := true } none) (.fixed 2)) {} none)
        [.element 1, .member 0 1] = none ∧
      subobject T cs #[] (.mk (.composite 0) { volatile := true } none) [.member 0 5] = some (8, charTy) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

def sVar : LocalVar := { name := "s", type := s1Ty, align := 8, loc := default }

def actS : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := #[sVar], body := .null },
    locals := fun x => if x = "s" then some 0 else none, va := none }

/-- The initialiser `2` of `.b = 2`, converted to `unsigned`. -/
def eB : Ast.Expr := ex (.intConst 2) uintTy

/-- **The store step of `.b = 2` evaluates its initialiser for the
bit-field** (`Step.initStoreBF`), keeping the other steps (here the
zero step of `a`), **and the value is written** (`Step.initBFV`): `b`
then reads 2, and the zero step still runs. -/
theorem bf_init_store (E : EnvSpec) (log : List Event) (k : Cont) :
    Step X.L E log (.stmt .null (.initRest 0 s1Ty [.store #[.member 0 1] eB, .zero #[.member 0 0]] k) actS [] (memB [7]))
      none (.expr (.src eB) (.initBF 0 0 bfB false) (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] (memB [7])) ∧
    Step X.L E log (.expr (.val (.int 2) []) (.initBF 0 0 bfB false) (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS []
        (memB [7])) none (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] (afterStore [7] bfB 2 [0])) ∧
    Mem.BFRead (afterStore [7] bfB 2 [0]) bfB 0 0 (afterStore [7] bfB 2 [0]) (.int 2) ∧
    ∃ m', Step X.L E log (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] (afterStore [7] bfB 2 [0])) none
      (.stmt .null (.initRest 0 s1Ty [] k) actS [] m') ∧ Mem.BFRead m' bfA 0 0 m' (.int 0) ∧
      Mem.BFRead m' bfB 0 0 m' (.int 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .initStoreBF rfl
  · exact .initBFV ⟨blkB [7], rfl, rfl, rfl, by decide⟩ (by decide) (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl)
  · exact bfRead_ints rfl rfl (by decide)
  exact ⟨_, .initZeroBF rfl ⟨_, rfl, rfl, rfl, by decide⟩
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl), bfRead_ints rfl rfl (by decide),
    bfRead_ints rfl rfl (by decide)⟩

/-- **A held bit-field value at the head is written** to its field, as
by `Step.initStoreBF` once evaluated (`Step.initSlotsHeldBF`, issue #688). -/
theorem bf_held_store (E : EnvSpec) (log : List Event) (k : Cont) (v : Val) (fp : Footprint) (m : Mem) :
    Step X.L E log (.stmt .null (.initSlots 0 s1Ty [.held #[.member 0 1] eB v fp] k) actS [] m) none
      (.expr (.val v fp) (.initBF 0 0 bfB false) (.initSlots 0 s1Ty [] k) actS [] m) :=
  .initSlotsHeldBF rfl

/-- **A bit-field's value may be evaluated before the step ahead of
it** (C17 6.7.9p23, `Step.initEarly`, the bit-field branch of
`InitStoreOK`): `b`'s, before the zero step of `a`. -/
theorem bf_early (E : EnvSpec) (log : List Event) (k : Cont) :
    Step X.L E log (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0], .store #[.member 0 1] eB] k) actS []
        (memB [7])) none
      (.expr (.src eB) (.initHold 0 s1Ty [.step (.zero #[.member 0 0])] #[.member 0 1] eB []) k actS [] (memB [7])) :=
  .initEarly (pre := [.zero #[.member 0 0]]) (post := []) rfl (.inr ⟨_, _, rfl⟩)
    (by
      rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
      rcases i with _ | _ | i <;> simp [eB, ex] at hi) (by decide)

/-- **Bit-field steps are taken first pending step first** (the step
list's order; the zero step's place is the frontend's, [c17-57], and
C17 6.7.9p10, p21 give its value): with the store of `b` pending before the zero step of `a`, the store's
initialiser is the only evaluation, for its write or held for it; with them the other way round, the zero
step is the only write (`Step.initZeroBF`), and the store's initialiser
may be evaluated before it (6.7.9p23, `Step.initEarly`), its write to
wait. -/
theorem bf_init_head_only (E : EnvSpec) (log : List Event) (k : Cont) (l : Option Event) (s : State) :
    (Step X.L E log (.stmt .null (.initRest 0 s1Ty [.store #[.member 0 1] eB, .zero #[.member 0 0]] k) actS []
        (memB [7])) l s →
      s = .expr (.src eB) (.initBF 0 0 bfB false) (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] (memB [7]) ∨
        s = .expr (.src eB) (.initHold 0 s1Ty [] #[.member 0 1] eB [.step (.zero #[.member 0 0])]) k actS []
          (memB [7])) ∧
    (Step X.L E log (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0], .store #[.member 0 1] eB] k) actS []
        (memB [7])) l s →
      (∃ m', s = .stmt .null (.initRest 0 s1Ty [.store #[.member 0 1] eB] k) actS [] m') ∨
        s = .expr (.src eB) (.initHold 0 s1Ty [.step (.zero #[.member 0 0])] #[.member 0 1] eB []) k actS [] (memB [7])) := by
  have hb : subobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 1] = none := by decide
  have ha : subobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 0] = none := by decide
  constructor
  · intro h
    cases h with
    | initStoreBF hbf =>
      cases hbf.symm.trans (rfl : bfSubobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 1] = _)
      exact .inl rfl
    | initStore hsub => rw [hb] at hsub; cases hsub
    | initEarly heq =>
      rcases InitOrderFacts.split_two heq with ⟨rfl, h, rfl⟩ | ⟨-, h, -⟩
      · cases h; exact .inr rfl
      · cases h
  · intro h
    cases h with
    | initZeroBF => exact .inl ⟨_, rfl⟩
    | initEarly heq =>
      rcases InitOrderFacts.split_two heq with ⟨-, h, -⟩ | ⟨rfl, h, rfl⟩
      · cases h
      · cases h
        exact .inr rfl
    | initZeroBFUB hbf _ _ hn =>
      cases hbf.symm.trans (rfl : bfSubobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 0] = _)
      exact (hn ⟨_, .mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl⟩).elim
    | initZero hsub => rw [ha] at hsub; cases hsub
    | initZeroVol hsub => rw [ha] at hsub; cases hsub
    | initZeroVolUB hsub => rw [ha] at hsub; cases hsub
    | initZeroSplit hsub => rw [ha] at hsub; cases hsub

/-! ### A zero step with no address left (`Step.initZeroBFUB`, issue #309) -/

/-- A `struct S1` object whose byte 0 is a fragment of a pointer to block 2. -/
def blkFr : Block := { blkB [] with contents := fun j => if j = 0 then .frag (.blk 2 0 .whole) 0 else .int 0 }

/-- A revealed `char` array filling `[1, 2 ^ 47)`. -/
def fillBlk : Block :=
  { size := Mem.addrBound - 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 1,
    exposed := true, born := 0, died := none, kind := .object true, owner := .unit,
    ty := fxBytes (Mem.addrBound - 1) }

/-- A live `char` object, not revealed. -/
def tgtBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit, ty := X.L.declTy 0 charTy }

def memFr : Mem :=
  { blocks := fun b => if b = 0 then some blkFr else if b = 1 then some fillBlk else if b = 2 then some tgtBlk
      else none, next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- In `memFr`, block 2 cannot be revealed (the reveal cause of
`bf_zero_place_ub` and `SemTestsCompLitBF.lit_bf_zero_place_ub`). -/
theorem memFr_no_reveal : ¬ ∃ m₁ base, memFr.Reveal 2 m₁ base := by
  rintro ⟨m₁, base, hr⟩
  cases hr with
  | known hb _ ha => simp [memFr, tgtBlk] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [memFr] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have := hd 1 fillBlk 1 (by decide) rfl rfl trivial
    simp [fillBlk, tgtBlk, Mem.addrBound] at h1 this
    omega

/-- The zero of `a` cannot be written (see `Mem.BFWrite` and
`memFr_no_reveal`). -/
theorem memFr_no_bfwrite : ¬ ∃ m', memFr.BFWrite bfA 0 0 0 m' := by
  rintro ⟨m', h⟩
  cases h with
  | mk hb hx _ _ =>
    simp only [memFr, ↓reduceIte, Option.some.injEq] at hb; subst hb
    have hk : bfKept bfA 0 (Mem.bfBytes blkFr bfA 0) = [.frag (.blk 2 0 .whole) 0] := by rfl
    rw [hk] at hx
    cases hx with
    | fragLive _ hp _ =>
      simp only [Mem.norm] at hp
      cases hp with
      | blk _ _ he =>
        cases he with
        | mk hr _ => exact memFr_no_reveal ⟨_, _, hr⟩
    | fragDead hnl => exact hnl ⟨tgtBlk, rfl, rfl⟩
    | other h => exact h _ _ rfl

/-- `FragsInBlock` of the kept byte. -/
theorem memFr_frags : ∀ blk, memFr.blocks 0 = some blk →
    memFr.FragsInBlock (bfKept bfA 0 (Mem.bfBytes blk bfA 0)) := by
  intro blk hb p i hm _
  simp only [memFr, ↓reduceIte, Option.some.injEq] at hb; subst hb
  have hk : bfKept bfA 0 (Mem.bfBytes blkFr bfA 0) = [.frag (.blk 2 0 .whole) 0] := by rfl
  rw [hk, List.mem_singleton] at hm
  cases hm
  exact ⟨tgtBlk, rfl, by decide⟩

/-- **`Step.initZeroBFUB`'s witness**, in `memFr` (restriction 1 (b),
issue #309). -/
theorem bf_zero_place_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    Step X.L E log (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] memFr) none .wrong :=
  .initZeroBFUB rfl ⟨blkFr, rfl, rfl, rfl, by decide⟩ memFr_frags memFr_no_bfwrite

/-- **The zero step of `a` in `memB [7]` is not `.wrong`** (see
`Step.initZeroBFUB`). -/
theorem bf_zero_not_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    ¬ Step X.L E log (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] (memB [7])) none .wrong := by
  have ha : subobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 0] = none := by decide
  intro h
  cases h with
  | initZeroBFUB hbf _ _ hn =>
    cases hbf.symm.trans (rfl : bfSubobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 0] = _)
    exact hn ⟨_, .mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl⟩
  | initZeroVolUB hsub => rw [ha] at hsub; cases hsub

def outerTy : QualType := .mk (.composite 2) {} none

/-- `blkFr` with its fragment two bytes into block 2. -/
def blkOob : Block := { blkB [] with contents := fun j => if j = 0 then .frag (.blk 2 2 .whole) 0 else .int 0 }

def memOob : Mem :=
  { blocks := fun b => if b = 0 then some blkOob else if b = 1 then some fillBlk else if b = 2 then some tgtBlk
      else none, next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- No `FragsInBlock` of `memOob`'s kept byte. -/
theorem memOob_frags : ¬ memOob.FragsInBlock (bfKept bfA 0 (Mem.bfBytes blkOob bfA 0)) := by
  intro h
  have hk : bfKept bfA 0 (Mem.bfBytes blkOob bfA 0) = [.frag (.blk 2 2 .whole) 0] := by rfl
  obtain ⟨blk, hb, hle⟩ := h (.blk 2 2 .whole) 0 (by rw [hk]; exact List.mem_singleton_self _) ⟨tgtBlk, rfl, rfl⟩
  simp [memOob] at hb; subst hb; simp [tgtBlk] at hle

/-- **The zero step of `a` in `memOob` is not `.wrong`** (see
`Step.initZeroBFUB`; mutant `rf-initzerobf-inblock`). -/
theorem bf_zero_oob_not_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    ¬ Step X.L E log (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] memOob) none .wrong := by
  have ha : subobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 0] = none := by decide
  intro h
  cases h with
  | initZeroBFUB hbf _ hfr _ =>
    cases hbf.symm.trans (rfl : bfSubobject X.L.target (X.L.comps actS.unit) (X.L.enums actS.unit) s1Ty [.member 0 0] = _)
    exact memOob_frags (hfr blkOob rfl)
  | initZeroVolUB hsub => rw [ha] at hsub; cases hsub

/-- A `struct Outer` object holding the bytes `bs` (then zeros). -/
def blkO (bs : List Nat) : Block :=
  { blk0 (X.L.declTy 0 outerTy) 24 8 (.object true) .unit none false with contents := fun j => .int (BitVec.ofNat 8 (bs.getD j 0)) }

/-- **`struct Outer o = { .inner.b = 2 };` initialises through the member
offset** (`bfSubobject`'s member case adds `inner`'s offset 8): the store
step goes to the field at offset 8, and the write leaves `c` (byte 0,
`'x'`) and `inner.a` (7 in byte 8) as they were. -/
theorem bf_init_nested (E : EnvSpec) (log : List Event) (k : Cont) :
    bfSubobject T cs #[] outerTy [.member 2 1, .member 0 1] = some (8, bfB) ∧
    Step X.L E log (.stmt .null (.initRest 0 outerTy [.store #[.member 2 1, .member 0 1] eB] k) actS []
        (mem1 (blkO [120, 0, 0, 0, 0, 0, 0, 0, 7])))
      none (.expr (.src eB) (.initBF 0 8 bfB false) (.initRest 0 outerTy [] k) actS []
        (mem1 (blkO [120, 0, 0, 0, 0, 0, 0, 0, 7]))) ∧
    ∃ m', Step X.L E log (.expr (.val (.int 2) []) (.initBF 0 8 bfB false) (.initRest 0 outerTy [] k) actS []
        (mem1 (blkO [120, 0, 0, 0, 0, 0, 0, 0, 7]))) none (.stmt .null (.initRest 0 outerTy [] k) actS [] m') ∧
      Mem.BFRead m' bfB 0 8 m' (.int 2) ∧ Mem.BFRead m' bfA 0 8 m' (.int (-1)) ∧
      (m'.blocks 0).map (·.contents 0) = some (.int 120) := by
  refine ⟨by decide, .initStoreBF rfl, _,
    .initBFV ⟨blkO [120, 0, 0, 0, 0, 0, 0, 0, 7], rfl, rfl, rfl, by decide⟩ (by decide)
      (.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl),
    bfRead_ints rfl rfl (by decide), bfRead_ints rfl rfl (by decide), rfl⟩

/-- A value is no call. -/
theorem callStep_val {E : EnvSpec} {log : List Event} {v : Val} {fp : Footprint} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {l : Option Event} {s : State} (h : CallStep X.L E log (.val v fp) c k a stk m l s) :
    False := by
  cases h <;> cases ‹Plug _ _ _ _›

/-- **A floating initialiser must fit the field** (C17 6.3.1.4p1): the
initialiser `8.0` of `unsigned b:5` stores 8, but of `int a:3`, where
8 does not fit, it is undefined (`Step.initBFUB`); an integer `8` there
is stored (as 0, reduced modulo 8). -/
theorem bf_init_float (E : EnvSpec) (log : List Event) (k : Cont) :
    Step X.L E log (.expr (.val (.int 8) []) (.initBF 0 0 bfB true) k actS [] (memB [])) none
      (.stmt .null k actS [] (afterStore [] bfB 8 [0])) ∧
    Step X.L E log (.expr (.val (.int 8) []) (.initBF 0 0 bfA true) k actS [] (memB [])) none .wrong ∧
    ¬ Step X.L E log (.expr (.val (.int 8) []) (.initBF 0 0 bfA true) k actS [] (memB [])) none
      (.stmt .null k actS [] (afterStore [] bfA 8 [0])) ∧
    Step X.L E log (.expr (.val (.int 8) []) (.initBF 0 0 bfA false) k actS [] (memB [])) none
      (.stmt .null k actS [] (afterStore [] bfA 8 [0])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .initBFV ⟨blkB [], rfl, rfl, rfl, by decide⟩ (by decide) (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl)
  · exact .initBFUB (by rintro ⟨_, _, h, -, hf, -⟩; cases h; exact absurd (hf rfl) (by decide))
      (fun h => by simp [bfIndetVal] at h)
  · intro h
    cases h with
    | initBFV _ hf _ => exact absurd (hf rfl) (by decide)
    | initBFIndet hi => simp [bfIndetVal] at hi
    | call _ hc => exact callStep_val hc
  · exact .initBFV ⟨blkB [], rfl, rfl, rfl, by decide⟩ (by decide) (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl)

/-- **A zero step of a bit-field makes it zero** (`Step.initZeroBF`). -/
theorem bf_init_zero (E : EnvSpec) (log : List Event) (k : Cont) :
    Step X.L E log (.stmt .null (.initRest 0 s1Ty [.zero #[.member 0 0]] k) actS [] (memB [7]))
      none (.stmt .null (.initRest 0 s1Ty [] k) actS [] (afterStore [7] bfA 0 [0])) ∧
    Mem.BFRead (afterStore [7] bfA 0 [0]) bfA 0 0 (afterStore [7] bfA 0 [0]) (.int 0) := by
  refine ⟨?_, ?_⟩
  · exact .initZeroBF rfl ⟨blkB [7], rfl, rfl, rfl, by decide⟩ (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl)
  · exact bfRead_ints rfl rfl (by decide)

/-- **An indeterminate initialiser of a bit-field is copied**
(`Step.initBFIndet`: the field takes an arbitrary value of its width,
here 0), **and the missing value of a call (`void`) is undefined**
(`Step.initBFUB`). -/
theorem bf_init_indet (E : EnvSpec) (log : List Event) (k : Cont) :
    Step X.L E log (.expr (.val .undef []) (.initBF 0 0 bfB false) k actS [] (memB [])) none
        (.stmt .null k actS [] (afterStore [] bfB 0 [0])) ∧
      Step X.L E log (.expr (.val .void []) (.initBF 0 0 bfB false) k actS [] (memB [])) none .wrong :=
  ⟨.initBFIndet rfl ⟨blkB [], rfl, rfl, rfl, by decide⟩ (by decide) (.mk rfl (exposeFrags_ints _ _ rfl) rfl rfl),
   .initBFUB (by rintro ⟨_, _, h, -⟩; cases h) (fun h => by simp [bfIndetVal] at h)⟩

/-- **The store of a bit-field initialiser needs its unit within the
object**: none past the end of a 4-byte block (`BFInit`). -/
theorem bf_init_bounds : ¬ BFInit (mem1 (blk0 fxInt 4 4 (.object true) .unit none false)) 0 0 bfD := by
  rintro ⟨blk, hb, -, -, hle⟩
  simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blk0, bfD] at hle

/-! ### A parsed union store, through the step relation -/

def uSrc : String :=
  "union U { unsigned a:3; unsigned char raw; };\nvoid f(union U *p) { p->raw = 0xf8; p->a = 5; }"

/-- **The frontend's `union U` and its accesses are the ones
`bf_union_store_step` steps**: the layout is `uComp`'s, `p->raw` is
member 1 (an ordinary member) and `p->a = 5` an assignment to bit-field
member 0, of type `unsigned`, of the right operand 5. -/
theorem frontend_union_store : True := by
  run_tac do
    let p ← match parse uSrc with
      | .ok p => pure p
      | .error ids => throwError m!"rejected: {ids}"
    let u ← compNamed p "U"
    expectEq "U members" u.members uMembers
    expectEq "U size, align, union" (u.size, u.align, u.isUnion) (4, 4, true)
    let some { body := some { body := .block _ ss, .. }, .. } := p.functions.toList.find? (·.name == "f")
      | throwError "no f"
    let five : Ast.Expr → Bool
      | .mk (.intConst 5) _ _ _ => true
      | .mk (.conv _ (.mk (.intConst 5) _ _ _) _ _ _) _ _ _ => true
      | _ => false
    let some ci := p.composites.toList.findIdx? (·.tag == some "U") | throwError "no U"
    let raw := ss.toList.any fun
      | .expr (.mk (.assign (.mk (.member _ c 1) _ _ _) _) _ _ _) => c == ci
      | _ => false
    let bfa := ss.toList.any fun
      | .expr (.mk (.assign (.mk (.bitField _ c 0) lty _ _) r) _ _ _) => c == ci && lty == uintTy && five r
      | _ => false
    unless raw do throwError "no store to p->raw"
    unless bfa do throwError "no store p->a = 5"
  trivial

/-- `p->a`, `p` of type `union U *`. -/
def uE : Ast.Expr := ex (.deref (ex (.var (.local "p")) (.mk (.pointer (.mk (.composite 3) {} none)) {} none)) false)
  (.mk (.composite 3) {} none)

/-- `p->a = 5` with `p` evaluated to the union's address and 5 to its value. -/
def uAssign : RExpr :=
  .op (.assign (ex (.bitField uE 3 0) uintTy) (ex (.intConst 5) uintTy)) uintTy
    [.op (.bitField uE 3 0) uintTy [.loc (.blk 0 0 .whole) []], .val (.int 5) []]

/-- **`p->a = 5` keeps the bits of `raw` above the field**: from the
union after `p->raw = 0xf8` (`11111000`), the assignment takes one step of
the execution (`Step.exprStep`, `Red.bfAssign`) to the value 5, and
reading `raw` afterwards, through the ordinary member, gives `0xfd`
(`11111101`), as GCC's read-modify-write does. -/
theorem bf_union_store_step (E : EnvSpec) (log : List Event) (k : Cont) :
    Step X.L E log (.expr uAssign .discard k X.act [] (memB [0xf8])) none
        (.expr (.val (.int 5) (bfFoot bfU true 0 0)) .discard k X.act [] (afterStore [0xf8] bfU 5 [0])) ∧
      (afterStore [0xf8] bfU 5 [0]).Load (.int 1 false) 1 (.blk 0 0 .whole) 0 0 (afterStore [0xf8] bfU 5 [0]) (.int 0xfd) := by
  have hat : BFAt (X.L.comps X.act.unit) (memB [0xf8]) 3 0 (.blk 0 0 .whole) bfU 0 0 :=
    ⟨uMembers[0]!, 4, .uint, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blkB, blk0]) (fun _ _ => Nat.mod_one _)⟩
  have hnc : ¬ ExprConflict uAssign := by
    rintro ⟨n, ty, kids, r', e', hp, hk⟩
    replace hk := hk.of_unseq
    have none : ∀ ks : List RExpr, (∀ k ∈ ks, k.touched = []) → ¬ KidsConflict ks := by
      rintro ks h ⟨_, _, ki, _, -, hi, -, x, hx, -⟩
      rw [h ki (List.mem_of_getElem? hi)] at hx; simp at hx
    cases hp with
    | here => exact none _ (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl) hk
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi =>
        cases hi
        cases hp' with
        | here => exact none _ (by intro k hk; simp at hk; subst hk; rfl) hk
        | kid hi' hp'' =>
          rename_i j _ _
          match j, hi' with
          | 0, hi' => cases hi'; cases hp''
      | 1, hi => cases hi; cases hp'
  refine ⟨.exprStep hnc (.of_plug (by rfl) .here)
    (Red.bfAssign (bty := uintTy) (blk := blkB [0xf8]) rfl hat rfl (by bf_writable) (by decide) noConflict_nil
      (Mem.BFWrite.mk (fill := [0]) rfl (exposeFrags_ints _ _ rfl) rfl rfl) (by decide)), ?_⟩
  exact .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _))
    rfl (.int (ints := [0xfd]) (exposeFrags_ints _ _ (by decide)) (by decide))

end VerifiedCC.C.SemTestsBitfields
