/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.PtrSub
import VerifiedCCSpec.C.Value

/-!
# Fixtures of the pointer-metadata constructors

`VerifiedCCSpec/C/PtrSub.lean`'s constructors and queries
(docs/design/SUBOBJECT-PTR.md, sections 2.2, 3, 3.1, 3.2, 3.5, 3.6 and
3.8), evaluated on the x86-64 layouts of

```c
struct H { int h; };                          /* 0, size 4 */
struct S { struct H h; int y; int a[2]; };    /* 1, size 16: h 0, y 4, a 8 */
union U { int i; unsigned u; struct H g; };   /* 2, size 4 */
struct F { long n; int a[]; };                /* 3, size 8, a at 8 */
struct G { long n; int a[1]; };               /* 4, size 16, a at 8 */
union W { struct F f; int raw[4]; };          /* 5, size 16 */
union Z { double _Complex z; unsigned char b[16]; };  /* 6, size 16 */
struct Q { int x; unsigned b:3; };            /* 7, size 8 */
struct E { int z[0]; };                      /* 8, size 0 (GNU) */
struct T { int a[2]; int b[2]; };             /* 9, size 16 */
struct V { union W w; int b[4]; };            /* 10, size 32: w 0, b 16 (GNU) */
struct Y { long n; int a[2][0]; };            /* 11, size 8, a at 8 (GNU) */
union B { int i; unsigned b:3; };             /* 12, size 4 */
struct G0 { long n; int a[0]; };              /* 13, size 8, a at 8 (GNU) */
struct G2 { long n; int a[2]; };              /* 14, size 16, a at 8 */
union X { union W w; int big[8]; };           /* 15, size 32 */
struct Leading { unsigned :0; int x; int y; };  /* 16, size 8: x 0, y 4 */
struct LeadBf { unsigned a:3; int x; };       /* 17, size 8: x 4 */
struct K { long n; union W w; };              /* 18, size 24: w 8 (GNU: C17 6.7.2.1p3
                                                 bars a union holding a flexible member
                                                 from being a structure member) */
struct SA { int a[2]; };                      /* 19, size 8 */
struct AH { struct H hs[2]; };                /* 20, size 8 */
struct GV { long n; volatile int a[1]; };     /* 21, size 16, a at 8 */
```

in unit 0, with the identity step translation, and in unit 1 the same
tables with one more entry, 22, a `union B` whose members it lists in
the other order, compatible with unit 0's 12 (`ctx2`). No rule calls the
constructors yet; these fix what they compute.
-/

namespace VerifiedCC.C.SemTestsPtrSub

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

def intTy : QualType := .mk (.int .int) {} none
def cintTy : QualType := .mk (.int .int) { const := true } none
def vintTy : QualType := .mk (.int .int) { volatile := true } none
def uintTy : QualType := .mk (.int .uint) {} none
def ucharTy : QualType := .mk (.int .uchar) {} none
def longTy : QualType := .mk (.int .long) {} none
def voidTy : QualType := .mk .void {} none
def dblTy : QualType := .mk (.float .double) {} none
def cplxTy : QualType := .mk (.complex .double) {} none
def compTy (c : Nat) : QualType := .mk (.composite c) {} none
def arrTy (e : QualType) (l : ArrayLen) : QualType := .mk (.array e l) {} none
def cGTy : QualType := .mk (.composite 4) { const := true } none
def fnTy : QualType := .mk (.function (.mk intTy [] false true)) {} none

def mem (n : String) (t : QualType) (o : Nat) : Member := { name := some n, type := t, offset := o }
def comp (tag : String) (u : Bool) (sz al : Nat) (ms : Array Member) (fam : Bool := false) : Composite :=
  { tag := some tag, isUnion := u, complete := true, hasFlexibleArray := fam, packed := false,
    size := sz, align := al, members := ms }

def bfB : BitFieldLayout := { unitOffset := 4, unitSize := 4, bitPos := 0, width := 3, «signed» := false }
def bfB0 : BitFieldLayout := { bfB with unitOffset := 0 }

def comps : Array Composite := #[
  comp "H" false 4 4 #[mem "h" intTy 0],
  comp "S" false 16 4 #[mem "h" (compTy 0) 0, mem "y" intTy 4, mem "a" (arrTy intTy (.fixed 2)) 8],
  comp "U" true 4 4 #[mem "i" intTy 0, mem "u" uintTy 0, mem "g" (compTy 0) 0],
  comp "F" false 8 8 #[mem "n" longTy 0, mem "a" (arrTy intTy .incomplete) 8] (fam := true),
  comp "G" false 16 8 #[mem "n" longTy 0, mem "a" (arrTy intTy (.fixed 1)) 8],
  comp "W" true 16 8 #[mem "f" (compTy 3) 0, mem "raw" (arrTy intTy (.fixed 4)) 0],
  comp "Z" true 16 8 #[mem "z" cplxTy 0, mem "b" (arrTy ucharTy (.fixed 16)) 0],
  comp "Q" false 8 4 #[mem "x" intTy 0, { name := some "b", type := uintTy, offset := 4, bitField := some bfB }],
  comp "E" false 0 4 #[mem "z" (arrTy intTy (.fixed 0)) 0],
  comp "T" false 16 4 #[mem "a" (arrTy intTy (.fixed 2)) 0, mem "b" (arrTy intTy (.fixed 2)) 8],
  comp "V" false 32 8 #[mem "w" (compTy 5) 0, mem "b" (arrTy intTy (.fixed 4)) 16],
  comp "Y" false 8 8 #[mem "n" longTy 0, mem "a" (arrTy (arrTy intTy (.fixed 0)) (.fixed 2)) 8],
  comp "B" true 4 4 #[mem "i" intTy 0, { name := some "b", type := uintTy, offset := 0, bitField := some bfB0 }],
  comp "G0" false 8 8 #[mem "n" longTy 0, mem "a" (arrTy intTy (.fixed 0)) 8],
  comp "G2" false 16 8 #[mem "n" longTy 0, mem "a" (arrTy intTy (.fixed 2)) 8],
  comp "X" true 32 8 #[mem "w" (compTy 5) 0, mem "big" (arrTy intTy (.fixed 8)) 0],
  comp "Leading" false 8 4 #[{ name := none, type := uintTy, offset := 0, bitField := some { bfB0 with width := 0 } },
    mem "x" intTy 0, mem "y" intTy 4],
  comp "LeadBf" false 8 4 #[{ name := some "a", type := uintTy, offset := 0, bitField := some bfB0 }, mem "x" intTy 4],
  comp "K" false 24 8 #[mem "n" longTy 0, mem "w" (compTy 5) 8],
  comp "SA" false 8 4 #[mem "a" (arrTy intTy (.fixed 2)) 0],
  comp "AH" false 8 4 #[mem "hs" (arrTy (compTy 0) (.fixed 2)) 0],
  comp "GV" false 16 8 #[mem "n" longTy 0, mem "a" (arrTy vintTy (.fixed 1)) 8]]

/-- Unit 1's tables: unit 0's, and at 22 a `union B` with its members in
the other order (`union B { unsigned b:3; int i; }`, compatible with
unit 0's 12, C17 6.2.7p1). -/
def comps1 : Array Composite :=
  comps.push (comp "B" true 4 4 #[{ name := some "b", type := uintTy, offset := 0, bitField := some bfB0 },
    mem "i" intTy 0])

/-- The context: unit 0 acting, a block of `n` bytes, level `lvl`,
dimension vector `ds`. -/
def ctx (n : Nat) (lvl : Fin 4 := 0) (ds : List (Option Nat) := []) : PCtx :=
  { target := Target.x86_64_linux, unit := 0, comps := fun _ => comps, enums := fun _ => #[],
    compat := fun u t u' t' => u == u' && tyCompat t t',
    stepMap := fun u c u' c' i => if u == u' && c == c' then some i else none,
    blockSize := n, flexArrays := lvl, dims := ds }

def obj (c : Nat) : ObjType := ⟨Target.x86_64_linux, 0, comps, #[], compTy c⟩

/-! ### Roots -/

def r16 : Bound := ⟨0, 16⟩
/-- `s`'s root designation, in a 16-byte block. -/
def dS : Des := ⟨0, 16, 0, compTy 1, [], false, false, some r16, false, false⟩
def rS : PtrSub := PtrSub.root (ctx 16) (compTy 1)

#guard rS == ⟨some r16, some dS, none⟩
-- A variably modified root takes its snapshot type.
#guard (PtrSub.root (ctx 12 (ds := [some 3])) (arrTy intTy (.variable "n"))).des.map (·.ty) ==
  some (arrTy intTy (.fixed 3))

/-! ### Resolution: each kind of same-address chain -/

def sh : List SubobjectStep := [.member 1 0]
def shh : List SubobjectStep := [.member 1 0, .member 0 0]
def sy : List SubobjectStep := [.member 1 1]
def sa : List SubobjectStep := [.member 1 2]

-- `B` itself.
#guard dS.resolve (ctx 16) 0 (compTy 1) == some ⟨[], 0, compTy 1⟩
-- Upward, through initial members (6.7.2.1p15).
#guard { dS with path := shh }.resolve (ctx 16) 0 (compTy 1) == some ⟨[], 0, compTy 1⟩
#guard { dS with path := shh }.resolve (ctx 16) 0 (compTy 0) == some ⟨sh, 0, compTy 0⟩
-- Downward, to the initial member's initial member.
#guard dS.resolve (ctx 16) 0 intTy == some ⟨shh, 0, intTy⟩
-- Two matches (`u.i` and `u.g.h`): no result.
def dU : Des := ⟨0, 4, 0, compTy 2, [], false, false, some ⟨0, 4⟩, false, false⟩
#guard dU.resolve (ctx 4) 0 intTy == none
#guard dU.resolve (ctx 4) 0 uintTy == some ⟨[.member 2 1], 0, uintTy⟩
-- Upward from an element 0 to its array.
def dSae : Des := { dS with path := sa, elems := true }
#guard dSae.resolve (ctx 16) 8 (arrTy intTy (.fixed 2)) == some ⟨sa, 8, arrTy intTy (.fixed 2)⟩
#guard dSae.objAtOff? (ctx 16) 12 == some ⟨sa ++ [.element 1], 12, intTy⟩
-- One past the array designates nothing, so nothing resolves.
#guard dSae.resolve (ctx 16) 16 intTy == none
-- Siblings are never candidates.
#guard { dS with path := sy }.resolve (ctx 16) 4 (arrTy intTy (.fixed 2)) == none

/-! ### Member selection -/

def dSy : Des := { dS with path := sy }
def pY : PtrSub := ⟨some ⟨4, 8⟩, some dSy, none⟩
-- Through a bounded root: the member's bound.
#guard PtrSub.member (ctx 16) rS 0 (compTy 1) 1 == pY
-- Through a whole base: an unbounded fresh root (ruling Q-K).
#guard PtrSub.member (ctx 16) .whole 0 (compTy 1) 1 ==
  ⟨none, some ⟨0, 16, 0, compTy 1, sy, false, false, none, false, true⟩, none⟩
-- Through a widened base whose designation resolves: widened (ledger 188 G a).
#guard PtrSub.member (ctx 16) ⟨none, some dS, none⟩ 0 (compTy 1) 1 == ⟨none, some dSy, none⟩
-- Through a bounded base whose designation does not resolve: a fresh root
-- keeping the base's bound.
def rU16 : PtrSub := PtrSub.root (ctx 16) (compTy 2)
#guard PtrSub.member (ctx 16) rU16 0 (compTy 1) 1 ==
  ⟨some r16, some ⟨0, 16, 0, compTy 1, sy, false, false, some r16, false, true⟩, none⟩
-- A step that does not translate: a fresh root.
#guard PtrSub.member { ctx 16 with stepMap := fun _ _ _ _ _ => none } rS 0 (compTy 1) 1 ==
  ⟨some r16, some ⟨0, 16, 0, compTy 1, sy, false, false, some r16, false, true⟩, none⟩
-- A structure that does not fit in the base's bound, and one of size 0.
#guard PtrSub.member (ctx 16) ⟨some ⟨0, 4⟩, some dU, none⟩ 0 (compTy 1) 1 == .whole
#guard PtrSub.member (ctx 16) rS 0 (compTy 8) 0 == .whole
-- `chr` is reset.
#guard PtrSub.member (ctx 16) ⟨some r16, some { dS with chr := true }, none⟩ 0 (compTy 1) 1 == pY

/-! ### Array decay -/

def dSa : Des := { dS with path := sa }
def pSa : PtrSub := ⟨some ⟨8, 16⟩, some dSa, none⟩
#guard PtrSub.member (ctx 16) rS 0 (compTy 1) 2 == pSa
-- (a) the resolved array, in elements mode, bounded by its extent.
#guard PtrSub.decay (ctx 16) pSa 8 (arrTy intTy (.fixed 2)) == ⟨some ⟨8, 16⟩, some dSae, none⟩
-- (a) an outer-length match.
#guard PtrSub.decay (ctx 16) pSa 8 (arrTy intTy (.fixed 3)) == ⟨some ⟨8, 16⟩, some dSae, none⟩
-- (a) through a widened base: widened.
#guard PtrSub.decay (ctx 16) ⟨none, some dSa, none⟩ 8 (arrTy intTy (.fixed 2)) == ⟨none, some dSae, none⟩
-- (a) an empty flexible array member: sticky, with no bound; then (a′).
def rF : PtrSub := PtrSub.root (ctx 8) (compTy 3)
def dFa : Des := ⟨0, 8, 0, compTy 3, [.member 3 1], false, false, some ⟨0, 8⟩, false, false⟩
#guard PtrSub.member (ctx 8) rF 0 (compTy 3) 1 == ⟨some ⟨8, 8⟩, some dFa, none⟩
def pFae : PtrSub := ⟨none, some { dFa with elems := true }, none⟩
#guard PtrSub.decay (ctx 8) ⟨some ⟨8, 8⟩, some dFa, none⟩ 8 (arrTy intTy .incomplete) == pFae
#guard ({ dFa with elems := true } : Des).sticky (ctx 8)
#guard PtrSub.decay (ctx 8) pFae 8 (arrTy intTy (.fixed 2)) == pFae
#guard PtrSub.member (ctx 8) pFae 8 (compTy 0) 0 == pFae
-- In a 16-byte block the member has two elements and is not sticky.
#guard PtrSub.decay (ctx 16) ⟨some ⟨8, 16⟩, some { dFa with lim := 16 }, none⟩ 8 (arrTy intTy .incomplete) ==
  ⟨some ⟨8, 16⟩, some { dFa with lim := 16, elems := true }, none⟩
-- (b) a bounded base with no array there: a fresh view, the base's bound.
#guard PtrSub.decay (ctx 16) ⟨some r16, none, none⟩ 0 (arrTy intTy (.fixed 2)) ==
  ⟨some r16, some ⟨0, 8, 0, arrTy intTy (.fixed 2), [], true, false, some r16, false, true⟩, none⟩
#guard PtrSub.decay (ctx 16) ⟨some ⟨0, 10⟩, none, none⟩ 4 (arrTy intTy .incomplete) ==
  ⟨some ⟨0, 10⟩, some ⟨4, 10, 0, arrTy intTy (.fixed 1), [], true, false, some ⟨0, 10⟩, false, true⟩, none⟩
-- (b) the array does not fit, or the pointer is at the bound's end: whole.
#guard PtrSub.decay (ctx 16) ⟨some ⟨0, 4⟩, none, none⟩ 0 (arrTy intTy (.fixed 2)) == .whole
#guard PtrSub.decay (ctx 16) ⟨some ⟨0, 4⟩, none, none⟩ 4 (arrTy intTy (.fixed 1)) == .whole
-- (b) an extent that cannot be computed: the input, without evidence.
#guard PtrSub.decay (ctx 16) ⟨some r16, none, none⟩ 0 (arrTy intTy (.variable "n")) == ⟨some r16, none, none⟩
#guard PtrSub.decay (ctx 16 (ds := [some 2])) ⟨some r16, none, none⟩ 0 (arrTy intTy (.variable "n")) ==
  ⟨some r16, some ⟨0, 8, 0, arrTy intTy (.fixed 2), [], true, false, some r16, false, true⟩, none⟩
-- (c) a widened base with a designation: an unbounded fresh view to the block's end.
#guard PtrSub.decay (ctx 16) ⟨none, some { dU with lim := 16 }, none⟩ 0 (arrTy intTy (.fixed 2)) ==
  ⟨none, some ⟨0, 16, 0, arrTy intTy (.fixed 2), [], true, false, none, false, true⟩, none⟩
-- (c) a whole base: whole.
#guard PtrSub.decay (ctx 16) .whole 0 (arrTy intTy (.fixed 2)) == .whole
-- An array of zero-size elements: whole.
#guard PtrSub.decay (ctx 16) pSa 8 (arrTy (arrTy intTy (.fixed 0)) (.fixed 2)) == .whole

/-! ### The bit-field designator and complex parts -/

def dQ : Des := ⟨0, 8, 0, compTy 7, [], false, false, some ⟨0, 8⟩, false, false⟩
#guard PtrSub.bfDes (ctx 8) (PtrSub.root (ctx 8) (compTy 7)) 0 (compTy 7) 1 == some { dQ with path := [.member 7 1] }
#guard PtrSub.bfDes (ctx 8) .whole 0 (compTy 7) 1 ==
  some ⟨0, 8, 0, compTy 7, [.member 7 1], false, false, none, false, true⟩

def dZ : Des := { dS with ty := compTy 6 }
def pZr : PtrSub := ⟨some r16, some { dZ with path := [.member 6 0], part := true }, none⟩
-- Resolved downward to the complex member, with `part`.
#guard PtrSub.complexPart (ctx 16) (PtrSub.root (ctx 16) (compTy 6)) 0 cplxTy == pZr
-- Unresolved: a fresh root over the complex object.
#guard PtrSub.complexPart (ctx 16) ⟨some r16, none, none⟩ 0 cplxTy ==
  ⟨some r16, some ⟨0, 16, 0, cplxTy, [], false, false, some r16, true, true⟩, none⟩

/-! ### Conversions -/

-- Function pointers come first (6.3.2.3p8); GNU object to function pointer.
#guard PtrSub.conv (ctx 16) pY 4 fnTy fnTy [] == pY
#guard PtrSub.conv (ctx 16) pY 4 intTy fnTy [] == ⟨none, some dSy, none⟩
-- Case 1: to a character type (R1).
#guard PtrSub.conv (ctx 16) pY 4 intTy ucharTy [] == ⟨none, some { dSy with chr := true }, none⟩
-- Case 2: qualifiers only.
#guard PtrSub.conv (ctx 16) pY 4 intTy cintTy [] == pY
-- Case 2 for a variably modified pointee, by the evaluated lengths.
#guard PtrSub.conv (ctx 16 (ds := [some 2])) pSa 8 (arrTy intTy (.fixed 2)) (arrTy intTy (.variable "n")) [] == pSa
#guard PtrSub.conv (ctx 16 (ds := [some 3])) pSa 8 (arrTy intTy (.fixed 2)) (arrTy intTy (.variable "n")) [] ==
  ⟨none, some dSa, none⟩
-- Case 3: to `void`, recording identity evidence.
def evY : Ev := ⟨intTy, [], ⟨4, 8⟩, some dSy⟩
def vY : PtrSub := ⟨none, some dSy, some evY⟩
#guard PtrSub.conv (ctx 16) pY 4 intTy voidTy [] == vY
-- Case 3 keeps evidence between `void` pointer types, and records none
-- from a character pointer or a disagreeing type.
#guard PtrSub.conv (ctx 16) vY 4 voidTy (.mk .void { const := true } none) [] == vY
#guard PtrSub.conv (ctx 16) pY 4 ucharTy voidTy [] == ⟨none, some dSy, none⟩
#guard PtrSub.conv (ctx 16) pY 4 uintTy voidTy [] == ⟨none, some dSy, none⟩
-- Case 4: an exact round trip restores the bound (N5).
#guard PtrSub.conv (ctx 16) vY 4 voidTy intTy [] == pY
-- Case 4: to a type that does not match the evidence, widened.
#guard PtrSub.conv (ctx 16) vY 4 voidTy uintTy [] == ⟨none, some dSy, none⟩
-- Case 4: upward along 6.7.2.1p15 from a bounded pointer, rebased and bounded.
def dSh : Des := { dS with path := sh }
def pH : PtrSub := ⟨some ⟨0, 4⟩, some dSh, none⟩
#guard PtrSub.member (ctx 16) rS 0 (compTy 1) 0 == pH
#guard PtrSub.conv (ctx 16) pH 0 (compTy 0) (compTy 1) [] == rS
-- Case 4: upward from a widened pointer, rebased, widened.
#guard PtrSub.conv (ctx 16) ⟨none, some dSh, none⟩ 0 (compTy 0) (compTy 1) [] == ⟨none, some dS, none⟩
-- Case 4: upward through an element 0, rebased to the array, widened.
#guard PtrSub.conv (ctx 16) ⟨some ⟨8, 16⟩, some dSae, none⟩ 8 intTy (arrTy intTy (.fixed 2)) [] ==
  ⟨none, some dSa, none⟩
-- Case 4: a downward match, widened with the designation kept (Q1).
#guard PtrSub.conv (ctx 16) rS 0 (compTy 1) intTy [] == ⟨none, some dS, none⟩
-- Case 4 on a sticky designation: kept, widened; `part` cleared otherwise.
#guard PtrSub.conv (ctx 8) pFae 8 intTy longTy [] == pFae
#guard PtrSub.conv (ctx 16) pZr 0 dblTy longTy [] == ⟨none, some { dZ with path := [.member 6 0] }, none⟩

/-! ### Reloads -/

-- The same type: kept, bound included.
#guard PtrSub.reload (ctx 16) pY 4 intTy == pY
#guard PtrSub.reload (ctx 16) pY 4 cintTy == pY
-- The one-past position of the array, at its element type: kept.
#guard PtrSub.reload (ctx 16) ⟨some ⟨8, 16⟩, some dSae, none⟩ 16 intTy == ⟨some ⟨8, 16⟩, some dSae, none⟩
-- Another type: widened, the designation rebased as case 4 rebases it.
#guard PtrSub.reload (ctx 16) pH 0 (compTy 1) == ⟨none, some dS, none⟩
-- A character type: widened, `chr` set.
#guard PtrSub.reload (ctx 16) pY 4 ucharTy == ⟨none, some { dSy with chr := true }, none⟩
-- A part pointer at its part's type keeps `part`; at another type loses it.
#guard PtrSub.reload (ctx 16) pZr 8 dblTy == pZr
#guard PtrSub.reload (ctx 16) pZr 0 longTy == ⟨none, some { dZ with path := [.member 6 0] }, none⟩
-- No designation, and evidence never survives a reload.
#guard PtrSub.reload (ctx 16) .whole 0 intTy == .whole
#guard PtrSub.reload (ctx 16) vY 4 voidTy == ⟨none, some dSy, none⟩

/-! ### Flexible-like trailing arrays (section 3.8) -/

-- `G`'s trailing `int a[1]` is flexible-like at levels 0 and 1 only.
#guard (FlexPolicy.ofLevel 0 (obj 4)).flex [.member 4 1]
#guard (FlexPolicy.ofLevel 1 (obj 4)).flex [.member 4 1]
#guard !(FlexPolicy.ofLevel 2 (obj 4)).flex [.member 4 1]
#guard !(FlexPolicy.ofLevel 3 (obj 4)).flex [.member 4 1]
-- A flexible array member is flexible-like at every level; a non-final
-- member, a non-array and a path through an element are not.
#guard (FlexPolicy.ofLevel 3 (obj 3)).flex [.member 3 1]
#guard !(FlexPolicy.ofLevel 0 (obj 9)).flex [.member 9 0]
#guard (FlexPolicy.ofLevel 0 (obj 9)).flex [.member 9 1]
#guard !(FlexPolicy.ofLevel 0 (obj 3)).flex [.member 3 0]
#guard !(FlexPolicy.ofLevel 0 ⟨Target.x86_64_linux, 0, comps, #[], arrTy (compTy 9) (.fixed 2)⟩).flex
  [.element 0, .member 9 1]
-- Through a union member: flexible-like, with the union's end as its endpoint.
#guard (FlexPolicy.ofLevel 3 (obj 5)).flex [.member 5 0, .member 3 1]
#guard flexEndAt (obj 5) 32 [.member 5 0, .member 3 1] = 16
#guard flexEndAt (obj 4) 32 [.member 4 1] = 32
-- So in a `union W` root, `f.a` has two elements, at level 3.
def dWfa : Des := ⟨0, 16, 0, compTy 5, [.member 5 0, .member 3 1], false, false, some r16, false, false⟩
#guard dWfa.elemsOf (ctx 16 3) ⟨[.member 5 0, .member 3 1], 8, arrTy intTy .incomplete⟩ == some (4, 2)
#guard dWfa.boundAt (ctx 16 3) dWfa.path == some ⟨8, 16⟩
-- A trailing `[1]` at level 0 ranges to the root's end; at level 3 it has its one element.
def dGa : Des := ⟨0, 24, 0, compTy 4, [.member 4 1], false, false, some ⟨0, 24⟩, false, false⟩
#guard dGa.boundAt (ctx 24 0) dGa.path == some ⟨8, 24⟩
#guard dGa.boundAt (ctx 24 3) dGa.path == some ⟨8, 12⟩
#guard ({ dGa with elems := true } : Des).objAtOff? (ctx 24 0) 16 == some ⟨[.member 4 1, .element 2], 16, intTy⟩
#guard ({ dGa with elems := true } : Des).objAtOff? (ctx 24 3) 16 == none

/-- `Sub.trailElem`: under `G`'s level-0 policy, in 24 bytes, `a[3]` of
the trailing `int a[1]` is a subobject; under the empty policy it is not
reached this way (`Sub.elem` needs `3 < 1`). -/
example : Sub (.ofLevel 0 ⟨Target.x86_64_linux, 0, comps, #[], compTy 4⟩) ⟨Target.x86_64_linux, 0, comps, #[], compTy 4⟩
    24 ([.member 4 1] ++ [.element 3]) (8 + 3 * 4) intTy (intTy.quals.union ({} : Quals)) := by
  have h : Sub (.ofLevel 0 ⟨Target.x86_64_linux, 0, comps, #[], compTy 4⟩) ⟨Target.x86_64_linux, 0, comps, #[], compTy 4⟩
      24 ([] ++ [.member 4 1]) (0 + 8) (arrTy intTy (.fixed 1)) ((arrTy intTy (.fixed 1)).quals.union {}) :=
    Sub.member (d := comps[4]!) (mb := mem "a" (arrTy intTy (.fixed 1)) 8) Sub.self rfl rfl rfl
  exact Sub.trailElem h (by decide) rfl (by decide) (by decide)

/-! ### Round-1 review fixtures

Each fix is checked by assertions, `example`s the kernel decides and
`#guard`s alike (the function-return cases, for one, by `#guard`s), and
the zero-stride `trailElem` fix by the theorem `trailElem_zero_stride`,
proved by cases. -/

/-! #### The type walks see through atomic types and function returns (P2-1) -/

/-- `int (*)[n]`, `_Atomic(int (*)[n])` and the function type of the
block-scope `typedef int (*Fn(void))[n];` (a function declared with that
type would have linkage, which C17 6.7.6.2p2 forbids). -/
def vlaP : QualType := .mk (.pointer (arrTy intTy (.variable "n"))) {} none
def atomVla : QualType := .mk (.atomic vlaP.ty 8 8) {} none
def fnVla : QualType := .mk (.function (.mk vlaP [] false true)) {} none
def atomP2 : QualType := .mk (.atomic (.pointer (arrTy intTy (.fixed 2))) 8 8) {} none

#guard lensOf [some 2] atomVla == [some 2]
example : lensOf [some 2] atomVla ≠ lensOf [some 3] atomVla := by decide
example : (ctx 16 (ds := [some 2])).snap atomVla = atomP2 := by decide
#guard lensOf [some 2] fnVla == [some 2]
#guard (ctx 16 (ds := [some 2])).snap fnVla == .mk (.function (.mk (.mk (.pointer (arrTy intTy (.fixed 2))) {} none) [] false true)) {} none
-- So two roots of an atomic pointer slot of different evaluated shapes differ.
#guard PtrSub.root (ctx 8 (ds := [some 2])) atomVla != PtrSub.root (ctx 8 (ds := [some 3])) atomVla

/-! #### A fresh view's elements stop at its span (P2-2) -/

def dU16 : Des := { dU with lim := 16 }
-- Case (c) at 12 in a 16-byte block: `int[2]` kept, one element inside.
def pc12 : PtrSub := PtrSub.decay (ctx 16) ⟨none, some dU16, none⟩ 12 (arrTy intTy (.fixed 2))
#guard pc12 == ⟨none, some ⟨12, 16, 0, arrTy intTy (.fixed 2), [], true, false, none, false, true⟩, none⟩
#guard pc12.des.bind (·.objAtOff? (ctx 16) 12) == some ⟨[.element 0], 12, intTy⟩
example : pc12.des.bind (·.objAtOff? (ctx 16) 16) = none := by decide
#guard pc12.des.bind (·.objAt? (ctx 16) [.element 1]) == none
-- At the block's end itself: formed, and no element designated.
def pc16 : PtrSub := PtrSub.decay (ctx 16) ⟨none, some dU16, none⟩ 16 (arrTy intTy (.fixed 2))
example : pc16.des.bind (·.objAtOff? (ctx 16) 16) = none := by decide
#guard pc16.des.bind (fun d => d.elemsOf (ctx 16) ⟨[], 16, d.ty⟩) == some (4, 0)
-- A non-fresh view keeps its declared count: `s.a` has its two elements.
#guard dSae.elemsOf (ctx 16) ⟨sa, 8, arrTy intTy (.fixed 2)⟩ == some (4, 2)

/-! #### An incomplete member off the policy stops at its structure (P2-3) -/

-- `struct V`'s `w.f.a`, under a non-final `w`, is on no level's policy;
-- its elements end with `f`, at byte 8, not in the following `b`.
def pVfa : List SubobjectStep := [.member 10 0, .member 5 0, .member 3 1]
def dVfa : Des := ⟨0, 32, 0, compTy 10, pVfa, false, false, some ⟨0, 32⟩, false, false⟩
#guard !(FlexPolicy.ofLevel 0 (obj 10)).flex pVfa
example : dVfa.elemsOf (ctx 32 3) ⟨pVfa, 8, arrTy intTy .incomplete⟩ = some (4, 0) := by decide
#guard dVfa.objAt? (ctx 32 3) (pVfa ++ [.element 0]) == none
#guard dVfa.boundAt (ctx 32 3) pVfa == some ⟨8, 8⟩
#guard ({ dVfa with elems := true } : Des).objAtOff? (ctx 32 3) 8 == none
-- The incomplete root keeps the whole elements below its limit.
def dRootInc : Des := ⟨0, 12, 0, arrTy intTy .incomplete, [], true, false, some ⟨0, 12⟩, false, false⟩
#guard dRootInc.elemsOf (ctx 12) ⟨[], 0, arrTy intTy .incomplete⟩ == some (4, 3)

/-! #### No row is inferred in a zero-stride array (P2-4) -/

-- `int a[2][0]`: both rows are at offset 0, so neither is the one.
def a20 : QualType := arrTy (arrTy intTy (.fixed 0)) (.fixed 2)
def rA20 : PtrSub := PtrSub.root (ctx 0) a20
example : rA20.des.bind (·.resolve (ctx 0) 0 (arrTy intTy (.fixed 0))) = none := by decide
-- An explicit path still names a row.
#guard rA20.des.bind (·.objAt? (ctx 0) [.element 1]) == some ⟨[.element 1], 0, arrTy intTy (.fixed 0)⟩
-- A positive stride still resolves downward: `s.a` to its element 0.
#guard dSa.resolve (ctx 16) 8 intTy == some ⟨sa ++ [.element 0], 8, intTy⟩

/-! #### Fresh decay keeps an incomplete array's qualifiers (P2-6) -/

def ciArr : QualType := .mk (.array intTy .incomplete) { const := true } none
def ci (k : Nat) : QualType := .mk (.array intTy (.fixed k)) { const := true } none
-- (b)
example : PtrSub.decay (ctx 16) ⟨some ⟨0, 10⟩, none, none⟩ 4 ciArr =
  ⟨some ⟨0, 10⟩, some ⟨4, 10, 0, ci 1, [], true, false, some ⟨0, 10⟩, false, true⟩, none⟩ := by decide
-- (c)
#guard PtrSub.decay (ctx 16) ⟨none, some dU16, none⟩ 4 ciArr ==
  ⟨none, some ⟨4, 16, 0, ci 3, [], true, false, none, false, true⟩, none⟩

/-! #### Complex parts: the fit, and `chr` (P2-7, P2-8) -/

-- A bound `[0, 16)` over the first of two complex objects: at 16 the
-- second does not fit in it, so whole; at 0 a fresh part.
example : PtrSub.complexPart (ctx 32) ⟨some r16, none, none⟩ 16 cplxTy = .whole := by decide
#guard PtrSub.complexPart (ctx 32) ⟨some r16, none, none⟩ 0 cplxTy ==
  ⟨some r16, some ⟨0, 16, 0, cplxTy, [], false, false, some r16, true, true⟩, none⟩
-- An unbounded base fits it in the block.
#guard PtrSub.complexPart (ctx 24) ⟨none, some { dU with lim := 24 }, none⟩ 16 cplxTy == .whole
-- The fresh branch keeps the base's `chr` (a character view of `u`,
-- converted to a complex pointer: `z` is no candidate).
example : PtrSub.complexPart (ctx 16) ⟨some r16, some { dU16 with chr := true }, none⟩ 0 cplxTy =
  ⟨some r16, some ⟨0, 16, 0, cplxTy, [], false, true, some r16, true, true⟩, none⟩ := by decide
#guard PtrSub.complexPart (ctx 16) ⟨some r16, some dU16, none⟩ 0 cplxTy ==
  ⟨some r16, some ⟨0, 16, 0, cplxTy, [], false, false, some r16, true, true⟩, none⟩
-- The resolved branch keeps it too.
#guard PtrSub.complexPart (ctx 16) ⟨some r16, some { dZ with chr := true }, none⟩ 0 cplxTy ==
  ⟨some r16, some { dZ with path := [.member 6 0], part := true, chr := true }, none⟩

/-! #### A part has no ancestors (P2-9) -/

-- `(union Z *)&__real__ u.z`: no rebase to `u`; widened, the part's
-- complex object kept, `part` cleared.
example : PtrSub.conv (ctx 16) pZr 0 dblTy (compTy 6) [] =
  ⟨none, some { dZ with path := [.member 6 0] }, none⟩ := by decide
#guard ({ dZ with path := [.member 6 0], part := true } : Des).ancestorsOf (ctx 16) ⟨[.member 6 0], 0, dblTy⟩ == []
-- The complex object itself still has its union as an ancestor.
#guard PtrSub.conv (ctx 16) ⟨some r16, some { dZ with path := [.member 6 0] }, none⟩ 0 cplxTy (compTy 6) [] ==
  ⟨some r16, some dZ, none⟩

/-! #### An object-mode reload ends a flexible-like array at its elements (P2-10) -/

-- `struct G` at level 0 in 16 bytes: `a`'s elements are `[8, 16)`.
def dG16 : Des := ⟨0, 16, 0, compTy 4, [.member 4 1], false, false, some r16, false, false⟩
def pG16 : PtrSub := ⟨some ⟨8, 16⟩, some dG16, none⟩
example : PtrSub.reload (ctx 16 0) pG16 16 (arrTy intTy (.fixed 1)) = pG16 := by decide
example : PtrSub.reload (ctx 16 0) pG16 12 (arrTy intTy (.fixed 1)) = ⟨none, some dG16, none⟩ := by decide
-- At level 3 it is `int[1]`, ending at 12.
#guard PtrSub.reload (ctx 16 3) pG16 12 (arrTy intTy (.fixed 1)) == pG16
#guard PtrSub.reload (ctx 16 3) pG16 16 (arrTy intTy (.fixed 1)) == ⟨none, some dG16, none⟩
-- An incomplete member ends at its witnessed elements: `F`'s `a` in 16 bytes.
def dF16 : Des := { dFa with lim := 16 }
#guard PtrSub.reload (ctx 16) ⟨some ⟨8, 16⟩, some dF16, none⟩ 16 (arrTy intTy .incomplete) ==
  ⟨some ⟨8, 16⟩, some dF16, none⟩

/-! #### Zero-size trailing elements have no `trailElem` witness (P2-5) -/

def OY : ObjType := obj 11

theorem sub_nil_any {fx : FlexPolicy} {O : ObjType} {n o t q} (h : Sub fx O n [] o t q) : o = 0 ∧ t = O.type := by
  generalize hp : ([] : List SubobjectStep) = p at h
  cases h with
  | self => exact ⟨rfl, rfl⟩
  | member => simp at hp
  | elem => simp at hp
  | famElem => simp at hp
  | famElemIn => simp at hp
  | trailElem => simp at hp

theorem sub_member1_any {fx : FlexPolicy} {O : ObjType} {n c i o t q} (h : Sub fx O n [.member c i] o t q) :
    ∃ d mb, O.comps[c]? = some d ∧ d.members[i]? = some mb ∧ t = mb.type := by
  generalize hp : [SubobjectStep.member c i] = p at h
  cases h with
  | self => cases hp
  | member _ hd hm =>
    obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.mp hp.symm |>.resolve_right (by simp)
    cases h; exact ⟨_, _, hd, hm, rfl⟩
  | elem => have := congrArg List.getLast? hp; simp at this
  | famElem => have := congrArg List.getLast? hp; simp at this
  | famElemIn => have := congrArg List.getLast? hp; simp at this
  | trailElem => have := congrArg List.getLast? hp; simp at this

/-- `Sub.trailElem` asks for elements of positive size: at level 0 the
trailing GNU `int a[2][0]` of `struct Y` is on the policy, and its rows
have size 0, so no `a[999]` is a subobject (only `Sub.elem`'s declared
`a[0]` and `a[1]`). The positive-stride control is the `struct G`
example above (`a[3]` of a trailing `int a[1]`). -/
theorem trailElem_zero_stride {o t q} : ¬ Sub (.ofLevel 0 OY) OY 24 [.member 11 1, .element 999] o t q := by
  intro h
  generalize hp : [SubobjectStep.member 11 1, .element 999] = p at h
  -- The array the last step is taken in is `a`, of type `int[2][0]`.
  have arr : ∀ {p' : List SubobjectStep} {i o' t' q'}, p' ++ [.element i] = [.member 11 1, .element 999] →
      Sub (.ofLevel 0 OY) OY 24 p' o' t' q' → p' = [.member 11 1] ∧ i = 999 ∧ t' = a20 := by
    intro p' i o' t' q' he hs
    have h1 := congrArg List.dropLast he
    have h2 := congrArg List.getLast? he
    simp at h1 h2
    subst h1
    obtain ⟨d, mb, hd, hm, rfl⟩ := sub_member1_any hs
    simp [OY, obj, comps] at hd; subst hd
    simp [comp] at hm; subst hm
    exact ⟨rfl, h2, rfl⟩
  cases h with
  | self => cases hp
  | member => have := congrArg List.getLast? hp; simp at this
  | elem hs hik =>
    obtain ⟨-, rfl, ht⟩ := arr hp.symm hs
    simp [a20, arrTy] at ht; omega
  | famElem hs => obtain ⟨-, -, ht⟩ := arr hp.symm hs; simp [a20, arrTy] at ht
  | famElemIn _ _ _ hs => obtain ⟨-, -, ht⟩ := arr hp.symm hs; simp [a20, arrTy] at ht
  | trailElem hs _ hsz hpos =>
    obtain ⟨-, -, ht⟩ := arr hp.symm hs
    simp [a20, arrTy] at ht
    obtain ⟨⟨rfl, -⟩, -⟩ := ht
    have h0 : OY.size (QualType.mk (CType.array intTy (.fixed 0)) {} none).ty = some 0 := by decide
    rw [h0] at hsz
    cases hsz; omega

/-! #### Member translation into another unit's order (P3-2) -/

/-- Unit 1's `union B`, 22, read as unit 0's, 12. -/
def ren1 (u : Nat) (t : CType) : CType := if u = 1 ∧ t = .composite 22 then .composite 12 else t

/-- Unit 0 acting on designations of unit 1, whose `union B` (22) lists
`b` first: the step map swaps the member indices between unit 0's 12
and unit 1's 22. -/
def ctx2 (n : Nat) : PCtx :=
  { ctx n with comps := fun u => if u = 1 then comps1 else comps,
               compat := fun u t u' t' => tyCompat (ren1 u t) (ren1 u' t'),
               stepMap := fun u c u' c' i =>
                 if u ≠ u' ∧ ((c = 12 ∧ c' = 22) ∨ (c = 22 ∧ c' = 12)) then some (1 - i)
                 else if c = c' then some i else none }

def dB1 : Des := ⟨0, 4, 1, compTy 22, [], false, false, some ⟨0, 4⟩, false, false⟩
-- Unit 0's `i` (12, index 0) is unit 1's (22, index 1); its `b` (1) is unit 1's 0.
#guard (PtrSub.member (ctx2 4) ⟨some ⟨0, 4⟩, some dB1, none⟩ 0 (compTy 12) 0).des.map (·.path) ==
  some [.member 22 1]
#guard (PtrSub.bfDes (ctx2 4) ⟨some ⟨0, 4⟩, some dB1, none⟩ 0 (compTy 12) 1).map (·.path) ==
  some [.member 22 0]
-- Through an elements-mode parent, `union B a[2]` of unit 1: `a[1].i`.
def dBa1 : Des := ⟨0, 8, 1, arrTy (compTy 22) (.fixed 2), [], true, false, some ⟨0, 8⟩, false, false⟩
#guard (PtrSub.member (ctx2 8) ⟨some ⟨0, 8⟩, some dBa1, none⟩ 4 (compTy 12) 0).des.map (·.path) ==
  some [.element 1, .member 22 1]
#guard (PtrSub.bfDes (ctx2 8) ⟨some ⟨0, 8⟩, some dBa1, none⟩ 4 (compTy 12) 1).map (·.path) ==
  some [.element 1, .member 22 0]
#guard (PtrSub.member (ctx2 8) ⟨some ⟨0, 8⟩, some dBa1, none⟩ 4 (compTy 12) 0).bound == some ⟨4, 8⟩

/-! #### Decay branches (P3-3) -/

-- A bounded fresh designation resolving to an 8-byte array keeps its
-- 16-byte `top`, not the array's range.
def pFrSa : PtrSub := PtrSub.member (ctx 16) rU16 0 (compTy 1) 2
#guard pFrSa == ⟨some r16, some ⟨0, 16, 0, compTy 1, sa, false, false, some r16, false, true⟩, none⟩
#guard PtrSub.decay (ctx 16) pFrSa 8 (arrTy intTy (.fixed 2)) ==
  ⟨some r16, some ⟨0, 16, 0, compTy 1, sa, true, false, some r16, false, true⟩, none⟩
-- (c) with an extent that cannot be computed: the input, evidence cleared.
#guard PtrSub.decay (ctx 16) ⟨none, some dU16, some evY⟩ 0 (arrTy intTy (.variable "n")) ==
  ⟨none, some dU16, none⟩
-- A bounded row of `int m[2][2]`: the row's extent, not the matrix's.
def m22 : QualType := arrTy (arrTy intTy (.fixed 2)) (.fixed 2)
def dM : Des := ⟨0, 16, 0, m22, [], true, false, some r16, false, false⟩
#guard PtrSub.decay (ctx 16) (PtrSub.root (ctx 16) m22) 0 m22 == ⟨some r16, some dM, none⟩
#guard PtrSub.decay (ctx 16) ⟨some r16, some dM, none⟩ 0 (arrTy intTy (.fixed 2)) ==
  ⟨some ⟨0, 8⟩, some { dM with path := [.element 0] }, none⟩
#guard PtrSub.decay (ctx 16) ⟨some r16, some dM, none⟩ 8 (arrTy intTy (.fixed 2)) ==
  ⟨some ⟨8, 16⟩, some { dM with path := [.element 1] }, none⟩

/-! #### Identity evidence over array types (P3-4) -/

-- A round trip through `void *` with evaluated lengths: `int (*)[n]`,
-- `n == 2`, restores the bound only for the same evaluated length.
def evSa : Ev := ⟨arrTy intTy (.variable "n"), [some 2], ⟨8, 16⟩, some dSa⟩
#guard PtrSub.conv (ctx 16) pSa 8 (arrTy intTy (.variable "n")) voidTy [some 2] == ⟨none, some dSa, some evSa⟩
#guard PtrSub.conv (ctx 16 (ds := [some 2])) ⟨none, some dSa, some evSa⟩ 8 voidTy (arrTy intTy (.variable "n")) [] == pSa
#guard PtrSub.conv (ctx 16 (ds := [some 3])) ⟨none, some dSa, some evSa⟩ 8 voidTy (arrTy intTy (.variable "n")) [] ==
  ⟨none, some dSa, none⟩
-- The same extent in another shape does not match: `long[1]` against `int[2]`.
def evSa2 : Ev := ⟨arrTy intTy (.fixed 2), [], ⟨8, 16⟩, some dSa⟩
#guard PtrSub.conv (ctx 16) ⟨none, some dSa, some evSa2⟩ 8 voidTy (arrTy longTy (.fixed 1)) [] == ⟨none, some dSa, none⟩
#guard PtrSub.conv (ctx 16) ⟨none, some dSa, some evSa2⟩ 8 voidTy (arrTy intTy (.fixed 2)) [] == pSa
-- Asymmetric: evidence `int[4]` admits `int (*)[]`; evidence `int[]` does not admit `int (*)[4]`.
def dWraw : Des := ⟨0, 16, 0, compTy 5, [.member 5 1], false, false, some r16, false, false⟩
def pWraw : PtrSub := ⟨some r16, some dWraw, none⟩
#guard PtrSub.member (ctx 16) (PtrSub.root (ctx 16) (compTy 5)) 0 (compTy 5) 1 == pWraw
def ev4 : Ev := ⟨arrTy intTy (.fixed 4), [], r16, some dWraw⟩
def evI : Ev := ⟨arrTy intTy .incomplete, [], r16, some dWraw⟩
#guard PtrSub.conv (ctx 16) pWraw 0 (arrTy intTy (.fixed 4)) voidTy [] == ⟨none, some dWraw, some ev4⟩
#guard PtrSub.conv (ctx 16) pWraw 0 (arrTy intTy .incomplete) voidTy [] == ⟨none, some dWraw, some evI⟩
#guard PtrSub.conv (ctx 16) ⟨none, some dWraw, some ev4⟩ 0 voidTy (arrTy intTy .incomplete) [] == pWraw
#guard PtrSub.conv (ctx 16) ⟨none, some dWraw, some evI⟩ 0 voidTy (arrTy intTy (.fixed 4)) [] == ⟨none, some dWraw, none⟩
-- An incomplete member, `F`'s `a` with two elements in 16 bytes: `int[2]`
-- agrees with its witnessed count, `int[3]` does not.
def pF16 : PtrSub := ⟨some ⟨8, 16⟩, some dF16, none⟩
#guard PtrSub.conv (ctx 16) pF16 8 (arrTy intTy (.fixed 2)) voidTy [] ==
  ⟨none, some dF16, some ⟨arrTy intTy (.fixed 2), [], ⟨8, 16⟩, some dF16⟩⟩
#guard PtrSub.conv (ctx 16) pF16 8 (arrTy intTy (.fixed 3)) voidTy [] == ⟨none, some dF16, none⟩

/-! #### Reload endpoints (P3-5) -/

-- One past the complex object, bounded and widened, at its part's type.
#guard PtrSub.reload (ctx 16) pZr 16 dblTy == pZr
#guard PtrSub.reload (ctx 16) ⟨none, pZr.des, none⟩ 16 dblTy == ⟨none, pZr.des, none⟩
#guard PtrSub.reload (ctx 16) pZr 16 longTy == ⟨none, some { dZ with path := [.member 6 0] }, none⟩
-- One past an ordinary object, `s.y`, at its type; not at another position.
#guard PtrSub.reload (ctx 16) pY 8 intTy == pY
#guard PtrSub.reload (ctx 16) pY 12 intTy == ⟨none, some dSy, none⟩
-- A variably modified reload type, by its evaluated length.
#guard PtrSub.reload (ctx 16 (ds := [some 2])) pSa 8 (arrTy intTy (.variable "n")) == pSa
#guard PtrSub.reload (ctx 16 (ds := [some 3])) pSa 8 (arrTy intTy (.variable "n")) == ⟨none, some dSa, none⟩

/-! #### Flexible-like trailing arrays: levels, endpoints, clipping (P3-6) -/

-- `[0]` is flexible-like at levels 0 to 2, `[2]` at level 0 only.
#guard (FlexPolicy.ofLevel 0 (obj 13)).flex [.member 13 1]
#guard (FlexPolicy.ofLevel 1 (obj 13)).flex [.member 13 1]
#guard (FlexPolicy.ofLevel 2 (obj 13)).flex [.member 13 1]
#guard !(FlexPolicy.ofLevel 3 (obj 13)).flex [.member 13 1]
#guard (FlexPolicy.ofLevel 0 (obj 14)).flex [.member 14 1]
#guard !(FlexPolicy.ofLevel 1 (obj 14)).flex [.member 14 1]
#guard !(FlexPolicy.ofLevel 2 (obj 14)).flex [.member 14 1]
#guard !(FlexPolicy.ofLevel 3 (obj 14)).flex [.member 14 1]
-- Nested unions: the innermost, `W`, ends the array, not `X`.
def pXfa : List SubobjectStep := [.member 15 0, .member 5 0, .member 3 1]
#guard (FlexPolicy.ofLevel 3 (obj 15)).flex pXfa
#guard flexEndAt (obj 15) 32 pXfa = 16
def dXfa : Des := ⟨0, 32, 0, compTy 15, pXfa, false, false, some ⟨0, 32⟩, false, false⟩
#guard dXfa.elemsOf (ctx 32 3) ⟨pXfa, 8, arrTy intTy .incomplete⟩ == some (4, 2)
-- Clipped by a root limit below the union's end: a 12-byte `union W`.
#guard flexEndAt (obj 5) 12 [.member 5 0, .member 3 1] = 12
def dWfa12 : Des := { dWfa with lim := 12, top := some ⟨0, 12⟩ }
#guard dWfa12.elemsOf (ctx 12 3) ⟨[.member 5 0, .member 3 1], 8, arrTy intTy .incomplete⟩ == some (4, 1)
#guard dWfa12.boundAt (ctx 12 3) dWfa12.path == some ⟨8, 12⟩

/-- A `trailElem` element inherits the qualifiers: `a[3]` of a `const
struct G`'s trailing `int a[1]`, at level 0, is `const`. -/
example : Sub (.ofLevel 0 ⟨Target.x86_64_linux, 0, comps, #[], cGTy⟩) ⟨Target.x86_64_linux, 0, comps, #[], cGTy⟩
    24 ([.member 4 1] ++ [.element 3]) (8 + 3 * 4) intTy { const := true } := by
  have h : Sub (.ofLevel 0 ⟨Target.x86_64_linux, 0, comps, #[], cGTy⟩) ⟨Target.x86_64_linux, 0, comps, #[], cGTy⟩
      24 ([] ++ [.member 4 1]) (0 + 8) (arrTy intTy (.fixed 1)) ((arrTy intTy (.fixed 1)).quals.union { const := true }) :=
    Sub.member (d := comps[4]!) (mb := mem "a" (arrTy intTy (.fixed 1)) 8) Sub.self rfl rfl rfl
  exact Sub.trailElem h (by decide) rfl (by decide) (by decide)

/-! ### Round-2 review fixtures -/

/-! #### The initial member after a zero-width bit-field (P2-1, P2-2) -/

-- `struct Leading { unsigned :0; int x; int y; }`: `x` (index 1) is its
-- initial member, at offset 0.
def dL : Des := ⟨0, 8, 0, compTy 16, [], false, false, some ⟨0, 8⟩, false, false⟩
def pLx : PtrSub := ⟨some ⟨0, 4⟩, some { dL with path := [.member 16 1] }, none⟩
#guard PtrSub.member (ctx 8) (PtrSub.root (ctx 8) (compTy 16)) 0 (compTy 16) 1 == pLx
-- Upward: `(struct Leading *)&s.x` is rebased to `s`, bounded.
example : PtrSub.conv (ctx 8) pLx 0 intTy (compTy 16) [] = ⟨some ⟨0, 8⟩, some dL, none⟩ := by decide
-- Downward: the root at 0 as `int` is `s.x`.
example : dL.resolve (ctx 8) 0 intTy = some ⟨[.member 16 1], 0, intTy⟩ := by decide
-- A leading positive-width bit-field is the initial member, and no
-- object to resolve to: `x`, at 4, is not at the address.
def dLB : Des := ⟨0, 8, 0, compTy 17, [], false, false, some ⟨0, 8⟩, false, false⟩
#guard initIdx comps[17]! == some 0
#guard dLB.resolve (ctx 8) 0 uintTy == none
#guard dLB.resolve (ctx 8) 0 intTy == none

/-! #### Declared zero-size rows stay indexable on the policy (P2-3) -/

-- `struct Y`'s `a[1]`, explicitly, at level 0 (on the policy) as at 3.
def dY : Des := ⟨0, 8, 0, compTy 11, [], false, false, some ⟨0, 8⟩, false, false⟩
example : dY.objAt? (ctx 8 0) [.member 11 1, .element 1] = some ⟨[.member 11 1, .element 1], 8, arrTy intTy (.fixed 0)⟩ := by decide
#guard dY.objAt? (ctx 8 3) [.member 11 1, .element 1] == some ⟨[.member 11 1, .element 1], 8, arrTy intTy (.fixed 0)⟩
#guard dY.objAt? (ctx 8 0) [.member 11 1, .element 2] == none
-- No row is inferred from the address.
#guard ({ dY with path := [.member 11 1] } : Des).resolve (ctx 8 0) 8 (arrTy intTy (.fixed 0)) == none

/-! #### An empty incomplete member off the policy is not sticky (P2-4) -/

-- `struct V`'s `w.f.a`, empty, off the policy: bounded `[8, 8)`, not sticky.
example : PtrSub.decay (ctx 32 3) ⟨some ⟨8, 8⟩, some dVfa, none⟩ 8 (arrTy intTy .incomplete) =
    ⟨some ⟨8, 8⟩, some { dVfa with elems := true }, none⟩ := by decide
#guard !({ dVfa with elems := true } : Des).sticky (ctx 32 3)
-- On the policy, `F`'s empty `a` is sticky (above, `pFae`).
#guard ({ dFa with elems := true } : Des).sticky (ctx 8)

/-! #### A zero stride of the resolved array (P2-5) -/

-- `int a[2][0]` decayed through an `int[2][n]` view, `n` unevaluated.
example : PtrSub.decay (ctx 0) rA20 0 (arrTy (arrTy intTy (.variable "n")) (.fixed 2)) = .whole := by decide
#guard PtrSub.decay (ctx 0 (ds := [some 0])) rA20 0 (arrTy (arrTy intTy (.variable "n")) (.fixed 2)) == .whole
#guard PtrSub.decay (ctx 0) rA20 0 a20 == .whole

/-! #### A fresh view's object-mode endpoint is clipped at its span (P3) -/

-- `pc12`'s view, `int[2]` over `[12, 16)`, in object mode: one past is 16.
def dV12 : Des := ⟨12, 16, 0, arrTy intTy (.fixed 2), [], false, false, none, false, true⟩
#guard dV12.sameType (ctx 16) 16 (arrTy intTy (.fixed 2))
#guard !dV12.sameType (ctx 16) 20 (arrTy intTy (.fixed 2))

/-! #### Resolution through a chain of unions stops early (P3) -/

/-- `union C0 { int i; }` and, for `k` from 1 to 39, `union Ck { union
C(k-1) a, b; }`: 2^39 paths reach `C0.i` from `C39`, which the search
does not enumerate. -/
def chain : Array Composite :=
  (List.range 40).toArray.map fun k =>
    if k = 0 then comp "C0" true 4 4 #[mem "i" intTy 0]
    else comp "C" true 4 4 #[mem "a" (compTy (k - 1)) 0, mem "b" (compTy (k - 1)) 0]
def ctxC : PCtx := { ctx 4 with comps := fun _ => chain }
def dC : Des := ⟨0, 4, 0, compTy 39, [], false, false, some ⟨0, 4⟩, false, false⟩
-- Two matches found, the search stops: no result.
#guard dC.resolve ctxC 0 intTy == none
#guard dC.resolve ctxC 0 (compTy 0) == none
-- No type below matches: nothing entered.
#guard dC.resolve ctxC 0 longTy == none
#guard dC.resolve ctxC 0 (compTy 39) == some ⟨[], 0, compTy 39⟩
#guard ({ dC with ty := compTy 1 } : Des).resolve ctxC 0 (compTy 0) == none
#guard ({ dC with ty := compTy 0 } : Des).resolve ctxC 0 intTy == some ⟨[.member 0 0], 0, intTy⟩

/-! #### A zero-size structure's member (P3) -/

-- `struct E { int z[0]; } es[2]`: `es[1].z` through the zero-size element.
def dEs : Des := ⟨0, 0, 0, arrTy (compTy 8) (.fixed 2), [], true, false, some ⟨0, 0⟩, false, false⟩
#guard PtrSub.member (ctx 0) ⟨some ⟨0, 0⟩, some dEs, none⟩ 0 (compTy 8) 0 == .whole
#guard PtrSub.decay (ctx 0) (PtrSub.root (ctx 0) (arrTy (compTy 8) (.fixed 2))) 0 (arrTy (compTy 8) (.fixed 2)) == .whole

/-! #### Sticky precedence (P3) -/

-- A bounded fresh root over `F`, ending where `a` starts: the decay of
-- `a` is sticky, its `top` no longer the enforced bound.
def pFrF : PtrSub := PtrSub.member (ctx 8) ⟨some ⟨0, 8⟩, some { dU with lim := 8 }, none⟩ 0 (compTy 3) 1
def dFrF : Des := ⟨0, 8, 0, compTy 3, [.member 3 1], false, false, some ⟨0, 8⟩, false, true⟩
#guard pFrF == ⟨some ⟨0, 8⟩, some dFrF, none⟩
#guard PtrSub.decay (ctx 8) pFrF 8 (arrTy intTy .incomplete) == ⟨none, some { dFrF with elems := true }, none⟩
-- The bit-field designator keeps a sticky designation.
#guard PtrSub.bfDes (ctx 8) pFae 8 (compTy 7) 1 == pFae.des

/-! #### Conversion precedence (P3) -/

-- From the widened designation of an object-to-function cast:
def pFn : PtrSub := PtrSub.conv (ctx 16) pY 4 intTy fnTy []
#guard pFn == ⟨none, some dSy, none⟩
#guard PtrSub.conv (ctx 16) pFn 4 fnTy fnTy [] == pFn
#guard PtrSub.conv (ctx 16) pFn 4 fnTy ucharTy [] == ⟨none, some { dSy with chr := true }, none⟩
#guard PtrSub.conv (ctx 16) ⟨none, some dSy, some evY⟩ 4 fnTy voidTy [] == ⟨none, some dSy, none⟩
-- `vY` to a character pointer: `chr`, no bound, no evidence.
#guard PtrSub.conv (ctx 16) vY 4 voidTy ucharTy [] == ⟨none, some { dSy with chr := true }, none⟩

/-! #### Identity evidence at one past, and for a part (P3) -/

-- One past `s.a`, in object mode.
def pSa16 : PtrSub := PtrSub.conv (ctx 16) pSa 16 (arrTy intTy (.fixed 2)) voidTy []
#guard pSa16 == ⟨none, some dSa, some ⟨arrTy intTy (.fixed 2), [], ⟨8, 16⟩, some dSa⟩⟩
#guard PtrSub.conv (ctx 16) pSa16 16 voidTy (arrTy intTy (.fixed 2)) [] == pSa
-- One past its elements.
def pSae : PtrSub := ⟨some ⟨8, 16⟩, some dSae, none⟩
def pSae16 : PtrSub := PtrSub.conv (ctx 16) pSae 16 intTy voidTy []
#guard pSae16 == ⟨none, some dSae, some ⟨intTy, [], ⟨8, 16⟩, some dSae⟩⟩
#guard PtrSub.conv (ctx 16) pSae16 16 voidTy intTy [] == pSae
-- A part: restored with `part := false`.
def pZr8 : PtrSub := PtrSub.conv (ctx 16) pZr 8 dblTy voidTy []
#guard pZr8 == ⟨none, some { dZ with path := [.member 6 0] }, some ⟨dblTy, [], r16, pZr.des⟩⟩
#guard PtrSub.conv (ctx 16) pZr8 8 voidTy dblTy [] == ⟨some r16, some { dZ with path := [.member 6 0] }, none⟩

/-! #### Flexible endpoints at nonzero offsets (P3) -/

-- `struct K`'s `w.f.a`: `w` at 8, so the union ends at 24 of the root.
def pKfa : List SubobjectStep := [.member 18 1, .member 5 0, .member 3 1]
#guard (FlexPolicy.ofLevel 3 (obj 18)).flex pKfa
#guard flexEndAt (obj 18) 40 pKfa = 24
#guard flexEndAt (obj 18) 20 pKfa = 20
-- A root at block offset 8: block-relative, unclipped and clipped.
def dKfa (lim : Nat) : Des := ⟨8, lim, 0, compTy 18, pKfa, false, false, some ⟨8, lim⟩, false, false⟩
#guard (dKfa 48).flexEnd (ctx 48 3) pKfa = 32
#guard (dKfa 28).flexEnd (ctx 28 3) pKfa = 28
#guard (dKfa 48).elemsOf (ctx 48 3) ⟨pKfa, 24, arrTy intTy .incomplete⟩ == some (4, 2)

/-! ### Round-3 review fixtures -/

/-! #### Decay's outer-length fallback asks the designated object only (P2-1) -/

-- `struct SA { int a[2]; } s` viewed as `int (*)[n]`, `n == 3`, widened:
-- `s.a` is below `s`, not `s` itself, so case (c)'s fresh view.
def dSA : Des := ⟨0, 8, 0, compTy 19, [], false, false, some ⟨0, 8⟩, false, false⟩
example : PtrSub.decay (ctx 8 (ds := [some 3])) ⟨none, some dSA, none⟩ 0 (arrTy intTy (.variable "n")) =
    ⟨none, some ⟨0, 8, 0, arrTy intTy (.fixed 3), [], true, false, none, false, true⟩, none⟩ := by decide
-- Element 0 of `s.a` (of `struct S`): its array is above it, so case (c) too.
example : PtrSub.decay (ctx 16 (ds := [some 3])) ⟨none, some dSae, none⟩ 8 (arrTy intTy (.variable "n")) =
    ⟨none, some ⟨8, 16, 0, arrTy intTy (.fixed 3), [], true, false, none, false, true⟩, none⟩ := by decide
-- The designated array itself still matches by its outer length (above).
#guard PtrSub.decay (ctx 16) pSa 8 (arrTy intTy (.fixed 3)) == ⟨some ⟨8, 16⟩, some dSae, none⟩

/-! #### No search below an array with no viable element (P3) -/

/-- The chain of `chain`, with `union C0 { int z[0]; long pad; }` at its
bottom: `int` is in every leaf, but in no element of one. -/
def chainZ (k : Nat) : Array Composite :=
  (List.range k).toArray.map fun j =>
    if j = 0 then comp "C0" true 8 8 #[mem "z" (arrTy intTy (.fixed 0)) 0, mem "pad" longTy 0]
    else comp "C" true 8 8 #[mem "a" (compTy (j - 1)) 0, mem "b" (compTy (j - 1)) 0]
def dCZ (k : Nat) : Des := ⟨0, 8, 0, compTy (k - 1), [], false, false, some ⟨0, 8⟩, false, false⟩
#guard (dCZ 12).resolve { ctx 8 with comps := fun _ => chainZ 12 } 0 intTy == none
#guard (dCZ 40).resolve { ctx 8 with comps := fun _ => chainZ 40 } 0 intTy == none
#guard (dCZ 40).resolve { ctx 8 with comps := fun _ => chainZ 40 } 0 longTy == none
#guard (dCZ 1).resolve { ctx 8 with comps := fun _ => chainZ 1 } 0 longTy == some ⟨[.member 0 1], 0, longTy⟩

/-! #### The downward walk adds nothing once two are found (P3) -/

def anyTy : QualType → Bool := fun _ => true
def two : List DObj := [⟨[], 0, intTy⟩, ⟨[], 0, intTy⟩]
#guard (dSa.down (ctx 16) anyTy 3 ⟨sa, 8, arrTy intTy (.fixed 2)⟩ two).length == 2
#guard (dSa.down (ctx 16) anyTy 3 ⟨sa, 8, arrTy intTy (.fixed 2)⟩ []).length == 1

/-! #### A designated object ends within the view (P3) -/

-- `s.y`, `[4, 8)`, in a view clipped to 4 bytes: not designated.
#guard ({ dS with lim := 4, path := sy } : Des).resolve (ctx 16) 4 intTy == none
#guard ({ dS with path := sy } : Des).resolve (ctx 16) 4 intTy == some ⟨sy, 4, intTy⟩
-- An empty flexible member at the end, and a zero-size object, still are.
#guard dFa.objAtOff? (ctx 8) 8 == some ⟨[.member 3 1], 8, arrTy intTy .incomplete⟩
#guard ({ dS with ty := compTy 8, lim := 0 } : Des).objAtOff? (ctx 0) 0 == some ⟨[], 0, compTy 8⟩

/-! #### Resolution against the full candidate list (P3) -/

-- A sole match through an array of composites: `ah.hs[0].h`.
def dAH : Des := ⟨0, 8, 0, compTy 20, [], false, false, some ⟨0, 8⟩, false, false⟩
#guard dAH.resolve (ctx 8) 0 intTy == some ⟨[.member 20 0, .element 0, .member 0 0], 0, intTy⟩
#guard dAH.resolve (ctx 8) 0 (compTy 0) == some ⟨[.member 20 0, .element 0], 0, compTy 0⟩
-- `B` (`s.h`) fails; its ancestor `s` and its descendant `s.h.h` both
-- match: ambiguous. Each alone is the one.
def dSh' : Des := { dS with path := sh }
#guard dSh'.resolveBy (ctx 16) 0 (fun t => t == intTy || t == compTy 1) == none
#guard dSh'.resolveBy (ctx 16) 0 (fun t => t == compTy 1) == some ⟨[], 0, compTy 1⟩
#guard dSh'.resolveBy (ctx 16) 0 (fun t => t == intTy) == some ⟨shh, 0, intTy⟩

/-! #### `trailElem` keeps the element's own qualifiers (P3) -/

def cGVTy : QualType := .mk (.composite 21) { const := true } none
def OGV : ObjType := ⟨Target.x86_64_linux, 0, comps, #[], cGVTy⟩

/-- `a[3]` of a `const struct GV`'s trailing `volatile int a[1]`, at
level 0 in 24 bytes: a scalar leaf, both `volatile` and `const`. -/
example : Leaf (.ofLevel 0 OGV) OGV 24 20 0 ([.member 21 1] ++ [.element 3]) (8 + 3 * 4) vintTy
    { const := true, volatile := true } := by
  have h : Sub (.ofLevel 0 OGV) OGV 24 ([] ++ [.member 21 1]) (0 + 8) (arrTy vintTy (.fixed 1))
      ((arrTy vintTy (.fixed 1)).quals.union { const := true }) :=
    Sub.member (d := comps[21]!) (mb := mem "a" (arrTy vintTy (.fixed 1)) 8) Sub.self rfl rfl rfl
  have h3 := Sub.trailElem h (by decide) rfl (by decide) (i := 3) (by decide)
  exact Leaf.scalar h3 (by intro c h; cases h) (by intro e l h; cases h) rfl (by decide) (by decide) (by decide)

/-! ### Round-4 review fixtures -/

/-- Unit 0's tables with three more entries: 22 `struct F0 { int a[0]; }`
(GNU, size 0), 23 `union UF0 { struct F0 f; long space; }` and 24
`union UFI { struct F0 f; int i; long space; }`. -/
def comps4 : Array Composite := comps ++ #[
  comp "F0" false 0 4 #[mem "a" (arrTy intTy (.fixed 0)) 0],
  comp "UF0" true 8 8 #[mem "f" (compTy 22) 0, mem "space" longTy 0],
  comp "UFI" true 8 8 #[mem "f" (compTy 22) 0, mem "i" intTy 0, mem "space" longTy 0]]
def ctx4 (n : Nat) (lvl : Fin 4 := 0) : PCtx := { ctx n lvl with comps := fun _ => comps4 }

/-! #### A trailing `[0]` that may be flexible-like is searched (P2-1) -/

def dUF : Des := ⟨0, 8, 0, compTy 23, [], false, false, some ⟨0, 8⟩, false, false⟩
def ufa0 : List SubobjectStep := [.member 23 0, .member 22 0, .element 0]
-- Level 0: `u.f.a[0]` is at byte 0 and fits in the union, the one `int`.
#guard dUF.objAt? (ctx4 8) ufa0 == some ⟨ufa0, 0, intTy⟩
#guard dUF.resolve (ctx4 8) 0 intTy == some ⟨ufa0, 0, intTy⟩
-- Level 3 lists no `[0]`: `a` has no element.
#guard dUF.resolve (ctx4 8 3) 0 intTy == none
-- With a direct `int` arm: two at level 0, `u.i` alone at level 3.
def dUFI : Des := { dUF with ty := compTy 24 }
#guard dUFI.resolve (ctx4 8) 0 intTy == none
#guard dUFI.resolve (ctx4 8 3) 0 intTy == some ⟨[.member 24 1], 0, intTy⟩
-- A `[0]` directly in a union is never flexible-like: the chain with
-- `union C0 { int z[0]; long pad; }` above stays `none`, and cheap.

/-! #### A declared element of a listed array keeps to the flexible endpoint (P2-2) -/

def OG : ObjType := obj 4

theorem sub_member1_off {fx : FlexPolicy} {O : ObjType} {n c i o t q} (h : Sub fx O n [.member c i] o t q) :
    ∃ d mb, O.comps[c]? = some d ∧ d.members[i]? = some mb ∧ t = mb.type ∧ o = mb.offset := by
  generalize hp : [SubobjectStep.member c i] = p at h
  cases h with
  | self => cases hp
  | member hs hd hm =>
    obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.mp hp.symm |>.resolve_right (by simp)
    cases h
    obtain ⟨rfl, -⟩ := sub_nil_any hs
    exact ⟨_, _, hd, hm, rfl, by omega⟩
  | elem => have := congrArg List.getLast? hp; simp at this
  | famElem => have := congrArg List.getLast? hp; simp at this
  | famElemIn => have := congrArg List.getLast? hp; simp at this
  | trailElem => have := congrArg List.getLast? hp; simp at this

/-- `struct G { long n; int a[1]; }` in 10 bytes at level 0: `a` starts
at byte 8, so no whole `int` fits, and `a[0]` is no subobject (as
`Des.objAt?` has it). -/
theorem elem_clipped_flex {o t q} : ¬ Sub (.ofLevel 0 OG) OG 10 [.member 4 1, .element 0] o t q := by
  intro h
  generalize hp : [SubobjectStep.member 4 1, .element 0] = p at h
  have arr : ∀ {p' : List SubobjectStep} {i o' t' q'}, p' ++ [.element i] = [.member 4 1, .element 0] →
      Sub (.ofLevel 0 OG) OG 10 p' o' t' q' → p' = [.member 4 1] ∧ o' = 8 ∧ t' = arrTy intTy (.fixed 1) := by
    intro p' i o' t' q' he hs
    have h1 := congrArg List.dropLast he
    simp at h1
    subst h1
    obtain ⟨d, mb, hd, hm, rfl, rfl⟩ := sub_member1_off hs
    simp [OG, obj, comps] at hd; subst hd
    simp [comp] at hm; subst hm
    exact ⟨rfl, rfl, rfl⟩
  have hsz : OG.size intTy.ty = some 4 := by decide
  have hfe : flexEndAt OG 10 [.member 4 1] = 10 := by decide
  have hfl : (FlexPolicy.ofLevel 0 OG).flex [.member 4 1] = true := by decide
  cases h with
  | self => cases hp
  | member => have := congrArg List.getLast? hp; simp at this
  | elem hs _ hs' hf =>
    obtain ⟨rfl, rfl, ht⟩ := arr hp.symm hs
    simp [arrTy] at ht
    obtain ⟨⟨rfl, -⟩, -⟩ := ht
    rw [hsz] at hs'; cases hs'
    have := hf hfl (by decide)
    rw [hfe] at this; omega
  | famElem hs => obtain ⟨-, -, ht⟩ := arr hp.symm hs; simp [arrTy] at ht
  | famElemIn _ _ _ hs => obtain ⟨-, -, ht⟩ := arr hp.symm hs; simp [arrTy] at ht
  | trailElem hs _ hs' _ hle =>
    obtain ⟨rfl, rfl, ht⟩ := arr hp.symm hs
    simp [arrTy] at ht
    obtain ⟨⟨rfl, -⟩, -⟩ := ht
    rw [hsz] at hs'; cases hs'
    rw [hfe] at hle; omega

theorem subGa (n : Nat) (fx : FlexPolicy) : Sub fx OG n ([] ++ [.member 4 1]) (0 + 8) (arrTy intTy (.fixed 1))
    ((arrTy intTy (.fixed 1)).quals.union {}) :=
  Sub.member (d := comps[4]!) (mb := mem "a" (arrTy intTy (.fixed 1)) 8) Sub.self rfl rfl rfl

-- In 12 bytes it fits; under the empty policy the declared `a[0]` is
-- one in 10 bytes too.
example : ∃ q, Sub (.ofLevel 0 OG) OG 12 ([] ++ [.member 4 1] ++ [.element 0]) (0 + 8 + 0 * 4) intTy q :=
  ⟨_, Sub.elem (subGa 12 _) (by decide) rfl (fun _ _ => by decide)⟩
example : ∃ q, Sub .empty OG 10 ([] ++ [.member 4 1] ++ [.element 0]) (0 + 8 + 0 * 4) intTy q :=
  ⟨_, Sub.elem (subGa 10 _) (by decide) rfl nofun⟩

/-! #### One span rule for lookup, ancestry and reload (P2-3) -/

-- The case-(c) view `[12, 16)` that keeps `int[2]`: its array, clipped
-- to its one element, is designated at its start, and at its end.
#guard dV12.objAtOff? (ctx 16) 12 == some ⟨[], 12, arrTy intTy (.fixed 2)⟩
#guard dV12.sameType (ctx 16) 12 (arrTy intTy (.fixed 2))
#guard dV12.sameType (ctx 16) 16 (arrTy intTy (.fixed 2))
-- `s.h.h` in a 4-byte view: `s.h` fits and is an ancestor; `s` is not,
-- as `s` is not designated directly.
def dShh4 : Des := { dS with lim := 4, path := shh }
#guard dShh4.resolve (ctx 16) 0 (compTy 0) == some ⟨sh, 0, compTy 0⟩
#guard dShh4.resolve (ctx 16) 0 (compTy 1) == none
#guard ({ dS with lim := 4 } : Des).objAtOff? (ctx 16) 0 == none
#guard ({ dS with path := shh } : Des).resolve (ctx 16) 0 (compTy 1) == some ⟨[], 0, compTy 1⟩
-- An incomplete member past `lim`, and an endpoint past it.
#guard ({ dFa with lim := 4 } : Des).objAtOff? (ctx 8) 8 == none
#guard !({ dS with lim := 4, path := sy } : Des).sameType (ctx 16) 8 intTy
#guard ({ dS with path := sy } : Des).sameType (ctx 16) 8 intTy
-- A complex part only of a complex object within the view.
def dZp : Des := { dZ with path := [.member 6 0], part := true }
#guard dZp.objAtOff? (ctx 16) 8 == some ⟨[.member 6 0], 8, dblTy⟩
#guard ({ dZp with lim := 8 } : Des).objAtOff? (ctx 16) 0 == none
#guard ({ dZp with lim := 8 } : Des).objAtOff? (ctx 16) 8 == none
#guard dZp.sameType (ctx 16) 16 dblTy
#guard !({ dZp with lim := 8 } : Des).sameType (ctx 16) 16 dblTy

/-! #### The dimension vector is positional (P3) -/

-- `int[n][m]` with `n` unevaluated and `m == 0`: zero stride, `.whole`.
#guard PtrSub.decay (ctx 16 (ds := [none, some 0])) ⟨some r16, none, none⟩ 0
  (arrTy (arrTy intTy (.variable "m")) (.variable "n")) == .whole
-- `n == 0` and `m` unevaluated: no stride known, the input kept.
#guard PtrSub.decay (ctx 16 (ds := [some 0, none])) ⟨some r16, none, none⟩ 0
  (arrTy (arrTy intTy (.variable "m")) (.variable "n")) == ⟨some r16, none, none⟩

/-! #### Sticky before zero stride (P3) -/

#guard PtrSub.decay (ctx 8) pFae 8 (arrTy (arrTy intTy (.fixed 0)) (.fixed 2)) == pFae

/-! #### Resolution against a reference enumeration (P3) -/

/-- Every object at `A`'s address below it, as `Des.downIn` reaches them
with no prune and no cap. -/
def allDown (ctx : PCtx) (d : Des) : Nat → DObj → List DObj
  | 0, _ => []
  | k + 1, A => match A.ty with
    | .mk (.array t _) _ _ => match d.elemsOf ctx A with
      | some (sz, n) =>
        if 0 < sz ∧ 0 < n then
          let E : DObj := ⟨A.path ++ [.element 0], A.off, t⟩
          E :: allDown ctx d k E
        else []
      | none => []
    | .mk (.composite c) _ _ => match (ctx.comps d.unit)[c]? with
      | some dc => (List.range dc.members.size).flatMap fun i => match dc.members[i]? with
        | some mb =>
          if atAddr dc i mb then
            let M : DObj := ⟨A.path ++ [.member c i], A.off, mb.type⟩
            M :: allDown ctx d k M
          else []
        | none => []
      | none => []
    | _ => []

/-- `B` if it matches, otherwise the one match among all its ancestors
and descendants at its address. -/
def refResolve (ctx : PCtx) (d : Des) (off : Nat) (m : QualType → Bool) : Option DObj := do
  let B ← d.objAtOff? ctx off
  if m B.ty then some B
  else match ((d.ancestorsOf ctx B).map (·.1) ++ allDown ctx d ((ctx.comps d.unit).size + 2) B).filter (m ·.ty) with
    | [R] => some R
    | _ => none

def agree (c : PCtx) (d : Des) (off : Nat) (m : QualType → Bool) : Bool :=
  d.resolveBy c off m == refResolve c d off m

-- The trailing `[0]` cases, both levels.
#guard agree (ctx4 8) dUF 0 (· == intTy) && agree (ctx4 8 3) dUF 0 (· == intTy)
#guard agree (ctx4 8) dUFI 0 (· == intTy) && agree (ctx4 8 3) dUFI 0 (· == intTy)
-- A matching `B` with matching descendants: `B`.
#guard agree (ctx 16) dS 0 (fun t => t == compTy 1 || t == compTy 0 || t == intTy)
#guard dS.resolveBy (ctx 16) 0 (fun t => t == compTy 1 || t == compTy 0 || t == intTy) == some ⟨[], 0, compTy 1⟩
-- None, one, several.
#guard agree (ctx 16) dS 0 (· == longTy) && dS.resolveBy (ctx 16) 0 (· == longTy) == none
#guard agree (ctx 16) dSh' 0 (· == intTy)
#guard agree (ctx 16) dSh' 0 (fun t => t == intTy || t == compTy 1)
#guard agree (ctx 8) dAH 0 (· == intTy) && agree (ctx 8) dAH 0 (· == compTy 0)
def ctxZ1 : PCtx := { ctx 8 with comps := fun _ => chainZ 1 }
#guard agree ctxZ1 (dCZ 1) 0 (· == longTy) && (dCZ 1).resolveBy ctxZ1 0 (· == longTy) == some ⟨[.member 0 1], 0, longTy⟩

/-! #### A complex part of an element (P3) -/

-- `&__imag__ a[1]` for `double _Complex a[2]`: the base's bound kept,
-- `a[1]` recorded, out of elements mode, the part at byte 24.
def rCA : PtrSub := PtrSub.root (ctx 32) (arrTy cplxTy (.fixed 2))
def pCAe : PtrSub := PtrSub.decay (ctx 32) rCA 0 (arrTy cplxTy (.fixed 2))
def pCAi : PtrSub := PtrSub.complexPart (ctx 32) pCAe 16 cplxTy
#guard pCAi.bound == pCAe.bound && pCAe.bound.isSome
#guard pCAi.des.map (fun d => (d.path, d.elems, d.part)) == some ([.element 1], false, true)
#guard pCAi.des.bind (·.objAtOff? (ctx 32) 24) == some ⟨[.element 1], 24, dblTy⟩

/-! ### Round-5 review fixtures -/

/-! #### An empty array's endpoint is within the view (P3) -/

-- `F`'s empty `a` at 8, in elements mode: in an 8-byte view its end is
-- at `lim`, so the reload, stickiness and bound see it; in a 4-byte view
-- it starts past `lim` and is none of them.
def dFae : Des := { dFa with elems := true }
#guard dFae.sameType (ctx 8) 8 intTy && dFae.sticky (ctx 8)
#guard !({ dFae with lim := 4 } : Des).sameType (ctx 8) 8 intTy
#guard !({ dFae with lim := 4 } : Des).sticky (ctx 8)
#guard ({ dFa with lim := 4 } : Des).boundAt (ctx 8) dFa.path == none
#guard dFa.boundAt (ctx 8) dFa.path == some ⟨8, 8⟩
#guard PtrSub.reload (ctx 8) ⟨some ⟨8, 8⟩, some { dFae with lim := 4 }, none⟩ 8 intTy != ⟨some ⟨8, 8⟩, some { dFae with lim := 4 }, none⟩

end VerifiedCC.C.SemTestsPtrSub
