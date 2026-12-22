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
struct E { };                                 /* 8, size 0 (GNU) */
struct T { int a[2]; int b[2]; };             /* 9, size 16 */
```

all in unit 0, with the identity step translation. No rule calls the
constructors yet; these fix what they compute.
-/

namespace VerifiedCC.C.SemTestsPtrSub

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

def intTy : QualType := .mk (.int .int) {} none
def cintTy : QualType := .mk (.int .int) { const := true } none
def uintTy : QualType := .mk (.int .uint) {} none
def ucharTy : QualType := .mk (.int .uchar) {} none
def longTy : QualType := .mk (.int .long) {} none
def voidTy : QualType := .mk .void {} none
def dblTy : QualType := .mk (.float .double) {} none
def cplxTy : QualType := .mk (.complex .double) {} none
def compTy (c : Nat) : QualType := .mk (.composite c) {} none
def arrTy (e : QualType) (l : ArrayLen) : QualType := .mk (.array e l) {} none
def fnTy : QualType := .mk (.function (.mk intTy [] false true)) {} none

def mem (n : String) (t : QualType) (o : Nat) : Member := { name := some n, type := t, offset := o }
def comp (tag : String) (u : Bool) (sz al : Nat) (ms : Array Member) (fam : Bool := false) : Composite :=
  { tag := some tag, isUnion := u, complete := true, hasFlexibleArray := fam, packed := false,
    size := sz, align := al, members := ms }

def bfB : BitFieldLayout := { unitOffset := 4, unitSize := 4, bitPos := 0, width := 3, «signed» := false }

def comps : Array Composite := #[
  comp "H" false 4 4 #[mem "h" intTy 0],
  comp "S" false 16 4 #[mem "h" (compTy 0) 0, mem "y" intTy 4, mem "a" (arrTy intTy (.fixed 2)) 8],
  comp "U" true 4 4 #[mem "i" intTy 0, mem "u" uintTy 0, mem "g" (compTy 0) 0],
  comp "F" false 8 8 #[mem "n" longTy 0, mem "a" (arrTy intTy .incomplete) 8] (fam := true),
  comp "G" false 16 8 #[mem "n" longTy 0, mem "a" (arrTy intTy (.fixed 1)) 8],
  comp "W" true 16 8 #[mem "f" (compTy 3) 0, mem "raw" (arrTy intTy (.fixed 4)) 0],
  comp "Z" true 16 16 #[mem "z" cplxTy 0, mem "b" (arrTy ucharTy (.fixed 16)) 0],
  comp "Q" false 8 4 #[mem "x" intTy 0, { name := some "b", type := uintTy, offset := 4, bitField := some bfB }],
  comp "E" false 0 1 #[],
  comp "T" false 16 4 #[mem "a" (arrTy intTy (.fixed 2)) 0, mem "b" (arrTy intTy (.fixed 2)) 8]]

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
  exact Sub.trailElem h (by decide) rfl (by decide)

end VerifiedCC.C.SemTestsPtrSub
