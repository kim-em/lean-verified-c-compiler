/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Float

/-!
# Complex types: `float _Complex` and `double _Complex`

The values and operations of the complex types (C11 6.2.5p11–p13,
6.3.1.6–6.3.1.8, 6.5.5–6.5.9, Annex G as GCC applies it by default;
docs/C-SEMANTICS.md, *Complex types*). A complex value is its two parts,
each a value of the corresponding real type's format (`Val.c32`,
`Val.c64`).

Addition, subtraction, negation and the mixed real and complex operations
are part by part, each part one floating operation of the C view (as
`FltArith`). The product and the quotient of two complex values, and a
real value divided by a complex one, are GCC's algorithms, as the agreed
profile entry describes them (lean-c-frontend `docs/INTERP.md`, *Complex
multiplication and division*; issue #11): a computation of several
floating operations, branching on their results. The `double _Complex`
quotient (`cdiv64`) is GCC 14's, which differs from the pinned
interpreter's entry in its choice of branch, its scale-up condition and
its `DBL_MIN` cutoff (docs/C-SEMANTICS.md, *Complex types*, and
`SemTestsComplex.gcc_boundaries`), so that interpreter is not an exact
oracle for those cases.

Each floating operation of these computations has the results the C view
permits (the floats semantics' NaN choice rule, `FltArith`): the correctly
rounded result where it is not a NaN, any quiet NaN where it is, anything
for a signalling NaN operand. The computations are written once, in a
small free monad (`FComp`) whose steps are those operations; `FComp.Results`
is the set of results the C view permits for the whole computation, each
operation's result chosen among its permitted ones.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-! ### Formats -/

/-- The IEEE 754 format of a floating format of the dialect. -/
def FFmt.format : FFmt → IEEEFloat.Format
  | .f32 => .binary32
  | .f64 => .binary64

/-- The bit patterns of the format. -/
abbrev FFmt.Bits (f : FFmt) : Type := IEEEFloat.Bits f.format

/-- `+0`, `+1` and `+∞` in the format. -/
def FFmt.zero : (f : FFmt) → f.Bits
  | .f32 => (0 : BitVec 32)
  | .f64 => (0 : BitVec 64)

def FFmt.one : (f : FFmt) → f.Bits
  | .f32 => (0x3F800000 : BitVec 32)
  | .f64 => (0x3FF0000000000000 : BitVec 64)

def FFmt.inf : (f : FFmt) → f.Bits
  | .f32 => (0x7F800000 : BitVec 32)
  | .f64 => (0x7FF0000000000000 : BitVec 64)

/-- A part as a value of the real type. -/
def FFmt.val : (f : FFmt) → f.Bits → Val
  | .f32, b => .f32 b
  | .f64, b => .f64 b

/-- A value of the real type of format `f`, as its bit pattern. -/
def FFmt.bitsOf : (f : FFmt) → Val → Option f.Bits
  | .f32, .f32 b => some b
  | .f64, .f64 b => some b
  | _, _ => none

/-- The complex value of format `f` with parts `re` and `im`. -/
def FFmt.cplx : (f : FFmt) → f.Bits → f.Bits → Val
  | .f32, a, b => .c32 a b
  | .f64, a, b => .c64 a b

/-- The parts of a complex value of format `f`. -/
def FFmt.partsOf : (f : FFmt) → Val → Option (f.Bits × f.Bits)
  | .f32, .c32 a b => some (a, b)
  | .f64, .c64 a b => some (a, b)
  | _, _ => none

/-- The format of the complex type `complex fk`'s parts on the target
(`none` for `long double _Complex`, which has no values, on every
target: also where `long double` has the format of a `double`,
`x86_64_linux_ldbl64`, as `abiFmt` excludes `long double`). -/
def cplxFmt (T : Target) : FloatKind → Option FFmt
  | .longDouble => none
  | fk => fltFmt T fk

/-- The part format of a complex arithmetic kind. -/
def cplxArithOf (T : Target) : ArithKind → Option FFmt
  | .complexFloat => fltFmt T .float
  | .complexDouble => fltFmt T .double
  | _ => none

/-- Whether `CplxArith`'s computation is GCC's for operator `o` on kind
`k`, with a right operand of type `bt`, on target `T`: always, except a
`double _Complex` quotient by a complex value off x86-64 (Smith's
algorithm, whose multiply-adds GCC fuses on AArch64, lean-c-frontend
`docs/INTERP.md`, *Complex arithmetic*, which `CplxArith` does not):
that quotient is outside the slice there. A quotient by a real value is
two divisions, the same on every target. -/
def CplxOpOk (T : Target) (o : ArithOp) (k : ArithKind) (bt : CType) : Prop :=
  o = .div → k = .complexDouble → (∃ fk, bt = .complex fk) → T.arch = "x86_64"

/-- The part format of a complex comparison kind. -/
def cmpCplxOf (T : Target) : CmpKind → Option FFmt
  | .complexFloat => fltFmt T .float
  | .complexDouble => fltFmt T .double
  | _ => none

/-! ### Values -/

/-- The real part of a complex value (`__real__`). -/
def cplxRe : Val → Option Val
  | .c32 a _ => some (.f32 a)
  | .c64 a _ => some (.f64 a)
  | _ => none

/-- The imaginary part of a complex value (`__imag__`). -/
def cplxIm : Val → Option Val
  | .c32 _ b => some (.f32 b)
  | .c64 _ b => some (.f64 b)
  | _ => none

/-- The complex value with real part `re` and imaginary part `im`, two
values of one floating format (`__builtin_complex`, the conversions). -/
def cplxOfParts : Val → Val → Option Val
  | .f32 a, .f32 b => some (.c32 a b)
  | .f64 a, .f64 b => some (.c64 a b)
  | _, _ => none

/-- A complex constant (`complexConst re im`): the frontend's two bit
patterns, in the part format (`none` if they are not of it). -/
def cplxConst (f : FFmt) (re im : FloatBits) : Option Val :=
  match fltConst f re, fltConst f im with
  | some a, some b => cplxOfParts a b
  | _, _ => none

/-- Unary minus (C11 6.5.3.3p3, G.5.1): both parts negated, each a sign
flip (`fltNeg`). -/
def cplxNeg : Val → Option Val
  | .c32 a b => some (.c32 (X86Float.C.Single.neg (.ofBits a)).toBits (X86Float.C.Single.neg (.ofBits b)).toBits)
  | .c64 a b => some (.c64 (X86Float.C.Double.neg (.ofBits a)).toBits (X86Float.C.Double.neg (.ofBits b)).toBits)
  | _ => none

/-- The truth value of a complex value (C11 6.3.1.2, 6.8.4.1p2: whether it
compares unequal to 0): true when either part is nonzero (`fltTruth`; a
NaN part is nonzero, `-0.0` is zero). -/
def cplxTruth : Val → Option Bool
  | .c32 a b => some (X86Float.C.Single.ne (.ofBits a) (.ofBits 0) || X86Float.C.Single.ne (.ofBits b) (.ofBits 0))
  | .c64 a b => some (X86Float.C.Double.ne (.ofBits a) (.ofBits 0) || X86Float.C.Double.ne (.ofBits b) (.ofBits 0))
  | _ => none

/-- Equality of complex values of format `f` (C11 6.5.9p4):
both parts equal (`fltCmp`: a NaN part is unequal to everything, `-0.0 ==
+0.0`). -/
def cplxEq (f : FFmt) (x y : Val) : Option Bool :=
  match f.partsOf x, f.partsOf y with
  | some (a, b), some (c, d) =>
    match fltCmp f .eq (f.val a) (f.val c), fltCmp f .eq (f.val b) (f.val d) with
    | some e₁, some e₂ => some (e₁ && e₂)
    | _, _ => none
  | _, _ => none

/-! ### Nondeterministic floating computations -/

/-- A computation of floating operations whose results are chosen among
those the C view permits. The steps are an arithmetic operation (`bin`)
and a conversion between the two formats (`widen`, `narrow`). -/
inductive FComp (α : Type) where
  | ret (a : α)
  | bin (f : FFmt) (o : IEEEFloat.C.BinOp) (a b : f.Bits) (k : f.Bits → FComp α)
  | widen (a : FFmt.f32.Bits) (k : FFmt.f64.Bits → FComp α)
  | narrow (a : FFmt.f64.Bits) (k : FFmt.f32.Bits → FComp α)

namespace FComp

def bind {α β : Type} : FComp α → (α → FComp β) → FComp β
  | .ret a, g => g a
  | .bin f o a b k, g => .bin f o a b fun x => (k x).bind g
  | .widen a k, g => .widen a fun x => (k x).bind g
  | .narrow a k, g => .narrow a fun x => (k x).bind g

instance : Monad FComp where
  pure := .ret
  bind := FComp.bind

/-- The results the C view permits for the computation: each operation's
result is any result it permits (`IEEEFloat.C.BinOp.Permitted`,
`ConvertPermitted`: the correctly rounded one, any quiet NaN where that
is a NaN, anything for a signalling NaN operand). -/
def Results {α : Type} : FComp α → α → Prop
  | .ret a, r => r = a
  | .bin f o a b k, r => ∃ x, IEEEFloat.C.BinOp.Permitted (f := f.format) o a b x ∧ (k x).Results r
  | .widen a k, r => ∃ x, IEEEFloat.C.ConvertPermitted .binary32 .binary64 a x ∧ (k x).Results r
  | .narrow a k, r => ∃ x, IEEEFloat.C.ConvertPermitted .binary64 .binary32 a x ∧ (k x).Results r

/-- One operation. -/
def op (f : FFmt) (o : IEEEFloat.C.BinOp) (a b : f.Bits) : FComp f.Bits := .bin f o a b .ret

end FComp

open FComp IEEEFloat

/-! ### GCC's complex multiplication and division

As lean-c-frontend `docs/INTERP.md`, *Complex multiplication and
division*, specifies them for x86-64 (each `p·q + s` a product, then a
sum: no fused multiply-add). -/

section Algorithms

variable (f : FFmt)

/-- `copysign(x, y)`: `x` with the sign of `y` (exact, NaNs included). -/
def csign (x y : f.Bits) : f.Bits := IEEEFloat.C.copysign x y

/-- `|x|` (exact). -/
def cabs (x : f.Bits) : f.Bits := IEEEFloat.Spec.abs f.format x

/-- `-x` (exact). -/
def cneg (x : f.Bits) : f.Bits := IEEEFloat.Spec.neg f.format x

/-- `x < y`, false when unordered. -/
def clt (x y : f.Bits) : Bool := (IEEEFloat.Spec.lt IEEEFloat.C.refPolicy f.format x y).1

/-- `x ≥ y`, false when unordered. -/
def cge (x y : f.Bits) : Bool := (IEEEFloat.Spec.le IEEEFloat.C.refPolicy f.format y x).1

/-- C11 G.5.1's "box": `copysign(isinf(v) ? 1 : 0, v)`. -/
def box (v : f.Bits) : f.Bits := csign f (if v.isInf then f.one else f.zero) v

/-- `copysign(0, v)` for a NaN `v`, else `v`. -/
def zeroNaN (v : f.Bits) : f.Bits := if v.isNaN then csign f f.zero v else v

/-- `(a + bi)(c + di)` (both formats): `x = ac - bd`, `y = ad + bc`, each
product rounded; if both are NaN, C11 G.5.1 Example 1's recovery of
infinities: an infinite factor becomes `±1` (`box`) and a NaN in the other
factor `±0`; or, if one of the products overflowed, every NaN becomes
`±0`; and then the parts are `∞·(ac - bd)` and `∞·(ad + bc)` on the new
values. -/
def cmul (a b c d : f.Bits) : FComp (f.Bits × f.Bits) := do
  let ac ← op f .mul a c
  let bd ← op f .mul b d
  let ad ← op f .mul a d
  let bc ← op f .mul b c
  let x ← op f .sub ac bd
  let y ← op f .add ad bc
  if !(x.isNaN && y.isNaN) then return (x, y)
  let r1 := a.isInf || b.isInf
  let (a, b, c, d) := if r1 then (box f a, box f b, zeroNaN f c, zeroNaN f d) else (a, b, c, d)
  let r2 := c.isInf || d.isInf
  let (a, b, c, d) := if r2 then (zeroNaN f a, zeroNaN f b, box f c, box f d) else (a, b, c, d)
  let r3 := !r1 && !r2 && (ac.isInf || bd.isInf || ad.isInf || bc.isInf)
  let (a, b, c, d) :=
    if r3 then (zeroNaN f a, zeroNaN f b, zeroNaN f c, zeroNaN f d) else (a, b, c, d)
  if r1 || r2 || r3 then
    let ac ← op f .mul a c
    let bd ← op f .mul b d
    let re ← op f .mul f.inf (← op f .sub ac bd)
    let ad ← op f .mul a d
    let bc ← op f .mul b c
    let im ← op f .mul f.inf (← op f .add ad bc)
    return (re, im)
  else return (x, y)

/-- C11 G.5.1 Example 2's recovery of the quotient `(x, y)` of `(a + bi)/(c
+ di)` when both parts are NaN: a nonzero or infinite dividend over zero
is an infinity, `copysign(∞, c)·a` and `copysign(∞, c)·b`; an infinite
dividend over a finite divisor is `∞·(ac + bd)`, `∞·(bc - ad)` with
`a` and `b` boxed; a finite dividend over an infinite divisor is
`0·(ac + bd)`, `0·(bc - ad)` with `c` and `d` boxed. -/
def cdivRecover (a b c d x y : f.Bits) : FComp (f.Bits × f.Bits) := do
  if !(x.isNaN && y.isNaN) then return (x, y)
  else if c.isZero && d.isZero && (!a.isNaN || !b.isNaN) then
    let i := csign f f.inf c
    return (← op f .mul i a, ← op f .mul i b)
  else if (a.isInf || b.isInf) && c.isFinite && d.isFinite then
    let a := box f a
    let b := box f b
    let re ← op f .mul f.inf (← op f .add (← op f .mul a c) (← op f .mul b d))
    let im ← op f .mul f.inf (← op f .sub (← op f .mul b c) (← op f .mul a d))
    return (re, im)
  else if (c.isInf || d.isInf) && a.isFinite && b.isFinite then
    let c := box f c
    let d := box f d
    let re ← op f .mul f.zero (← op f .add (← op f .mul a c) (← op f .mul b d))
    let im ← op f .mul f.zero (← op f .sub (← op f .mul b c) (← op f .mul a d))
    return (re, im)
  else return (x, y)

end Algorithms

/-- `float _Complex` division: the parts widen to binary64, `x = (ac +
bd)/(c² + d²)` and `y = (bc - ad)/(c² + d²)` in binary64, each part
narrows to binary32, then the recovery in binary32 on the original
parts. -/
def cdiv32 (a b c d : FFmt.f32.Bits) : FComp (FFmt.f32.Bits × FFmt.f32.Bits) := do
  let a' ← FComp.widen a .ret
  let b' ← FComp.widen b .ret
  let c' ← FComp.widen c .ret
  let d' ← FComp.widen d .ret
  let m := op .f64 .mul
  let den ← op .f64 .add (← m c' c') (← m d' d')
  let x ← op .f64 .div (← op .f64 .add (← m a' c') (← m b' d')) den
  let y ← op .f64 .div (← op .f64 .sub (← m b' c') (← m a' d')) den
  cdivRecover .f32 a b c d (← FComp.narrow x .ret) (← FComp.narrow y .ret)

/-- `DBL_MAX / 2`, `2^52`, `2^-52`, `DBL_MAX / 2 / 2^52`, `1/2` and
`DBL_MIN`, the constants of `double _Complex` division. -/
def dBig : FFmt.f64.Bits := (0x7FDFFFFFFFFFFFFF : BitVec 64)
def dScaleUp : FFmt.f64.Bits := (0x4330000000000000 : BitVec 64)
def dScaleDown : FFmt.f64.Bits := (0x3CB0000000000000 : BitVec 64)
def dBigDivS : FFmt.f64.Bits := (0x7C9FFFFFFFFFFFFF : BitVec 64)
def dHalf : FFmt.f64.Bits := (0x3FE0000000000000 : BitVec 64)
def dMin : FFmt.f64.Bits := (0x0010000000000000 : BitVec 64)

/-- The scaling of `double _Complex` division: each part multiplied by
`k`, except a NaN part, which stays that NaN, quietened (its sign and
payload kept). -/
def cscale (k a b c d : FFmt.f64.Bits) : FComp (FFmt.f64.Bits × FFmt.f64.Bits × FFmt.f64.Bits × FFmt.f64.Bits) := do
  let s (v : FFmt.f64.Bits) : FComp FFmt.f64.Bits :=
    if v.isNaN then pure (IEEEFloat.Bits.quiet (f := FFmt.f64.format) v) else op .f64 .mul v k
  return (← s a, ← s b, ← s c, ← s d)

/-- `double _Complex` division on x86-64, as GCC 14 at `-O0` computes it
(measured black-box, `tests/complex-gcc/profile.c`). The scaling first
(`cscale`), by the divisor's larger part `e`: `|d|` if `|c| < |d|`,
else `|c|` (so a NaN `c`). All four parts are halved if `e ≥ BIG`;
else they are multiplied by `2^52` if `e < 2^-52`, or if `e < BIG/2^52`
and one dividend part's magnitude is `< DBL_MIN` while the other's is
`< BIG/2^52`.
A NaN part stays that NaN, quietened, its sign and payload kept, as on
x86: the recovery's `box` reads its sign, so `(-0 + 1i)/(∞ + NaN i)`
has the real part `+0` for a positive NaN, and would have `-0` if the
scaling could flip it. Then Smith's algorithm, with GCC's alternative
formula unless `|r| > DBL_MIN` (also for `|r| = DBL_MIN`), each `p·q +
s` a product then a sum, and the recovery on the scaled values. -/
def cdiv64 (a b c d : FFmt.f64.Bits) : FComp (FFmt.f64.Bits × FFmt.f64.Bits) := do
  let f := FFmt.f64
  let m := op f .mul
  let dv := op f .div
  let ma (p q s : f.Bits) : FComp f.Bits := do op f .add (← m p q) s
  let ms (p q s : f.Bits) : FComp f.Bits := do op f .sub s (← m p q)
  let e := cabs f (if clt f (cabs f c) (cabs f d) then d else c)
  let tiny (p q : f.Bits) : Bool := clt f (cabs f p) dMin && clt f (cabs f q) dBigDivS
  let (a, b, c, d) ←
    if cge f e dBig then cscale dHalf a b c d
    else if clt f e dScaleDown || (clt f e dBigDivS && (tiny a b || tiny b a)) then cscale dScaleUp a b c d
    else pure (a, b, c, d)
  let (x, y) ← do
    if clt f (cabs f c) (cabs f d) then
      let r ← dv c d
      let den ← ma c r d
      if clt f dMin (cabs f r) then
        pure (← dv (← ma a r b) den, ← dv (← ma b r (cneg f a)) den)
      else
        pure (← dv (← ma c (← dv a d) b) den, ← dv (← ma c (← dv b d) (cneg f a)) den)
    else
      let r ← dv d c
      let den ← ma d r c
      if clt f dMin (cabs f r) then
        pure (← dv (← ma b r a) den, ← dv (← ms a r b) den)
      else
        pure (← dv (← ma d (← dv b c) a) den, ← dv (← ms d (← dv a c) b) den)
  cdivRecover f a b c d x y

/-- Complex division in format `f`. -/
def cdiv : (f : FFmt) → f.Bits → f.Bits → f.Bits → f.Bits → FComp (f.Bits × f.Bits)
  | .f32 => cdiv32
  | .f64 => cdiv64

/-! ### Complex arithmetic (C11 6.5.5, 6.5.6, G.5.1, G.5.2) -/

/-- An operand of a complex operation: a complex value, or a value of the
corresponding real type, which takes part as a real value (G.5.1, G.5.2:
not as a complex value with a zero imaginary part). -/
inductive COperand (f : FFmt) where
  | re (x : f.Bits)
  | cx (a b : f.Bits)

/-- The operand a value is, in format `f`. -/
def COperand.of (f : FFmt) (v : Val) : Option (COperand f) :=
  match f.partsOf v, f.bitsOf v with
  | some (a, b), _ => some (.cx a b)
  | none, some x => some (.re x)
  | none, none => none

/-- The computation of `x op y` for a complex arithmetic kind, `x` or `y`
complex (lean-c-frontend `docs/AST.md`, *Complex arithmetic*): with `x`
real and `z = a + bi`, `x + z` is `(x + a) + bi`, `z - x` is `(a - x) +
bi`, `x - z` is `(x - a) - bi`, `x * z` is `xa + xbi`, `z / x` is `a/x +
(b/x)i`, and `x / z` is `(x + 0i) / z`; two complex operands add and
subtract part by part, and multiply and divide by `cmul` and `cdiv`.
`none` for two real operands and for the other operators (constraints of
6.5.5p2, 6.5.7p2, 6.5.10–6.5.12). -/
def cplxArithComp (f : FFmt) : ArithOp → COperand f → COperand f → Option (FComp (f.Bits × f.Bits))
  | .add, .cx a b, .cx c d => some do return (← op f .add a c, ← op f .add b d)
  | .add, .re x, .cx a b => some do return (← op f .add x a, b)
  | .add, .cx a b, .re x => some do return (← op f .add a x, b)
  | .sub, .cx a b, .cx c d => some do return (← op f .sub a c, ← op f .sub b d)
  | .sub, .re x, .cx a b => some do return (← op f .sub x a, cneg f b)
  | .sub, .cx a b, .re x => some do return (← op f .sub a x, b)
  | .mul, .cx a b, .cx c d => some (cmul f a b c d)
  | .mul, .re x, .cx a b => some do return (← op f .mul x a, ← op f .mul x b)
  | .mul, .cx a b, .re x => some do return (← op f .mul a x, ← op f .mul b x)
  | .div, .cx a b, .cx c d => some (cdiv f a b c d)
  | .div, .re x, .cx c d => some (cdiv f x f.zero c d)
  | .div, .cx a b, .re x => some do return (← op f .div a x, ← op f .div b x)
  | _, _, _ => none

/-- Complex arithmetic in part format `f`: `r` is a result the C view
permits for `x op y`. Never undefined, except on an indeterminate
operand (no rule): as for real floating operands, division by zero,
overflow and invalid operations have their IEEE 754 results. -/
def CplxArith (f : FFmt) (o : ArithOp) (x y r : Val) : Prop :=
  ∃ ox oy c p, COperand.of f x = some ox ∧ COperand.of f y = some oy ∧
    cplxArithComp f o ox oy = some c ∧ c.Results p ∧ r = f.cplx p.1 p.2

end VerifiedCC.C
