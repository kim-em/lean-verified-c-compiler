/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Closed

/-!
# Semantics tests of the integer types (milestone 4)

One test per rule of `docs/C-SEMANTICS.md`, *The integer types in the
intake*, at the widths the integer-types slice adds to the intake (8, 16
and 64 bits, signed and unsigned). Like `SemTests.lean`, they import only
the definitions.
-/

namespace VerifiedCC.C.SemTestsInts

open LeanCFrontend LeanCFrontend.Ast

abbrev T : Target := Target.x86_64_linux

/-- LP64 sizes and alignments (C17 6.2.5, 6.2.8; docs/PROFILE.md, *Data
model*), and `char` is signed. -/
theorem lp64_layout :
    sizeOf T #[] (.int .char) = some 1 ∧ sizeOf T #[] (.int .short) = some 2 ∧ sizeOf T #[] (.int .uint) = some 4 ∧
      sizeOf T #[] (.int .long) = some 8 ∧ sizeOf T #[] (.int .ullong) = some 8 ∧
      alignOf T #[] (.int .ushort) = some 2 ∧ alignOf T #[] (.int .llong) = some 8 ∧
      T.isSigned .char = true ∧ T.isSigned .uchar = false := by
  decide

/-- Conversion to an unsigned type is modulo `2^N` (C17 6.3.1.3p2). -/
theorem conv_unsigned_mod :
    convInt T .ushort 70000 = 4464 ∧ convInt T .uint (-1) = 4294967295 ∧
      convInt T .ulong (-1) = 18446744073709551615 ∧ convInt T .uchar 256 = 0 := by
  decide

/-- Conversion of an out-of-range value to a signed type reduces modulo
`2^N` (6.3.1.3p3, implementation-defined; the profile's choice, GCC's). -/
theorem conv_signed_mod :
    convInt T .short 40000 = -25536 ∧ convInt T .char 255 = -1 ∧ convInt T .int 4294967295 = -1 ∧
      convInt T .long 9223372036854775808 = -9223372036854775808 ∧ convInt T .schar (-129) = 127 := by
  decide

/-- A value in range is unchanged by a conversion (6.3.1.3p1). -/
theorem conv_in_range : convInt T .short (-32768) = -32768 ∧ convInt T .ullong 5 = 5 := by decide

/-- 64-bit signed overflow is undefined (6.5p5); 64-bit unsigned
arithmetic wraps (6.2.5p9). -/
theorem overflow_64 :
    intArith .add true 64 9223372036854775807 1 = none ∧
      intArith .mul true 64 4294967296 4294967296 = none ∧
      intArith .add false 64 18446744073709551615 1 = some 0 ∧
      intArith .sub false 64 0 1 = some 18446744073709551615 := by
  decide

/-- `LLONG_MIN / -1` and `LLONG_MIN % -1` are undefined (6.5.5p6); so is
division by zero at any width (6.5.5p5). -/
theorem llong_min_div_ub :
    intArith .div true 64 (-9223372036854775808) (-1) = none ∧
      intArith .rem true 64 (-9223372036854775808) (-1) = none ∧
      intArith .div false 64 7 0 = none ∧ intArith .rem true 64 (-7) 2 = some (-1) := by
  decide

/-- A shift of a 64-bit value: by 63 defined, by 64 undefined (6.5.7p3);
unsigned left shifts discard the high bits. -/
theorem shift_64 :
    intArith .shl false 64 1 63 = some 9223372036854775808 ∧ intArith .shl false 64 1 64 = none ∧
      intArith .shl false 64 3 63 = some 9223372036854775808 ∧
      intArith .shr true 64 (-9223372036854775808) 63 = some (-1) := by
  decide

/-- **A signed left shift is GCC's two's complement** (c17-137): of a
negative value and past the sign bit, at 32, 64 and 128 bits
(`__int128`, in the semantics though not in the intake), the result
reduced into the type's range from either sign; a count of 0 is the
identity. A count that is negative, the width or above it is undefined
whatever the left operand's value, sign or signedness (6.5.7p3). -/
theorem shift_signed_gcc :
    intArith .shl true 64 (-1) 1 = some (-2) ∧ intArith .shl true 64 1 63 = some (-9223372036854775808) ∧
      intArith .shl true 64 3 63 = some (-9223372036854775808) ∧ intArith .shl true 64 (-1) 63 = some (-9223372036854775808) ∧
      intArith .shl true 32 1 31 = some (-2147483648) ∧ intArith .shl true 32 0x40000000 1 = some (-2147483648) ∧
      intArith .shl true 32 (-1) 1 = some (-2) ∧ intArith .shl true 32 0x7fffffff 1 = some (-2) ∧
      intArith .shl true 32 (-2147483648) 1 = some 0 ∧ intArith .shl true 32 0x40000001 2 = some 4 ∧
      intArith .shl true 32 (-2147483647) 1 = some 2 ∧ intArith .shl true 32 (-1) 0 = some (-1) ∧
      intArith .shl true 32 1 30 = some 1073741824 ∧
      intArith .shl true 64 1 64 = none ∧ intArith .shl true 64 1 65 = none ∧ intArith .shl true 64 1 (-1) = none ∧
      intArith .shl true 64 (-1) 64 = none ∧ intArith .shl true 32 1 32 = none ∧
      intArith .shl false 32 1 (-1) = none ∧ intArith .shl false 32 1 33 = none ∧
      intArith .shl true 32 0 32 = none ∧ intArith .shl true 32 (-1) (-1) = none ∧
      intArith .shl true 32 0 31 = some 0 ∧ intArith .shl true 32 0 (-1) = none ∧
      intArith .shl true 128 1 127 = some (-170141183460469231731687303715884105728) ∧
      intArith .shl true 128 (-1) 127 = some (-170141183460469231731687303715884105728) ∧
      intArith .shl true 128 1 128 = none ∧
      intArith .shl true 64 9223372036854775807 1 = some (-2) ∧
      intArith .shl true 64 (-9223372036854775808) 1 = some 0 ∧
      intArith .shl true 128 170141183460469231731687303715884105727 1 = some (-2) ∧
      intArith .shl true 128 (-170141183460469231731687303715884105728) 1 = some 0 := by
  decide

/-- Negation: of `LLONG_MIN` undefined (6.5p5); of an unsigned `long`,
modulo `2^64`. Complement acts on the representation (6.5.3.3p4). -/
theorem unary_64 :
    intUnary .neg true 64 (-9223372036854775808) = none ∧ intUnary .neg false 64 1 = some 18446744073709551615 ∧
      intUnary .bitNot true 64 0 = some (-1) := by
  decide

/-- Narrow operands are computed in `int` after the promotions (6.3.1.1p2):
`(unsigned char)255 + (unsigned char)1` is `256`, not `0`, and
`(short)-32768 * (short)-1` is `32768`. -/
theorem promoted_narrow :
    intArith .add true 32 (convInt T .uchar 255) (convInt T .uchar 1) = some 256 ∧
      intArith .mul true 32 (convInt T .short (-32768)) (-1) = some 32768 := by
  decide

/-- Bitwise operators on the representation (6.2.6.2p2), at 64 bits. -/
theorem bitwise_64 :
    intArith .bitAnd true 64 (-1) 255 = some 255 ∧
      intArith .bitXor false 64 18446744073709551615 1 = some 18446744073709551614 := by
  decide

/-- The ranges of the types (5.2.4.2.1, at the profile's widths), which
the intake's `Typed.constOk` asks of a constant (6.4.4.1p5). -/
theorem ranges :
    InRange T .ushort 65535 ∧ ¬ InRange T .ushort 65536 ∧ InRange T .llong (-9223372036854775808) ∧
      ¬ InRange T .ulong (-1) ∧ InRange T .schar (-128) := by
  decide

end VerifiedCC.C.SemTestsInts
