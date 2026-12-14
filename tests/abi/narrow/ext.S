/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   tests/abi/narrow/ext.S: foreign callees of the unit under test
   (narrow.c) that check its outgoing narrow arguments. The psABI leaves
   the bits of a narrow argument above its width unspecified, but GCC and
   Clang callees may rely on the caller's extension to 32 bits (Clang -O2
   does), so the compiler under test extends each (docs/PROFILE.md,
   *Integers*). Each function compares the low 32 bits of every argument
   register with the expected extension and returns a mask with bit i set
   if argument i is wrong; the upper 32 bits are not looked at. */
	.text
	.macro	want reg, value, bit
	cmpl	$\value, \reg
	je	1f
	orl	$\bit, %eax
1:
	.endm
/* int x_ext(signed char a, unsigned char b, short c, unsigned short d,
             char e, unsigned f), called with (-5, 200, -30000, 60000, -3,
   4000000000): a negative signed value of each narrow width, an unsigned
   one with its top bit set. */
	.globl	x_ext
	.type	x_ext, @function
x_ext:
	xorl	%eax, %eax
	want	%edi, -5, 1
	want	%esi, 200, 2
	want	%edx, -30000, 4
	want	%ecx, 60000, 8
	want	%r8d, -3, 16
	want	%r9d, -294967296, 32
	ret
	.size	x_ext, .-x_ext
/* int x_ext2(unsigned char a, signed char b, unsigned short c, short d),
   called with (255, -128, 65535, -1): the extremes. */
	.globl	x_ext2
	.type	x_ext2, @function
x_ext2:
	xorl	%eax, %eax
	want	%edi, 255, 1
	want	%esi, -128, 2
	want	%edx, 65535, 4
	want	%ecx, -1, 8
	ret
	.size	x_ext2, .-x_ext2
/* int x_extb(_Bool a, _Bool b, _Bool c), called with (1, 0, 1): each 0
   or 1 in its low 32 bits (the psABI fixes bits 1 to 7; GCC callers
   extend to 32 bits, and Clang callees rely on it). */
	.globl	x_extb
	.type	x_extb, @function
x_extb:
	xorl	%eax, %eax
	want	%edi, 1, 1
	want	%esi, 0, 2
	want	%edx, 1, 4
	ret
	.size	x_extb, .-x_extb
	.section	.note.GNU-stack,"",@progbits
