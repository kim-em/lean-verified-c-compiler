/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   tests/abi/narrow/dirty.S: results of the narrow integer types with
   garbage in every bit of %rax above the result's width (psABI: those
   bits are unspecified). narrow.c declares them with their narrow
   result types. */
	.text
	.macro	dirty name, value
	.globl	\name
	.type	\name, @function
\name:
	movabsq	$\value, %rax
	ret
	.size	\name, .-\name
	.endm
	dirty	d_sc, 0x5bd1e99512345680	/* (signed char) -128 */
	dirty	d_uc, 0xa5a5a5a5a5a5a5c8	/* (unsigned char) 200 */
	dirty	d_c, 0x00000000000001fd		/* (char) -3 */
	dirty	d_s, 0xffff0000ffff8ad0		/* (short) -30000 */
	dirty	d_us, 0x123456789abcea60	/* (unsigned short) 60000 */
	dirty	d_u, 0xdeadbeefee6b2800		/* (unsigned) 4000000000 */
	dirty	d_i, 0x0000000188ca6c00		/* (int) -2000000000 */
	dirty	d_b, 0xfedcba9876543201		/* (_Bool) 1: bits 1 to 7 zero (psABI), garbage above */
	dirty	d_b0, 0x5555555555555500	/* (_Bool) 0 */
	.section	.note.GNU-stack,"",@progbits
