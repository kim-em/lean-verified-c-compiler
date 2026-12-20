/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/s3-22int-double/al.S: v_al, an entry to v (callee.c) that
   records the caller's %al (psABI 3.5.7: an upper bound on the vector
   registers a call to a variadic function uses) in v_al_seen, then
   enters v with every argument register as it found it. */
	.text
	.globl v_al
	.type v_al, @function
v_al:
	movb %al, v_al_seen(%rip)
	jmp v
	.size v_al, .-v_al
	.section .note.GNU-stack,"",@progbits
