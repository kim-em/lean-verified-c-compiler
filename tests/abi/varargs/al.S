/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/varargs/al.S: vmix_al, an entry to vmix (callee.c) that
   records the caller's %al (psABI 3.5.7: an upper bound on the vector
   registers a call to a variadic function uses) and then enters vmix
   with every register as it found it. */
	.text
	.globl vmix_al
	.type vmix_al, @function
vmix_al:
	movb %al, vmix_al_seen(%rip)
	jmp vmix
	.size vmix_al, .-vmix_al
	.section .note.GNU-stack,"",@progbits
