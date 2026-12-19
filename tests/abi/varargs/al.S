/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/varargs/al.S: vmix_al and vput_al, entries to vmix and vput
   (callee.c) that record the caller's %al, each in its own slot
   (vmix_al_seen, vput_al_seen), (psABI 3.5.7: an upper bound on the vector
   registers a call to a variadic function uses) and then enter the
   callee with every register as they found it. */
	.text
	.globl vmix_al
	.type vmix_al, @function
vmix_al:
	movb %al, vmix_al_seen(%rip)
	jmp vmix
	.size vmix_al, .-vmix_al
	.globl vput_al
	.type vput_al, @function
vput_al:
	movb %al, vput_al_seen(%rip)
	jmp vput
	.size vput_al, .-vput_al
	.section .note.GNU-stack,"",@progbits
