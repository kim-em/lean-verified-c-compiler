# A minimal static executable with none of our labels (no `__vcc_env_ret`):
# `--loader-only` checks it without a model (tests/link-image.sh; PR 18's
# third review).
	.text
	.globl _start
_start:
	movl $60, %eax
	xorl %edi, %edi
	syscall
	.section .note.GNU-stack,"",@progbits
