# `helper` as an untyped assembly label (STT_NOTYPE): a call of it still
# needs a declared contract (tests/link-image.sh; PR 18's second review).
	.text
	.globl helper
helper:
	leaq 1(%rdi), %rax
	ret
	.section .note.GNU-stack,"",@progbits
