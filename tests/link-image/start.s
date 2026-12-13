# The startup code of the linked-image check's tests (a foreign component):
# calls main and exits with its result. The return site is the environment's
# return label `__vcc_env_ret`.
	.text
	.globl _start
	.type _start, @function
_start:
	call main
	.globl __vcc_env_ret
__vcc_env_ret:
	movl %eax, %edi
	movl $60, %eax
	syscall
	.section .note.GNU-stack,"",@progbits
