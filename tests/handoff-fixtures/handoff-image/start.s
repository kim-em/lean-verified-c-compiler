# The foreign component of the Handoff image fixture (tests/lean/HandoffImage.lean):
# the startup code calls the compiled f and exits with status 0; the return site is
# the environment's return label __vcc_env_ret; g is the foreign function f calls
# (no arguments, it returns at once).
	.text
	.globl _start
	.type _start, @function
_start:
	call f
	.globl __vcc_env_ret
__vcc_env_ret:
	xorl %edi, %edi
	movl $60, %eax
	syscall
	.size _start, .-_start
	.globl g
	.type g, @function
g:
	ret
	.size g, .-g
	.section .note.GNU-stack,"",@progbits
