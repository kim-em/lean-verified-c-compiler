# A weak foreign `wfn`, tied with the weak `wfn` of the `weakCall` unit:
# linked before `weakCall.o` it wins, though our units come first in the
# link the separate-compilation statement describes (tests/link-image.sh;
# PR 18's fourth review).
	.text
	.weak wfn
	.type wfn, @function
wfn:
	movl $2, %eax
	ret
	.section .note.GNU-stack,"",@progbits
