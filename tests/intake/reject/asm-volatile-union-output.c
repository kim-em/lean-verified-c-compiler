/* Outside the slice: an extended-asm register output to a union member
   that shares its bytes with a volatile member (original work,
   Apache-2.0). The C semantics judges a register output's store by the
   bytes (Step.asmRetVolUB), so "=r" (u.i) beside a volatile u.v is
   undefined there, stricter than C17 (docs/C-SEMANTICS.md); the slice
   refuses every asm statement, so no accepted program reaches it.
   expect: slice.asm */
union u { int i; volatile int v; };
int f(void) { union u x = {0}; __asm__("movl $1, %0" : "=r"(x.i)); return x.i; }
