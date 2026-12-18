/* Outside the slice, conservatively: a symbol attribute the frontend
   drops after a pointer declarator's '*' (original work, Apache-2.0).
   Under the default -fno-common (the only mode lean-cc accepts) GCC
   emits an ordinary .bss definition of x with or without it (it matters
   only when it keeps an explicit 'common' from taking effect); it is
   refused with the other symbol attributes written there.
   expect: slice.placement-attribute */
int * __attribute__((nocommon)) x;
int main(void) { return x == 0; }
