/* Outside the slice since #440 PR 3b (original work, Apache-2.0): a
   pointer-to-integer conversion of an address in a static initializer,
   as a structure member: the semantics' startup memory does not keep the
   exposure it makes (Slice.checkStaticInit).
   expect: slice.init */
int x;
struct S { unsigned long n; } s = { (unsigned long)&x };
