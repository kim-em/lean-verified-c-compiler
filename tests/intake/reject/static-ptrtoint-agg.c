/* Outside the slice since #440 PR 3b (original work, Apache-2.0): a
   pointer-to-integer conversion of an address in a static initializer,
   as a structure member: the semantics' startup memory does not keep a
   new exposure it may make (Slice.checkStaticInit; here x has external
   linkage and is exposed at startup anyway, so the refusal is
   conservative).
   expect: slice.init */
int x;
struct S { unsigned long n; } s = { (unsigned long)&x };
