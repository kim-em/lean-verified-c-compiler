/* Outside the slice (original work, Apache-2.0): a structure pointer
   converted to char * and back. C17 6.3.2.3p7 defines it (the pointer is
   suitably aligned and compares equal to the original), but the intake
   judges a conversion to a structure or union pointer by its types alone:
   from a pointer other than void * to a pointee of a stricter alignment
   it is refused (Slice.checkCompCast; issue #361). Convert through
   void * instead.
   expect: slice.conv */
struct S { int x; };
int f(struct S *sp) { struct S *q = (struct S *)(char *)sp; return q->x; }
