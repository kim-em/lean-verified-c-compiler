/* Outside the slice (original work, Apache-2.0): a structure pointer
   converted to char * and back. For a suitably aligned sp, C17 6.3.2.3p7
   defines it (the result compares equal to the original), but the intake
   compares only the pointee types' alignments: a conversion to a
   structure or union pointer from a pointer other than void * whose
   pointee is less aligned is refused (Slice.checkCompCast), a
   conservative refusal tracked in issue #361. For an sp known to be
   suitably aligned, convert through void * instead.
   expect: slice.conv */
struct S { int x; };
int f(struct S *sp) { struct S *q = (struct S *)(char *)sp; return q->x; }
