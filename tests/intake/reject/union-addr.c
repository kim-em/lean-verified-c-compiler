/* Outside the slice (original work, Apache-2.0): the address of a
   union's byte member, kept in a pointer. The semantics takes a
   character access through a pointer as an access to the
   representation of whatever object holds the byte (C.lvRepr), so
   g.i = (*q = 1) is undefined there, where C17 defines it: q designates
   the member g.b[0], an object distinct from g.i (6.2.5p20), and 6.5p2
   makes only two unsequenced accesses to one scalar object undefined
   (docs/C-SEMANTICS.md, Known imprecisions, "A byte member reached
   through a pointer"; decision 72). The slice refuses taking the
   address of a union's member or of a subobject of one.
   expect: slice.union-addr */
union u { unsigned i; unsigned char b[4]; } g;
int main(void) {
  unsigned char *q = &g.b[0];
  g.i = (*q = 1);
  return 0;
}
