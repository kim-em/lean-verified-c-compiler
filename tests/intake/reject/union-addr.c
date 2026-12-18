/* Outside the slice (original work, Apache-2.0): the address of a
   union's byte member, kept in a pointer. The semantics takes a
   character access through a pointer as an access to the
   representation of whatever object holds the byte (C.lvRepr), so
   g.i = (*q = 1) is undefined there, where C17 defines it: q designates
   the member g.b[0], an object distinct from g.i (6.2.5p20), and 6.5p2
   makes undefined only a side effect on a scalar object unsequenced
   with another side effect on it or a value computation using its value
   (docs/C-SEMANTICS.md, Known imprecisions, "A byte member reached
   through a pointer"; decision 72). The slice refuses taking the
   address of a union's member or of a subobject of one, except where
   it is dereferenced directly: in *(&g.b[0]), &g.b[0] is g.b + 0
   (6.5.3.2p3, & of a subscript) and the * designates the element
   (6.5.3.2p4), a form the semantics recognises by its syntax. The
   pointer stored in q still designates the element in C17, but the
   semantics, classifying the access by its lvalue's syntax, loses it.
   expect: slice.union-addr */
union u { unsigned i; unsigned char b[4]; } g;
int main(void) {
  unsigned char *q = &g.b[0];
  g.i = (*q = 1);
  return 0;
}
