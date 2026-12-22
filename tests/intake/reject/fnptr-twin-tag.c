/* Outside the slice (original work, Apache-2.0; decision 72): a
   file-scope `struct S` and a block-scope `struct S` with other members
   are twins by their tag alone (Slice.compTwin): the foreign unit
   tests/intake/reject-env/fnptr-twin-tag.c defines `f` with a pointer to
   a `struct S` it only declares, compatible with both (C17 6.2.7p1: the
   members are compared only for types completed in both units), so the
   call through the cast is defined in C17 (gcc's program prints "ok").
   The semantics, comparing the two entries as distinct types, would make
   it undefined; the cast's type is refused (slice.fnptr-twin), and
   tests/run.sh checks both.
   expect: slice.fnptr-twin */
struct S { int a; };
void f(struct S *);
int main(void) {
  struct S { long b; } t = {0};
  ((void (*)(struct S *))f)(&t);
  return 0;
}
