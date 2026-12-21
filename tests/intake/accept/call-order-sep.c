/* Original work, Apache-2.0. Pairs no call can separate (decision 72;
   docs/C-SEMANTICS.md, slice.call-order; Slice.NestedWrite): a call's
   body runs between two accesses only when it may follow one and
   precede the other (C17 6.5.2.2p10). The writes here are each after
   every call of their full expression, across a sequence point
   (5.1.2.3p3) or as the store of an operator whose operand holds the
   call (6.5.16p3), and the accesses beside them are to other objects,
   so this is defined. */
struct buf { char *b; unsigned long n, size; };
struct out { unsigned long a; };
struct sum { unsigned long c; };
static char store[8];
static int grows;
static unsigned long seen = 99;
static int grow(struct buf *B) { grows++; seen = B->n; B->size = sizeof store; return 1; }
static void add(struct buf *B, char c) {
  ((void)(B->n < B->size || grow(B)), (B->b[B->n++] = c));
}
static unsigned long seven(void) { return 7; }
static void both(struct out *s, struct sum *t) { s->a = t->c = seven(); }
int main(void) {
  struct buf B = { store, 0, 0 };
  struct out s = { 0 };
  struct sum t = { 0 };
  add(&B, 'a');
  add(&B, 'b');
  both(&s, &t);
  if (B.n != 2 || store[0] != 'a' || store[1] != 'b' || grows != 1 || seen != 0)
    return 1;
  if (s.a != 7 || t.c != 7)
    return 2;
  return 0;
}
