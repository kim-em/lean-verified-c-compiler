/* Outside the slice: a compound literal whose designators are out of
   member order, evaluated again in its lifetime (6.5.2.5p15), whose
   initialiser reads the earlier instance: .y = p->x reads the earlier
   x if it is evaluated before the write of x, and the new one after,
   which the semantics' layout-order stores may decide differently from
   list order (original work, Apache-2.0; decision 72;
   docs/C-SEMANTICS.md, initialiser order).
   expect: slice.expr */
struct S { int x; int y; };
int f(void) {
  int n = 0, r = 0;
  struct S *p = 0;
again:
  p = &(struct S){.y = p ? p->x : -1, .x = n++};
  r = p->y;
  if (n < 2)
    goto again;
  return r;
}
