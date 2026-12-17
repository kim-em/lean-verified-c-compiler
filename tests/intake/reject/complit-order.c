/* Outside the slice: a compound literal whose designators are out of
   member order, whose stores the semantics may not make in list order
   (original work, Apache-2.0; decision 72; docs/C-SEMANTICS.md,
   initialiser order).
   expect: slice.expr */
struct S { int x; int y; };
int f(void) { return (struct S){.y = 2, .x = 1}.x; }
