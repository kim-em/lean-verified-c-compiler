/* Outside the slice (original work, Apache-2.0): a designated
   initialiser of an automatic volatile-qualified object (or an array of
   volatile elements; a volatile member of an unqualified structure is
   left to the slice), here with a string member, is refused by the driver before the slice's string step
   (Driver/Frontend.lean; C17 6.7.9p19), even in layout order.
   expect: slice.volatile-designator */
struct S { char s[3]; int n; };
int f(void) {
  volatile struct S x = { .s = "ab", .n = 1 };
  return x.n;
}
