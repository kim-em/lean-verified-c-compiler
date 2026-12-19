/* Outside the slice: an automatic structure without an initialiser that
   could have been declared register (C17 6.3.2.1p2: its address never
   taken, never assigned), whose character member read would load an
   indeterminate byte with no pick on the Step.initIndet path (it reads
   zero on the Step.initAgg one; docs/C-SEMANTICS.md, c17-146)
   (original work, Apache-2.0).
   expect: slice.init */
struct s { unsigned char c; int i; };
int f(void) {
  struct s v;
  return v.c + 1;
}
