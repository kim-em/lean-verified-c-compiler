/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   parameter of type pointer to a pointer to a function (the check
   follows pointers, CType.fnPtrHeld).
   expect: slice.type */
typedef int (*F)(int);
static int inc(int x) { return x + 1; }
static int take(F *pf) { return (*pf)(1); }
int main(void) { F f = inc; return take(&f) == 2 ? 0 : 1; }
