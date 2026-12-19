/* In the slice since fn-ptr F3b-i (original work, Apache-2.0): a
   parameter of type pointer to a pointer to a function (F3a's refusal,
   which followed pointers, CType.fnPtrHeld, is lifted). */
typedef int (*F)(int);
static int inc(int x) { return x + 1; }
static int take(F *pf) { return (*pf)(1); }
int main(void) { F f = inc; return take(&f) == 2 ? 0 : 1; }
