/* In the slice: conversions to _Bool, from integers and pointers (C17
   6.3.1.2), _Bool objects, results and promotion (original work,
   Apache-2.0). */
_Bool g = 7;
_Bool flag(int *p) { return p; }
_Bool nz(long x) { return x; }
int f(int *p) {
  _Bool b = (_Bool)p;
  _Bool c = 256;
  g = b + c;
  return p != 0 && (_Bool)p && g == 1 && nz(0) == 0 && flag(p) + b;
}
int main(void) {
  /* g's static initialiser (7 converted to _Bool is 1), read before f
     stores to it. */
  if (g != 1)
    return 9;
  int x = 0;
  int r = 10 * f(&x);
  r = r + f(0) + 100 * g + 1000 * nz(-1);
  /* A null pointer converts to 0, a non-null one to 1, observed directly
     (f(0) short-circuits). */
  int *np = 0;
  _Bool bn = np;
  if (flag(0) != 0 || bn != 0 || (_Bool)np != 0 || flag(&x) != 1)
    return 7;
  return r;
}
