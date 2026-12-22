/* In the slice since fn-ptr F3c (original work, Apache-2.0): pointers to
   functions with `float` and `double` parameters and results across the
   boundary with a foreign component (accept-env/fnptr-float-env.c,
   compiled by gcc; the values in %xmm registers, psABI §3.2.3). A
   function of the unit passed out as a parameter and called back (one
   with a `float` result and parameter beside an `int`, one with an `int`
   then a `double` parameter, so the classes are counted apart); a pointer
   to a function of the unit received back as a result and called; the
   address of a foreign function received as a result (the unit also
   calls it directly, so the linked model has its block; the unit does
   not take it itself, which a non-PIE compile refuses,
   [driver.fn-addr-nopie]), called through, compared with the same
   function's address received again (6.5.9p6) and passed back out, at
   `double` and at `float` (a 32-bit SSE value each way; one result
   discarded, 6.3.2.2p1, the call still counted by the foreign side);
   and a function of the unit taking a pointer to
   such a function, called back by the foreign side with its own. */
int putchar(int c);

double fmapd(double (*f)(double), double x);
float fmapf(float (*f)(float, int), float x, int n);
double fsum3(double (*f)(int, double), int n);
double fhalf(double x);
double (*fkeepd(double (*f)(double)))(double);
double (*fgethalf(void))(double);
float fnegf(float x);
float (*fgetneg(void))(float);
float fapplyf(float (*f)(float), float x);
int fnegcount(void);
double fvia(double (*g)(double (*)(double), double), double x);

static double sq(double x) { return x * x; }
static float scale(float x, int n) { return x * (float)n; }
static double add(int i, double h) { return i + h; }
static double uapply(double (*f)(double), double x) { return f(x) + 100; }

static void put(long v) {
  char b[24];
  int i = 0;
  if (v < 0) { putchar('-'); v = -v; }
  do { b[i++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (i) putchar(b[--i]);
  putchar('\n');
}

int main(void) {
  double (*k)(double) = fkeepd(sq);
  double (*h)(double) = fgethalf();
  put((long)fmapd(sq, 1.5 * 4));
  put((long)(fmapf(scale, 2.5f, 3) * 10));
  put((long)(fsum3(add, 3) * 10));
  put((long)k(7.0) + (long)h(84.0) + (long)fhalf(10.0) + (fkeepd(h) == h));
  put((long)fvia(uapply, 64.0));
  put((long)fmapd(fkeepd(h), 30.0));
  {
    float (*ng)(float) = fgetneg();
    (void)ng(1.0f);
    put(fnegcount());
    put((long)(ng(2.5f) * 4) + (long)fnegf(-3.0f));
    put((long)(fapplyf(ng, 6.0f) * 10) + 1000 * (fgetneg() == ng));
    put(fnegcount());
  }
  return 0;
}
