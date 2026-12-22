/* The foreign component of tests/intake/accept/fnptr-float-env.c
   (original work, Apache-2.0): functions taking and returning pointers
   to functions with `float` and `double` parameters and results, which
   they call, and calling back a function of the unit with one. */
volatile double fenv_seen;
/* In the one-callback wrappers, a store after the callback keeps gcc
   from making it a sibling call (see accept-env/fnptr-env.c); fsum3's
   loop accumulates after each of its calls. */
double fmapd(double (*f)(double), double x) { double r = f(x); fenv_seen = r; return r; }
float fmapf(float (*f)(float, int), float x, int n) { float r = f(x, n); fenv_seen = r; return r; }
double fsum3(double (*f)(int, double), int n) {
  double s = 0;
  for (int i = 0; i < n; i++) s = 10 * s + f(i, 0.5);
  fenv_seen = s;
  return s;
}
double fhalf(double x) { return x / 2; }
double (*fkeepd(double (*f)(double)))(double) { return f; }
double (*fgethalf(void))(double) { return fhalf; }
double fvia(double (*g)(double (*)(double), double), double x) { double r = g(fhalf, x); fenv_seen = r; return r; }
static int fneg_calls;
float fnegf(float x) { fneg_calls++; return -x; }
float (*fgetneg(void))(float) { return fnegf; }
int fnegcount(void) { return fneg_calls; }
float fapplyf(float (*f)(float), float x) { float r = f(x); fenv_seen = r; return r; }
