/* The foreign component of accept/float-quals.c (original work,
   Apache-2.0): it reads through the pointers to const float and const
   double the unit passes, takes named const floating parameters,
   returns a const double result, and calls back into the unit with
   pointers into the unit's own arrays and with const floating values,
   one callback's result declared const float, with no C library
   function. */
double env_dot(const double *a, const double *b, int n) {
  double s = 0.0;
  for (int i = 0; i < n; i++) s += a[i] * b[i];
  return s;
}
const float *env_max(const float *p, int n) {
  const float *m = p;
  for (int i = 1; i < n; i++) if (p[i] > *m) m = p + i;
  return m;
}
double env_scale(const double x, const float k) { return x * k; }
double unit_head(const double *p);
float unit_twice(const float x);
const double *unit_tail(const double *p, int n);
double unit_half(const double x);
const float unit_cq(const float x);
/* Writes through a plain pointer into an array the unit also views
   through a pointer to const double. */
void env_set(double *p, int i, double v) { p[i] = v; }
/* Calls back into the unit with pointers into the unit's arrays cbt and
   cbu, passed as T and U (so that each pointer has the unit's block) and a const float value. */
double env_cb(const double *t, const double *u) {
  const float h = 0.75f;
  return unit_head(t + 1) + unit_twice(h) + *unit_tail(u, 3) + unit_half(5.0);
}
/* A const double result, computed with the unit's const float one. */
const double env_cq(const double x) { const float k = unit_cq(4.0f); return x * k; }
