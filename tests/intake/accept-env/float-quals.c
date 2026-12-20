/* The foreign component of accept/float-quals.c (original work,
   Apache-2.0): it reads through the pointers to const float and const
   double the unit passes, takes and returns const-qualified floating
   parameters, and calls back into the unit with such pointers and
   values, with no C library function. */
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
/* Writes through a plain pointer into an array the unit also views
   through a pointer to const double. */
void env_set(double *p, int i, double v) { p[i] = v; }
/* Calls back into the unit with a pointer to const double and a const
   float value. */
double env_cb(void) {
  static const double t[2] = {3.5, -1.0};
  const float h = 0.75f;
  static const double u[3] = {0.125, 0.25, 8.0};
  return unit_head(t + 1) + unit_twice(h) + *unit_tail(u, 3) + unit_half(5.0);
}
