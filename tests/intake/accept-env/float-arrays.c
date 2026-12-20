/* The foreign component of accept/float-arrays.c (original work,
   Apache-2.0): it fills, sums and indexes arrays through the pointers
   the unit passes, and calls back into the unit with such pointers, with no C library function. */
void env_fill(double *p, int n) {
  for (int i = 0; i < n; i++) p[i] = 0.25 * (i + 1);
}
double env_sum(double *p, int n) {
  double s = 0.0;
  for (int i = 0; i < n; i++) s += p[i];
  return s;
}
float *env_pick(float *a, int i) { return a + i; }
double *env_last(double *p, int n) { return p + n - 1; }
double *unit_mid(double *p, int n);
float unit_get(float *p, int i);
float *unit_at(float *p, int i);
/* Calls back into the unit with pointers to its arrays. */
double env_cb(double *p, int n) {
  float f[3] = {0.5f, 0.75f, 1.0f};
  return *unit_mid(p, n) + unit_get(f, 1) + *unit_at(f, 2);
}
