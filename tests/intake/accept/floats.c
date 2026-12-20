/* In the slice with floats (#692): float and double objects, parameters
   and results, their arithmetic, comparisons, conversions and compound
   assignments (original work, Apache-2.0). */
static double sq(double x) { return x * x; }
double g = 2.5;
int main(void) {
  float f = 1.5f;
  double d = sq(g) + f;
  if (!(d > 7.0 && d < 8.0)) return 1;
  int i = (int)d;
  d += 0.25;
  return i == 7 && d == 8.0 ? 0 : 2;
}
