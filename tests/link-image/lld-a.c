/* lld fixture (issue #244; original work, Apache-2.0): read-only tables
   (static and external), a pointer to read-only data and one to writable
   data, and a call into another unit; exits 0, printing 4. */
int putchar(int c);
static const int tab[5] = {3, 1, 4, 1, 5};
const int big[3] = {100, 200, 300};
const int *pbig = big;
int cnt;
int *pcnt = &cnt;
int sum(void);
int main(void) {
  int i = 0; int s = 0;
  while (i < 5) { s = s + tab[i]; i = i + 1; }
  *pcnt = s;
  putchar(48 + s % 10); putchar(10);
  return sum() + pbig[1] - 206 + cnt - 14;
}
