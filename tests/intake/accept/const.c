/* In the slice: const and restrict (milestone 4, qualifiers). const
   objects (file scope, automatic, parameters, arrays and structures), pointers
   to const, const pointers, the qualification conversions of C17
   6.3.2.3p2 (char * to const char *, as an argument, by assignment, a
   cast and in ?:), restrict pointers, and calls through prototypes whose
   parameters' qualifiers differ from the definition's (compatible, C17
   6.7.6.3p15), and a write through a pointer with const cast away
   from a writable object (original work, Apache-2.0). */
const int k = 7;
static const unsigned char tab[5] = {1, 2, 3, 5, 8};
const long tentative;
struct pt { int x; int y; };
const struct pt origin = {3, 4};
static const struct pt pts[2] = {{1, 2}, {5, 6}};
int counter;
int *const pc = &counter;

static int len(const char *s) {
  int n = 0;
  while (*s) { s++; n++; }
  return n;
}

static int sum(const int *restrict a, int n) {
  int t = 0;
  for (const int *p = a; p < a + n; ++p) t += *p;
  return t;
}

static void copy(int *restrict d, const int *restrict s, const int n) {
  for (int i = 0; i < n; i++) d[i] = s[i];
}

static int ptsum(const struct pt *p) { return p->x + p->y; }

int deref(int *p);
int addk(int k, const char *s);
static const char name[3] = {4, 5, 0};
static int early(void) { return deref(&counter) + addk(1, name); }
int deref(int *const p) { return *p; }
int addk(const int k, const char *const s) { return k + s[0]; }

static const int *pick(int c, const int *a, int *b) { return c ? a : b; }

int main(void) {
  char buf[4];
  buf[0] = 'a'; buf[1] = 'b'; buf[2] = 'c'; buf[3] = 0;
  char *m = buf;
  const char *cm = m;
  const char *const ccm = buf;
  const int z = 3;
  const int arr[3] = {10, 20, 30};
  int w[3];
  copy(w, arr, 3);
  *pc = 2;
  const int *cp = (const int *)&counter;
  const struct pt local = {7, 8};
  int r = len(m) + len(cm) + len(ccm) + z + k + tab[4] + (int)tentative;
  struct pt mut = {9, 10};
  /* A struct pt * converted to const struct pt * (C17 6.3.2.3p2); 19
     taken back off below. */
  r += ptsum(&mut) - 19;
  r += sum(arr, 3) + sum(w, 3) + *cp + ptsum(&origin) + ptsum(&pts[1]) + ptsum(&local);
  r += *pick(0, &z, &counter) + *pick(1, &arr[1], w) + local.y + origin.x;
  r += early();
  /* Casting const away from a pointer to a writable object and writing
     through it is defined (C17 6.7.3p6 is about objects defined const). */
  *(int *)cp = 5;
  r += counter == 5 ? 0 : 1000;
  return r == 222 ? 0 : 1;
}
