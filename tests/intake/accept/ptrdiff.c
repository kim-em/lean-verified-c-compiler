/* In the slice since the ptr-diff PR (original work, Apache-2.0): pointer
   subtraction (C17 6.5.6p9), of type ptrdiff_t: two pointers into, or
   one past, the same array object (a scalar counting as one element),
   giving the difference of their subscripts. Element sizes 1, 2, 4, 8 and 12 (a structure); positive,
   negative and zero differences; one past the end minus the start; two
   pointers into an array member of a structure; a const pointee against
   an unqualified one; the result converted to int, compared, used in a
   condition (as a truth value, zero and nonzero) and in further
   arithmetic; operands that are calls; initialisers out of order, by a
   range designator, and naming the array initialised. Its
   output is fixed (ptrdiff.stdout, exit 0). */
int putchar(int c);

struct trio { int a; int b; int c; };
struct holder { char tag; int vals[5]; long tail; };

static char cs[8];
static short ss[6];
static int is[5];
static long ls[4];
static struct trio ts[3];
static struct holder h;

static void put_long(long v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) put_long(v / 10);
  putchar('0' + (int)(v % 10));
}

static void line(long v) { put_long(v); putchar('\n'); }

static int *at(int i) { return &is[i]; }
static const int *cat(int i) { return is + i; }

/* The distance from p to the first element equal to v, or to the end. */
static long find(const int *p, const int *end, int v) {
  const int *q = p;
  while (q != end && *q != v) q++;
  return q - p;
}

int main(void) {
  int i;
  for (i = 0; i < 5; i++) is[i] = 10 * i;
  /* Each element size, both ways round. */
  line(&cs[7] - &cs[2]);
  line(&cs[2] - &cs[7]);
  line(&ss[5] - ss);
  line(ss - &ss[5]);
  line(&is[4] - &is[1]);
  line(&is[1] - &is[4]);
  line(&ls[3] - &ls[0]);
  line(&ls[0] - &ls[3]);
  line(&ts[2] - &ts[0]);
  line(&ts[0] - &ts[2]);
  /* Zero, one past the end minus the start, one past the end minus
     itself, and a scalar as a one-element array (6.5.6p7). */
  line(&is[3] - &is[3]);
  line((is + 5) - is);
  line((ts + 3) - ts);
  line((is + 5) - (is + 5));
  line((&h.tail + 1) - &h.tail);
  /* An array member of a structure. */
  line(&h.vals[4] - &h.vals[0]);
  line(h.vals - (h.vals + 5));
  /* A const pointee against an unqualified one, and calls as operands. */
  line(cat(4) - at(1));
  line(at(0) - cat(3));
  /* The result converted to int, compared, in a condition, and in
     further arithmetic. */
  {
    int n = &is[4] - is;
    line(n);
    line(n * 2 + (&ls[2] - ls));
    if (&is[2] - is == 2) putchar('y'); else putchar('n');
    if (is - &is[2] < 0) putchar('y'); else putchar('n');
    if (&is[1] - is) putchar('y'); else putchar('n');
    if (&is[1] - &is[1]) putchar('y'); else putchar('n');
    putchar('\n');
  }
  /* Initialisers whose values are subtractions that read nothing: a GNU
     range designator storing one value twice, designators out of
     order, and a subtraction naming the array being initialised, with
     an implicit zero after it. */
  {
    long r[2] = {[0 ... 1] = &is[3] - is};
    long o[2] = {[1] = (is + 3) - (is + 1), [0] = (is + 4) - is};
    long z[2] = {z + 1 - z};
    line(r[0] + r[1]);
    line(o[0] * 10 + o[1]);
    line(z[0] * 10 + z[1]);
  }
  /* A scan: the distance to each value's first occurrence (5: not
     found), with 10 at indices 1 and 3, so the first is 1. */
  is[3] = 10;
  for (i = 0; i < 6; i++) line(find(is, is + 5, 10 * i + (i == 5)));
  return 0;
}
