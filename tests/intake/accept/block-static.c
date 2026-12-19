/* In the slice since block-scope statics (original work, Apache-2.0): an
   object declared in a block with `static` (without `_Thread_local`,
   refused apart) has static storage duration
   (C17 6.2.4p3) and no linkage (6.2.2p6). It is one object for the whole
   execution, initialised once before startup, so it keeps its value
   between calls and is shared by recursive activations, and its address
   stays valid after the function returns. The frontend lifts it to a
   global `name.N` of the unit (labelled `tag.name.N`, Names.blockStatic):
   a counter, a recursion depth, a returned address, a const table, an
   address of one static in another's initialiser (with an offset too,
   6.6p9), an array from a string literal (6.7.9p14, p21), the same
   identifier in two functions and in two blocks of one, and a
   zero-initialised array. */
int putchar(int c);

static void print_int(int n) {
  if (n < 0) { putchar('-'); n = -n; }
  if (n >= 10) print_int(n / 10);
  putchar('0' + n % 10);
}

static int counter(void) {
  static int n = 40;
  return ++n;
}

static int deepest(int k) {
  static int depth;
  static int max;
  depth++;
  if (depth > max) max = depth;
  if (k > 0) deepest(k - 1);
  depth--;
  return max;
}

static int *cell(void) {
  static int x = 7;
  return &x;
}

static int digit_value(int i) {
  static const unsigned char table[] = { 3, 1, 4, 1, 5, 9, 2, 6 };
  return table[i & 7];
}

static int chained(void) {
  static int a = 5;
  static int *p = &a;
  *p += 1;
  return a;
}

static int offset(void) {
  static int arr[3] = { 10, 20, 30 };
  static int *q = &arr[1];
  return *q + q[1];
}

static int text_at(int i) {
  static char text[4] = "ab";
  return text[i];
}

static int same_a(void) { static int v = 100; return v++; }
static int same_b(void) { static int v = 200; return v++; }

static int blocks(int c) {
  int r = 0;
  if (c) { static int v = 1; r += v++; }
  else { static int v = 50; r += v++; }
  return r;
}

static int zeroed(int i) {
  static int hist[4];
  hist[i & 3]++;
  return hist[0] * 1000 + hist[1] * 100 + hist[2] * 10 + hist[3];
}

int main(void) {
  int i;
  print_int(counter()); putchar(' ');
  print_int(counter()); putchar(' ');
  print_int(counter()); putchar('\n');
  print_int(deepest(4)); putchar(' ');
  print_int(deepest(2)); putchar('\n');
  int *p = cell();
  *p = 12;
  print_int(*cell()); putchar('\n');
  for (i = 0; i < 8; i++) print_int(digit_value(i));
  putchar('\n');
  print_int(chained()); putchar(' ');
  print_int(chained()); putchar('\n');
  print_int(same_a()); putchar(' ');
  print_int(same_b()); putchar(' ');
  print_int(same_a()); putchar(' ');
  print_int(same_b()); putchar('\n');
  print_int(blocks(1)); putchar(' ');
  print_int(blocks(0)); putchar(' ');
  print_int(blocks(1)); putchar(' ');
  print_int(blocks(0)); putchar('\n');
  print_int(offset()); putchar(' ');
  print_int(text_at(1)); putchar(' ');
  print_int(text_at(3)); putchar('\n');
  for (i = 0; i < 7; i++) zeroed(i);
  print_int(zeroed(3)); putchar('\n');
  return counter() - 44;
}
