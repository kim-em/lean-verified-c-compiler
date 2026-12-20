/* In the slice (original work, Apache-2.0): GNU statement expressions at
   statement position (Stmt.voidStmtExpr?), with no objects and no value:
   as the whole expression statement, under a conversion to void, and in
   the form glibc's assert takes in a GNU dialect, a comma after a
   (void) sizeof constant (the CHECK macro below is <assert.h>'s,
   spelled out, with its own failure function). Their statements are an
   if, loops, blocks with no objects, null statements and expression
   statements, another such statement expression among them. Its output
   is fixed (stmt-expr-void.stdout, exit 0). */
int putchar(int c);

static int failures;

static void fail(int line) {
  failures++;
  putchar('F');
  putchar('0' + line % 10);
  putchar('\n');
}

#define CHECK(expr) \
  ((void) sizeof ((expr) ? 1 : 0), __extension__ ({ if (expr) ; else fail(__LINE__); }))

static void put_int(int v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) put_int(v / 10);
  putchar('0' + v % 10);
}

static void line(int v) { put_int(v); putchar('\n'); }

static int sum_to(int n) {
  int s = 0, i = 0;
  ({ while (i < n) { i++; s += i; } });
  return s;
}

int main(void) {
  int x = 1;
  ({ x++; ; });
  line(x);
  (void)({ if (x == 2) x = 10; else x = 20; });
  line(x);
  CHECK(x == 10);
  CHECK(x == 11);
  ({ ({ x++; ; }); { x *= 2; } for (; x < 25; ) x++; ; });
  line(x);
  line(sum_to(4));
  (void)({ while (x > 20) { x--; } });
  line(x);
  line(failures);
  return 0;
}
