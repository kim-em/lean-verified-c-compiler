/* In the slice since fn-ptr F3d (original work, Apache-2.0): calls
   through pointers to variadic functions (C17 6.5.2.2p7: the trailing
   arguments after the default argument promotions; psABI §3.2.3, §3.5.7:
   %al an upper bound, at most 8, on the vector registers used; the
   compiler passes the exact number), to foreign functions
   compiled by gcc that read their trailing arguments with va_arg
   (accept-env/fnptr-va-env.c). What it shares with Quake's host_cmd.c
   (`void (*print)(char *fmt, ...)`, set to one of two printers and
   called): a pointer to a variadic function chosen at run time, called
   with a format and its values, and a `void` one. The pointers are
   received from the foreign side; the unit also calls each target
   directly, so the linked model has its block (a foreign function the
   units do not refer to has none, docs/C-SEMANTICS.md c17-151). The
   calls pass INTEGER arguments past the six registers (on the stack),
   `double`s up to the eight vector registers (the slice's bound on SSE
   arguments, Slice.maxSseArgs), a `float` and a `char` promoted
   (6.5.2.2p6), and pointers. Each value of a call is weighted by its
   position, and within each register class the values of a call
   differ, so a lost value, or two values of a class swapped, changes
   the output. */
int putchar(int c);

long (*gpick(int i))(const char *, ...);
long (*ggetmix(void))(double, const char *, ...);
void (*ggetlog(void))(const char *, ...);
long gsumA(const char *fmt, ...);
long gsumB(const char *fmt, ...);
long gmix(double x, const char *fmt, ...);
void glog(const char *fmt, ...);
long glogged(void);

static void put(long v) {
  char b[24];
  int i = 0;
  if (v < 0) { putchar('-'); v = -v; }
  do { b[i++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (i) putchar(b[--i]);
  putchar('\n');
}

struct out { long (*print)(const char *, ...); int tag; };

static long run(long (*p)(const char *, ...), int n) {
  return p("ii", n, n + 1);
}

int main(void) {
  int i;
  struct out o;
  long (*print)(const char *, ...);
  long (*mix)(double, const char *, ...) = ggetmix();
  float f = 1.25f;
  char c = 'A';
  for (i = 0; i < 2; i++) {
    print = gpick(i);
    put(print("idlp", 3, 2.5, 7L, "z"));
    put(print("iiiiiiii", 1, 2, 3, 4, 5, 6, 7, 8));
    put(print("dddddddd", 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0) % 1000003);
    put(print("didi", f, 3, 0.125, c) % 1000003);
    put(print(""));
    /* 22 INTEGER (the format and 21 ints) and 8 SSE arguments, 30 in
       all: the bounds are per class (Slice.checkVaArgs). */
    put(print("iiiiiiiiiiiiiiiiiiiiidddddddd", 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
              19, 20, 21, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0) % 1000003);
  }
  o.print = gpick(0);
  o.tag = 4;
  put(o.print("i", o.tag) + run(o.print, 5) + run(gpick(1), 2));
  put(mix(1.5, "ddddddd", 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0) % 1000003);
  put(mix(0.5, "liilii", 9L, 8, 7, 6L, 5, 4));
  {
    void (*log)(const char *, ...) = ggetlog();
    log("il", 6, 5L);
    log("d", 0.25);
    put(glogged());
  }
  /* The direct calls that give the targets their blocks. */
  put(gsumA("i", 1) + gsumB("i", 1) + gmix(1.0, "") );
  glog("");
  put(glogged());
  return 0;
}
