/* In the slice since string-literal expressions (original work,
   Apache-2.0): a literal designates its array object of static storage
   duration (C17 6.4.5p6), the unit's read-only object `.str.N`
   (`Compile.Lower.strGlobal`, emitted at the label `tag..str.N`),
   converted to a pointer to its first element (6.3.2.1p3): through a
   pointer, indexed, discarded, walked to its terminating null and passed
   as an argument; and its size (6.5.3.4p4, no conversion). */
int putchar(int c);

static void print(const char *s) {
  while (*s) { putchar(*s); s++; }
}

static int f(void) { const char *p = "hi"; (void)"ab"; return p[1] + "xyz"[2]; }

int main(void) {
  print("hello, world\n");
  const char *q = "second line\n";
  print(q);
  if (f() != 'i' + 'z') return 1;
  if (sizeof("abc") != 4) return 2;
  return "exit"[0] - 'e';
}
