/* Original work, Apache-2.0. A foreign function's alias of a va_list,
   read after va_end (#1378; docs/C-SEMANTICS.md, row c17-1378-1): f
   passes ap to echo (accept-env/va-echo.c, which returns it, C17 7.16p3:
   echo applies no va_arg), ends ap, and reads its 24 bytes through the
   alias. The semantics' va_end keeps the bytes, as GCC's does, so they
   are those from before it: gp_offset 8 (one named INTEGER parameter),
   and reg_save_area a pointer that is not null. lean-cc's program must
   print as gcc's, 111. */
int putchar(int);
void *echo(__builtin_va_list ap);

static int f(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, n);
  unsigned char before[24];
  __builtin_memcpy(before, ap, 24);
  void *alias = echo(ap);
  __builtin_va_end(ap);
  unsigned char after[24];
  __builtin_memcpy(after, alias, 24);
  int same = 1;
  for (int i = 0; i < 24; i++)
    if (before[i] != after[i])
      same = 0;
  void *reg;
  __builtin_memcpy(&reg, (unsigned char *)alias + 16, sizeof reg);
  unsigned gp;
  __builtin_memcpy(&gp, alias, 4);
  return same * 100 + (reg != 0) * 10 + (gp == 8u);
}

int main(void) {
  int r = f(1, 2, 3);
  putchar('0' + r / 100);
  putchar('0' + r / 10 % 10);
  putchar('0' + r % 10);
  putchar('\n');
  return 0;
}
