/* Original work, Apache-2.0. A write to a va_list between va_start and
   va_end is what a read after va_end sees (#1378; docs/C-SEMANTICS.md,
   row c17-1378-1): f starts ap, whose gp_offset is then 8 (one named
   INTEGER parameter), passes it to poke (accept-env/va-poke.c), which
   stores gp_offset 16 through it (C17 6.5.16.1p2 for the store's effect,
   7.16p3: poke applies no va_arg), then ends ap and reads gp_offset.
   va_end keeps the bytes as they are at the va_end, so the read gives
   16, not va_start's 8. lean-cc's program must print as gcc's, 16. */
int putchar(int);
void poke(__builtin_va_list ap);

static unsigned f(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, n);
  poke(ap);
  __builtin_va_end(ap);
  unsigned gp;
  __builtin_memcpy(&gp, ap, 4);
  return gp;
}

int main(void) {
  unsigned r = f(1, 2);
  putchar('0' + (int)(r / 10));
  putchar('0' + (int)(r % 10));
  putchar('\n');
  return 0;
}
