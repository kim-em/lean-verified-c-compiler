/* Foreign component of accept/voidptr.c (original work, Apache-2.0): a
   bump allocator over a static pool (16-byte aligned, as malloc's results
   are) whose free does nothing, and a byte fill, using no C library
   function. The fill stores through a volatile pointer, so that gcc does
   not turn its loop into a call of memset. */
static _Alignas(16) unsigned char pool[4096];
static unsigned long used;

void *pool_alloc(unsigned long n) {
  n = (n + 15) & ~15ul;
  if (n > sizeof pool - used) return 0;
  void *p = pool + used;
  used += n;
  return p;
}

void pool_free(void *p) { (void)p; }

void *fill(void *p, int c, unsigned long n) {
  volatile unsigned char *b = p;
  for (unsigned long i = 0; i < n; i++) b[i] = (unsigned char)c;
  return p;
}
