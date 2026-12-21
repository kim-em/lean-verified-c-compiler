/* In the slice (original work, Apache-2.0): accesses through a
   type-changing pointer conversion written inline, which slice.pun
   refused until #361 P1 (Slice.checkCondArms):
   - an access wider than a byte through any spelling (Slice.wideChunk):
     a member of a structure reached through a cast of a void * or of an
     integer, an unsigned read through a cast of the address of an int
     member (C17 6.5p7 allows the corresponding unsigned type), under
     a conditional, and a store and compound assignment through one; the
     semantics reads an access's classification only for a byte access
     (Touch.Same; VerifiedCC/Frontend/PunFacts.lean);
   - a byte read through a chain of conversions and pointer arithmetic
     from a pointer read from an object (Slice.punBase), as siphash's
     SIP_U8TO64_LE((const unsigned char *)src + 8) spells it, classified
     as *p is (PunFacts.punBase_repr);
   - the same through &* (*&*(unsigned char *)p, (&*(unsigned char *)p)[i]),
     each pointer operand evaluated once;
   - a byte view of a variable of an integer type (Slice.varView), as zlib's
     endianness test *(unsigned char *)&endian spells it.
   Each value is printed in full, and the program's output compared with
   gcc's. */
int putchar(int c);

struct S { int a; long b; };
struct key { unsigned char k[16]; };

static struct S s = { 5, 7 };
static struct key key = { { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 } };

static int geta(void *v) { return ((struct S *)v)->a; }
static long getb(unsigned long n) { return ((struct S *)n)->b; }
static void seta(void *v, int x) { ((struct S *)v)->a = x; ((struct S *)v)->a += 1; }
static int pick(int k, int *p, void *v) { return *(k ? p : (int *)v); }

static unsigned long u8to64(const void *src) {
  return ((unsigned long)(((const unsigned char *)src + 8)[0]) << 0)
       | ((unsigned long)(((const unsigned char *)src + 8)[1]) << 8)
       | ((unsigned long)(((const unsigned char *)src + 8)[7]) << 56);
}

/* A byte read through *&* and through (&*...)[i] on a call's result
   (Slice.punBase's &* arm): the call is evaluated once per access (C17
   6.5.3.2p3: &*E is E, with E evaluated). */
static int calls;
static struct key *nextkey(void) { calls++; return &key; }
static int amp_star(void) {
  return *&*(unsigned char *)nextkey() + (&*(unsigned char *)nextkey())[3];
}

static int little(void) {
  unsigned endian = 1;
  return *(unsigned char *)&endian;
}

static void dec(long x) {
  if (x >= 10) dec(x / 10);
  putchar('0' + (int)(x % 10));
}

static void digit(long x) { dec(x); putchar(' '); }

int main(void) {
  int i = 9;
  digit(geta(&s));
  digit(getb((unsigned long)&s));
  seta(&s, 2);
  digit(s.a);
  digit(pick(1, &i, &s));
  digit(pick(0, &i, &s));
  digit((long)*(unsigned *)(void *)&s.a);
  unsigned long w = u8to64(&key);
  digit((long)(w & 0xff));
  digit((long)((w >> 8) & 0xff));
  digit((long)(w >> 56));
  digit(little());
  digit(amp_star());
  digit(calls);
  putchar('\n');
  return 0;
}
