/* In the slice (original work, Apache-2.0): pointers to structures and
   unions converted from pointers to less aligned types, which
   Slice.checkCompCast refused until #755 PR 3 (these were
   tests/intake/reject/struct-char-roundtrip.c and struct-from-bytes.c):
   - a structure pointer converted to char * and back; C17 6.3.2.3p7
     defines it for a suitably aligned sp, the result comparing equal to
     the original;
   - a byte pointer to a structure object converted to a pointer to its
     type, also through const unsigned char *;
   - the same for a union object, read through its int member;
   - a static initialiser converting through char * (an address
     constant, C17 6.6p9);
   - a null pointer converted through char * to a structure pointer,
     still a null pointer (C17 6.3.2.3p3, p4).
   The addresses are the objects', so suitably aligned; the semantics
   checks the destination's alignment at the value (docs/C-SEMANTICS.md,
   c17-129). */
int putchar(int c);

struct S { int x; };
struct hdr { int len; int kind; };
union U { int i; char c; };

struct S s = { 3 };
struct hdr hd = { 5, 2 };
union U uu = { 6 };
unsigned char *bytes;
struct S *sp0 = (struct S *)(char *)&s;

int f(struct S *sp) { struct S *q = (struct S *)(char *)sp; return q->x + (q == sp); }
int g(void) { struct hdr *h = (struct hdr *)bytes; return h->len; }
int k(const unsigned char *b) { const struct hdr *h = (const struct hdr *)b; return h->kind; }
int u(unsigned char *b) { union U *q = (union U *)b; return q->i; }
int n(void) { struct S *q = (struct S *)(char *)(void *)0; return q == 0; }

int main(void) {
  bytes = (unsigned char *)&hd;
  putchar('0' + f(&s));
  putchar('0' + g());
  putchar('0' + k(bytes));
  putchar('0' + u((unsigned char *)&uu));
  putchar('0' + sp0->x);
  putchar('0' + n());
  putchar('\n');
  return 0;
}
