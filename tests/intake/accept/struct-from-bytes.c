/* In the slice (original work, Apache-2.0): pointers to structures
   converted from pointers to less aligned types, which Slice.checkCompCast
   refused until #755 PR 3 (these were tests/intake/reject/
   struct-char-roundtrip.c and struct-from-bytes.c):
   - a structure pointer converted to char * and back; C17 6.3.2.3p7
     defines it for a suitably aligned sp, the result comparing equal to
     the original;
   - a byte pointer to a structure object converted to a pointer to its
     type, also through const unsigned char *.
   The semantics checks the destination's alignment at the value
   (docs/C-SEMANTICS.md, c17-129). */
int putchar(int c);

struct S { int x; };
struct hdr { int len; int kind; };

struct S s = { 3 };
struct hdr hd = { 5, 2 };
unsigned char *bytes;

int f(struct S *sp) { struct S *q = (struct S *)(char *)sp; return q->x + (q == sp); }
int g(void) { struct hdr *h = (struct hdr *)bytes; return h->len; }
int k(const unsigned char *b) { const struct hdr *h = (const struct hdr *)b; return h->kind; }

int main(void) {
  bytes = (unsigned char *)&hd;
  putchar('0' + f(&s));
  putchar('0' + g());
  putchar('0' + k(bytes));
  putchar('\n');
  return 0;
}
