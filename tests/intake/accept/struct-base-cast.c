/* In the slice (original work, Apache-2.0): a pointer to a structure
   converted to a pointer to its first member's structure type, whose
   alignment is not stricter (C17 6.7.2.1p15, 6.3.2.3p7;
   Slice.checkCompCast admits it), and a round trip of a structure
   pointer through void * to a pointer to an incomplete structure, then to
   char * and back from char * to the incomplete structure: the C
   semantics takes an incomplete structure's alignment as 1
   (docs/C-SEMANTICS.md, "Incomplete pointees", more defined than C17),
   and so does the intake. */
int putchar(int c);

struct base { int tag; };
struct derived { struct base b; long extra; };
struct opaque;

struct derived d = { { 7 }, 9 };

int tag_of(struct derived *dp) { struct base *bp = (struct base *)dp; return bp->tag; }

struct opaque *hide(struct derived *dp) { return (struct opaque *)(void *)dp; }
char *bytes_of(struct opaque *o) { return (char *)o; }

int main(void) {
  int t = tag_of(&d);
  char *c = bytes_of(hide(&d));
  struct opaque *o = (struct opaque *)c;
  putchar('0' + t);
  putchar(o == hide(&d) ? 'y' : 'n');
  putchar('\n');
  return 0;
}
