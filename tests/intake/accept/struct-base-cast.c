/* In the slice (original work, Apache-2.0), five conversions:
   - (struct base *)dp: a pointer to a structure converted to a pointer to
     its first member's structure type, whose alignment is not stricter
     (C17 6.7.2.1p15, 6.3.2.3p7);
   - opaque * -> char * -> opaque *: hide(&d) makes a struct opaque * of
     d's address through void *, bytes_of converts it to char *, and the
     cast back to struct opaque * compares equal to it;
   - at an odd address: c + 1 converted to struct opaque * directly and
     through void * gives equal pointers (no access through either);
   - (struct base *)&d in a static initializer, read through gp->tag;
   - (struct base *)&d as __builtin_memcpy's source, the copy read back
     (both admitted since #361's P2 removed Slice.checkBackCast).
   The C semantics takes an incomplete structure's alignment as 1
   (docs/C-SEMANTICS.md, "Incomplete pointees", more defined than C17);
   the intake compares no alignments, and admits these conversions. */
int putchar(int c);

struct base { int tag; };
struct derived { struct base b; long extra; };
struct opaque;

struct derived d = { { 7 }, 9 };
struct base *gp = (struct base *)&d;

int tag_of(struct derived *dp) { struct base *bp = (struct base *)dp; return bp->tag; }

struct opaque *hide(struct derived *dp) { return (struct opaque *)(void *)dp; }
char *bytes_of(struct opaque *o) { return (char *)o; }

int main(void) {
  int t = tag_of(&d);
  char *c = bytes_of(hide(&d));
  struct opaque *o = (struct opaque *)c;
  char *c1 = c + 1;
  struct opaque *o1 = (struct opaque *)c1;
  putchar('0' + t);
  putchar(o == hide(&d) ? 'y' : 'n');
  putchar(o1 == (struct opaque *)(void *)c1 ? 'y' : 'n');
  putchar((char *)o1 == c1 ? 'y' : 'n');
  struct base out;
  __builtin_memcpy(&out, (struct base *)&d, sizeof out);
  putchar('0' + gp->tag);
  putchar('0' + out.tag);
  putchar('\n');
  return 0;
}
