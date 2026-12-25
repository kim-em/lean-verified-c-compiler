/* #1177: declares f (unused) with struct in holding a 128-bit enumerated
   member (a GNU enumeration with a constant outside 64 bits), which the
   slice refuses in a linked declaration (CLinkCheck.enumUnitsOK; a
   multi-byte one is in since docs/design/ENUMS.md E3-i, a one-byte one
   since E5a);
   clink-e2.c defines f with struct in incomplete, so the units link as C. */
enum e { A = (__int128)1 << 70 };
struct in { enum e k; };
struct out { struct in *p; };
void f(struct out *q);
int e1(void) { return 0; }
