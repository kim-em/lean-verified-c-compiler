/* #1177: declares f (unused) with struct in holding a one-byte (packed)
   enumerated member, which the slice refuses in a linked declaration
   (CLinkCheck.enumUnitsOK; a multi-byte one is in since docs/design/ENUMS.md
   E3-i);
   clink-e2.c defines f with struct in incomplete, so the units link as C. */
enum __attribute__((packed)) e { A };
struct in { enum e k; };
struct out { struct in *p; };
void f(struct out *q);
int e1(void) { return 0; }
