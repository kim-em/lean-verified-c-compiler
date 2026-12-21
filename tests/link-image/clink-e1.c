/* #1177: declares f (unused) with struct in holding an enumerated member,
   which the slice refuses in a linked declaration (CLinkCheck.enumUnitsOK);
   clink-e2.c defines f with struct in incomplete, so the units link as C. */
enum e { A };
struct in { enum e k; };
struct out { struct in *p; };
void f(struct out *q);
int e1(void) { return 0; }
