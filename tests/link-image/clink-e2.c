/* #1177: defines f with struct in incomplete (see clink-e1.c). */
struct in;
struct out { struct in *p; };
void f(struct out *q) { }
