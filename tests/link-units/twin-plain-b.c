/* With twin-plain-a.c (fn-ptr F3b-ii; original work, Apache-2.0): its
   `struct S` twin, named by no function type. */
int printf(const char *, ...);
struct S { long b; };
struct S sb = { 2 };
int geta(void);
int main(void) { printf("%ld\n", sb.b + geta()); return 0; }
