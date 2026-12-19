/* In the slice (original work, Apache-2.0); issue #844, v2. Array
   dimensions are elaborated in source order (lean-c-frontend#371): the
   packed enumeration declared in the first bound redeclares `N` as 2
   before the second bound reads it, so `x` is sizeof(char[1][2]), 2, as
   GCC gives. The frontend before #371 read the outer `N` (1). */
enum { N = 1 };
int f(void) {
    static unsigned long x = sizeof(char[sizeof(enum __attribute__((packed, unused)) { N = 2 })][N]);
    return x;
}
int main(void) { return f(); }
