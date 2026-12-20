/* Outside the first slice (original work, Apache-2.0).
   expect: slice.static
   The conditional's test designates `missing`, a function with internal
   linkage that is never defined (C17 6.9p3). The flattened initialiser
   keeps only `impl`, but the retained typed one refers to `missing`. */
typedef int (*F)(int);
static int missing(int);
static int impl(int x) { return x + 1; }
static F p = missing ? impl : 0;
int main(void) { return p(1) - 2; }
