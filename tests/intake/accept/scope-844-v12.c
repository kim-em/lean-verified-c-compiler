/* In the slice (original work, Apache-2.0); issue #844, v12.
   `__builtin_types_compatible_p` ignores the qualifiers of array elements
   as GCC does (lean-c-frontend#352): 1. The frontend before #352 gave 0. */
static int x = __builtin_types_compatible_p(const int[3], int[3]);
int main(void) { return x; }
