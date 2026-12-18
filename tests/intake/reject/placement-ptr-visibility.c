/* Outside the slice, conservatively: a symbol attribute the frontend
   drops after a pointer declarator's '*' (original work, Apache-2.0).
   GCC 11.5 and 14 ignore visibility there, with a warning, and so x keeps
   default visibility; it is refused like the other symbol attributes
   written there, which GCC can honour there.
   expect: slice.placement-attribute */
int * __attribute__((visibility("hidden"))) x;
int main(void) { return x == 0; }
