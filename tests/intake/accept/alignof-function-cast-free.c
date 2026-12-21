/* Original work, Apache-2.0; issue #980: the queries of
   driver-reject/alignof-function-neighbour.c without a cast, which
   driver.alignof-expr admits: of the address of a function declared
   aligned(32) (8) and of a function with no aligned attribute (1), as
   GCC 11 and 14 and the pinned frontend give them. The program exits 0
   when each query has GCC's value. */
void g(void) __attribute__((aligned(32)));
void f(void);
int main(void) {
  return (__alignof__(&g) != 8) | (__alignof__(f) != 1) << 1;
}
