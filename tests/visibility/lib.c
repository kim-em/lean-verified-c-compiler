/* The definition of api.c's `helper`, hidden by its attribute (with or
   without -fvisibility=hidden), and an internal `twice2` with a
   visibility attribute, which GCC ignores on an internal symbol: it
   stays LOCAL DEFAULT (issue #245). */
static __attribute__((visibility("hidden"))) int twice2(int x) { return x + x; }
__attribute__((visibility("hidden"))) int helper(int x) { return x + 1 + twice2(0); }
