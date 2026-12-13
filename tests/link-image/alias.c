/* `helper` and an alias of it, `helper2`: two foreign functions at one
   address, which the boundary cannot tell apart (tests/link-image.sh). */
long helper(long x) { return x + 1; }
long helper2(long x) __attribute__((alias("helper")));
