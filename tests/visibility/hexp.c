/* Explicit visibility attributes on external definitions (issue #245):
   `hfun` and `hvar` are hidden by their attributes, `dvar` keeps the
   default by its own under -fvisibility=hidden, and `pvar` and `main`
   have no attribute, so the flag decides. */
__attribute__((visibility("hidden"))) int hfun(int x) { return x + 2; }
__attribute__((visibility("hidden"))) int hvar = 3;
__attribute__((visibility("default"))) int dvar = 4;
int pvar = 5;
/* 3 + 3 + 4 + 5 */
int main(void) { return hfun(1) + hvar + dvar + pvar; }
