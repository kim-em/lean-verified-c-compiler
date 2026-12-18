/* Explicit hidden attributes on external definitions (issue #245):
   `hfun` and `hvar` are hidden by their attributes, whatever the flag,
   and `pvar` and `main` have no attribute, so the flag decides
   (hexpd.c: the default attribute). */
__attribute__((visibility("hidden"))) int hfun(int x) { return x + 2; }
__attribute__((visibility("hidden"))) int hvar = 3;
int pvar = 5;
/* 3 + 3 + 5 */
int main(void) { return hfun(1) + hvar + pvar; }
