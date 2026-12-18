/* Hidden declarations whose every use is discarded (issue #245): the
   value of `(void)&x` is not used (C17 6.8.3p2), so neither gcc nor
   lean-cc refers to `x` or `y` in the object, and lean-cc leaves their
   undefined symbols default (GNU ld would require a definition of an
   undefined hidden one even with no relocation to it). */
__attribute__((visibility("hidden"))) extern int x;
__attribute__((visibility("hidden"))) extern int y[2];
int main(void) { (void)&x; (void)y; return 0; }
