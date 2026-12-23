/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): the second call is through a
   pointer to a function whose parameter is a pointer to a function
   (`void (*)(void (*)(int))`, Slice.checkIndirectRigid). The foreign
   unit tests/intake/reject-env/ext-bind-nested-proto.c defines
   `void f(void (*p)())`, compatible with both calls' types (C17 6.5.2.2p9,
   6.7.6.3p15), so both are defined (gcc's program prints "ok"). Without
   a contract type the semantics fixes `f`'s type at its first call, and
   may fix `void (void (*)(void))`, against which the second call is
   undefined. tests/run.sh checks both.
   expect: slice.call */
int puts(const char *);
void f(void (*)(void));
void (*getf(void))(void);
static void g(void) { }
static void h(int x) { (void)x; }
int main(void) {
  f(g);
  ((void (*)(void (*)(int)))getf())(h);
  puts("ok");
  return 0;
}
