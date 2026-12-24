/* In the slice (original work, Apache-2.0): the witness of #1404
   (docs/C-SEMANTICS.md c17-1356-1). The first call of the external `f`
   passes a `void (*)(void)`; a later call, through a pointer converted to
   `void (*)(void (*)(int))`, passes a `void (*)(int)`. The foreign `f`
   (accept-env/ext-bind-nested-proto.c) takes a `void (*)()`, compatible
   with both, so both calls are defined (C17 6.5.2.2p9, 6.7.6.3p15). The
   semantics records the calls, not the first call's choice of definition
   (`C.ExtDefAgrees`, `Mem.extCalls`), so the second call is defined
   there too (`SemTestsExtDef.ext_nested_proto_both`). The foreign
   `fcalls` counts the calls that reached `f` with a pointer, so the
   output shows that both ran. */
int putchar(int);
void f(void (*)(void));
void (*getf(void))(void);
int fcalls(void);
static void g(void) { }
static void h(int x) { (void)x; }
int main(void) {
  f(g);
  ((void (*)(void (*)(int)))getf())(h);
  putchar('0' + fcalls());
  putchar('\n');
  return 0;
}
