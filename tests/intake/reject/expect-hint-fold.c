/* Rejected by the frontend (original work, Apache-2.0); lean-c-frontend#400,
   issue #358. __builtin_expect whose hint has a side effect, of a value
   GCC may fold to a constant and then not evaluate the hint (x * 0 here):
   the pinned frontend refuses it rather than choose. A value that is an
   integer constant expression drops the hint, as GCC does; one GCC never
   folds keeps it (expect-hint.c).
   expect: unsupported.builtin-expect (frontend) */
long hint;
int x;
int main(void) {
  (void)__builtin_expect(x * 0, (hint = 1, 1L));
  return (int)hint;
}
