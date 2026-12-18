/* Outside the slice (original work, Apache-2.0): a postfix ++ and an
   overflow builtin that writes its object, in one expression. GCC
   documents the builtin as a function, so it is sequenced as a call,
   and with respect to it i++ is a single evaluation (C17 6.5.2.4p2):
   i ends 5 or 6. The semantics lets the builtin run between the read of
   i++ and its deferred store, which leaves i 1 too, an outcome C17
   excludes under the profile's reading of GCC's builtins as callees (docs/C-SEMANTICS.md, Known imprecisions, "Callee-like
   builtins and deferred read-modify-write stores"; decision 72). The
   slice refuses __builtin_memcpy or an overflow builtin in a full
   expression with a ++, -- or compound assignment, other than at its
   root, of an lvalue the builtin may reach.
   expect: slice.builtin-rmw */
int main(void) {
  int i = 0;
  int r = i++ + __builtin_add_overflow(5, 0, &i);
  return 10 / (i - 1) + r;
}
