/* Outside the slice (original work, Apache-2.0): an overflow predicate
   (__builtin_add_overflow_p) evaluated at run time, whose semantics the
   slice does not give (one in a constant expression is folded by
   lean-c-frontend, tests/intake/accept/overflow-forms.c).
   expect: slice.builtin */
int f(int a, int b) { return __builtin_add_overflow_p(a, b, (int)0); }
