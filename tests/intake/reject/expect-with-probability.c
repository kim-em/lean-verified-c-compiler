/* Rejected by the frontend (original work, Apache-2.0).
   __builtin_expect_with_probability is not among the builtins the pinned
   lean-c-frontend supports (GCC 9 and later accept it).
   expect: unsupported.builtin (frontend) */
int main(void) {
  int x = 1;
  return __builtin_expect_with_probability(x, 1, 0.9) - 1;
}
