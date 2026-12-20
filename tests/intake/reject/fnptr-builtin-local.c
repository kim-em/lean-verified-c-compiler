/* Outside the slice (original work, Apache-2.0): the address of a GNU
   builtin. GCC binds `__builtin_memcpy` as a value to the library's
   `memcpy`; lean-cc would refer to the builtin's own name (fn-ptr F3a's
   twentieth review).
   expect: slice.builtin */
void *__builtin_memcpy(void *, const void *, unsigned long);
typedef void *(*M)(void *, const void *, unsigned long);
int main(void) {
  M p = __builtin_memcpy;
  char a = 1, b = 0;
  p(&b, &a, 1);
  return b != 1;
}
