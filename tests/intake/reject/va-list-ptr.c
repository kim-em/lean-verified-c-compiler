/* Outside the slice (original work, Apache-2.0): a pointer to a va_list
   object, `&ap` (a `struct __va_list_tag (*)[1]`, an array operand of
   `&` not decaying, C17 6.3.2.1p3), and a `va_list *` parameter. The
   pointers to arrays of other structures are in since the
   arrays-of-structures unblocker; access to a `va_list` through a
   pointer waits for a later varargs item.
   expect: slice.va-list-ptr */
typedef __builtin_va_list va_list;
void use(va_list *p);
int f(int n, ...) {
  va_list ap;
  use(&ap);
  return n;
}
