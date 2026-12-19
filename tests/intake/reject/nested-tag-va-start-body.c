/* Outside the slice (original work, Apache-2.0): a tag body in
   __builtin_va_start's second operand, which the frontend's stopgap class
   nested-tag-body refuses (lean-c-frontend#361), as
   nested-tag-va-start.c.
   expect: profile.nested-tag-body (frontend) */
enum { N = 2 };
int f(int n, ...) {
    __builtin_va_list ap;
    __builtin_va_start(ap, (enum { N = 3 }){0});
    __builtin_va_end(ap);
    return N + n;
}
int main(void) { return f(1); }
