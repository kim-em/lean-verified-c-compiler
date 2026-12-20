/* Outside the slice (original work, Apache-2.0): a named tag reference in
   __builtin_va_start's second operand, which the frontend's stopgap class
   nested-tag-body refuses (lean-c-frontend#361; in C23 the operand is
   discarded with its declarations, and in C17 it is elaborated to check
   C17 7.16.1.4p4's last named parameter). The driver's frontend profile
   selects the class.
   expect: profile.nested-tag-body (frontend) */
int f(int n, ...) {
    __builtin_va_list ap;
    __builtin_va_start(ap, sizeof(struct S *));
    __builtin_va_end(ap);
    return n;
}
int main(void) { return f(1); }
