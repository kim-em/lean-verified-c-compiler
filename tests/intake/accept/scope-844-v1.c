/* In the slice (original work, Apache-2.0); issue #844, v1. The scope of
   the block-scope `a` begins after its declarator (C17 6.2.1p7), so the
   designator's `sizeof a[0]` names the local `char a[]`, not the global
   `int a[4]`: the array has 2 elements, and GCC returns 2. The pinned
   frontend before lean-c-frontend#371 typed the designator first and
   read the global's element size (4), giving 5. */
int a[4];
int f(void) {
    static char a[] = { [sizeof a[0]] = 1 };
    return sizeof a;
}
int main(void) { return f(); }
