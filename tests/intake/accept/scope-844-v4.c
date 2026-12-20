/* In the slice (original work, Apache-2.0); issue #844, v4. The operand
   of a parenthesised `__builtin_constant_p` declares `struct S` in the
   scope of the function body's outer block, in source order
   (lean-c-frontend#344), so the inner
   block's `struct S { int m; }` declares a new type: `P` points to the
   outer one, the types are not compatible, and `x` is 1, as GCC gives.
   The frontend before #344 gave 2.
   (`x` is automatic: a static initialiser with a scope hazard is the
   driver's refusal, driver.bool-init.) */
int f(void) {
    (void)(__builtin_constant_p)(sizeof(struct S *));
    {
        typedef struct S *P;
        struct S { int m; };
        unsigned long x = sizeof(char[1 + __builtin_types_compatible_p(P, struct S *)]);
        return x;
    }
}
int main(void) { return f(); }
