/* Outside the slice (original work, Apache-2.0): main declared
   _Noreturn. C17 6.7.4p4 forbids a function specifier in a declaration
   of main (a constraint); the closed start closedInitA gives such a
   program none (Linked.noInlineMain). GNU's noreturn attribute on main is
   refused the same way (the frontend records it as _Noreturn).
   expect: slice.function */
_Noreturn int main(void) { for (;;) {} }
