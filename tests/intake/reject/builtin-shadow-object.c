/* Rejected by the frontend (original work, Apache-2.0); issue #752,
   lean-c-frontend#477, its third reproducer. A local object named like a
   builtin hides it, so the call calls an int: GCC 14 refuses it ("called
   object is not a function", C17 6.5.2.2p1), as the pinned frontend now
   does (it took the call as the builtin's, 1, before #477).
   expect: expr.call (frontend) */
int main(void) { int __builtin_constant_p = 0; return __builtin_constant_p(1); }
