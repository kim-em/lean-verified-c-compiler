/* Outside the slice (original work, Apache-2.0; decision 72): an
   _Atomic type, which the driver's frontend profile refuses before
   elaboration (Driver/Frontend.lean, frontendProfile), here as an
   old-style parameter and an atomic structure.
   expect: profile.atomics (frontend) */
struct S { int a; };
_Atomic struct S g;
void f(x) _Atomic unsigned char x; { (void)x; }
