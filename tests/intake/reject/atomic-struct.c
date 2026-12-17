/* Outside the slice (original work, Apache-2.0; decision 72): an
   atomic structure, declared while incomplete and completed later (the
   one _Atomic in the file is the incomplete declaration's)
   (C17 6.2.5p27, 6.2.7p1), which the driver's frontend profile refuses
   during elaboration, before the slice check.
   expect: profile.atomics (frontend) */
struct S;
extern _Atomic struct S g;
struct S { int a; };
