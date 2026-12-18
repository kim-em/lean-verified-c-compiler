/* Outside the slice (original work, Apache-2.0; decision 72): an
   _Atomic old-style parameter, whose incoming type the frontend records
   unpromoted (C17 6.5.2.2p6), which the driver's frontend profile
   refuses during elaboration, before the slice check.
   expect: profile.atomics (frontend) */
void f(x) _Atomic unsigned char x; { (void)x; }
