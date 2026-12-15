/* Outside the slice: a structure aligned beyond 16 bytes (original work, Apache-2.0).
   expect: slice1.align */
struct s { int a; } _Alignas(32) g;
