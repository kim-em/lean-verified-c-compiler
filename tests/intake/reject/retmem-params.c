/* Outside the slice (original work, Apache-2.0): a definition whose structure result is
   returned in memory, with 22 INTEGER parameters besides the result's
   address (Bounds.tooMany counts the address; Quake Q5 PR 4).
   expect: bounds.params */
struct S { long a, b, c; };
struct S f(long a0, long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10,
           long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20,
           long a21) { struct S s; s.a = a0; s.b = a21; s.c = a10; return s; }
