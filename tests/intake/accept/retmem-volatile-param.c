/* In the slice since the third volatile flip (original work, Apache-2.0):
   a volatile parameter of a definition whose structure result is returned
   in memory (Quake Q5 PR 4, #1397 item 8). Called from its foreign
   component, accept-env/retmem-volatile-param.c. */
struct S { long a, b, c; };
struct S f(volatile long x) { struct S s; s.a = x; s.b = x + 1; s.c = x + 2; return s; }
