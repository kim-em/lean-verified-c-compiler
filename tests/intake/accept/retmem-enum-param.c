/* In the slice since Quake Q5 PR 4 with enum parameters (Enums E3-ii): a
   definition whose structure result is returned in memory, with an
   enumerated parameter and 20 long ones. The enumerated parameter is of
   class INTEGER (Slice.intCount), so with the result's address the
   definition has 22 INTEGER arguments, the most Bounds admits
   (Bounds.maxParams). retmem-enum-param-params.c, with one more, is
   refused. The result's address, e and a0 to a3 are passed in registers,
   a4 to a19 on the stack. Called from its foreign component,
   accept-env/retmem-enum-param.c (original work, Apache-2.0). */
enum E { E0, E1, E2 };
struct S { long a, b, c; };
struct S f(enum E e, long a0, long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9,
           long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19) {
  struct S s; s.a = (long)e; s.b = a19; s.c = a3 + 1000 * a4; return s;
}
