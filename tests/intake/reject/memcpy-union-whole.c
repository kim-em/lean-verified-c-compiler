/* Outside the slice: a __builtin_memcpy operand converted from the
   address of a whole union that has a volatile member (original work,
   Apache-2.0). The C semantics' addrObjP names all of `u` for
   `(int *)&u`, having no composite table to pick a member, so the copy
   is judged by every volatile part of `u` and meets `u.v`, stricter than
   C17 when `u.s` is the member stored (docs/C-SEMANTICS.md;
   memcpy_union_cast_whole); the slice keeps volatile members out
   (Slice.memberOk), so no accepted program makes the copy.
   expect: slice.type */
union u { struct { int x; } s; volatile int v; };
int f(void) { union u u = {0}; int j = 1; __builtin_memcpy((int *)&u, &j, 4); return j; }
