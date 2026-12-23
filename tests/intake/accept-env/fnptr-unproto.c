/* The foreign component of tests/intake/accept/fnptr-unproto.c (original
   work, Apache-2.0): an old-style definition with a `char *` parameter,
   which the unit calls through `int (*)(char *)` with a `void *` argument
   (converted as by assignment, C17 6.5.2.2p7) and with a `char *` one,
   and a prototyped one it calls through a pointer to a function type
   without a prototype converted back to its own, with `int *` arguments,
   each reached through a function returning a pointer to it (and called
   directly by the unit, which declares both). */
int ext_klen(s) char *s; { int n = 0; while (s[n]) n++; return n; }
long ext_diff(int *a, int *b) { return a - b; }
int (*ext_klen_ptr(void))(char *s) { return ext_klen; }
long (*ext_diff_ptr(void))(int *a, int *b) { return ext_diff; }
