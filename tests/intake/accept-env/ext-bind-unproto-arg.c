/* The foreign component of accept/ext-bind-unproto-arg.c (original work,
   Apache-2.0): an old-style `ext_klen` and a pointer to it. */
int ext_klen(s) char *s; { int n = 0; while (s[n]) n++; return n; }
int (*ext_klen_ptr(void))(char *s) { return ext_klen; }
