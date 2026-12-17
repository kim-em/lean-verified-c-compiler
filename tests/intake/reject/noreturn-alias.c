/* Outside the slice (original work, Apache-2.0; decision 72): a
   function alias declared _Noreturn whose target is not, which the
   semantics' resolution would make _Noreturn on every call of the
   target (docs/C-SEMANTICS.md, alias). The intake refuses the alias
   attribute, and the _Noreturn declaration.
   expect: slice.attribute */
int t(void) { return 0; }
_Noreturn int a(void) __attribute__((alias("t")));
int f(void) { return t(); }
