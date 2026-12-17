/* Outside the slice (original work, Apache-2.0): a function alias
   declared _Noreturn whose target is not. The link check refuses such
   a program (ResolveOK.aliasNoreturn: it is unlinkable, so no
   execution of t meets the alias's _Noreturn promise, C17 6.7.4p8;
   docs/C-SEMANTICS.md, alias); this fixture covers the intake's own
   refusal of the alias attribute.
   expect: slice.attribute */
int t(void) { return 0; }
_Noreturn int a(void) __attribute__((alias("t")));
int f(void) { return t(); }
