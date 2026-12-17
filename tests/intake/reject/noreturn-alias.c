/* Outside the slice (original work, Apache-2.0): a function alias
   declared _Noreturn whose target is not. f calls t directly, which
   GNU C lets return; the model's resolution would carry the alias's
   _Noreturn promise (C17 6.7.4p8, a promise of the declaration reached
   through the alias) onto t, so the link check refuses such a program
   (ResolveOK.aliasNoreturn: it is unlinkable; docs/C-SEMANTICS.md,
   alias). This fixture covers the intake's own refusal of the alias
   attribute.
   expect: slice.attribute */
int t(void) { return 0; }
_Noreturn int a(void) __attribute__((alias("t")));
int f(void) { return t(); }
