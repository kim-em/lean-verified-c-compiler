/* Outside the slice (original work, Apache-2.0): a call with an
   argument of an external function declared without a prototype and not
   defined in the unit; a direct call of such a declaration is in only
   with no arguments (tests/intake/accept/unproto-noarg.c).
   expect: slice.call */
int f(); int g(void) { return f(1); }
