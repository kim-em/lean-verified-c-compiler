/* --gc-sections fixture (issue #244; original work, Apache-2.0): calls
   a foreign function (gc-fext.c); nothing calls it, so --gc-sections
   discards it whole, and the foreign function with it. */
int ext_f(int x);
int ucall(int x) { return ext_f(x); }
