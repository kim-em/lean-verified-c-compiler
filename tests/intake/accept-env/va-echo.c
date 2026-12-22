/* The foreign component of accept/va-echo.c (original work,
   Apache-2.0): returns its parameter, which on x86-64 is a pointer to the caller's
   va_list (an array parameter adjusts to a pointer, C17 6.7.6.3p7), so
   the result is an alias of the caller's list; it applies no va_arg. */
void *echo(__builtin_va_list ap) { return ap; }
