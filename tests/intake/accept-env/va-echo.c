/* The foreign component of accept/va-echo.c (original work,
   Apache-2.0): returns the va_list it is passed, applying no va_arg. */
void *echo(__builtin_va_list ap) { return ap; }
