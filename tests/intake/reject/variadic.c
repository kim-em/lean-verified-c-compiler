/* Outside the slice (original work, Apache-2.0): a variadic definition.
   Calls of variadic functions are in the slice (the varargs calls slice);
   defining one, with va_start and va_arg, is a later slice
   (Slice.checkFunction).
   expect: slice.function */
int first(int n, ...) { return n; }
