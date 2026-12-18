/* Outside the slice: a function the environment may call with a
   va_list parameter, outside the ABI relation's domain (DefCovered;
   original work, Apache-2.0).
   expect: slice.abi */
typedef __builtin_va_list va_list;
int cb(va_list ap) { return 0; }
