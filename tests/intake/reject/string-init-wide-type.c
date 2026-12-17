/* Outside the slice (original work, Apache-2.0): a wide literal
   initialises only an array whose element type is compatible with
   wchar_t (C17 6.7.9p15), not merely of its width. On x86-64 wchar_t is
   int, so unsigned int is incompatible. lean-c-frontend refuses it, and
   Slice.strArrOk, which sees only the code units, relies on that.
   expect: init.string-type (frontend) */
unsigned int w[] = L"ab";
int f(void) { return w[0]; }
