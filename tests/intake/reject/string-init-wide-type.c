/* Outside the slice (original work, Apache-2.0): an L-prefixed literal
   initialises only an array whose element type is compatible with a
   qualified or unqualified version of wchar_t (C17 6.7.9p15; u and U
   literals, char16_t and char32_t; const int w[] = L"ab" is valid), not
   merely of its width. On the x86-64 Linux target wchar_t is
   int, so unsigned int is incompatible. lean-c-frontend refuses it, and
   Slice.strArrOk, which sees only the code units, relies on that.
   expect: init.string-type (frontend) */
unsigned int w[] = L"ab";
int f(void) { return w[0]; }
