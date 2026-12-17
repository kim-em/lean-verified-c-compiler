/* Outside the slice (original work, Apache-2.0): for direct array
   initialisation, an L-prefixed literal initialises only an array whose element type is compatible with a
   qualified or unqualified version of wchar_t (C17 6.7.9p15; u and U
   literals, char16_t and char32_t; const int w[] = L"ab" is valid), not
   merely of its width. On the x86-64 Linux target wchar_t is
   int, so unsigned int is incompatible. lean-c-frontend refuses it
   before either intake path (the AST carries no literal prefix):
   Slice.strArrOk for an automatic array and Slice.checkStaticInit for a
   static one see only the code units and rely on that.
   expect: init.string-type (frontend) */
unsigned int w[] = L"ab";
int f(void) { return w[0]; }
