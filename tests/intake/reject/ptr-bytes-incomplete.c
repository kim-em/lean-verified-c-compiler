/* Outside the slice: __builtin_memcpy through pointers to an incomplete
   structure, which another unit may complete with a pointer member
   (original work, Apache-2.0; decision 72, Codex rounds 8 and 12 of PR
   #279). With the completion struct O { int *p; }, the one-byte copy
   splits the pointer, so it could rebuild a pointer from bytes with an
   integer's provenance, possibly ambiguous (restriction 3).
   expect: slice.ptr-bytes */
struct O;
void cp(struct O *d, struct O *s) { __builtin_memcpy(d, s, 1); }
