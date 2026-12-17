/* Outside the slice: __builtin_memcpy through pointers to an incomplete
   structure, which another unit may complete with a pointer member
   (original work, Apache-2.0; decision 72, Codex round 8 of PR #279).
   The copy could rebuild a pointer from bytes with an integer's
   provenance, possibly ambiguous (restriction 3).
   expect: slice.ptr-bytes */
struct O;
void cp(struct O *d, struct O *s) { __builtin_memcpy(d, s, 8); }
