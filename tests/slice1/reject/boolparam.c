/* Outside the slice: a definition with a _Bool parameter, whose
   conversion at entry the proof does not yet follow (original work,
   Apache-2.0). A declaration with one is in the slice.
   expect: slice1.type */
_Bool g(_Bool b);
int f(_Bool b) { return b; }
