/* Outside the slice since #440 PR 3b (original work, Apache-2.0): a
   pointer-to-integer conversion of an object's address retained in a
   static initializer, refused conservatively by the slice. Since
   milestone 12's RC-1 the driver's Driver.BoolInit scan lets the
   identifier through (it refuses only conversions to _Bool), so the
   slice's refusal is the one reported.
   expect: slice.init */
int x;
unsigned long t = (unsigned long)&x;
