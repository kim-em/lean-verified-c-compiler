/* Outside the slice since #440 PR 3b (original work, Apache-2.0): a
   pointer-to-integer conversion the frontend retains in a static
   initializer, here of a null pointer (no identifier, so the driver's
   Driver.BoolInit check does not come first); refused conservatively.
   expect: slice.init */
long t = (long)(int *)0;
