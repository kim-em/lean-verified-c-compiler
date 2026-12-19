/* Outside the slice since #440 PR 3b (original work, Apache-2.0): a
   pointer-to-integer conversion the frontend retains in a static
   initializer, here of a null pointer; refused conservatively (an
   object's address: static-ptrtoint-obj.c).
   expect: slice.init */
long t = (long)(int *)0;
