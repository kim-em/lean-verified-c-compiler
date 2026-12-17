/* Outside the slice (original work, Apache-2.0): a cast of a pointer to
   its own type, which the frontend makes an identity cast conversion.
   expect: slice.conv */
int f(int *p) { return *(int *)p; }
