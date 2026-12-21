/* Outside the slice (original work, Apache-2.0): an external function
   declared without a prototype and not defined in the unit; only
   definitions without one are in, of any linkage.
   expect: slice.function */
int f(); int g(void) { return f(); }
