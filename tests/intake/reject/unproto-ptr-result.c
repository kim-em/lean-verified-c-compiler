/* Outside the slice (original work, Apache-2.0): a used function
   declared without a prototype, not defined in the unit, whose result is
   a pointer; a used such declaration is in only with an integer,
   floating or void result (Slice.unprotoDeclOk), whose type names no
   structure or union another unit's tables could give a meaning to (an
   unused one skips the check).
   expect: slice.function */
char *name(); int g(void) { return name() != 0; }
