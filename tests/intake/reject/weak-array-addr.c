/* Outside the slice (original work, Apache-2.0; decision 72): the
   address of an element of an unresolved weak array, which the ELF
   linker gives as null plus the offset and the semantics makes
   undefined (arithmetic on a null pointer; docs/C-SEMANTICS.md, weak).
   In a function body, so execution reaches the arithmetic (in a static
   initialiser the resolution check refuses it, ResolveOK.nullTyped).
   The intake refuses the weak declaration it uses.
   expect: slice.attribute */
extern int xs[2] __attribute__((weak));
int *f(void) { return &xs[0]; }
