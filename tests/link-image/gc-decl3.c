/* --gc-sections fixture (issue #244; original work, Apache-2.0): a
   declaration of shared_v incompatible with gc-decl1.c's (C17 6.2.7p2),
   in a unit nothing refers to, which --gc-sections discards. */
extern long shared_v;
long decl3_read(void) { return shared_v; }
