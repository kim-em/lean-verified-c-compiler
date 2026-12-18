/* --gc-sections fixture (issue #244; original work, Apache-2.0): with
   gc-decl2.c, two declarations of shared_v whose types are not
   compatible (C17 6.2.7p2), which the source link check refuses. */
int shared_v = 1;
