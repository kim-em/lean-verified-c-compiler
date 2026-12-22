/* A second unit's declaration that gives the array of unknown size of
   inc-main.c a size (C17 6.2.7p3, the composite type): the environment's
   block is the declared size (issue #1207's PR 2). */
extern int a[3];
int second(void) { return a[1]; }
