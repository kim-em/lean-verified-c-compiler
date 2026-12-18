/* A system header with a hidden declaration and no definition that
   refers to it: nothing for the pruning to remove (the control of
   pruned-f.c and pruned-g.c). */
__attribute__((visibility("hidden"))) extern int x;
