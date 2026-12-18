/* A hidden declaration whose only use is a discarded load (issue #245,
   round 8 of PR #469): gcc drops the load and emits no reference to `x`,
   so its link leaves ddef.c's definition default; lean-cc keeps the
   load, and its hidden reference would make the definition hidden. The
   image check refuses the link (ImageCheck.hiddenByReference). */
__attribute__((visibility("hidden"))) extern int x;
int main(void) { (void)x; return 0; }
