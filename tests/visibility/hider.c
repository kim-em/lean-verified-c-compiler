/* A foreign (gcc) object that declares lean-cc's default-visibility
   `api` hidden: the linker merges the two to hidden, which the image
   check refuses (ImageCheck.visProblems). */
__attribute__((visibility("hidden"))) int api(int);
int hider(void) { return api(0); }
