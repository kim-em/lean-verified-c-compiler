/* A foreign (gcc) object that declares lean-cc's default-visibility
   `api` hidden: the linker merges the two to hidden, which the image
   check refuses: as a visibility mismatch where api stays global (a
   non-PIE), as a default definition made local where the linker
   localises it (a PIE: defaultLocalized). */
__attribute__((visibility("hidden"))) int api(int);
int hider(void) { return api(0); }
