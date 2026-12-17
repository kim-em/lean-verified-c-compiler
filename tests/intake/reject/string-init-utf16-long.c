/* Outside the slice (original work, Apache-2.0): a UTF-16 literal one
   code unit too long for its array. U+1F600 is two code units, a
   surrogate pair, so it fits `unsigned short s[2]` with the null dropped
   (C17 6.7.9p15, tests/intake/accept/string-init.c) but not s[1]: the
   constraint of 6.7.9p2 counts code units, not characters.
   lean-c-frontend refuses it.
   expect: init.string-too-long (frontend) */
unsigned short s[1] = u"\U0001F600";
int f(void) { return s[0]; }
