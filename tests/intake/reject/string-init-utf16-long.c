/* Outside the slice (original work, Apache-2.0): a UTF-16 literal one
   code unit too long for its array. U+1F600 is two code units, a
   surrogate pair in the target's UTF-16 encoding of char16_t (C17
   6.4.5p6, 6.10.8.2), whose successive units initialise
   successive elements (6.7.9p15), so it fits `unsigned short s[2]` with
   the null dropped (tests/intake/accept/string-init.c) but not s[1],
   where the second unit would initialise no element: the constraint of
   6.7.9p2.
   lean-c-frontend refuses it by default (see
   LeanCFrontend.Elab.stringInitFor?).
   expect: init.string-too-long (frontend) */
unsigned short s[1] = u"\U0001F600";
int f(void) { return s[0]; }
