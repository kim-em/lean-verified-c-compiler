/* --gc-sections fixture (issue #244; original work, Apache-2.0),
   compiled by gcc: a main that calls gc-partial.c's kept, so that the
   only lean-cc unit the link keeps is one it keeps part of. */
int kept(int x);
int main(void) { return kept(5); }
