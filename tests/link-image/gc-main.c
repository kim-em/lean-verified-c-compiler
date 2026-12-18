/* --gc-sections fixture (issue #244; original work, Apache-2.0): main
   calls gc-used.c's used and gc-partial.c's kept; nothing calls
   gc-unused.c, so a link with --gc-sections discards it whole. */
int used(int x);
int main(void) { return used(2); }
