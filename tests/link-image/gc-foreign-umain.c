/* --gc-sections fixture (issue #244; original work, Apache-2.0),
   compiled by gcc: a main that calls gc-used.c's used, for a
   freestanding link whose main is not checked. */
int used(int x);
int main(void) { return used(2); }
