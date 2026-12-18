/* --gc-sections fixture (issue #244; original work, Apache-2.0). */
extern long shared_v;
long readv(void) { return shared_v; }
