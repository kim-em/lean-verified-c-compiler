/* --gc-sections fixture (issue #244; original work, Apache-2.0). */
long readv(void);
int main(void) { return (int) readv(); }
