/* --gc-sections fixture (issue #244; original work, Apache-2.0),
   compiled by gcc: reads gc-donly.c's data. */
extern int donly[];
int main(void) { return donly[1]; }
