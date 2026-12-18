/* --gc-sections fixture (issue #244; original work, Apache-2.0): its
   code is called (gc-pmain.c), its data is not referred to, so
   --gc-sections keeps .text and discards .data. */
int lonely[4] = {1, 2, 3, 4};
int kept(int x) { return x + 1; }
