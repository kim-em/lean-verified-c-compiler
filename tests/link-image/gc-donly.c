/* --gc-sections fixture (issue #244; original work, Apache-2.0): data
   alone, which gc-foreign-dmain.c reads, so the only local anchor the
   link keeps is a .data one. */
int donly[2] = {1, 6};
