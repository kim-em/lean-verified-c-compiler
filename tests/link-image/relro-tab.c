/* Foreign-RELRO fixture (issue #244; original work, Apache-2.0),
   compiled by gcc -fPIE: a global const object of relocated pointers,
   which a PIE places in .data.rel.ro; the test's -z relro link puts
   that under PT_GNU_RELRO. */
const char *const relro_tab[2] = { "a", "b" };
