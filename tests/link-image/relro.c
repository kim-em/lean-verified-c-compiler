/* PR 21's fourth review: an ordinary gcc PIC object with a const pointer
   in .data.rel.ro, which get-main.c does not reference. Linked statically
   with -z relro (no program interpreter), the file has a PT_GNU_RELRO
   header that nothing applies: the image passes. */
int relro_z;
int *const relro_q = &relro_z;
