/* The foreign component of accept/va-poke.c (original work,
   Apache-2.0): writes gp_offset 16 into the caller's va_list through
   its parameter, a pointer to that list (C17 6.7.6.3p7), whose first
   member is the unsigned int gp_offset (psABI 3.5.7), and applies no
   va_arg (C17 7.16p3). */
void poke(__builtin_va_list ap) { *(unsigned *)ap = 16; }
