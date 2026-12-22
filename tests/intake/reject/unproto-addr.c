/* Outside the slice (original work, Apache-2.0): the address of a
   function declared without a prototype and not defined in the unit;
   such a declaration is in only called directly with no arguments, and
   a pointer to a function type without a prototype is outside the slice.
   expect: slice.type */
void ping(); void (*fp)(void); int main(void) { fp = (void (*)(void))ping; return 0; }
