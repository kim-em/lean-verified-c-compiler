/* Outside the slice (original work, Apache-2.0): the address of a
   function declared without a prototype and not defined in the unit;
   such a declaration is in only called directly with no arguments
   (Slice.unprotoDeclAddr: a pointer to a function type without a
   prototype is in the slice since fn-ptr F3e, but the declaration gives
   no parameter information for calls through the address).
   expect: slice.function */
void ping(); void (*fp)(void); int main(void) { fp = (void (*)(void))ping; return 0; }
