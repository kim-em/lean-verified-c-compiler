/* Outside the slice (original work, Apache-2.0): the address, taken by
   unary &, of a function declared without a prototype and not defined
   in the unit (C17 6.3.2.1p4: no decay, unproto-addr.c's case); a
   pointer to a function type without a prototype is outside the slice.
   expect: slice.type */
void ping(); void (*fp)(void); int main(void) { fp = (void (*)(void))&ping; return 0; }
