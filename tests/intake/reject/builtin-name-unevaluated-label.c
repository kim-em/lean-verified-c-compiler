/* Outside the slice (original work, Apache-2.0): the __asm__ label form
   of builtin-name-unevaluated.c, in the operand of __builtin_constant_p.
   Refused by the driver's check of the syntax tree alone
   (Driver.BuiltinNames).
   expect: slice.builtin */
int main(void) {
  return __builtin_constant_p(({ extern int x __asm__("__builtin_abs"); 1; }));
}
