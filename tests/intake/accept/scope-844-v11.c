/* In the slice (original work, Apache-2.0); issue #844, v11. The `mode`
   attribute applies in a type name (lean-c-frontend#351): `int` in QI
   mode is one byte, as GCC gives. The frontend before #351 ignored it
   (4). */
static unsigned long x = sizeof(int __attribute__((mode(QI))));
int main(void) { return x; }
