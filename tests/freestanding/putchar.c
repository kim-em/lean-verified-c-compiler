/* The foreign C component of the freestanding (-nostdlib) links of the
   tests (original work, Apache-2.0): putchar, written to standard output
   with the write system call, unbuffered. Compiled by gcc with
   -ffreestanding; the C library's putchar writes the same bytes. */
int putchar(int c) {
  unsigned char b = (unsigned char)c;
  long r;
  __asm__ volatile ("syscall" : "=a"(r) : "a"(1L), "D"(1L), "S"(&b), "d"(1L) : "rcx", "r11", "memory");
  return r == 1 ? b : -1;
}
