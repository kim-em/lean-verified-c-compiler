/* Foreign component of accept/trap.c (original work, Apache-2.0): mark
   writes one character to standard output with the write system call,
   unbuffered, so that it is out before the program traps. */
void mark(int c) {
  unsigned char b = (unsigned char)c;
  long r;
  __asm__ volatile ("syscall" : "=a"(r) : "a"(1L), "D"(1L), "S"(&b), "d"(1L) : "rcx", "r11", "memory");
  (void)r;
}
