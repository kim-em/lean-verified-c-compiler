/* Foreign component of accept/trap.c (original work, Apache-2.0): mark
   writes one character to standard output with the write system call,
   unbuffered, so that it is out before the program traps. It first makes
   the process not dumpable (prctl, PR_SET_DUMPABLE 0), by the system call
   too, since the freestanding link has no C library: the trap then starts
   no core-dump helper, and still ends the process by its signal
   (docs/TESTING.md, *Deliberate crashes and the core-dump helper*). mark
   runs before the trap, and repeating the call is harmless. */
void mark(int c) {
  unsigned char b = (unsigned char)c;
  long r;
  __asm__ volatile ("syscall" : "=a"(r) : "a"(157L), "D"(4L), "S"(0L) : "rcx", "r11", "memory");
  __asm__ volatile ("syscall" : "=a"(r) : "a"(1L), "D"(1L), "S"(&b), "d"(1L) : "rcx", "r11", "memory");
  (void)r;
}
