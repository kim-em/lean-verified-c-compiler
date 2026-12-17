/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   Micro suite (docs/design/OPT.md, section 4.1): original work, not a
   workload. */
/* waitstatus STATUS-FILE EXE: run EXE (no arguments, this environment)
   as a child, write its wait status (decimal) to STATUS-FILE, or
   `exec-failed` if EXE could not be executed, and exit as it did (128 +
   the signal for a signal; 127 for a failed exec). measure.py runs the
   profiled workload under it, since perf stat exits 0 for a workload
   killed by a signal. Without the C library (x86-64 Linux system calls
   only), so the instructions it adds to the profiled count are a few
   hundred, not the dynamic loader's and libc's start-up. */
typedef unsigned long u64;

static long sys(long n, long a, long b, long c, long d) {
  long r;
  register long r10 __asm__("r10") = d;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10) : "rcx", "r11", "memory");
  return r;
}

static void quit(long code) { for (;;) sys(60, code, 0, 0, 0); }

void entry(long *sp) {
  long argc = sp[0];
  char **argv = (char **)(sp + 1);
  char **envp = argv + argc + 1;
  if (argc != 3) quit(125);
  /* A close-on-exec pipe tells a failed execve (a byte written) from a
     workload that ran and exited 127 (closed by the exec, nothing). */
  int fds[2];
  if (sys(293, (long)fds, 02000000, 0, 0) != 0) quit(125); /* pipe2 O_CLOEXEC */
  long pid = sys(57, 0, 0, 0, 0); /* fork */
  if (pid < 0) quit(125);
  if (pid == 0) {
    char *args[2] = {argv[2], 0};
    sys(3, fds[0], 0, 0, 0);
    sys(59, (long)argv[2], (long)args, (long)envp, 0); /* execve */
    sys(1, fds[1], (long)"x", 1, 0);
    quit(127);
  }
  sys(3, fds[1], 0, 0, 0);
  int status = 0;
  if (sys(61, pid, (long)&status, 0, 0) != pid) quit(125); /* wait4 */
  char b;
  long failed = sys(0, fds[0], (long)&b, 1, 0) == 1; /* read */
  long fd = sys(2, (long)argv[1], 01 | 0100 | 01000, 0600, 0); /* open O_WRONLY|O_CREAT|O_TRUNC */
  if (fd < 0) quit(125);
  if (failed) {
    if (sys(1, fd, (long)"exec-failed\n", 12, 0) != 12 || sys(3, fd, 0, 0, 0) != 0) quit(125);
    quit(127);
  }
  char buf[16];
  int n = 0;
  u64 v = (unsigned)status;
  char tmp[16];
  do { tmp[n++] = (char)('0' + v % 10); v /= 10; } while (v);
  for (int i = 0; i < n; i++) buf[i] = tmp[n - 1 - i];
  buf[n++] = '\n';
  if (sys(1, fd, (long)buf, n, 0) != n || sys(3, fd, 0, 0, 0) != 0) quit(125);
  if ((status & 0x7f) == 0) quit((status >> 8) & 0xff);
  quit(128 + (status & 0x7f));
}

__asm__(".globl _start\n_start:\n\tmov %rsp, %rdi\n\tand $-16, %rsp\n\tcall entry\n\thlt\n");
