/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   Micro suite (docs/design/OPT.md, section 4.1): original work, not a
   workload. */
/* waitstatus STATUS-FILE EXE: run EXE (no arguments, this environment)
   as a child, write its wait status (decimal) to STATUS-FILE, or
   `exec-failed` if EXE could not be executed, or `spawn-failed` if the
   child could not be created (pipe2 or fork failing, before EXE runs),
   and exit as it did (128 + the signal for a signal; 127 for a failed
   exec; 125 for a failed spawn), each word followed by a newline.
   Failing after EXE ran exits 125: a failed wait4 writes nothing, and a
   failed or short write leaves at most part of a record, without its
   newline, which measure.py does not read as a status; a failed close
   after a full write can leave a complete record beside exit 125, which
   measure.py refuses on the exit status (perf passes it through). measure.py runs the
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

/* Write a status word to the status file, opened before the child is
   created, and exit with CODE (125 if the word cannot be written). */
static void report(long fd, const char *w, long n, long code) {
  if (sys(1, fd, (long)w, n, 0) != n || sys(3, fd, 0, 0, 0) != 0) quit(125);
  quit(code);
}

void entry(long *sp) {
  long argc = sp[0];
  char **argv = (char **)(sp + 1);
  char **envp = argv + argc + 1;
  if (argc != 3) quit(125);
  /* The status file is opened (close-on-exec) before the child exists,
     so a failure to create the child is reported as such. */
  long fd = sys(2, (long)argv[1], 01 | 0100 | 01000 | 02000000, 0600, 0); /* open O_WRONLY|O_CREAT|O_TRUNC|O_CLOEXEC */
  if (fd < 0) quit(125);
  /* A close-on-exec pipe tells a failed execve (a byte written) from a
     workload that ran and exited 127 (closed by the exec, nothing). */
  int fds[2];
  if (sys(293, (long)fds, 02000000, 0, 0) != 0) report(fd, "spawn-failed\n", 13, 125); /* pipe2 O_CLOEXEC */
  long pid = sys(57, 0, 0, 0, 0); /* fork */
  if (pid < 0) report(fd, "spawn-failed\n", 13, 125);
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
  if (failed) report(fd, "exec-failed\n", 12, 127);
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
