/* A foreign object whose .tdata needs 4-byte alignment and whose .tbss
   needs 64 (issue #290, item 2, the PR's fourth review): GNU ld may
   give its PT_TLS a p_vaddr that is not a multiple of p_align (only
   congruent to p_offset), which the loader keeps in each thread's
   block. Its constructor exits with status 95 unless the main thread's
   copy has its values and alignment, and then writes "ok" to the file
   VCC_TLS_MARK names. Original work, Apache-2.0. */
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>
_Thread_local int tls_small = 5;
_Thread_local _Alignas(64) char tls_wide[64];

__attribute__((constructor)) static void tls_align_check(void) {
  uintptr_t a = (uintptr_t)tls_wide;
  /* An optimization barrier: GCC would fold the alignment test to true. */
  __asm__ volatile("" : "+r"(a));
  if (tls_small != 5 || tls_wide[63] != 0 || a % 64 != 0) _exit(95);
  const char *mark = getenv("VCC_TLS_MARK");
  if (mark) {
    int fd = open(mark, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0 || write(fd, "ok", 2) != 2) _exit(96);
    close(fd);
  }
}
