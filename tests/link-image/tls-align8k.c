/* A foreign object whose .tdata needs 8192-byte alignment, above the
   page (issue #290, item 2, the PR's eighteenth review): its PT_TLS has
   p_align 8192. Its constructor exits with status 95 unless the main
   thread's copy has its value and alignment, and then writes "ok" to
   the file VCC_TLS_MARK names. Original work, Apache-2.0. */
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>
_Thread_local _Alignas(8192) int tls_page = 6;

__attribute__((constructor)) static void tls_align8k_check(void) {
  uintptr_t a = (uintptr_t)&tls_page;
  /* An optimization barrier: GCC would fold the alignment test to true. */
  __asm__ volatile("" : "+r"(a));
  if (tls_page != 6 || a % 8192 != 0) _exit(95);
  const char *mark = getenv("VCC_TLS_MARK");
  if (mark) {
    int fd = open(mark, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0 || write(fd, "ok", 2) != 2) _exit(96);
    close(fd);
  }
}
