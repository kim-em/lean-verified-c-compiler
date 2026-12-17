/* A foreign object with thread-local storage (issue #290, item 2),
   compiled by gcc, linked with lean-cc's units: an initialized .tdata
   (one word holding an address, which the loader relocates in the PIE
   and the link resolves in the non-PIE), and a .tbss
   larger than what follows it in the image, so that ld gives the next
   sections .tbss's addresses. Before main, its constructor checks the
   main thread's copy (the relocated pointer, the initial value, the
   zero-filled tail) and exits with status 97 if it is wrong; when they
   are right it writes "ok" to the file VCC_TLS_MARK names, so that a run
   shows the check ran. tls_preinit takes the bounds of the empty
   .preinit_array, which GNU ld gives .tbss's index (the PR's eighteenth
   review). Original work, Apache-2.0. */
#include <fcntl.h>
#include <stdlib.h>
#include <unistd.h>
int tls_global = 4;
_Thread_local int tls_count = 3;
_Thread_local int *tls_ptr = &tls_global;
_Thread_local char tls_big[8192];
static _Thread_local int tls_local = 2;

extern void (*__preinit_array_start[])(void), (*__preinit_array_end[])(void);
void *tls_preinit(int end) { return end ? (void *)__preinit_array_end : (void *)__preinit_array_start; }

int tls_bump(int x) {
  tls_big[x] += 1;
  tls_local += x;
  return *tls_ptr + tls_count + tls_big[x] + tls_local;
}

__attribute__((constructor)) static void tls_check(void) {
  if (tls_ptr != &tls_global || *tls_ptr != 4 || tls_count != 3 || tls_big[8191] != 0 || tls_bump(100) != 4 + 3 + 1 + 102)
    _exit(97);
  const char *mark = getenv("VCC_TLS_MARK");
  if (mark) {
    int fd = open(mark, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0 || write(fd, "ok", 2) != 2) _exit(96);
    close(fd);
  }
}
