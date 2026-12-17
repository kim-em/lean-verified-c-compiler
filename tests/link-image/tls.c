/* A foreign object with thread-local storage (issue #290, item 2),
   compiled by gcc, linked with lean-cc's units: an initialized .tdata
   (one word holding an address, relocated by the loader), and a .tbss
   larger than what follows it in the image, so that ld gives the next
   sections .tbss's addresses. Original work, Apache-2.0. */
int tls_global = 4;
_Thread_local int tls_count = 3;
_Thread_local int *tls_ptr = &tls_global;
_Thread_local char tls_big[8192];
static _Thread_local int tls_local = 2;

int tls_bump(int x) {
  tls_big[x] += 1;
  tls_local += x;
  return *tls_ptr + tls_count + tls_big[x] + tls_local;
}
