/* A foreign object with a thread-local section named like a C
   identifier (issue #290, item 2, the PR's thirteenth review), whose
   bounds it takes: GNU ld defines __start_my_tls and __stop_my_tls,
   STT_NOTYPE symbols of size 0 in that section, at its first address
   and at its end; and its default script's __tdata_start (the PR's
   seventeenth review), a hidden STT_NOTYPE marker at .tdata's first
   address, local once linked. Original work, Apache-2.0. */
__attribute__((section("my_tls"))) _Thread_local int tls_v = 1;
_Thread_local int tls_w = 2;
extern char __start_my_tls[];
extern char __stop_my_tls[];
extern char __tdata_start[];
char *tls_tdata(void) { return __tdata_start; }
char *tls_start(void) { return __start_my_tls; }
char *tls_stop(void) { return __stop_my_tls; }
int tls_get(void) { return tls_v; }
