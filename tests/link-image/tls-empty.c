/* A foreign object with GCC's zero-length thread-local array (issue
   #290, item 2, the PR's eighteenth review): GNU ld drops its empty
   .tbss and emits no PT_TLS, but keeps the size-0 STT_TLS symbol, with
   another section's index. Original work, Apache-2.0. */
_Thread_local int tls_none[0];
void *tls_none_at(void) { return tls_none; }
