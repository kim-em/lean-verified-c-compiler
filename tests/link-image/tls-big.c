/* A foreign object whose zero-filled thread-local array is above 4 GiB
   (issue #290, item 2, the PR's eighteenth review): its PT_TLS has
   p_filesz 0 and p_memsz 0x100000001. It is unreferenced: an access's
   TPOFF32 offset could not reach it. Original work, Apache-2.0. */
_Thread_local unsigned char tls_huge[0x100000001ULL];
