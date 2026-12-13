/* A large foreign .bss (4 GiB) in a small file: the check must not
   enumerate its bytes (tests/link-image.sh). */
char big[1L << 32];
