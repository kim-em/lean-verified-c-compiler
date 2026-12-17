/* Outside the slice (original work, Apache-2.0; decision 72): GCC's
   buffer form of __atomic_load on _Bool, which the semantics has no
   rule for yet (a program reaching it is stuck, where C17 7.17.7.2
   defines the load), and which the driver's frontend profile refuses
   during elaboration, before the slice check. The source holds the
   byte 2, which GCC's byte copy keeps (C17 6.2.6.1p4-5), read back
   through a character access.
   expect: profile.atomics (frontend) */
_Bool x, out;
int f(void) {
  *(unsigned char *)&x = 2;
  __atomic_load(&x, &out, 0);
  return *(unsigned char *)&out;
}
