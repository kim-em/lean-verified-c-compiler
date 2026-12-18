/* Outside the slice (original work, Apache-2.0): GCC's buffer builtin
   __atomic_load on a plain _Bool, which the semantics has no rule for
   yet (a program reaching it is stuck: a coverage restriction, not a
   decision-72 case), and which the driver's frontend profile refuses
   during elaboration, before the slice check. The baseline is GCC's
   builtin, which copies the byte: the source holds the byte 2, which a
   typed _Bool load need not keep (C17 6.2.6.1p5), read back through a
   character access.
   expect: profile.atomics (frontend) */
_Bool x, out;
int f(void) {
  *(unsigned char *)&x = 2;
  __atomic_load(&x, &out, 0);
  return *(unsigned char *)&out;
}
