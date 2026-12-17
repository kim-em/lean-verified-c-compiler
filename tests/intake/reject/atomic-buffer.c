/* Outside the slice (original work, Apache-2.0; decision 72): GCC's
   buffer form of __atomic_load on _Bool, which the driver's frontend
   profile refuses before elaboration.
   expect: profile.atomics (frontend) */
_Bool x, out;
int f(void) { __atomic_load(&x, &out, 0); return out; }
