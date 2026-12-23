/* A volatile _Bool parameter (original work, Apache-2.0): the refusal of
   _Bool parameters reads it as _Bool (Slice.notBoolTy), beside the
   refusal of the volatile parameter (c-2c, Slice.checkLocal).
   expect: slice.type */
int f(volatile _Bool b) { return b; }
