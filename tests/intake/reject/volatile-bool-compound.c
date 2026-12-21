/* A compound assignment to a volatile _Bool (original work, Apache-2.0):
   the refusal of _Bool reads it as _Bool (Slice.notBoolTy), beside the
   refusal of the volatile types.
   expect: slice.expr */
void f(volatile _Bool *p) { *p += 256; }
