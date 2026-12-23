/* A compound assignment to a volatile _Bool (original work, Apache-2.0):
   refused as a volatile read-modify-write (c-2c, ExprNode.volForbidden?)
   before the _Bool refusal (Slice.notBoolTy), beside the pointer's.
   expect: slice.volatile */
void f(volatile _Bool *p) { *p += 256; }
