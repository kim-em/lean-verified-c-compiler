/* Outside the slice: a symbol attribute the frontend drops after a
   pointer declarator's '*' (original work, Apache-2.0). GCC applies the
   TLS model to the declaration and changes the code that accesses x
   (under -fPIC); the pinned lean-c-frontend keeps only 'aligned' there.
   This defined and accessed thread-local object is outside the slice too
   ([slice.global]);
   tests/run.sh checks that both are reported.
   expect: slice.placement-attribute */
_Thread_local int * __attribute__((tls_model("initial-exec"))) x;
int main(void) { return x == 0; }
