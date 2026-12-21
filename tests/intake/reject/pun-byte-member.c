/* Outside the slice (original work, Apache-2.0); issue #361. A byte
   member access through a type-changing conversion written inline, as
   expat's SB_BYTE_TYPE spells it,
   ((const struct normal_encoding *)(enc))->type[...]: the semantics
   classifies it as a possible representation access (C.ptrCast), which
   could conflict with an unsequenced access to another object C17 counts
   distinct, so the intake keeps it out until subobject provenance
   (decision 52, #599). The same access through a pointer variable is in.
   Accesses wider than a byte are in since #361 P1 (Slice.wideChunk).
   expect: slice.pun */
struct enc { int kind; };
struct normal_encoding { struct enc e; unsigned char type[256]; };

int byte_type(const struct enc *enc, const char *p) {
  return ((const struct normal_encoding *)(enc))->type[(unsigned char)*p];
}
