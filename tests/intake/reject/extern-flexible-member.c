/* Outside the slice (original work, Apache-2.0); issue #1116.
   A flexible array member of an object the environment owns: a foreign
   unit may define `x` with a compatible `struct S { int n; int a[2]; }`
   (C17 6.2.7p1, 6.7.6.2p6), where `x.a[1]` arguably is defined
   (6.7.2.1p18), but the startup block of `x` has the declared type's
   size only. The intake refuses the member access, which must stay so
   until the block's size is tied to the image (the #1107 prerequisite).
   The member check refuses the access (slice.member); the decay, the
   member's type and the declaration are refused too (slice.conv,
   slice.type).
   expect: slice.member */
struct S { int n; int a[]; };
extern struct S x;
int main(void) { return x.a[1]; }
