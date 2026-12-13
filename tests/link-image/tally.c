/* A foreign strong definition of `tally`, which the `aux` unit defines
   weakly: the weak definition loses, and its bytes stay where the linker
   put them (tests/link-image.sh). */
long tally = 3;
