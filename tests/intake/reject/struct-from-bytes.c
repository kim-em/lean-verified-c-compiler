/* Outside the slice (original work, Apache-2.0): a byte pointer read
   from an object converted to a pointer to a structure of a stricter
   alignment. C17 6.3.2.3p7 makes it undefined when the address is not
   suitably aligned; the intake compares only the pointee types'
   alignments, so it is refused (Slice.checkCompCast). Converting through
   void * removes this refusal but does not make a misaligned address
   valid: only for bytes known to point to a suitably aligned struct hdr
   object is ((struct hdr *)(void *)bytes)->len defined.
   expect: slice.conv */
struct hdr { int len; int kind; };
unsigned char *bytes;
int f(void) { struct hdr *h = (struct hdr *)bytes; return h->len; }
