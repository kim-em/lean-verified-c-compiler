/* Outside the slice (original work, Apache-2.0): a byte pointer read
   from an object converted to a pointer to a structure of a stricter
   alignment. C17 6.3.2.3p7 makes it undefined when the address is not
   suitably aligned; the intake compares only the pointee types'
   alignments, so it is refused (Slice.checkCompCast). Converting through
   void * clears this alignment refusal but does not make a misaligned
   address valid: only for bytes known to point to a live, suitably
   aligned struct hdr object is
     struct hdr *h = (struct hdr *)(void *)bytes; return h->len;
   defined (the slice admits this form; the inline
   ((struct hdr *)(void *)bytes)->len is refused as slice.pun).
   expect: slice.conv */
struct hdr { int len; int kind; };
unsigned char *bytes;
int f(void) { struct hdr *h = (struct hdr *)bytes; return h->len; }
