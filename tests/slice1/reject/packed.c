/* Outside the slice: a packed structure (original work, Apache-2.0).
   expect: slice1.type */
struct __attribute__((packed)) s { char c; int a; } g;
