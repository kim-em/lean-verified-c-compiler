/* Outside the slice: a function the environment may call back with a
   parameter of enumerated type (original work, Apache-2.0).
   expect: slice.type */
enum e { A, B };
int cb(enum e x) { return 0; }
