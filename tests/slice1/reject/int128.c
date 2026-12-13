/* Outside the first slice (original work, Apache-2.0). A 16-byte integer
   flattens to two 8-byte items, which the slice's data items allow, so the
   rejection must come from the type.
   expect: slice1.type */
__int128 g = 1;
