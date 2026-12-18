/* The definition of hobj.c's and hinstr.c's hidden `hx` (issue #245),
   hidden itself: a definition the references' unit makes hidden must be
   one its own unit makes hidden too (ImageCheck.hiddenByReference). */
__attribute__((visibility("hidden"))) int hx = 7;
