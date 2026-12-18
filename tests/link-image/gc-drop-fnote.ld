/* --gc-sections fixture (issue #244; original work, Apache-2.0): drops
   the note sections of the foreign gc-fnote objects. */
SECTIONS { /DISCARD/ : { *gc-fnote*.o(.note.vcc.unit*) } }
