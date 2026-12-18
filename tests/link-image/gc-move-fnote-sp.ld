/* --gc-sections fixture (issue #244; original work, Apache-2.0): moves
   the note sections of the foreign gc-fnote objects into an output
   section named as the unit records' section with a trailing space. */
SECTIONS { ".note.vcc.unit " : { *gc-fnote*.o(.note.vcc.unit) } }
