/* --gc-sections fixture (issue #244; original work, Apache-2.0): moves
   the note sections of the foreign gc-fnote objects into another output
   section. */
SECTIONS { .notes.backup : { *gc-fnote*.o(.note.vcc.unit*) } }
