/* --gc-sections fixture (issue #244; original work, Apache-2.0): moves
   the unit records of libthin.a's members into another output section,
   where the note reader does not read them. */
SECTIONS { .notes.backup : { *libthin.a:*(.note.vcc.unit) } }
