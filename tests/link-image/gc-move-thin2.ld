/* --gc-sections fixture (issue #244; original work, Apache-2.0): moves
   the unit records of libthin.a's members into an output section whose
   name starts with the records' section name and a space. */
SECTIONS { ".note.vcc.unit backup" : { *libthin.a:*(.note.vcc.unit) } }
