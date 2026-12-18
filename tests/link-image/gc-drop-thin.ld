/* --gc-sections fixture (issue #244; original work, Apache-2.0): drops
   the unit records of libthin.a's members (a thin archive of an object
   the link is also given directly). */
SECTIONS { /DISCARD/ : { *libthin.a:*(.note.vcc.unit) } }
