/* --gc-sections fixture (issue #244; original work, Apache-2.0): a
   linker script (an input, so it augments the default one) that drops
   the unit record of gc-unused's object. */
SECTIONS { /DISCARD/ : { *gc-unused*(.note.vcc.unit) } }
