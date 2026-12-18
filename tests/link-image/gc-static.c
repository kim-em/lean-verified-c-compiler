/* --gc-sections fixture (issue #244; original work, Apache-2.0):
   internal linkage alone, so two copies of its object link, and nothing
   refers to either, so --gc-sections discards both whole when each is
   its own input section (separate objects, or an aggregate nothing else
   keeps); an ld -r aggregate with a live unit puts the copies in its
   live .text, which the link keeps (agg2.o). */
static int lonely_counter = 1;
static int lonely(int x) { lonely_counter = lonely_counter + x; return lonely_counter; }
