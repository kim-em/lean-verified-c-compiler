/* --gc-sections fixture (issue #244; original work, Apache-2.0): no
   other unit refers to anything here, so --gc-sections discards both of
   its allocated sections (its unit record stays). */
int unused_counter = 7;
int unused(int x) { unused_counter = unused_counter + x; return unused_counter; }
