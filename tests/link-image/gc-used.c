/* --gc-sections fixture (issue #244; original work, Apache-2.0). */
int bias = 4;
int used(int x) { return x + bias; }
