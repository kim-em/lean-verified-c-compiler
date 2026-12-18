/* Foreign-RELRO fixture (issue #244; original work, Apache-2.0): a
   unit that does not mention relro-tab.c's relro_tab. */
int main(void) { return 0; }
