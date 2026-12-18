/* Foreign-RELRO fixture (issue #244; original work, Apache-2.0): a
   unit that reads relro-tab.c's relro_tab, so mentions it. */
extern const char *const relro_tab[2];
int main(void) { return relro_tab[1] != 0 ? 0 : 1; }
