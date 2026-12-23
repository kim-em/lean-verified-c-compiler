/* The foreign component of accept/ext-bind-array-size.c (original work,
   Apache-2.0): `ping` takes a pointer to an array of unknown size,
   compatible with both of the unit's call types (C17 6.7.6.2p6). */
void ping(int (*p)[]) { (*p)[0] = 1; }
void (*getping(void))(int (*)[2]) { return (void (*)(int (*)[2]))ping; }
