/* The foreign component of accept/volatile-kill.c (original work,
   Apache-2.0), compiled by gcc: it defines the volatile flag, as nauty's
   nautil.c defines nauty_kill_request, and sets and reads it. */
volatile int nauty_kill_request = 0;
void request_kill(void) { nauty_kill_request = 1; }
int kill_seen(void) { return nauty_kill_request; }
