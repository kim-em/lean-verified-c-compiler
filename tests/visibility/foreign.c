/* A foreign (gcc) object that calls lean-cc's hidden `helper` in the
   same image: hidden visibility restricts dynamic export, not calls
   within the static link. */
int helper(int);
int foreign_call(void) { return helper(10); }
