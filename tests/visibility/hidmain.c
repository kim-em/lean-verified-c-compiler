/* Everything hidden: under -Wl,--export-dynamic no definition of ours
   is exported (issue #245). */
int helper(int x);
int main(void) { return helper(4); }
