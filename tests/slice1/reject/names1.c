/* Outside the source domain (original work, Apache-2.0): a function whose
   symbol has the compiler's reserved prefix __vcc_ (Names1; C17 7.1.3
   reserves identifiers beginning with two underscores). -fsyntax-only
   rejects it as compilation does (the one decision, Compile.sourceCheck).
   expect: names1.symbol */
int __vcc_f(void) { return 0; }
int g(void) { return __vcc_f(); }
