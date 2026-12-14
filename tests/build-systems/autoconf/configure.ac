# The Autoconf and Automake toy project (original work, Apache-2.0;
# tests/build-systems/run.sh). Two translation units in a static
# library, two programs, two configure-time feature probes, `make check`.
AC_PREREQ([2.70])
AC_INIT([mini], [1.0])
AC_CONFIG_SRCDIR([arith.c])
AC_CONFIG_HEADERS([config.h])
AM_INIT_AUTOMAKE([foreign -Wall -Werror subdir-objects])
AC_PROG_CC
AM_PROG_AR
AC_PROG_RANLIB

# A link probe that must succeed, and one that must fail, each with a
# program in the first slice.
AC_MSG_CHECKING([whether putchar links])
AC_LINK_IFELSE([AC_LANG_PROGRAM([[int putchar(int c);]], [[putchar(10);]])],
  [AC_DEFINE([MINI_HAVE_PUTCHAR], [1], [Define to 1 if putchar links.])
   AC_MSG_RESULT([yes])],
  [AC_MSG_RESULT([no])])
AC_MSG_CHECKING([whether mini_no_such_function links])
AC_LINK_IFELSE([AC_LANG_PROGRAM([[int mini_no_such_function(int c);]], [[mini_no_such_function(10);]])],
  [AC_DEFINE([MINI_HAVE_NO_SUCH_FUNCTION], [1], [Define to 1 if mini_no_such_function links.])
   AC_MSG_RESULT([yes])],
  [AC_MSG_RESULT([no])])

AC_CONFIG_FILES([Makefile])
AC_OUTPUT
