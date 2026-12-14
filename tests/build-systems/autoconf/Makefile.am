# The Autoconf and Automake toy project (original work, Apache-2.0).
noinst_LIBRARIES = libmini.a
libmini_a_SOURCES = arith.c seq.c mini.h
noinst_PROGRAMS = demo
demo_SOURCES = demo.c
demo_LDADD = libmini.a
check_PROGRAMS = test-mini
test_mini_SOURCES = test-mini.c
test_mini_LDADD = libmini.a
TESTS = test-mini
