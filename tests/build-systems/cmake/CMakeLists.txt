# The CMake toy project (original work, Apache-2.0;
# tests/build-systems/run.sh). Two translation units in a static
# library, two programs, two configure-time feature probes, `ctest`.
cmake_minimum_required(VERSION 3.16)
project(mini C)
include(CheckCSourceCompiles)
# A link probe that must succeed, and one that must fail, each with a
# program in the first slice (check_c_source_compiles links an
# executable).
check_c_source_compiles("int putchar(int c);\nint main(void) { putchar(10); return 0; }" MINI_HAVE_PUTCHAR)
check_c_source_compiles("int mini_no_such_function(int c);\nint main(void) { mini_no_such_function(10); return 0; }" MINI_HAVE_NO_SUCH_FUNCTION)
configure_file(config.h.in config.h)
include_directories(${CMAKE_CURRENT_BINARY_DIR})
add_library(mini STATIC arith.c seq.c)
add_executable(demo demo.c)
target_link_libraries(demo mini)
add_executable(test-mini test-mini.c)
target_link_libraries(test-mini mini)
enable_testing()
add_test(NAME test-mini COMMAND test-mini)
