# The Meson toy project (original work, Apache-2.0;
# tests/build-systems/run.sh). Two translation units in a static
# library, two programs, two configure-time feature probes, `meson test`.
project('mini', 'c', version: '1.0')
cc = meson.get_compiler('c')
conf = configuration_data()
# A link probe that must succeed, and one that must fail, each with a
# program in the first slice.
if cc.links('int putchar(int c);\nint main(void) { putchar(10); return 0; }', name: 'putchar')
  conf.set('MINI_HAVE_PUTCHAR', 1)
endif
if cc.links('int mini_no_such_function(int c);\nint main(void) { mini_no_such_function(10); return 0; }',
    name: 'mini_no_such_function')
  conf.set('MINI_HAVE_NO_SUCH_FUNCTION', 1)
endif
configure_file(output: 'config.h', configuration: conf)
mini = static_library('mini', 'arith.c', 'seq.c')
executable('demo', 'demo.c', link_with: mini)
test('test-mini', executable('test-mini', 'test-mini.c', link_with: mini))
