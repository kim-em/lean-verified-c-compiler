/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/floorprobe.c: a build-system feature probe, the
 * kind of program configure scripts and CMake's check_c_source_compiles
 * compile to ask whether the compiler has __builtin_floor (software
 * tracker, docs/TRACKER.md).
 *
 * The math-builtins demo: its only construct outside lean-cc's intake is
 * the __builtin_floor call, whose result the probe discards (C17 6.8.3p2;
 * the intake refuses the builtin's node before it looks inside it, so its
 * double operand is not refused on its own), so it needs no other
 * unblocker. It prints nothing and exits 0.
 */
int main(void) {
  (void)__builtin_floor(2.5);
  return 0;
}
