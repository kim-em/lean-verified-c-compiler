/*
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * FNV-1a (64-bit) of the eight bytes of `w`, least significant first,
 * against the Lean toolchain's <lean/lean.h>: a unit with 1531 functions,
 * 650 of them definitions, all but this one the headers' helpers, for the
 * kernel intake test (tests/lean/IntakeLeanHTests.lean, issue #933; the
 * fixture of kim-em/lean-c-ffi-proofs, bridge/c/src/fnv1a.c).
 */
#include <lean/lean.h>

uint64_t lffi_fnv1a_word(uint64_t w) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (int i = 0; i < 8; i++) {
    h ^= (w >> (8 * i)) & 0xff;
    h *= 0x100000001b3ULL;
  }
  return h;
}
