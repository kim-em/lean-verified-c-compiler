#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# Build tests/complex-gcc/profile.c with a GCC of 12 or later (CC, default
# gcc) at -O0 and run it on N operand quadruples (default 20000000).
set -euo pipefail
cc=${CC:-gcc}
n=${1:-20000000}
# GCC 11 and older divide without the scaling, so the profile does not
# describe them: refuse them up front rather than report mismatches.
# Clang also defines __GNUC__ (as 4) but divides differently: require GCC.
macros=$("$cc" -dM -E -x c /dev/null)
if ! grep -q '^#define __GNUC__ ' <<<"$macros" || grep -q '^#define __clang__ ' <<<"$macros"; then
  echo "$cc is not GCC; the profile check needs GCC 12 or later: set CC (e.g. CC=gcc14-gcc)" >&2
  exit 2
fi
# The profile is GCC's x86-64 libgcc (on AArch64, for one, libgcc's
# binary64 division fuses multiply-adds): require that target.
if ! grep -q '^#define __x86_64__ ' <<<"$macros"; then
  echo "$cc does not target x86-64; the profile check needs an x86-64 GCC 12 or later" >&2
  exit 2
fi
major=$("$cc" -dumpversion | cut -d. -f1)
if ! [[ "$major" =~ ^[0-9]+$ ]] || (( major < 12 )); then
  echo "$cc is GCC $("$cc" -dumpversion); the profile check needs GCC 12 or later: set CC (e.g. CC=gcc14-gcc)" >&2
  exit 2
fi
# The reference build (docs/TOOLCHAIN.md, *Complex arithmetic reference*).
reference='gcc (GCC) 14.2.1 20250110 (Red Hat 14.2.1-7)'
version=$("$cc" --version | sed -n 1p)
if [[ "${version#* }" == "${reference#* }" ]]; then
  echo "$cc: $version (the reference build)"
else
  echo "$cc: $version (not the reference build, $reference: a comparison)"
fi
dir=$(mktemp -d "${TMPDIR:-/var/tmp}/complex-gcc.XXXXXX")
trap 'rm -rf "$dir"' EXIT
"$cc" -O0 -ffp-contract=off -static-libgcc "$(dirname "$0")/profile.c" -o "$dir/profile" -lm
# The corpus `gcc_corpus` checks the semantics against (in
# VerifiedCC/C/SemTestsComplex.lean, between the GCC CORPUS markers) is
# this compiler's output.
lean="$(dirname "$0")/../../VerifiedCC/C/SemTestsComplex.lean"
"$dir/profile" --corpus > "$dir/corpus"
sed -n '/^-- BEGIN GCC CORPUS$/,/^-- END GCC CORPUS$/p' "$lean" | sed '1d;$d' > "$dir/block"
if ! cmp -s "$dir/corpus" "$dir/block"; then
  echo "the GCC corpus in $lean is not $cc's output (profile --corpus):" >&2
  diff "$dir/block" "$dir/corpus" | head -20 >&2 || true
  exit 1
fi
echo "corpus: $(grep -c '^  (' "$dir/corpus") entries match"
"$dir/profile" "$n"
