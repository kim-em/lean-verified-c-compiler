#!/usr/bin/env bash
# Driver/Pins.lean must name the toolchain of lean-toolchain and the
# revision of every package of lake-manifest.json, in the manifest's order,
# each name without the guillemets Lean may escape it with (the AST records
# of -fvcc-ast-record= carry them; docs/LVCC-COMPILE.md).
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
python3 -I - Driver/Pins.lean lake-manifest.json lean-toolchain <<'EOF'
import json, re, sys
pins, manifest, toolchain = sys.argv[1:4]
src = open(pins, encoding="utf-8").read()
tc = re.search(r'def toolchain : String := "([^"]*)"', src)
body = re.search(r'def packages : List \(String × String\) := \[(.*?)\]', src, re.S)
if not tc or not body:
    print("check-pins: Driver/Pins.lean: cannot find `toolchain` or `packages`", file=sys.stderr); sys.exit(2)
got = re.findall(r'\("([^"]*)", "([^"]*)"\)', body.group(1))
# A name Lean escapes (`«lean-verified-asm»`) is given without the guillemets.
# (Python 3.8: no str.removeprefix.)
def bare(n):
    return n[1:-1] if n.startswith("«") and n.endswith("»") else n
want = [(bare(p["name"]), p["rev"]) for p in json.load(open(manifest, encoding="utf-8"))["packages"]]
want_tc = open(toolchain, encoding="utf-8").read().strip()
ok = True
if tc.group(1) != want_tc:
    print(f"check-pins: Driver/Pins.lean: toolchain {tc.group(1)!r}, lean-toolchain says {want_tc!r}", file=sys.stderr); ok = False
if got != want:
    print(f"check-pins: Driver/Pins.lean: packages {got}, lake-manifest.json says {want}", file=sys.stderr); ok = False
if ok: print("check-pins: Driver/Pins.lean matches lean-toolchain and lake-manifest.json")
sys.exit(0 if ok else 1)
EOF
