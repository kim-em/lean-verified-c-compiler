#!/bin/bash
# The obligation-(b) runs of bench/linkwith/README.md (settled item 17):
# the synthetic shapes, each under a memory cap. Usage: run.sh BENCH
# (the compiled bench executable).
set -u
b=${1:?usage: run.sh BENCH}
R=(systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 timeout 3000)
"${R[@]}" "$b" plain 200 10 --ref
"${R[@]}" "$b" weak 200 10 200 --ref
"${R[@]}" "$b" common 200 10 200 --ref
"${R[@]}" "$b" heavy 2000 200 --ref
"${R[@]}" "$b" plain 2000 10
"${R[@]}" "$b" weak 2000 10 2000
"${R[@]}" "$b" common 2000 10 2000
"${R[@]}" "$b" heavy 20000 2000
"${R[@]}" "$b" mixed 20000 2000
"${R[@]}" "$b" single 5000
