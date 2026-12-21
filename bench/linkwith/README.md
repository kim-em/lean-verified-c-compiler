# `linkWithFast` against `Link.link` (#1068, obligation (b))

Settled item 17: the checker resolves a link with commons in one pass, through
`LinkWithFast.linkWithFast` (`linkWithFast_eq : @linkWithFast = @Link.linkWith`),
at most twice the cost of `Link.link` on the same components.
`Bench.lean` times `Link.link`, `linkWithFast []`, `linkWithFast commons` and,
on small inputs, `Link.linkWith`, on one list of components each. The real-image
mode reads a linked image's unit records, recompiles them and builds
`ours ++ [fc]` as `ImageCheck.modelWith` does. The synthetic modes build N units
of D functions each, with weak rows, commons, or both (`common-heavy`: the
20000 + 2000 link of COMMON-EVIDENCE.md section 7).

`Bench.lean` is no module of any library (`scripts/audit.sh` skips `bench/`).
Build it compiled, from a built checkout (`TC` the toolchain of `lean-toolchain`):

```
LP=$(lake env printenv LEAN_PATH)
env LEAN_PATH="$LP" $TC/bin/lean -c Bench.c --root=bench/linkwith bench/linkwith/Bench.lean
$TC/bin/leanc -c -O3 -DNDEBUG Bench.c -o Bench.o
grep -v MAIN_OBJ .lake/build/bin/lean-cc.rsp > link.rsp   # MAIN_OBJ: the line of lean-cc's own main object
$TC/bin/leanc -o bench Bench.o @link.rsp
./bench image IMAGE --ref         # a linked image with lean-cc's unit records
bench/linkwith/run.sh ./bench     # the synthetic shapes
```

(lean-cc's `main` object in `lean-cc.rsp` must be left out of `link.rsp`, since
`Bench.lean` defines its own `main`.)

## Results (22 Dec 2026, this repository at 598d24fec; median of 3, ms)

| input | Link.link | linkWithFast [] | linkWithFast commons | Link.linkWith | fast/link |
|---|---|---|---|---|---|
| wjcrypt-aes (real: 3 components, 15 defs) | 14 | 4 | – | 14 | 0.29 |
| 21 library units of the tracker (real: 22 components, 119 defs) | 150 | 43 | – | 166 | 0.29 |
| plain 200×10 | 244 | 4 | – | 2,406 | 0.02 |
| weak 200×10 + 200 | 300 | 5 | – | 5,874 | 0.02 |
| common 200×10 + 200 | 273 (err) | 4 (err) | 4 (ok) | 4,856 | 0.01 |
| common-heavy 2000 + 200, all regular | 295 | 4 | – | 95,227 | 0.01 |
| plain 2000×10 | 29,548 | 41 | – | – | 0.001 |
| weak 2000×10 + 2000 | 36,935 | 56 | – | – | 0.002 |
| common-heavy 20000 + 2000 | 25,789 (err) | 43 (err) | 42 (ok) | – | 0.002 |
| same, all regular | 26,205 | 39 | – | – | 0.001 |
| mixed 20000 + 2000 | 26,649 (err) | 37 (err) | 38 (ok) | – | 0.001 |
| single-name 5000 | 4 (err) | 3 (err) | 3 (ok) | – | 0.75 |

"(err)": `Link.link` reads every definition as regular, so a link with commons
is an error there (`defNotLabel`); the bound is read on the all-regular rows.
The bound holds on every input. The largest corpus programs (Lua, zlib,
SQLite, nauty, Quake) did not compile at the time, and the host had no static C
library, so the real images' foreign component is small.
