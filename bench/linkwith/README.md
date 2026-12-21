# `linkWithFast` against `Link.link` (#1068, obligation (b))

Settled item 17: the checker resolves a link with commons in one pass, through
`LinkWithFast.linkWithFast` (`linkWithFast_eq : @linkWithFast = @Link.linkWith`),
at most twice the cost of `Link.link` on the same components.
`LinkWithBench.lean` times `Link.link`, `linkWithFast []`, `linkWithFast commons` and,
on small inputs, `Link.linkWith`, on one list of components each. The real-image
mode reads a linked image's unit records, recompiles them and builds
`ours ++ [fc]` as `ImageCheck.modelWith` does. The synthetic modes build N units
of D functions each, with weak rows, commons, or both (`common-heavy`: the
20000 + 2000 link of COMMON-EVIDENCE.md section 7).

`LinkWithBench.lean` is the lake executable `vcc-linkwith-bench` (not a
default target):

```
lake build vcc-linkwith-bench
.lake/build/bin/vcc-linkwith-bench image IMAGE --ref   # a linked image with lean-cc's unit records
bench/linkwith/run.sh .lake/build/bin/vcc-linkwith-bench  # the synthetic shapes
```

The results below were taken with the same program built by hand with
`leanc -O3`; lake's executable build is the same compiled code.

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
