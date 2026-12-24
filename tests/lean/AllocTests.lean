/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc.Glibc
import TrackerTheorems.Common

/-!
# Tests of the `malloc` and `free` contracts (docs/design/TRACKER-THEOREMS.md section 4.7)

`VerifiedCCSpec/C/Libc/Alloc.lean`. Fixtures:
* `malloc.allowed`: a non-null result that is a multiple of 16 with
  exactly its allocation (accepted, also at a large size), and `malloc(0)`
  returning null with no operation (accepted); a misaligned result (8 or
  1 modulo 16), a null result for `n > 0` (with or without an
  allocation), a non-null result for `n = 0` (with no allocation, one of
  size 1, or one of size 0), an allocation of another size or at another address, no
  allocation, an extra operation (a write, a read, an output, a second
  allocation), the allocation in an `envStep` before the return (rule 8's
  premise), a `void` return, a 32-bit result, a 32-bit argument, and a
  termination: refused;
* `mallocLive` on traces: a `malloc` block (live), freed (not live), freed
  and allocated again by `malloc` at the same address (live), an
  allocation by another function (`calloc`) or by the startup's call in
  (not live), a `malloc` block freed and the address reused by `calloc`
  (not live), a `malloc` response after an `envStep` (not counted),
  another address (not live), two adjacent compliant `malloc` blocks
  (both live); a `malloc` inside a callback during a foreign call (live),
  released in the foreign call's return (not live) and allocated again by
  `malloc` (live); and a release in each kind of environment response
  (not live);
* `free.pre`: a null pointer (accepted, after any trace); a `malloc`
  block at offset 0 (accepted); an ambiguous pointer at its start
  (accepted through its second candidate); an interior pointer, the
  pointer one past the end of the block before it whose address is the
  `malloc` block's start, a double free, a block whose last announcement
  is `calloc`'s or the startup's, a unit's block at that address, a
  pointer with no candidate at a `malloc` block's address (also after
  the address was freed and reused by `malloc`), a pointer with no
  address, and arguments of another shape: refused;
* `free.allowed`: `[.free a]` for a non-null `a`, and no operation for
  null (accepted); no operation for non-null, a release for null, a
  release of another address, an extra operation, a release in an
  `envStep`, a returned value, and a 32-bit argument: refused;
* non-vacuity, independent predicate checks with matching literals:
  `malloc(24)` allowed with `[.alloc 0x1000 24]`, then `free` of that
  block passing `pre` (its `ArgView`) and allowed with `[.free 0x1000]`
  (its `AbiVal`), and `free(NULL)` passing `pre` and allowed with no
  operation. They do not derive the two views from one call step;
* the library: `malloc` and `free` are entries of `Glibc.lib`, whose
  types `Library.check` checks against glibc's header unit (in
  `LibcTests.lean` and `StdioTests.lean`), with the contracts' types;
  for a link declaring both, `Libc.build` installs `Libc.malloc` for
  `malloc` and `Libc.free` for `free`;
* the world (`TrackerTheorems/Common.lean`): `malloc` and `free` get
  their contracts when listed, none otherwise; `LibOK` admits a world
  with `malloc` and `free`, and with `malloc` alone, and refuses one with
  `free` but not `malloc`, and one with `calloc`.
-/

namespace VerifiedCC.AllocTests

open VerifiedCC.C VerifiedCC.C.Libc

/-! ### `malloc` -/

/-- `malloc.allowed`, for a 64-bit argument and a 64-bit result. -/
theorem malloc_allowed_iff (s : Std) (log hist : List Event) (V₀ V : SharedView) (n p : BitVec 64)
    (ops : List EnvOp) :
    Libc.malloc.allowed s log [.mk 64 n] hist V₀ V (.extRet (some (.mk 64 p)) ops) ↔
      ((n = 0 ∧ p = 0 ∧ ops = []) ∨ (n ≠ 0 ∧ p ≠ 0 ∧ p.toNat % 16 = 0 ∧ ops = [.alloc p.toNat n.toNat])) := by
  constructor
  · rintro ⟨n', hn, p', ops', he, h⟩
    simp at hn he
    obtain ⟨rfl, rfl⟩ := he
    subst hn
    exact h
  · exact fun h => ⟨n, rfl, p, ops, rfl, h⟩

/-- `malloc`'s response to the size `n`, of the result `p` after `ops`, is admitted. -/
abbrev mOK (n p : BitVec 64) (ops : List EnvOp) : Prop :=
  Libc.malloc.allowed .c17 [] [.mk 64 n] [] SharedView.empty SharedView.empty (.extRet (some (.mk 64 p)) ops)

-- Accepted: an aligned non-null result with exactly its allocation.
example : mOK 24 0x1000 [.alloc 0x1000 24] := (malloc_allowed_iff ..).2 (by decide)
example : mOK 20000 0x7f0000000010 [.alloc 0x7f0000000010 20000] := (malloc_allowed_iff ..).2 (by decide)
-- Accepted: `malloc(0)` returns null, with no operation (the named premise).
example : mOK 0 0 [] := (malloc_allowed_iff ..).2 (by decide)

-- Refused: a misaligned result.
example : ¬ mOK 24 0x1008 [.alloc 0x1008 24] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 24 0x1001 [.alloc 0x1001 24] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
-- Refused: null for `n > 0` (the memory-enough premise), with or without an allocation.
example : ¬ mOK 24 0 [] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 24 0 [.alloc 0 24] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
-- Refused: a non-null result for `n = 0`, with or without an allocation.
example : ¬ mOK 0 0x1000 [] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 0 0x1000 [.alloc 0x1000 1] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
-- Refused: a non-null result for `n = 0` with an allocation of size 0 (only `n ≠ 0` refuses it).
example : ¬ mOK 0 0x1000 [.alloc 0x1000 0] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
-- Refused: the allocation of another size, at another address, or none.
example : ¬ mOK 24 0x1000 [.alloc 0x1000 16] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 24 0x1000 [.alloc 0x2000 24] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 24 0x1000 [] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
-- Refused: an extra operation beside the allocation.
example : ¬ mOK 24 0x1000 [.alloc 0x1000 24, .write 0x1000 0] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 24 0x1000 [.read 0x1000 0, .alloc 0x1000 24] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 24 0x1000 [.alloc 0x1000 24, .output 1 65] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 24 0x1000 [.alloc 0x1000 24, .alloc 0x2000 24] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)
example : ¬ mOK 0 0 [.output 1 65] := fun h => absurd ((malloc_allowed_iff ..).1 h) (by decide)

-- Refused: the allocation in an `envStep` before the return (rule 8's premise), a `void` return,
-- a 32-bit result, a termination, and a 32-bit argument.
example : ¬ Libc.malloc.allowed .c17 [] [.mk 64 24] [] SharedView.empty SharedView.empty (.envStep [.alloc 0x1000 24]) := by
  simp [Libc.malloc]
example : ¬ Libc.malloc.allowed .c17 [] [.mk 64 24] [] SharedView.empty SharedView.empty (.extRet none [.alloc 0x1000 24]) := by
  simp [Libc.malloc]
example : ¬ Libc.malloc.allowed .c17 [] [.mk 64 24] [] SharedView.empty SharedView.empty
    (.extRet (some (.mk 32 0x1000)) [.alloc 0x1000 24]) := by
  simp [Libc.malloc]
example : ¬ Libc.malloc.allowed .c17 [] [.mk 64 24] [] SharedView.empty SharedView.empty (.exit 0 []) := by
  simp [Libc.malloc]
example : ¬ Libc.malloc.allowed .c17 [] [.mk 32 24] [] SharedView.empty SharedView.empty
    (.extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]) := by
  simp [Libc.malloc]
-- `malloc` returns: it may not compute for ever.
example : ¬ Libc.malloc.diverge .c17 [] [.mk 64 24] [] := id

/-! ### `malloc` blocks in the trace -/

/-- The startup, then `malloc(24)` returning 0x1000. -/
def logM : List Event :=
  [.callIn 5 [] [] 0 0, .extCall "malloc" [.mk 64 24] 0, .extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]]

/-- `logM`, then `free(0x1000)`. -/
def logFreed : List Event := logM ++ [.extCall "free" [.mk 64 0x1000] 0, .extRet none [.free 0x1000]]

/-- `logFreed`, then `malloc(24)` returning 0x1000 again. -/
def logAgain : List Event :=
  logFreed ++ [.extCall "malloc" [.mk 64 24] 0, .extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]]

/-- The startup, then `calloc(1, 24)` returning 0x1000. -/
def logCalloc : List Event :=
  [.callIn 5 [] [] 0 0, .extCall "calloc" [.mk 64 1, .mk 64 24] 0, .extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]]

/-- The startup's call in announces 0x1000. -/
def logEntry : List Event := [.callIn 5 [] [.alloc 0x1000 24] 0 0]

/-- `logFreed`, then `calloc` returning 0x1000. -/
def logReused : List Event :=
  logFreed ++ [.extCall "calloc" [.mk 64 1, .mk 64 24] 0, .extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]]

/-- A `malloc` call whose allocation comes after an `envStep`: not a `malloc` response's. -/
def logStep : List Event :=
  [.callIn 5 [] [] 0 0, .extCall "malloc" [.mk 64 24] 0, .envStep [], .extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]]

/-- `logM`, then `malloc(16)` returning 0xff0, the block just before 0x1000 (0x1000 is one past its
end): a compliant response (`mOK 16 0xff0 [.alloc 0xff0 16]`), so `logTwo` is a trace `malloc`'s
contract admits. -/
def logTwo : List Event :=
  logM ++ [.extCall "malloc" [.mk 64 16] 0, .extRet (some (.mk 64 0xff0)) [.alloc 0xff0 16]]

example : mOK 16 0xff0 [.alloc 0xff0 16] := (malloc_allowed_iff ..).2 (by decide)

/-- The startup, then a foreign function `g` that calls back into the units, which call
`malloc(24)`, answered with 0x1000, and return to `g`. -/
def logNested : List Event :=
  [.callIn 5 [] [] 0 0, .extCall "g" [] 0, .callIn 7 [] [] 0 0, .extCall "malloc" [.mk 64 24] 0,
    .extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24], .retOut none fun _ => none]

example : mallocLive logM 0x1000 = true := by decide
example : mallocLive logFreed 0x1000 = false := by decide
example : mallocLive logAgain 0x1000 = true := by decide
example : mallocLive logCalloc 0x1000 = false := by decide
example : mallocLive logEntry 0x1000 = false := by decide
example : mallocLive logReused 0x1000 = false := by decide
example : mallocLive logStep 0x1000 = false := by decide
example : mallocLive logM 0x1008 = false := by decide
example : mallocLive [] 0x1000 = false := by decide
example : mallocLive logTwo 0xff0 = true ∧ mallocLive logTwo 0x1000 = true := by decide
-- A `malloc` in a callback during a foreign call: live; released by the foreign call's return: not
-- live; then allocated again by `malloc` at the same address: live.
example : mallocLive logNested 0x1000 = true := by decide
example : mallocLive (logNested ++ [.extRet none [.free 0x1000]]) 0x1000 = false := by decide
example : mallocLive (logNested ++ [.extRet none [.free 0x1000], .extCall "malloc" [.mk 64 24] 0,
    .extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]]) 0x1000 = true := by decide
-- A release in every kind of environment response that carries operations (`evOps`) ends it.
example : ∀ e ∈ [Event.extRet none [.free 0x1000], .callIn 7 [] [.free 0x1000] 0 0, .exit 0 [.free 0x1000],
    .abort [.free 0x1000], .envStep [.free 0x1000], .asmRet [] [.free 0x1000] none, .asmStep [.free 0x1000],
    .callInUncovered 7 [.free 0x1000]], mallocLive (logM ++ [e]) 0x1000 = false := by decide
-- The call of `free` itself (in the trace `allowed` sees) leaves the block live.
example : mallocLive (logM ++ [.extCall "free" [.mk 64 0x1000] 0]) 0x1000 = true := by decide

/-! ### `free.pre` -/

/-- `free.pre`, for one pointer argument. -/
theorem free_pre_iff (s : Std) (log : List Event) (p : PtrView) (V : SharedView) :
    Libc.free.pre s log [.ptr p] V ↔
      (p.addr = some 0 ∨
        ∃ B ∈ p.blocks, p.addr = some B.base ∧ B.kind = .object true .envHeap ∧ mallocLive log B.base = true) := by
  simp [Libc.free]

/-- The block `malloc` returned in `logM`, as the view shows it. -/
def blkM : ShBlock := { base := 0x1000, size := 24, kind := .object true .envHeap }

/-- The block before it in `logTwo`, ending at 0x1000. -/
def blkN : ShBlock := { base := 0xff0, size := 16, kind := .object true .envHeap }

/-- A unit's block at 0x1000. -/
def blkU : ShBlock := { base := 0x1000, size := 24, kind := .object true .unit }

/-- `free(p)` after `log` passes `pre`. -/
abbrev fPre (log : List Event) (p : PtrView) : Prop := Libc.free.pre .c17 log [.ptr p] SharedView.empty

-- Accepted: a null pointer, after any trace.
example : fPre [] ⟨some 0, []⟩ := (free_pre_iff ..).2 (by decide)
example : fPre logFreed ⟨some 0, []⟩ := (free_pre_iff ..).2 (by decide)
-- Accepted: a `malloc` block at offset 0, also after it was freed and `malloc` returned it again.
example : fPre logM ⟨some 0x1000, [blkM]⟩ := (free_pre_iff ..).2 (by decide)
example : fPre logAgain ⟨some 0x1000, [blkM]⟩ := (free_pre_iff ..).2 (by decide)
-- Accepted: an ambiguous pointer at the `malloc` block's start, through its second candidate.
example : fPre logTwo ⟨some 0x1000, [blkN, blkM]⟩ := (free_pre_iff ..).2 (by decide)

-- Refused: an interior pointer.
example : ¬ fPre logM ⟨some 0x1008, [blkM]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
-- Refused: the pointer one past the end of `blkN`, at `blkM`'s start (provenance decides).
example : ¬ fPre logTwo ⟨some 0x1000, [blkN]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
-- Refused: a double free (the block's last announcement was freed).
example : ¬ fPre logFreed ⟨some 0x1000, [blkM]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
-- Refused: a block another function or the startup announced, and a `malloc` address reused by `calloc`.
example : ¬ fPre logCalloc ⟨some 0x1000, [blkM]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
example : ¬ fPre logEntry ⟨some 0x1000, [blkM]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
example : ¬ fPre logReused ⟨some 0x1000, [blkM]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
-- Refused: a unit's block at a `malloc` block's address (owner `.envHeap` is required too).
example : ¬ fPre logM ⟨some 0x1000, [blkU]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
-- Refused: a pointer with no candidate at the `malloc` block's address (empty provenance, or a
-- pointer into a dead block), and a pointer with no address.
example : ¬ fPre logM ⟨some 0x1000, []⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
-- (also after the address was freed and `malloc` returned it again: a stale pointer's view has no
-- candidate, as its block is dead, `Mem.ptrView`; this checks `pre` at that view only)
example : ¬ fPre logAgain ⟨some 0x1000, []⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
example : ¬ fPre logM ⟨none, [blkM]⟩ := fun h => absurd ((free_pre_iff ..).1 h) (by decide)
-- Refused: arguments of another shape.
example : ¬ Libc.free.pre .c17 logM [.int 0] SharedView.empty := by simp [Libc.free]
example : ¬ Libc.free.pre .c17 logM [] SharedView.empty := by simp [Libc.free]
example : ¬ Libc.free.pre .c17 logM [.ptr ⟨some 0, []⟩, .ptr ⟨some 0, []⟩] SharedView.empty := by simp [Libc.free]

/-! ### `free.allowed` -/

/-- `free.allowed`, for a 64-bit argument and a `void` return. -/
theorem free_allowed_iff (s : Std) (log hist : List Event) (V₀ V : SharedView) (a : BitVec 64) (ops : List EnvOp) :
    Libc.free.allowed s log [.mk 64 a] hist V₀ V (.extRet none ops) ↔
      ((a = 0 ∧ ops = []) ∨ (a ≠ 0 ∧ ops = [.free a.toNat])) := by
  constructor
  · rintro ⟨a', ha, ops', he, h⟩
    simp at ha he
    subst ha he
    exact h
  · exact fun h => ⟨a, rfl, ops, rfl, h⟩

/-- `free(a)`'s return after `ops` is admitted. -/
abbrev fOK (a : BitVec 64) (ops : List EnvOp) : Prop :=
  Libc.free.allowed .c17 logM [.mk 64 a] [] SharedView.empty SharedView.empty (.extRet none ops)

example : fOK 0x1000 [.free 0x1000] := (free_allowed_iff ..).2 (by decide)
example : fOK 0 [] := (free_allowed_iff ..).2 (by decide)
example : ¬ fOK 0x1000 [] := fun h => absurd ((free_allowed_iff ..).1 h) (by decide)
example : ¬ fOK 0 [.free 0] := fun h => absurd ((free_allowed_iff ..).1 h) (by decide)
example : ¬ fOK 0x1000 [.free 0x1008] := fun h => absurd ((free_allowed_iff ..).1 h) (by decide)
example : ¬ fOK 0x1000 [.free 0x1000, .write 0x1000 0] := fun h => absurd ((free_allowed_iff ..).1 h) (by decide)
example : ¬ fOK 0x1000 [.free 0x1000, .free 0x1000] := fun h => absurd ((free_allowed_iff ..).1 h) (by decide)
example : ¬ Libc.free.allowed .c17 logM [.mk 64 0x1000] [] SharedView.empty SharedView.empty (.envStep [.free 0x1000]) := by
  simp [Libc.free]
example : ¬ Libc.free.allowed .c17 logM [.mk 64 0x1000] [] SharedView.empty SharedView.empty
    (.extRet (some (.mk 32 0)) [.free 0x1000]) := by
  simp [Libc.free]
-- Refused: a 32-bit argument, with an otherwise valid `void` response.
example : ¬ Libc.free.allowed .c17 logM [.mk 32 0x1000] [] SharedView.empty SharedView.empty
    (.extRet none [.free 0x1000]) := by
  simp [Libc.free]
example : ¬ Libc.free.diverge .c17 logM [.mk 64 0x1000] [] := id

/-! ### Non-vacuity: independent predicate checks with matching literals

`free.pre` receives the arguments as `ArgView`s and `free.allowed` as
`AbiVal`s (`Contract.pre`, `Contract.allowed`; `CallStep.external` gives
`pre` `Mem.argViewsAt` of the C values and records `ToAbiList`'s ABI
values in the pending frame that `ContractOK` passes to `allowed`). A
pointer into a live shared block at address `a` is `.ptr p` with
`p.addr = some a` in the first and `.mk 64 a` in the second. Each
fixture below checks `pre` and `allowed` separately, on views written
by hand with matching literals (the same address, and the trace each
receives: `allowed`'s ends with the call's `extCall`). They show that
both predicates hold of such views; they do not build the views from
one memory and one operand through `CallStep.external`, so they would
not detect a disagreement between `Mem.argViewsAt` and `ToAbiList`. -/

-- (b) `malloc(24)` is answered with 0x1000 and `[.alloc 0x1000 24]`: the response `logM` records.
example : Libc.malloc.pre .c17 [.callIn 5 [] [] 0 0] [.int 24] SharedView.empty ∧
    Libc.malloc.allowed .c17 [.callIn 5 [] [] 0 0, .extCall "malloc" [.mk 64 24] 0] [.mk 64 24] []
      SharedView.empty SharedView.empty (.extRet (some (.mk 64 0x1000)) [.alloc 0x1000 24]) :=
  ⟨trivial, (malloc_allowed_iff ..).2 (by decide)⟩

-- (a) After it, `free` of exactly that block: `pre` holds of the pointer at its start, and the
-- response `[.free 0x1000]` is allowed; then the block is no longer a live `malloc` block.
example : Libc.free.pre .c17 logM [.ptr ⟨some 0x1000, [blkM]⟩] SharedView.empty ∧
    Libc.free.allowed .c17 (logM ++ [.extCall "free" [.mk 64 0x1000] 0]) [.mk 64 0x1000] []
      SharedView.empty SharedView.empty (.extRet none [.free 0x1000]) ∧
    mallocLive logFreed 0x1000 = false :=
  ⟨(free_pre_iff ..).2 (by decide), (free_allowed_iff ..).2 (by decide), by decide⟩

-- (c) `free(NULL)`: `pre` holds of the null pointer, and the response with no operation is allowed.
example : Libc.free.pre .c17 logM [.ptr ⟨some 0, []⟩] SharedView.empty ∧
    Libc.free.allowed .c17 (logM ++ [.extCall "free" [.mk 64 0] 0]) [.mk 64 0] []
      SharedView.empty SharedView.empty (.extRet none []) :=
  ⟨(free_pre_iff ..).2 (by decide), (free_allowed_iff ..).2 (by decide)⟩

-- `pre`'s `ArgView` of a pointer argument is `Mem.argView`'s `.ptr (m.ptrView p)` (no structure
-- argument is involved). This unfolds `argViewAt` only; it does not relate the view to `ToAbi.ptr`.
example (T : LeanCFrontend.Target) (cs : Array LeanCFrontend.Ast.Composite) (es : Array LeanCFrontend.Ast.EnumInfo)
    (m : Mem) (t : LeanCFrontend.Ast.CType) (p : Ptr) : m.argViewAt T cs es t (.ptr p) = .ptr (m.ptrView p) := rfl

/-! ### The library -/

example : Glibc.lib.entries.map (·.sym) = ["putchar", "malloc", "free"] := rfl
example : (Glibc.lib.entries.find? (·.sym == "malloc")).map (·.ty) = some mallocTy := rfl
example : (Glibc.lib.entries.find? (·.sym == "free")).map (·.ty) = some freeTy := rfl
example : Libc.malloc.type = some (0, mallocTy) ∧ Libc.free.type = some (0, freeTy) := ⟨rfl, rfl⟩
example : ({ Glibc.lib with entries := Glibc.lib.entries.drop 1 } : Library).check = true := by decide

/-- A unit declaring `void *malloc(size_t)` and `void free(void *)`. -/
def uHeap : LeanCFrontend.Ast.Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], globals := #[], strings := #[],
    functions := #[
      { name := "malloc", symbol := "malloc", type := mallocTy, linkage := .external, definition := .none,
        isInline := false, noreturn := false, loc := { file := "u.c", line := 1, col := 1, offset := 0 } },
      { name := "free", symbol := "free", type := freeTy, linkage := .external, definition := .none,
        isInline := false, noreturn := false, loc := { file := "u.c", line := 2, col := 1, offset := 0 } }] }

def lHeap : Linked := { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => Profile.base, units := [uHeap] }

-- The library installs, for this link, `Libc.malloc` for `malloc` and `Libc.free` for `free`, with
-- their types in unit 0.
theorem installHeap : Glibc.lib.installFor lHeap =
    some [("malloc", { Libc.malloc with type := some (0, mallocTy) }), ("free", { Libc.free with type := some (0, freeTy) })] :=
  rfl

theorem buildHeap : build [Glibc.lib] lHeap = some fun f =>
    ([("malloc", { Libc.malloc with type := some (0, mallocTy) }), ("free", { Libc.free with type := some (0, freeTy) })].lookup
      f).getD Contract.any := by
  rw [build, ite_eq_left (show ([Glibc.lib].all Library.check && Disjoint [Glibc.lib]) = true by decide)]
  simp only [List.mapM_cons, List.mapM_nil, installHeap]
  rfl

example : ∃ f, build [Glibc.lib] lHeap = some f ∧ f "malloc" = { Libc.malloc with type := some (0, mallocTy) } ∧
    f "free" = { Libc.free with type := some (0, freeTy) } := ⟨_, buildHeap, rfl, rfl⟩

/-! ### The world -/

section World
open TrackerTheorems.Common

def wHeap : World := { libc := [.putchar, .malloc, .free] }

example (S : C.Linked) (syms : String → Nat) : LibFn.malloc.contract? wHeap S syms = some Libc.malloc := by
  simp [LibFn.contract?, wHeap]
example (S : C.Linked) (syms : String → Nat) : LibFn.free.contract? wHeap S syms = some Libc.free := by
  simp [LibFn.contract?, wHeap]
-- Unlisted, they have none (`Contract.any` in `envOf`).
example (S : C.Linked) (syms : String → Nat) : LibFn.malloc.contract? {} S syms = none := by
  simp [LibFn.contract?]
example (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) :
    (envOf wHeap S syms A).contract "free" = Libc.free := by
  simp [envOf, LibFn.ofName?, LibFn.all, LibFn.name, LibFn.contract?, wHeap]
example (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) :
    (envOf wHeap S syms A).contract "malloc" = Libc.malloc := by
  simp [envOf, LibFn.ofName?, LibFn.all, LibFn.name, LibFn.contract?, wHeap]
example : wHeap.names = ["main"] := by decide

example (S : C.Linked) : LibOK S wHeap :=
  ⟨by decide, fun _ => by decide, fun h => by simp [wHeap] at h⟩
example (S : C.Linked) : LibOK S { libc := [.putchar, .malloc] } :=
  ⟨by decide, fun h => by simp at h, fun h => by simp at h⟩
example (S : C.Linked) : ¬ LibOK S { libc := [.putchar, .free] } :=
  fun h => absurd (h.2.1 (by decide)) (by decide)
example (S : C.Linked) : ¬ LibOK S { libc := [.putchar, .malloc, .calloc, .free] } :=
  fun h => absurd (h.1 .calloc (by decide)) (by decide)

end World

end VerifiedCC.AllocTests
