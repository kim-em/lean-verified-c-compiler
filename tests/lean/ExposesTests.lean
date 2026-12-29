/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Statements
import TrackerTheorems.Fib.Program
import TrackerTheorems.Hanoi.Program
import TrackerTheorems.Rgb.Program
import TrackerTheorems.Ptrdiff.Program
import TrackerTheorems.Fib.Theorem
import TrackerTheorems.Top.StartMem
import VerifiedCC.C.SemTests
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.HeapIte

/-!
# Tests of the exposure reservation (docs/design/TRACKER-THEOREMS.md, section 3.5)

`TrackerTheorems/Exposes.lean`, `envOf`'s caller selection
(`TrackerTheorems/Common.lean`) and `Headroom`
(`TrackerTheorems/Statements.lean`). Fixtures:

* **selection by exposure, not by `W.libc`**: an arena-like unit (a
  private static array converted to an integer, `putchar` its only
  library call) and a fib-like one (only `putchar(int)`, and a pointer
  passed to a function the unit defines) have the same world `{}`; only
  the arena-like one exposes (`arena_exposes`, `fibLike_not_exposes`), so
  only its caller is `noEntryAlloc (hostedTopAt …)` (`arena_caller`,
  `fibLike_caller`). A hello-like unit (a string literal passed to
  `printf`) and a times-like one (a local array passed to `printf`) expose
  too (`hello_exposes`, `times_exposes`);
* **the restrictions compose**: a fizzbuzz-like unit (a string literal's
  address passed to `fputs` with `stdout`), in a world with `fputs`, gets
  `noEntryAlloc (hostedTopS …)` (`fizz_caller`), which refuses both an
  allocation and a write to `stdout` at the entry (`fizz_alloc_refused`,
  `fizz_stdout_refused`); the same unit in a world without `fputs` (its
  `stdout` restriction alone off) gets `noEntryAlloc (hostedTopAt …)`
  (`fizz_noFputs_caller`), and a non-exposing unit in a world with `fputs`
  `hostedTopS` alone (`fibLike_fputs_caller`);
* **the published rows that expose nothing are not selected**: fib,
  hanoi, rgb and ptrdiff (`fib_not_exposes` …), so their statements are as
  before;
* **`Headroom`'s two clauses each matter**: a memory whose one revealed
  block covers the address space but the first byte has no window
  (`headroom_revealed_refused`: without the window clause it would), and a
  memory whose one unrevealed block of nearly `2 ^ 47` bytes has a
  consistent placement above the bound that leaves a window, but no
  bounded one that does (`headroom_unbounded_refused`: without the bound
  clause it would); a small memory has it (`headroom_small`);
* **the window is positive and aligned**: a revealed block covering
  `[startStride, 2 ^ 47)` leaves only the window at 0
  (`headroom_zero_refused`), and two revealed blocks `[1, startStride + 1)`
  and `[2 * startStride + 1, 2 ^ 47)` leave a gap of `startStride` bytes
  that no aligned window fits (`headroom_misaligned_refused`);
* **two units**: a call resolves in the calling unit, so an external
  `putstr` is not another unit's `static putstr` (`putstr_exposes`), and a
  call through a pointer object has no known callee
  (`send_exposes`); a unit that defines `putstr` and calls it is not
  selected (`putstr_defined_not_exposes`), nor one whose external
  `putstr` another unit defines with external linkage
  (`putstr_other_unit_not_exposes`);
* **`stdoutModelled` and the plain start-up**: a world with `stdout` modelled
  and `getchar` (`wModel`) has `stdout` among its names, `putcharS`, and
  `hostedTopS`, under `noEntryWrite` for `startup := .plain`
  (`fibLike_model_caller`, `arena_model_caller` with `noEntryAlloc`); its
  caller refuses a write and a loader write at the entry, which `{}`'s
  admits (`model_write_refused`, `model_loaderWrite_refused`), and a
  write after a legal operation (`model_mixed_refused`); it admits an entry
  with no operation (`model_ok`) and a write in the `.exit` after the
  return (`model_exit_write_ok`); `StdinFits` admits `getchar` beside it,
  not beside `fputs`.
-/

namespace TrackerTheorems.ExposesTests

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Common
open VerifiedCC.C.SemTests (intTy ex T blk0 mem1 consistent_one)

def charTy : QualType := .mk (.int .char) {} none
def charPtr : QualType := .mk (.pointer charTy) {} none
def ulongTy : QualType := .mk (.int .ulong) {} none
def arrTy : QualType := .mk (.array (.mk (.int .ulong) {} none) (.fixed 512)) {} none

def e (n : ExprNode) (t : QualType) : Ast.Expr := .mk n t .rvalue default

def fnTy (ps : List QualType) (v : Bool := false) : FunType := .mk intTy ps v true

def fdecl (n : String) (t : FunType) (b : Option FunctionBody) (l : Linkage := .external) : FunctionDecl :=
  { name := n, symbol := n, type := t, linkage := l, definition := if b.isSome then .external else .none,
    isInline := false, noreturn := false, body := b, loc := default }

/-- The function designator `s` of type `t`, decayed to a pointer
(C17 6.3.2.1p4), as the frontend gives a direct call's callee. -/
def fnRef (s : String) (t : FunType) : Ast.Expr :=
  e (.conv .functionDecay (.mk (.var (.global s)) (.mk (.function t) {} none) .lvalue default) false false [])
    (.mk (.pointer (.mk (.function t) {} none)) {} none)

def body (ss : List Stmt) : FunctionBody := { params := #[], locals := #[], body := .block #[] ss.toArray }

def unitOf (fs : List FunctionDecl) : Ast.Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := fs.toArray

def link (u : Ast.Program) : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [u] }

def link2 (u v : Ast.Program) : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [u, v] }

/-- `putchar(65);` -/
def putcharCall : Stmt :=
  .expr (e (.call (fnRef "putchar" (fnTy [intTy])) #[e (.intConst 65) intTy] (fnTy [intTy]) false) intTy)

/-- arena-like: `(uintptr_t)arena_words; putchar(65);` -/
def arenaUnit : Ast.Program :=
  unitOf [fdecl "putchar" (fnTy [intTy]) none,
    fdecl "main" (fnTy []) (some (body [
      .expr (e (.conv .pointerToInt
        (e (.conv .arrayDecay (.mk (.var (.global "arena_words")) arrTy .lvalue default) false false [])
          (.mk (.pointer ulongTy) {} none)) true false []) ulongTy),
      putcharCall]))]

/-- fib-like: `f(p); putchar(65);` with `f` defined in the unit. -/
def fibLikeUnit : Ast.Program :=
  unitOf [fdecl "putchar" (fnTy [intTy]) none,
    fdecl "f" (fnTy [charPtr]) (some (body [])),
    fdecl "main" (fnTy []) (some (body [
      .expr (e (.call (fnRef "f" (fnTy [charPtr])) #[e (.var (.local "p")) charPtr] (fnTy [charPtr]) false) intTy),
      putcharCall]))]

/-- `"..."` decayed to `char *`. -/
def litArg : Ast.Expr := e (.conv .arrayDecay (.mk (.stringLit "s0") charTy .lvalue default) false false []) charPtr

/-- hello-like: `printf("...");` -/
def helloUnit : Ast.Program :=
  unitOf [fdecl "printf" (fnTy [charPtr] true) none,
    fdecl "main" (fnTy []) (some (body [
      .expr (e (.call (fnRef "printf" (fnTy [charPtr] true)) #[litArg] (fnTy [charPtr] true) false) intTy)]))]

/-- times-like: `char row[] = …; printf(row, 1);`, the format a local
array. -/
def timesUnit : Ast.Program :=
  unitOf [fdecl "printf" (fnTy [charPtr] true) none,
    fdecl "main" (fnTy []) (some (body [
      .expr (e (.call (fnRef "printf" (fnTy [charPtr] true))
        #[e (.conv .arrayDecay (.mk (.var (.local "row")) charTy .lvalue default) false false []) charPtr,
          e (.intConst 1) intTy] (fnTy [charPtr] true) false) intTy)]))]

/-- fizzbuzz-like: `fputs("...", stdout); putchar(65);` -/
def fizzUnit : Ast.Program :=
  unitOf [fdecl "putchar" (fnTy [intTy]) none, fdecl "fputs" (fnTy [charPtr, charPtr]) none,
    fdecl "main" (fnTy []) (some (body [
      .expr (e (.call (fnRef "fputs" (fnTy [charPtr, charPtr])) #[litArg, e (.var (.global "stdout")) charPtr]
        (fnTy [charPtr, charPtr]) false) intTy),
      putcharCall]))]

/-- `putstr("...");` in unit 0, which declares `putstr` with external
linkage and does not define it, beside a unit that defines a `static`
function of the same name: the call is to the library's `putstr`, not
to the other unit's. -/
def putstrUnit : Ast.Program :=
  unitOf [fdecl "putstr" (fnTy [charPtr]) none,
    fdecl "main" (fnTy []) (some (body [
      .expr (e (.call (fnRef "putstr" (fnTy [charPtr])) #[litArg] (fnTy [charPtr]) false) intTy)]))]

def staticPutstrUnit : Ast.Program :=
  unitOf [fdecl "putstr" (fnTy [charPtr]) (some (body [])) .internal]

/-- `send("...");` through the file-scope pointer object `send` (its
lvalue conversion, not a function designator), beside a unit that
defines a `static` function `send`: the callee is unknown. -/
def sendUnit : Ast.Program :=
  unitOf [fdecl "main" (fnTy []) (some (body [
      .expr (e (.call (e (.conv .lvalue (.mk (.var (.global "send"))
          (.mk (.pointer (.mk (.function (fnTy [charPtr])) {} none)) {} none) .lvalue default) false false [])
          (.mk (.pointer (.mk (.function (fnTy [charPtr])) {} none)) {} none))
        #[litArg] (fnTy [charPtr]) false) intTy)]))]

def staticSendUnit : Ast.Program :=
  unitOf [fdecl "send" (fnTy [charPtr]) (some (body [])) .internal]

/-! ### Selection -/

theorem arena_exposes : Exposes (link arenaUnit) = true := by decide
theorem fibLike_not_exposes : Exposes (link fibLikeUnit) = false := by decide
theorem hello_exposes : Exposes (link helloUnit) = true := by decide
theorem fizz_exposes : Exposes (link fizzUnit) = true := by decide
theorem times_exposes : Exposes (link timesUnit) = true := by decide

/-- A call resolves in the calling unit: another unit's `static`
function of the same name does not make the call a defined one. -/
theorem putstr_exposes : Exposes (link2 putstrUnit staticPutstrUnit) = true := by decide

/-- A call through a pointer object is to an unknown callee, whatever
function a unit defines under the object's name. -/
theorem send_exposes : Exposes (link2 sendUnit staticSendUnit) = true := by decide

/-- A call resolves across units too: unit 0's external `putstr` is
unit 1's external definition, so the call is not selected (C17 6.2.2p2). -/
theorem putstr_other_unit_not_exposes :
    Exposes (link2 putstrUnit (unitOf [fdecl "putstr" (fnTy [charPtr]) (some (body []))])) = false := by
  decide

/-- The unit defining the function itself, the call is not selected. -/
theorem putstr_defined_not_exposes :
    Exposes (link (unitOf [fdecl "putstr" (fnTy [charPtr]) (some (body [])),
      fdecl "main" (fnTy []) (some (body [
        .expr (e (.call (fnRef "putstr" (fnTy [charPtr])) #[litArg] (fnTy [charPtr]) false) intTy)]))])) = false := by
  decide

def wFizz : World := { libc := [.putchar, .fputs] }

theorem arena_caller (syms : String → Nat) (A : Nat → Prop) :
    (envOf {} (link arenaUnit) syms A).topLevel = Libc.noEntryAlloc (Libc.hostedTopAt (syms "main")) := by
  simp [envOf, arena_exposes]

theorem fibLike_caller (syms : String → Nat) (A : Nat → Prop) :
    (envOf {} (link fibLikeUnit) syms A).topLevel = Libc.hostedTopAt (syms "main") := by
  simp [envOf, fibLike_not_exposes]

theorem fizz_caller (syms : String → Nat) (A : Nat → Prop) :
    (envOf wFizz (link fizzUnit) syms A).topLevel =
      Libc.noEntryAlloc (Libc.hostedTopS (syms "main") (syms "stdout")) := by
  simp [envOf, wFizz, fizz_exposes]

theorem fizz_noFputs_caller (syms : String → Nat) (A : Nat → Prop) :
    (envOf { libc := [.putchar] } (link fizzUnit) syms A).topLevel =
      Libc.noEntryAlloc (Libc.hostedTopAt (syms "main")) := by
  simp [envOf, fizz_exposes]

theorem fibLike_fputs_caller (syms : String → Nat) (A : Nat → Prop) :
    (envOf wFizz (link fibLikeUnit) syms A).topLevel = Libc.hostedTopS (syms "main") (syms "stdout") := by
  simp [envOf, wFizz, fibLike_not_exposes]

/-- The fizzbuzz-like world's caller refuses an allocation at the entry
(`main` at 64, `stdout` at 200) … -/
theorem fizz_alloc_refused (A : Nat → Prop) (V : SharedView) :
    ¬ (envOf wFizz (link fizzUnit) (fun s => if s = "main" then 64 else 200) A).topLevel [] V V
      (.callIn 64 [] [.alloc 4096 16] 0 0) := by
  rw [fizz_caller]; simp [Libc.noEntryAlloc, Libc.NoAllocs]

/-- … and a write to `stdout`, … -/
theorem fizz_stdout_refused (A : Nat → Prop) (V : SharedView) :
    ¬ (envOf wFizz (link fizzUnit) (fun s => if s = "main" then 64 else 200) A).topLevel [] V V
      (.callIn 64 [] [.write 203 0] 0 0) := by
  rw [fizz_caller]; simp [Libc.noEntryAlloc, Libc.hostedTopS, Libc.StdoutRange]

/-- … and admits an entry that does neither. -/
theorem fizz_ok (A : Nat → Prop) (V : SharedView) :
    (envOf wFizz (link fizzUnit) (fun s => if s = "main" then 64 else 200) A).topLevel [] V V
      (.callIn 64 [] [.write 300 0] 0 0) := by
  rw [fizz_caller]
  simp [Libc.noEntryAlloc, Libc.NoAllocs, Libc.hostedTopS, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads,
    Libc.StdoutRange]

/-- The arena-like world's caller refuses an allocation at the entry,
which the fib-like world's, with the same record `{}`, admits. -/
theorem arena_alloc_refused (A : Nat → Prop) (V : SharedView) :
    ¬ (envOf {} (link arenaUnit) (fun _ => 64) A).topLevel [] V V (.callIn 64 [] [.alloc 4096 16] 0 0) ∧
      (envOf {} (link fibLikeUnit) (fun _ => 64) A).topLevel [] V V (.callIn 64 [] [.alloc 4096 16] 0 0) := by
  rw [arena_caller, fibLike_caller]
  simp [Libc.noEntryAlloc, Libc.NoAllocs, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]

/-! ### `stdoutModelled` and the plain start-up -/

/-- A world whose units read `stdout` without `fputs`, with `getchar`, and
no store at the entry (nauty's). -/
def wModel : World := { libc := [.putchar, .getchar], stdin := some [], stdoutModelled := true, startup := .plain }

/-- `stdout` modelled selects `hostedTopS` (and `stdout` is a name);
`startup := .plain` wraps it in `noEntryWrite`. -/
theorem fibLike_model_caller (syms : String → Nat) (A : Nat → Prop) :
    (envOf wModel (link fibLikeUnit) syms A).topLevel =
      Libc.noEntryWrite (Libc.hostedTopS (syms "main") (syms "stdout")) := by
  simp [envOf, wModel, fibLike_not_exposes]

theorem wModel_names : wModel.names = ["main", "stdout"] := by decide

/-- `putchar`'s contract in that world is `putcharS`. -/
theorem wModel_putchar (S : Linked) (syms : String → Nat) :
    LibFn.putchar.contract? wModel S syms = some (Libc.putcharS (syms "stdout")) := by
  simp [LibFn.contract?, wModel]

/-- The restrictions compose with `noEntryAlloc` on an exposing unit. -/
theorem arena_model_caller (syms : String → Nat) (A : Nat → Prop) :
    (envOf wModel (link arenaUnit) syms A).topLevel =
      Libc.noEntryWrite (Libc.noEntryAlloc (Libc.hostedTopS (syms "main") (syms "stdout"))) := by
  simp [envOf, wModel, arena_exposes]

/-- The world's caller refuses a write at the entry, of any byte, which
the default world's (`{}`) admits, … -/
theorem model_write_refused (A : Nat → Prop) (V : SharedView) :
    ¬ (envOf wModel (link fibLikeUnit) (fun s => if s = "main" then 64 else 200) A).topLevel [] V V
      (.callIn 64 [] [.write 300 0] 0 0) ∧
    (envOf {} (link fibLikeUnit) (fun _ => 64) A).topLevel [] V V (.callIn 64 [] [.write 300 0] 0 0) := by
  rw [fibLike_model_caller, fibLike_caller]
  simp [Libc.noEntryWrite, Libc.NoWrites, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]

/-- … and a loader write, … -/
theorem model_loaderWrite_refused (A : Nat → Prop) (V : SharedView) :
    ¬ (envOf wModel (link fibLikeUnit) (fun s => if s = "main" then 64 else 200) A).topLevel [] V V
      (.callIn 64 [] [.loaderWrite "x" 0 1] 0 0) := by
  rw [fibLike_model_caller]; simp [Libc.noEntryWrite, Libc.NoWrites]

/-- … and admits an entry with no operation. -/
theorem model_ok (A : Nat → Prop) (V : SharedView) :
    (envOf wModel (link fibLikeUnit) (fun s => if s = "main" then 64 else 200) A).topLevel [] V V
      (.callIn 64 [] [] 0 0) := by
  rw [fibLike_model_caller]
  simp [Libc.noEntryWrite, Libc.NoWrites, Libc.hostedTopS, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]

/-- … refuses a write after a legal operation in the same call in, … -/
theorem model_mixed_refused (A : Nat → Prop) (V : SharedView) :
    ¬ (envOf wModel (link fibLikeUnit) (fun s => if s = "main" then 64 else 200) A).topLevel [] V V
      (.callIn 64 [] [.output 1 65, .write 300 0] 0 0) := by
  rw [fibLike_model_caller]; simp [Libc.noEntryWrite, Libc.NoWrites]

/-- … and leaves the `.exit` after `main`'s return as the wrapped caller has it: a
write there (not to `stdout`) is admitted. -/
theorem model_exit_write_ok (sn : Snapshot) (A : Nat → Prop) (V : SharedView) :
    (envOf wModel (link fibLikeUnit) (fun s => if s = "main" then 64 else 200) A).topLevel
      [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn] V V (.exit 0 [.write 300 0]) := by
  rw [fibLike_model_caller]
  simp only [Libc.noEntryWrite, Libc.hostedTopS, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]
  exact ⟨⟨⟨[.callIn 64 [] [] 0 0], sn, rfl⟩, by simp⟩, by simp [Libc.StdoutRange]⟩

/-- `getchar` may stand beside a modelled `stdout`, not beside `fputs`. -/
example : StdinFits (link fibLikeUnit) wModel = true := by decide
example : StdinFits (link fibLikeUnit) { wModel with libc := [.putchar, .getchar, .fputs] } = false := by decide

/-! ### The published rows -/

theorem fib_not_exposes (o : Compile.Opts) : Exposes (linkOf [Fib.program] [o]) = false :=
  show Exposes (link Fib.program) = false by decide
theorem hanoi_not_exposes (o : Compile.Opts) : Exposes (linkOf [Hanoi.program] [o]) = false :=
  show Exposes (link Hanoi.program) = false by decide
theorem rgb_not_exposes (o : Compile.Opts) : Exposes (linkOf [Rgb.program] [o]) = false :=
  show Exposes (link Rgb.program) = false by decide
theorem ptrdiff_not_exposes (o : Compile.Opts) : Exposes (linkOf [Ptrdiff.program] [o]) = false :=
  show Exposes (link Ptrdiff.program) = false by decide

/-! ### `Headroom` -/

/-- A block of every byte but the first, revealed at 1. -/
def bigRev : Block := blk0 .unknown (Mem.addrBound - 1) 1 (.object true) .env (some 1) true

/-- The same, unrevealed. -/
def bigUnrev : Block := blk0 .unknown (Mem.addrBound - 1) 1 (.object true) .unit none false

/-- **No window beside a block that fills the address space**: the
window clause refuses it. -/
theorem headroom_revealed_refused : ¬ Headroom (mem1 bigRev) := by
  rintro ⟨pl, a, hc, -, ha, -, hle, hd⟩
  have hp := (hc.1 0 bigRev rfl).2.2.2 1 rfl
  have h := hd 0 bigRev rfl
  simp only [bigRev, blk0, startStride, Mem.addrBound] at h hle hp
  omega

/-- **An unrevealed block of nearly `2 ^ 47` bytes**: placed at
`2 ^ 47` it is consistent and leaves the window at `startStride`, but
that placement is not bounded, and a bounded one puts it at 1: the bound
clause refuses it. -/
theorem headroom_unbounded_refused : ¬ Headroom (mem1 bigUnrev) := by
  rintro ⟨pl, a, hc, hb, ha, -, hle, hd⟩
  have hpos := (hc.1 0 bigUnrev rfl).2.1
  have hbd := hb 0 bigUnrev rfl
  have h := hd 0 bigUnrev rfl
  simp only [bigUnrev, blk0, startStride, Mem.addrBound] at h hle hbd
  omega

/-- Without the bound clause, it would have the window: a consistent
placement at `2 ^ 47`. -/
theorem bigUnrev_consistent_high : Mem.Consistent (mem1 bigUnrev) (fun _ => Mem.addrBound) ∧
    ¬ Mem.Bounded (mem1 bigUnrev) (fun _ => Mem.addrBound) := by
  refine ⟨⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mem1] at hc⟩, fun h => ?_⟩
  · by_cases h : b = 0
    · subst h; simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      refine ⟨by simp [bigUnrev, blk0, Nat.mod_one], by decide, ⟨by simp [bigUnrev, blk0], by simp [bigUnrev, blk0, Mem.addrBound],
        by simp [bigUnrev, blk0]⟩, by simp [bigUnrev, blk0]⟩
    · simp [mem1, h] at hb
  · by_cases h : b = 0
    · by_cases h' : b' = 0
      · exact absurd (h.trans h'.symm) hne
      · simp [mem1, h'] at hb'
    · simp [mem1, h] at hb
  · have := h 0 bigUnrev rfl
    simp [bigUnrev, blk0, Mem.addrBound] at this

/-- A revealed block over `[startStride, 2 ^ 47)`. -/
def topRev : Block := blk0 .unknown (Mem.addrBound - startStride) 1 (.object true) .env (some startStride) true

/-- **The window is positive**: only the window at 0 misses `topRev`. -/
theorem headroom_zero_refused : ¬ Headroom (mem1 topRev) := by
  rintro ⟨pl, a, hc, -, ha, hal, hle, hd⟩
  have hp := (hc.1 0 topRev rfl).2.2.2 startStride rfl
  have h := hd 0 topRev rfl
  simp only [topRev, blk0, startStride, Mem.addrBound] at h hle hp hal
  omega

/-- Two blocks, revealed at `x` and `y`. -/
def mem2 (x : Block) (y : Block) : Mem :=
  { mem1 x with blocks := fun b => if b = 0 then some x else if b = 1 then some y else none, next := 2 }

def lowRev : Block := blk0 .unknown startStride 1 (.object true) .env (some 1) true
def highRev : Block :=
  blk0 .unknown (Mem.addrBound - 2 * startStride - 1) 1 (.object true) .env (some (2 * startStride + 1)) true

/-- **The window is aligned**: the gap `[startStride + 1,
2 * startStride + 1)` has `startStride` bytes but holds no aligned
window. -/
theorem headroom_misaligned_refused : ¬ Headroom (mem2 lowRev highRev) := by
  rintro ⟨pl, a, hc, -, ha, hal, hle, hd⟩
  have hp₀ := (hc.1 0 lowRev rfl).2.2.2 1 rfl
  have hp₁ := (hc.1 1 highRev rfl).2.2.2 (2 * startStride + 1) rfl
  have h₀ := hd 0 lowRev rfl
  have h₁ := hd 1 highRev rfl
  simp only [lowRev, highRev, blk0, startStride, Mem.addrBound] at h₀ h₁ hle hp₀ hp₁ hal
  omega

/-- A one-block memory has it: the block at 64, the window at
`startStride`. -/
theorem headroom_small : Headroom (mem1 (blk0 .unknown 16 8 (.object true) .unit none false)) := by
  refine ⟨fun _ => 64, startStride, consistent_one _ 64 (by decide) (by decide) (by decide) (by simp [blk0]),
    fun b blk hb => ?_, by decide, by decide, by decide, fun b blk hb => ?_⟩ <;>
  · by_cases h : b = 0
    · subst h; simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp [blk0, startStride, Mem.addrBound]
    · simp [mem1, h] at hb

/-! ### Fresh ambiguity identifiers are not vacuous

`MemOK`, its `AmbFresh` and `AmbAdj` parts included, holds of a real
program's startup memory: fib's, as `startMem` builds it for every option
set fib's facts admit (its comparison list is empty, so it holds no
ambiguity). It holds too of a memory that does hold one (`ambHeld`: a
live object byte naming `.amb 0 1 0`, of two adjacent blocks). And the
parts reject what they should: a memory whose one recorded comparison
names `.amb 0 1 0` meets `AmbFresh` once the identifier 0 is issued, and
not before, and meets `AmbAdj` only with blocks 0 and 1 adjacent. -/

section AmbFreshNonVacuous

open VerifiedCC VerifiedCC.C VerifiedCC.Logic

example (os : List Compile.Opts) (ho : UnitOpts os [Fib.program]) :
    MemOK (Top.startMem (linkOf [Fib.program] os)) := by
  have hm := Top.startMem_init (Fib.facts.wf os ho) (Fib.facts.worldFits os ho).2.2.1
  exact Fib.facts.memOK_start os ho hm (cs := (Top.startMem (linkOf [Fib.program] os)).constraints)
    (fun c hc => by rw [hm.constraints] at hc; cases hc) (fun c hc => by rw [hm.constraints] at hc; cases hc) hm.placed

/-- At startup the next identifier has no choice, and no live exposed
object is empty (`AmbFresh.choice`, `MemOK.noEmptyExposed`). -/
example (os : List Compile.Opts) (ho : UnitOpts os [Fib.program]) :
    (Top.startMem (linkOf [Fib.program] os)).choiceOf (Top.startMem (linkOf [Fib.program] os)).ambNext = none ∧
      NoEmptyExposed (Top.startMem (linkOf [Fib.program] os)) := by
  have hm := Top.startMem_init (Fib.facts.wf os ho) (Fib.facts.worldFits os ho).2.2.1
  have h := Fib.facts.memOK_start os ho hm (cs := (Top.startMem (linkOf [Fib.program] os)).constraints)
    (fun c hc => by rw [hm.constraints] at hc; cases hc) (fun c hc => by rw [hm.constraints] at hc; cases hc) hm.placed
  exact ⟨h.ambFresh.choice _ (Nat.le_refl _), h.noEmptyExposed⟩

/-- A choice for an identifier not yet issued breaks `AmbFresh.choice`. -/
example : ¬ AmbFresh { Mem.empty with ambChoice := fun _ => some true } := fun h => by
  have := h.choice 0 (Nat.zero_le _); simp [Mem.choiceOf] at this

/-- A live exposed object of no bytes breaks `NoEmptyExposed`. -/
def emptyExposed : Block :=
  { size := 0, align := 1, contents := fun _ => .undef, alive := true, addr := some 16, exposed := true,
    born := 0, died := none, kind := .object true, owner := .envHeap, ty := .unknown, eff := fun _ => none,
    regLike := false }

example : ¬ NoEmptyExposed { Mem.empty with blocks := fun b => if b = 0 then some emptyExposed else none } :=
  fun h => by have := h 0 _ rfl rfl rfl rfl; simp [emptyExposed] at this

/-- Each qualifier of `NoEmptyExposed` binds: an empty block that is dead,
not an object, or private (as raw `Mem.alloc 0` makes one) breaks nothing. -/
theorem noEmptyExposed_one (blk : Block)
    (h : blk.alive = true → blk.isObject = true → blk.exposed = true → 0 < blk.size) :
    NoEmptyExposed { Mem.empty with blocks := fun b => if b = 0 then some blk else none } := by
  intro b blk' hb; simp only at hb; split at hb
  · cases hb; exact h
  · cases hb

example : NoEmptyExposed { Mem.empty with blocks := fun b => if b = 0 then some { emptyExposed with alive := false } else none } :=
  noEmptyExposed_one _ fun h => by cases h

example : NoEmptyExposed { Mem.empty with
    blocks := fun b => if b = 0 then some { emptyExposed with kind := .function none "f" } else none } :=
  noEmptyExposed_one _ fun _ h => by cases h

example : NoEmptyExposed { Mem.empty with blocks := fun b => if b = 0 then some { emptyExposed with exposed := false } else none } :=
  noEmptyExposed_one _ fun _ _ h => by cases h

/-- Choices are keyed by representative: with identifier 0 issued and the
classes of 0 and 2 swapped, a choice at raw key 0 is identifier 2's, not
yet issued, and breaks `AmbFresh`; one at raw key 2 is identifier 0's. -/
def swapRep (k : Nat) : Nat := if k = 0 then 2 else if k = 2 then 0 else k

def choiceAt (r : Nat) : Mem :=
  { Mem.empty with ambNext := 1, ambRep := swapRep, ambChoice := fun j => if j = r then some true else none }

theorem choiceAt_none (r b₁ b₂ j) : ¬ (choiceAt r).AmbAt b₁ b₂ j := by
  rintro (⟨_, _, _, _, _, h, -⟩ | ⟨c, hc, -⟩ | ⟨_, _, _, h, -⟩)
  · simp [choiceAt, Mem.empty] at h
  · simp [choiceAt, Mem.empty] at hc
  · simp [choiceAt, Mem.empty] at h

example : ¬ AmbFresh (choiceAt 0) := fun h => by
  have := h.choice 2 (by decide); simp [choiceAt, Mem.choiceOf, swapRep] at this

example : AmbFresh (choiceAt 2) where
  rep k hk j hj := by
    simp only [choiceAt, swapRep]; split <;> split <;> (try split) <;> (try split) <;> simp_all <;> omega
  below _ _ _ h := (choiceAt_none _ _ _ _ h).elim
  pairs _ _ _ _ _ _ h := (choiceAt_none _ _ _ _ h).elim
  choice k hk := by
    have hk : 1 ≤ k := hk
    simp only [choiceAt, Mem.choiceOf, swapRep]; split <;> (try split) <;> simp_all <;> omega

example : (choiceAt 2).choiceOf 0 = some true := rfl

/-- An environment allocation installs no empty exposed object: `MemOK`
survives a one-byte `EnvOp.alloc` and a write into it, and one of no
bytes is no `EnvOps` step (`Mem.EnvOps.alloc` asks `0 < n`). -/
example {m m' : Mem} {A : Nat → Prop} {a : Nat} {v : BitVec 8} (h : MemOK m)
    (he : Mem.EnvOps A m [.alloc a 1, .write a v] m') : NoEmptyExposed m' :=
  (h.envOps he (by intro op hop; simp at hop; rcases hop with rfl | rfl <;> simp)).noEmptyExposed

example {m m' : Mem} {A : Nat → Prop} {a : Nat} : ¬ Mem.EnvOps A m [.alloc a 0] m' := by
  intro he; cases he; omega

/-- The empty memory recording `.amb 0 1 0 = .addr 16`, with `n` identifiers issued. -/
def ambOne (n : Nat) : Mem :=
  { Mem.empty with ambNext := n, constraints := [⟨.amb 0 1 0, .addr 16, true⟩] }

example : AmbFresh (ambOne 1) where
  rep k hk j hj := by simpa [ambOne, Mem.empty] using hj
  choice k _ := by simp [ambOne, Mem.empty, Mem.choiceOf]
  below b₁ b₂ j := by
    rintro (⟨_, _, _, _, _, h, -⟩ | ⟨c, hc, hp⟩ | ⟨_, _, _, h, -⟩)
    · simp [ambOne, Mem.empty] at h
    · simp only [ambOne, List.mem_singleton] at hc ⊢; subst hc
      rcases hp with ⟨-, hp | hp⟩ <;> simp at hp; omega
    · simp [ambOne, Mem.empty] at h
  pairs b₁ b₂ j b₁' b₂' j' := by
    have key : ∀ b₁ b₂ j, (ambOne 1).AmbAt b₁ b₂ j → b₁ = 0 ∧ b₂ = 1 := by
      rintro b₁ b₂ j (⟨_, _, _, _, _, h, -⟩ | ⟨c, hc, hp⟩ | ⟨_, _, _, h, -⟩)
      · simp [ambOne, Mem.empty] at h
      · simp only [ambOne, List.mem_singleton] at hc; subst hc
        rcases hp with ⟨-, hp | hp⟩ <;> simp at hp; exact ⟨hp.1.symm, hp.2.1.symm⟩
      · simp [ambOne, Mem.empty] at h
    intro ha ha' _
    obtain ⟨h1, h2⟩ := key _ _ _ ha
    obtain ⟨h1', h2'⟩ := key _ _ _ ha'
    exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩

example : ¬ AmbFresh (ambOne 0) := fun h =>
  absurd (h.below 0 1 0 (.inr (.inl ⟨_, List.mem_singleton_self _, by simp [PlaceCon.AmbNull], .inl rfl⟩))) (by simp [ambOne])

/-- `ambOne 1` holds the ambiguity of blocks `0` and `1`, which it lacks:
its candidates are not adjacent. -/
example : ¬ AmbAdj (ambOne 1) := fun h => by
  obtain ⟨-, _, _, _, hb, -⟩ := h 0 1 0 (.inr (.inl ⟨_, List.mem_singleton_self _, by simp [PlaceCon.AmbNull], .inl rfl⟩))
  simp [ambOne, Mem.empty] at hb

/-- The empty memory recording `.amb 0 1 0 ≠ .addr 0` and its mirror,
with no identifier issued. It tests the syntactic exclusion: neither
record is where memory holds the ambiguity (`PlaceCon.AmbNull`), so the
memory is fresh and adjacent (`AmbFresh`, `AmbAdj`). -/
def ambNullOne : Mem :=
  { Mem.empty with constraints := [⟨.amb 0 1 0, .addr 0, false⟩, ⟨.addr 0, .amb 0 1 0, false⟩] }

theorem ambNullOne_none (b₁ b₂ j) : ¬ ambNullOne.AmbAt b₁ b₂ j := by
  rintro (⟨_, _, _, _, _, h, -⟩ | ⟨c, hc, hn, -⟩ | ⟨_, _, _, h, -⟩)
  · simp [ambNullOne, Mem.empty] at h
  · simp only [ambNullOne, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hn ⟨rfl, .inl ⟨⟨_, _, _, rfl⟩, rfl⟩⟩
    · exact hn ⟨rfl, .inr ⟨rfl, _, _, _, rfl⟩⟩
  · simp [ambNullOne, Mem.empty] at h

example : AmbFresh ambNullOne ∧ AmbAdj ambNullOne :=
  ⟨⟨fun k hk j hj => by simpa [ambNullOne, Mem.empty] using hj,
    fun _ _ _ h => (ambNullOne_none _ _ _ h).elim, fun _ _ _ _ _ _ h => (ambNullOne_none _ _ _ h).elim,
    fun _ _ => by simp [ambNullOne, Mem.empty, Mem.choiceOf]⟩,
   fun _ _ _ h => (ambNullOne_none _ _ _ h).elim⟩

/-- The same comparisons found equal do bind a placement, and are held. -/
example : ({ Mem.empty with constraints := [⟨.amb 0 1 0, .addr 0, true⟩] } : Mem).AmbAt 0 1 0 :=
  .inr (.inl ⟨_, List.mem_singleton_self _, by simp [PlaceCon.AmbNull], .inl rfl⟩)

/-- A live exposed cell of 4 bytes at address `a`. -/
def cell4 (a : Nat) : Block :=
  { size := 4, align := 1, contents := fun _ => .undef, alive := true, addr := some a, exposed := true,
    born := 0, died := none, kind := .object true, owner := .envHeap, ty := .unknown, eff := fun _ => none,
    regLike := false }

/-- `ambOne 1` with blocks `0` and `1` adjacent, at 16 and 20. -/
def ambAdjOne : Mem :=
  { ambOne 1 with blocks := fun b => if b = 0 then some (cell4 16) else if b = 1 then some (cell4 20) else none }

example : AmbAdj ambAdjOne := by
  rintro b₁ b₂ j (⟨b, _, _, _, _, h, -, -, -, hc⟩ | ⟨c, hc, hp⟩ | ⟨_, _, _, h, -⟩)
  · simp only [ambAdjOne] at h; split at h
    · cases h; simp [cell4] at hc
    · split at h
      · cases h; simp [cell4] at hc
      · cases h
  · simp only [ambAdjOne, ambOne, List.mem_singleton] at hc; subst hc
    rcases hp with ⟨-, hp | hp⟩ <;> simp at hp
    obtain ⟨rfl, rfl, -⟩ := hp
    exact ⟨by decide, cell4 16, cell4 20, 16, by simp [ambAdjOne], by simp [ambAdjOne], rfl, rfl, rfl, by decide⟩
  · simp [ambAdjOne, ambOne, Mem.empty] at h

/-- The lower candidate's conjuncts of `Mem.AdjPair` bind: a pair whose
lower candidate is empty, or not exposed, is none. -/
def pairOf (lo hi : Block) : Mem :=
  { ambOne 1 with blocks := fun b => if b = 0 then some lo else if b = 1 then some hi else none }

example : ¬ (pairOf { cell4 16 with size := 0 } (cell4 16)).AdjPair 0 1 := by
  rintro ⟨-, blk₁, -, -, h₁, -, -, -, -, hz⟩
  simp [pairOf] at h₁; subst h₁; simp at hz

example : ¬ (pairOf { cell4 16 with exposed := false } (cell4 20)).AdjPair 0 1 := by
  rintro ⟨-, blk₁, -, -, h₁, -, -, -, he, -⟩
  simp [pairOf] at h₁; subst h₁; simp at he

/-- A live shared, exposed cell of 4 bytes at address `a`, its byte 0 holding `x`. -/
def heldCell (a : Nat) (x : AByte) : Block :=
  { size := 4, align := 1, contents := fun i => if i = 0 then x else .undef, alive := true, addr := some a,
    exposed := true, shared := true, born := 0, died := none, kind := .object true, owner := .unit,
    ty := .unknown, eff := fun _ => none, regLike := false }

/-- **A sound memory holding an ambiguity**: block 1 at 20 holds a
fragment of `.amb 0 1 0`, whose candidates 0 (at 16) and 1 are adjacent;
the identifier 0 is issued. -/
def ambHeld : Mem :=
  { Mem.empty with
    blocks := fun b => if b = 0 then some (heldCell 16 .undef)
      else if b = 1 then some (heldCell 20 (.frag (.amb 0 1 0 .whole) 0)) else none,
    next := 2, ambNext := 1 }

theorem ambHeld_at00 : ambHeld.AmbAt 0 1 0 := .inl ⟨1, _, 0, .whole, 0, rfl, rfl, rfl, by decide, rfl⟩

theorem ambHeld_at {b₁ b₂ j} (h : ambHeld.AmbAt b₁ b₂ j) : b₁ = 0 ∧ b₂ = 1 ∧ j = 0 := by
  rcases h with ⟨b, blk, i, s, k, hb, -, -, -, hc⟩ | ⟨c, hc, -⟩ | ⟨_, _, _, h, -⟩
  · simp only [ambHeld] at hb; split at hb
    · cases hb; simp only [heldCell] at hc; split at hc <;> cases hc
    · split at hb
      · cases hb; simp only [heldCell] at hc; split at hc
        · cases hc; exact ⟨rfl, rfl, rfl⟩
        · cases hc
      · cases hb
  · simp [ambHeld, Mem.empty] at hc
  · simp [ambHeld, Mem.empty] at h

theorem ambHeld_ok : MemOK ambHeld where
  minv := by
    refine ⟨fun b hb => ?_, fun b blk hb _ => ?_, ⟨fun b => if b = 0 then 16 else 20, ?_, ?_, ?_⟩⟩
    · have hb' : 2 ≤ b := hb
      have h0 : b ≠ 0 := by bomega
      have h1 : b ≠ 1 := by bomega
      simp [ambHeld, h0, h1]
    · simp only [ambHeld] at hb; split at hb
      · cases hb; rfl
      · split at hb
        · cases hb; rfl
        · cases hb
    · intro b blk hb
      simp only [ambHeld] at hb; split at hb
      · cases hb; subst_vars; decide
      · split at hb
        · cases hb; subst_vars; decide
        · cases hb
    · intro b b' blk blk' hne hb hb' _ _
      simp only [ambHeld] at hb hb'
      split at hb <;> split at hb' <;> (try split at hb) <;> (try split at hb') <;> cases hb <;> cases hb' <;>
        subst_vars <;> simp_all [heldCell]
    · intro c hc; simp [ambHeld, Mem.empty] at hc
  clocked b blk d hb hd := by
    simp only [ambHeld] at hb; split at hb
    · cases hb; cases hd
    · split at hb
      · cases hb; cases hd
      · cases hb
  cons c hc := by simp [ambHeld, Mem.empty] at hc
  exposed b blk hb he := by
    simp only [ambHeld] at hb; split at hb
    · cases hb; rfl
    · split at hb
      · cases hb; rfl
      · cases hb
  words b blk i p hb hs hi := by
    simp only [ambHeld] at hb; split at hb
    · cases hb; simp [heldCell] at hi
    · split at hb
      · cases hb; simp [heldCell] at hi
      · cases hb
  frags b blk i p k hb _ _ _ hc b₀ hpb := by
    have key : ∀ b₀ : BlockId, b₀ = 0 ∨ b₀ = 1 →
        ∃ blk₀, ambHeld.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true := by
      rintro b₀ (rfl | rfl)
      · exact ⟨_, rfl, rfl, rfl⟩
      · exact ⟨_, rfl, rfl, rfl⟩
    simp only [ambHeld] at hb; split at hb
    · cases hb; simp only [heldCell] at hc; split at hc <;> cases hc
    · split at hb
      · cases hb; simp only [heldCell] at hc; split at hc
        · cases hc
          rcases hpb with ⟨_, _, h⟩ | ⟨_, _, _, _, h, hb'⟩
          · cases h
          · cases h; exact key _ hb'
        · cases hc
      · cases hb
  ambFresh := by
    refine ⟨fun k hk j hj => ?_, fun b₁ b₂ j ha => ?_, fun b₁ b₂ j b₁' b₂' j' ha ha' _ => ?_, fun k _ => ?_⟩
    · simpa [ambHeld, Mem.empty] using hj
    · obtain ⟨-, -, rfl⟩ := ambHeld_at ha; decide
    · obtain ⟨rfl, rfl, -⟩ := ambHeld_at ha
      obtain ⟨rfl, rfl, -⟩ := ambHeld_at ha'
      exact ⟨rfl, rfl⟩
    · simp [ambHeld, Mem.empty, Mem.choiceOf]
  ambAdj b₁ b₂ j ha := by
    obtain ⟨rfl, rfl, -⟩ := ambHeld_at ha
    exact ⟨by decide, _, _, 16, rfl, rfl, rfl, rfl, rfl, by decide⟩
  noEmptyExposed b blk hb _ _ _ := by
    simp only [ambHeld] at hb; split at hb
    · cases hb; decide
    · split at hb
      · cases hb; decide
      · cases hb

/-- **The lower candidate freed while the ambiguity is held**: after
block 0 dies, block 1 still holds the fragment, and the dead lower
candidate is still exposed and of some bytes (`MemOK.ambLowExposed`). -/
def ambFreed : Mem := ambHeld.free 0 (heldCell 16 .undef)

example : (∃ blk, ambFreed.blocks 0 = some blk ∧ blk.alive = false ∧ blk.exposed = true ∧ 0 < blk.size) := by
  have h : MemOK ambFreed := ambHeld_ok.free rfl rfl
  have ha : ambFreed.AmbAt 0 1 0 := .inl ⟨1, _, 0, .whole, 0, rfl, rfl, rfl, by decide, rfl⟩
  exact ⟨_, rfl, rfl, h.ambLowExposed ha rfl⟩

/-- **A commit for an issued identifier**: it makes the choice, a second
commit keeps it, and the memory stays sound, so the next identifier has
none (`MemOK.choice_fresh`, the step `Fr.commit` takes). -/
def ambCommitted : Mem := ambHeld.commit (.amb 0 1 0 .whole) true

example : ambCommitted.choiceOf 0 = some true ∧ (ambCommitted.commit (.amb 0 1 0 .whole) false).choiceOf 0 = some true :=
  ⟨rfl, rfl⟩

example : MemOK ambCommitted ∧ ambCommitted.choiceOf 1 = none := by
  have h : MemOK ambCommitted := by
    rw [ambCommitted, VCG.commit_eq]
    refine ambHeld_ok.setChoice _ (ambHeld_ok.choice_fresh fun k => ?_)
    by_cases hk : k = 0
    · subst hk; exact .inr ⟨0, by decide, rfl⟩
    · refine .inl ?_
      simp [Mem.commit, Mem.choiceOf, ambHeld, Mem.empty, hk]
  exact ⟨h, h.ambFresh.choice 1 (Nat.le_refl _)⟩

/-- `Fr.commit`'s issuance premise is met by a heap view's cell. -/
example {L : Linked} {m₀ M : Mem} {A S} {E : List VCG.HCell} {c : VCG.HCell}
    (hF : VCG.Fr L m₀ A S M) (hE : VCG.HCells M E) (hc : c ∈ E) (s : Bool) :
    VCG.Fr L (m₀.commit c.q s) A S (M.commit c.q s) :=
  hF.commit c.q s fun _ _ _ _ hq => VCG.HCells.issued hF.base.ok hE hc hq

/-! The ambiguity premises of the frame library on an ambiguous value:
an entry's arguments (`Fr0.entry`'s `hv`) and a stored pointer
(`Fr.storePtr`'s `hq`) are met for the ambiguity `ambHeld` holds
(`MemOK.ambJoin_held`, `MemOK.ambJoin_ptr`), and not for one not issued. -/

example : AmbJoin ambHeld (ValsAmb [.ptr (.amb 0 1 0 .whole)]) :=
  ambHeld_ok.ambJoin_held fun b₁ b₂ j ⟨v, hv, ha⟩ => by
    simp only [List.mem_singleton] at hv; subst hv
    obtain ⟨s, he⟩ := ha; cases he; exact ambHeld_at00

example : AmbJoin ambHeld (BytesAmb (ptrFrags (.amb 0 1 0 .whole))) :=
  ambHeld_ok.ambJoin_ptr fun b₁ b₂ j s he => by cases he; exact ambHeld_at00

example : ¬ AmbJoin ambHeld (ValsAmb [.ptr (.amb 0 1 5 .whole)]) := fun h => by
  have := (h 0 1 5 ⟨_, List.mem_singleton_self _, .whole, rfl⟩).1
  simp [ambHeld, Mem.empty] at this

end AmbFreshNonVacuous

end TrackerTheorems.ExposesTests
