/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Program
import TrackerTheorems.Statements

/-!
# fib: what the program does, and what its machine code does

The tracker's `fib` (`scripts/tracker/classics/fib.c`, built with
`-DFIB_MAX=38` as its bench workload is, docs/TRACKER.md, *Theorems*)
prints `fib 0`, …, `fib 38` in decimal, one per line, with `putchar`,
and returns 0: it passes those characters to `putchar`, in order, and
the theorem says that it does, whatever each call returns (a call may
fail with `EOF`, `Common.Run`). `program` is the unit lean-cc compiles for it
(`TrackerTheorems/Fib/Program.lean`).

* **The C theorem** (`c_spec`): in the open semantics of the unit, in
  an environment with `putchar`'s contract and a hosted program's
  top-level caller (`env`, `TrackerTheorems.Common`), from every initial
  state, no execution has undefined behaviour (`Safe`), and every
  behaviour is the run (`call in`, then exactly the `putchar` calls
  for the characters of `output`, each answered as `putchar`'s contract
  allows, then `main` returning 0 and `exit 0`) or one in
  which the environment broke its contract, stopped while in control, or
  idled for ever in a `putchar`, after a prefix of the run (`Outcome`).
* **The machine-code corollary** (`machine_spec`): for every link of
  the object `Compile.compileObj` makes of the unit, loaded with the
  environment's allocations outside the image, every behaviour of the
  machine is, through the boundary relation, a source behaviour with
  that outcome, or extends a prefix after which the environment broke
  its contract, or is a stack-exhaustion fault after a prefix of one.
  It follows from `c_spec`'s proof and `Main.compile_safe`: the start
  of the image is a startup memory with the image's placement facts
  recorded (`Machine.lean`).

The statements are definitions here (`CSpec`, `MachineSpec`), written
out in full; each is `Common.CSpecOf program output` and
`Common.MachineSpecOf program output` (`TrackerTheorems/Statements.lean`),
which `scripts/tracker/theorem-proofs.py` checks. The
theorems are `c_spec` (`TrackerTheorems/Fib/Theorem.lean`) and
`machine_spec` (`TrackerTheorems/Fib/Machine.lean`).
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- The Fibonacci numbers. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- `FIB_MAX`, as the tracker builds the program. -/
def fibMax : Nat := 38

/-- The output the program is meant to write, the characters it passes
to `putchar`: `fib 0`, …, `fib fibMax` in decimal, each followed by a
newline. -/
def output : String := String.join ((List.range (fibMax + 1)).map fun i => toString (fib i) ++ "\n")

/-- The linked program of the unit, compiled with options `o`. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- **The C theorem's statement.** For options `o` of the C17 profile
(lean-cc's, `-std=gnu17`) and every image area `A`: from every initial
state of the open semantics, no execution has undefined behaviour, and
every behaviour has the outcome `Common.Outcome output`. -/
def CSpec : Prop :=
  ∀ (o : Compile.Opts) (A : Nat → Prop) (c₀ : C.State × List C.Event), o.profile = C.Profile.ofStd .c17 →
    C.openInit (linked o) c₀ →
      Safe (C.openLTS (linked o) (Common.env A)) c₀ ∧
        ∀ b, Behaves (C.openLTS (linked o) (Common.env A)) c₀ b → Common.Outcome output b

/-- **The machine-code corollary's statement.** For options `o` of the
C17 profile, every link profile `prof` (an executable, or another the
linker supports, `Link.Profile`), every link `L` of the unit's compiled
object (`Main.LinkedFrom` with `Compile.compileObj`) with that profile
loaded at `s₀`, and every
image area `A` that covers the image's footprint: some initial state
`c₀` of the source matches the loaded image (`Main.ImageStart`), and
every behaviour of the machine is matched, through the boundary relation
(`Main.abiRel`), by a source behaviour from `c₀` with the outcome
`Common.Outcome output`: the same behaviour, or one after a prefix of
which the environment broke its contract, or a stack-exhaustion fault
after a prefix of it. -/
def MachineSpec : Prop :=
  ∀ (o : Compile.Opts) (prof : Link.Profile) (bases : List (List Nat)) (foreign : List Link.Component) (envRet : Label)
    (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) (A : Nat → Prop),
    o.profile = C.Profile.ofStd .c17 →
    LinkedFrom Compile.compileObj [(o, program)] bases foreign envRet L prof →
    Open.LinkLoaded L st (ifaceOf Target.x86_64_linux [(o, program)]) s₀ prof →
    (∀ x, Open.footprint L st (ifaceOf Target.x86_64_linux [(o, program)]) x → A x) →
    ∃ c₀, ImageStart Target.x86_64_linux [(o, program)] L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux [(o, program)]))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (linked o) (Common.env A)) c₀ bs ∧ Common.Outcome output bs ∧
          (bt.SameBy (abiRel Target.x86_64_linux [(o, program)] L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel Target.x86_64_linux [(o, program)] L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel Target.x86_64_linux [(o, program)] L st) tt tr ∧ bs.HasPrefix tr)

end TrackerTheorems.Fib
