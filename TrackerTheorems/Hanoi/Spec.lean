/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Program
import TrackerTheorems.Common
import Main.Theorems

/-!
# hanoi: what the program does, and what its machine code does

The tracker's `hanoi` (`scripts/tracker/classics/hanoi.c`, built with
`-DDISCS=27` as its bench workload is, docs/TRACKER.md, *Theorems*)
moves `discs` discs from peg 0 to peg 2 by the recursive solution of the
towers of Hanoi, counting the moves and folding each move `(from, to)`
into a checksum, `check * 31 + (from * 3 + to)` modulo `2 ^ 64`; it then
prints the number of moves and the checksum in decimal, separated by a
space and followed by a newline, with `putchar`, and returns 0.
`program` is the unit lean-cc compiles for it
(`TrackerTheorems/Hanoi/Program.lean`).

* **The C theorem** (`CSpec`): in the open semantics of the unit, in
  an environment with `putchar`'s contract and a hosted program's
  top-level caller (`env`, `TrackerTheorems.Common`), from every initial
  state, no execution has undefined behaviour (`Safe`), and every
  behaviour is the run (`call in`, then exactly the `putchar` calls
  writing `output`, then `main` returning 0 and `exit 0`) or one in
  which the environment broke its contract, stopped while in control, or
  idled for ever in a `putchar`, after a prefix of the run (`Outcome`).
* **The machine-code corollary** (`MachineSpec`): for every link of
  the object `Compile.compileObj` makes of the unit, loaded with the
  environment's allocations outside the image, every behaviour of the
  machine is, through the boundary relation, a source behaviour with
  that outcome, or extends a prefix after which the environment broke
  its contract, or is a stack-exhaustion fault after a prefix of one.
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- The moves of the recursive solution that moves `n` discs from peg
`src` to peg `dst` by way of peg `via`, in order, each `(from, to)`. -/
def moves : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _, _ => []
  | n + 1, src, dst, via => moves n src via dst ++ [(src, dst)] ++ moves n via dst src

/-- One move folded into the checksum: `check * 31 + (from * 3 + to)`,
modulo `2 ^ 64`. -/
def step (check : Nat) (mv : Nat × Nat) : Nat := (check * 31 + (mv.1 * 3 + mv.2)) % 2 ^ 64

/-- `DISCS`, as the tracker builds the program. -/
def discs : Nat := 27

/-- The moves the program makes: `discs` discs from peg 0 to peg 2. -/
def run : List (Nat × Nat) := moves discs 0 2 1

/-- What the program writes: the number of moves and the checksum of
the moves, from 0, in decimal, separated by a space, then a newline. -/
def output : String := toString run.length ++ " " ++ toString (run.foldl step 0) ++ "\n"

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
C17 profile, every link `L` of the unit's compiled object
(`Main.LinkedFrom` with `Compile.compileObj`) loaded at `s₀`, and every
image area `A` that covers the image's footprint: some initial state
`c₀` of the source matches the loaded image (`Main.ImageStart`), and
every behaviour of the machine is matched, through the boundary relation
(`Main.abiRel`), by a source behaviour from `c₀` with the outcome
`Common.Outcome output`: the same behaviour, or one after a prefix of
which the environment broke its contract, or a stack-exhaustion fault
after a prefix of it. -/
def MachineSpec : Prop :=
  ∀ (o : Compile.Opts) (bases : List (List Nat)) (foreign : List Link.Component) (envRet : Label)
    (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) (A : Nat → Prop),
    o.profile = C.Profile.ofStd .c17 →
    LinkedFrom Compile.compileObj [(o, program)] bases foreign envRet L →
    Open.LinkLoaded L st (ifaceOf Target.x86_64_linux [(o, program)]) s₀ →
    (∀ x, Open.footprint L st (ifaceOf Target.x86_64_linux [(o, program)]) x → A x) →
    ∃ c₀, ImageStart Target.x86_64_linux [(o, program)] L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux [(o, program)]))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (linked o) (Common.env A)) c₀ bs ∧ Common.Outcome output bs ∧
          (bt.SameBy (abiRel Target.x86_64_linux [(o, program)] L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel Target.x86_64_linux [(o, program)] L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel Target.x86_64_linux [(o, program)] L st) tt tr ∧ bs.HasPrefix tr)

end TrackerTheorems.Hanoi
