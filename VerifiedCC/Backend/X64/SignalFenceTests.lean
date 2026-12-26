import VerifiedCC.Compile.X64
import VerifiedCC.IR.Lc.LowerTests

/-!
# `atomic_signal_fence` emits no machine instruction

`atomic_signal_fence` is lowered to `Lc`'s no-op fence `asfence`
(docs/design/ATOMICS.md, section 2), which selection drops
(`Select.selInstr`). So the assembly emitted for a function whose body
is only signal fences at constant orders is the assembly of the same
function with an empty body. (A non-constant order is still evaluated:
only the fence itself emits nothing.) A `seq_cst` thread fence, by
contrast, emits `mfence` (A4's `afenceRule`), so the comparison tells
the two apart. The helper calls `Lower.unit` and `selectFor` directly,
bypassing the intake (which refuses atomic operations until A6), then
runs the middle end, `prepare`, placement and emission at the default
options.

Owner: atomics C track.
-/

namespace VerifiedCC.Backend.X64.SignalFenceTests

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Backend.X64

def sfOpts : Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := "sf", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- The assembly of a source, from `Lower.unit` to emission. -/
def sfAsm (src : String) : Except String String := do
  let p ← IR.Lc.LowerTests.parse src
  let lc ← (Lower.unit Target.x86_64_linux p false).mapError fun _ => "lowering failed"
  let m := selectFor sfOpts (Compile.middleAt sfOpts lc)
  match X64.emit sfOpts (prepare m) place with
  | .ok o => return o.asm.print
  | .error e => throw s!"emission failed: {reprStr e}"

/-- The middle end's output for a source at options `o`, before selection. -/
def sfMid (src : String) (o : Compile.Opts := sfOpts) : Option String := do
  let p ← (IR.Lc.LowerTests.parse src).toOption
  let lc ← (Lower.unit Target.x86_64_linux p false).toOption
  return reprStr (Compile.middleAt o lc)

/-- The orders of the `asfence`s in the middle end's output, in order. -/
def sfOrders (src : String) (o : Compile.Opts := sfOpts) : Option (List String) :=
  (sfMid src o).map fun t => ((t.splitOn "asfence").drop 1).map fun x =>
    (((x.splitOn "MemOrder.").getD 1 "").splitOn ")").headD ""

def sixFences : String :=
  "void f(void) { __atomic_signal_fence(0); __atomic_signal_fence(1); __atomic_signal_fence(2); " ++
  "__atomic_signal_fence(3); __atomic_signal_fence(4); __atomic_signal_fence(5); }"

-- The code handed to selection keeps each fence at its order, at `-O0`
-- and at `-O1` (beside a foldable expression), so the assembly
-- comparison below is not vacuous.
#guard sfOrders sixFences == some ["relaxed", "consume", "acquire", "release", "acqRel", "seqCst"]
#guard sfOrders "int f(void) { int x = 2 + 3; __atomic_signal_fence(2); return x * 1; }" { sfOpts with optLevel := .O1 } ==
  some ["acquire"]

-- Selection drops the fence and keeps the temporary counter.
#guard (Select.selInstr [] (Select.vaFn none) (.asfence .acquire) 7).1.isEmpty && (Select.selInstr [] (Select.vaFn none) (.asfence .acquire) 7).2 == 7

-- Each of the six orders alone, and all six together: the same assembly
-- as the empty function.
#guard (sfAsm "void f(void) { }").toOption.isSome
#guard [0, 1, 2, 3, 4, 5].all fun o =>
  (sfAsm s!"void f(void) \{ __atomic_signal_fence({o}); }").toOption == (sfAsm "void f(void) { }").toOption
#guard (sfAsm sixFences).toOption == (sfAsm "void f(void) { }").toOption

-- A `seq_cst` thread fence has code, so the comparison can fail: its
-- assembly is not the empty function's.
#guard ((sfAsm "void f(void) { __atomic_thread_fence(5); }").toOption.map (·.contains "mfence")) == some true
#guard (sfAsm "void f(void) { __atomic_thread_fence(5); }").toOption != (sfAsm "void f(void) { }").toOption
#guard (sfAsm "void f(void) { __atomic_thread_fence(5); __atomic_signal_fence(5); }").toOption ==
  (sfAsm "void f(void) { __atomic_thread_fence(5); }").toOption

end VerifiedCC.Backend.X64.SignalFenceTests
