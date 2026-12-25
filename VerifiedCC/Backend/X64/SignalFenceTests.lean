import VerifiedCC.Compile.X64
import VerifiedCC.IR.Lc.LowerTests

/-!
# `atomic_signal_fence` emits no machine instruction

`atomic_signal_fence` is lowered to `Lc`'s no-op fence `asfence`
(docs/design/ATOMICS.md, section 2), which selection drops
(`Select.selInstr`). So the assembly emitted for a function whose body
is only signal fences at constant orders is the assembly of the same
function with an empty body. (A non-constant order is still evaluated:
only the fence itself emits nothing.) The helper calls `Lower.unit` and
`selectFor` directly, bypassing the intake (which refuses atomic
operations until A6) and the backend's readiness check (`scaleOkB`,
which refuses them until A4), then runs the middle end, `prepare`,
placement and emission at the default options.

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

/-- The middle end's output for a source, before selection. -/
def sfMid (src : String) : Option String := do
  let p ← (IR.Lc.LowerTests.parse src).toOption
  let lc ← (Lower.unit Target.x86_64_linux p false).toOption
  return reprStr (Compile.middleAt sfOpts lc)

-- The code handed to selection still has the fences (`asfence`, one
-- per call), so the assembly comparison is not vacuous.
#guard ((sfMid "void f(void) { __atomic_signal_fence(5); __atomic_signal_fence(0); }").map
  fun t => (t.splitOn "asfence").length) == some 3

-- Each of the six orders, alone and together: the same assembly as the
-- empty function.
#guard (sfAsm "void f(void) { }").toOption.isSome
#guard [0, 1, 2, 3, 4, 5].all fun o =>
  (sfAsm s!"void f(void) \{ __atomic_signal_fence({o}); }").toOption == (sfAsm "void f(void) { }").toOption
#guard (sfAsm "void f(void) { __atomic_signal_fence(5); __atomic_signal_fence(0); __atomic_signal_fence(2); }").toOption ==
  (sfAsm "void f(void) { }").toOption

end VerifiedCC.Backend.X64.SignalFenceTests
