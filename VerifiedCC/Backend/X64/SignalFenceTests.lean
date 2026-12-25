import VerifiedCC.Compile.X64
import VerifiedCC.IR.Lc.LowerTests

/-!
# `atomic_signal_fence` emits no machine instruction

`atomic_signal_fence` is lowered to `Lc`'s no-op fence `asfence`
(docs/design/ATOMICS.md, section 2), which selection drops
(`Select.selInstr`). So the assembly emitted for a function whose body
is only signal fences is the assembly of the same function with an empty
body. Built without the intake's checks (`Lower.unit`; the intake
refuses atomic operations until A5-4 lifts its refusal, and selection's
premise until A4, `scaleOkB`), through the middle end, selection,
`prepare`, placement and emission at the default options.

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

-- The lowered body has the fences (`asfence`), so the test is not vacuous.
#guard match IR.Lc.LowerTests.parse "void f(void) { __atomic_signal_fence(5); __atomic_signal_fence(0); }" with
  | .ok p => match Lower.unit Target.x86_64_linux p false with
    | .ok u => u.funcs.any fun fn => (reprStr fn.body).contains "asfence"
    | .error _ => false
  | .error _ => false

-- Every order: the same assembly as the empty function.
#guard (sfAsm "void f(void) { __atomic_signal_fence(5); __atomic_signal_fence(0); __atomic_signal_fence(2); }").toOption.isSome
#guard (sfAsm "void f(void) { __atomic_signal_fence(5); __atomic_signal_fence(0); __atomic_signal_fence(2); }").toOption ==
  (sfAsm "void f(void) { }").toOption
#guard (sfAsm "void f(void) { __atomic_signal_fence(3); }").toOption == (sfAsm "void f(void) { }").toOption

end VerifiedCC.Backend.X64.SignalFenceTests
