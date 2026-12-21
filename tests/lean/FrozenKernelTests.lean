/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import LeanCFrontendEmbed.IncludeC
import VerifiedCCSpec.Frontend.SystemFiles

/-! The specification's classification of a frozen unit's files
(`VerifiedCC.Frontend.SystemFiles`) reduced by the kernel on an
`include_c` literal (issue #731): what a consumer that states a property
of a frozen unit's intake relies on.

The unit, `frozen-kernel/src/k.c`, includes the system header `<sh.h>`,
which includes `"inner.h"` beside itself, so that header is system
through the fixed point. It also includes the user header `"local.h"`.
Each header has static helpers. The system headers' unused ones are
pruned and the user header's are kept.

The expected record (`frozen-kernel/m.records/k.c.json`) is written from
the repository root by
`lake exe vcc-frozen-fixture tests/lean/frozen-kernel/m.json k.c OUT`,
which elaborates as `include_c` does, then copying `OUT.record.json` to
`tests/lean/frozen-kernel/m.records/k.c.json`.

The fixture is an input of this module's library (lakefile.toml,
`FrozenKernelFixtureTests`; issue #1109): the six files `include_c`
reads, at their paths; the optional binding `frozen-kernel/m.local.json`,
if a file is at that path (a suffix match, see lakefile.toml); and the
bytes of every file of the directory. A change to their bytes, a file
added, or one moved to the binding's path from elsewhere in the
directory (but from a path with the same suffix) gives the module
another trace. Separately, `fixtureDigests` lists
the six committed files' SHA-256 digests, and tests/driver/frozen-kernel.sh
checks the directory's files against that list and the record against a
new elaboration: a changed fixture file fails that check until this
module changes too. -/

namespace FrozenKernelTests

open LeanCFrontend VerifiedCC.Frontend

/-- The SHA-256 of each file of `frozen-kernel/`, sorted by path: what
tests/driver/frozen-kernel.sh checks the fixture against, so that a
change to any of them is a change to this module too. -/
def fixtureDigests : List (String × String) :=
  [("m.json", "397056fd3de6366af985da8feeec637612fec09378efd1c549b521e07c099c3d"),
   ("m.records/k.c.json", "c3d57844cbeeb4f6930ffc1c1bf739100f76c436bce969011a788c98b60c722f"),
   ("src/k.c", "64ccf70cea4de32e304448ab0f4977c3dac83ba7e6d0eca07ef8b43c6e7fb195"),
   ("src/local.h", "c7800e319d923b4e6e9bc1f1233990d4f8b548b377e7ca6dbe05847c328aeae4"),
   ("sys/inner.h", "690193d4025ed353e8629f0a345be92633c7757904009b2e96cf1907b25bdb67"),
   ("sys/sh.h", "4bae561dc30c887319b275cf8202305a26bc92a5d9195ff6bdc5c40281ab4ace")]

/-- The unit, frozen. -/
def k : Embed.Included := include_c "k.c" using "frozen-kernel/m.json"

/-- `frozen-kernel/m.json`, as a value: `#guard` below checks that its
digest is the one the record names. -/
def manifest : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend },
               { name := "sys", system := true, kind := .package "sys" },
               { name := "src", kind := .package "src" }],
    dialect := { std := .c17, gnu := false },
    source := "src" }

-- The manifest value is a valid manifest (`Manifest.validate`, which the
-- driver's parse runs: a frontend root that is not a system root, which
-- the digest alone would not tell, is refused) whose digest the record
-- names.
#guard match manifest.validate with | .ok _ => true | .error _ => false
#guard manifest.digest == k.record.manifest
-- The control: the frontend root as a user root keeps the digest but
-- fails validation.
#guard
  let bad : Pinned.Manifest := { manifest with roots := manifest.roots.map fun r =>
    if r.name == "frontend" then { r with system := false } else r }
  bad.digest == k.record.manifest && (match bad.validate with | .ok _ => false | .error _ => true)

-- The classification, by the kernel: `inner.h`, found beside the system
-- header `sh.h`, is system through the fixed point.
theorem kernel_system_files :
    SystemFiles.systemFiles manifest k.record = ["sys/sh.h", "sys/inner.h"] := by
  decide +kernel

-- A user header, the primary file and a name the record does not have
-- are not system.
example : SystemFiles.isSystem manifest k.record "src/local.h" = false := by decide +kernel
example : SystemFiles.isSystem manifest k.record "src/k.c" = false := by decide +kernel
example : SystemFiles.isSystem manifest k.record "sys/unrecorded.h" = false := by decide +kernel
-- ... and the system headers are.
example : SystemFiles.isSystem manifest k.record "sys/sh.h" = true := by decide +kernel
example : SystemFiles.isSystem manifest k.record "sys/inner.h" = true := by decide +kernel

-- The intake itself (`Slice.intake`: the pruning and the slice's
-- rejections), by the kernel. The system headers' unused helpers (`spare`,
-- `spare_ld`, `inner_spare`) are pruned. The user header's unused ones (`local_spare`,
-- and `local_ld`, a `long double` function outside the slice) are kept, so
-- an intake that pruned every unused internal definition would fail here.
-- `local_ld` gives the slice's rejections.
theorem kernel_intake_pruned :
    (SystemFiles.intake manifest k.record k.elaborated.program).1.functions.map (·.name) =
      #["used", "local", "local_spare", "local_ld", "f"] := by decide +kernel
theorem kernel_intake_rejections :
    (SystemFiles.intake manifest k.record k.elaborated.program).2.map (·.id) =
      #["slice.type", "slice.type", "slice.abi"] := by decide +kernel
-- The control: the frozen program has all eight.
example : k.elaborated.program.functions.map (·.name) =
    #["inner_spare", "spare", "spare_ld", "used", "local", "local_spare", "local_ld", "f"] := by
  decide +kernel
-- The slice's check runs on the pruned unit, not on the frozen program.
-- The unpruned program has the same three rejections from the system
-- header's unused `spare_ld` too. The intake's rejections are all the user
-- header's, so an intake that checked the frozen program would fail here.
example : (VerifiedCC.Frontend.Slice.check k.elaborated.program).map (fun r => (r.id, r.loc.map (·.file))) =
    #[("slice.type", some "sys/sh.h"), ("slice.type", some "sys/sh.h"), ("slice.abi", some "sys/sh.h"),
      ("slice.type", some "src/local.h"), ("slice.type", some "src/local.h"),
      ("slice.abi", some "src/local.h")] := by decide +kernel
theorem kernel_intake_checks_pruned :
    (SystemFiles.intake manifest k.record k.elaborated.program).2.map (fun r => r.loc.map (·.file)) =
      #[some "src/local.h", some "src/local.h", some "src/local.h"] := by decide +kernel

/-- Whether the definition `n`'s value uses a constant of `WellFounded`
(`WellFounded.fix`, `WellFounded.Nat.fix`), itself or through its own
auxiliary definitions: a definition by well-founded recursion. -/
def usesWF (env : Lean.Environment) (n : Lean.Name) : Bool :=
  go 3 n
where
  /-- Through the auxiliary definitions under `n` (`n._unary`, the form
  Lean gives a definition by well-founded recursion), to depth `d`. -/
  go : Nat → Lean.Name → Bool
  | 0, _ => false
  | d + 1, m =>
    match env.find? m with
    | some ci => (ci.value?.map fun v => v.getUsedConstants.any fun c =>
        (`WellFounded).isPrefixOf c || (n.isPrefixOf c && c != m && go d c)).getD false
    | none => false

/-- The definitions of `VerifiedCCSpec.Frontend.SystemFiles` (the module's
own constants), with their auxiliary definitions. -/
def classifierDefs (env : Lean.Environment) : List Lean.Name :=
  match env.getModuleIdx? `VerifiedCCSpec.Frontend.SystemFiles with
  | some i => (env.constants.toList.filterMap fun (n, _) =>
      if env.getModuleIdxFor? n == some i then some n else none)
  | none => []

/-- Whether the constant `n` has another executable implementation than its
kernel body (`@[implemented_by]`, or a foreign binding, `Lean.isExtern`),
or no body the kernel can unfold (an `opaque` or an axiom). -/
def overridden (env : Lean.Environment) (n : Lean.Name) : Bool :=
  (Lean.Compiler.getImplementedBy? env n).isSome || Lean.isExtern env n ||
    match env.find? n with
    | some (.opaqueInfo _) | some (.axiomInfo _) => true
    | _ => false

-- The classifier's own definitions use structural recursion only (none is
-- defined by well-founded recursion), and none has another executable
-- implementation or an opaque body; there are some. The controls:
-- `Slice.reachable` is defined by well-founded recursion, and
-- `Array.size` has another implementation, and the checks see both.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let ds := classifierDefs env
  unless ds.length > 10 do throwError "SystemFiles: only {ds.length} definitions found"
  let wf := ds.filter (usesWF env)
  unless wf.isEmpty do throwError "SystemFiles: defined by well-founded recursion: {wf}"
  -- `Role.ctorIdx` is Lean's generated constructor index, whose
  -- implementation Lean supplies with its kernel body: not the module's own.
  let ov := ds.filter fun d =>
    overridden env d && d != ``VerifiedCC.Frontend.SystemFiles.Role.ctorIdx
  unless ov.isEmpty do throwError "SystemFiles: another implementation or no kernel body: {ov}"
  unless usesWF env ``VerifiedCC.Frontend.Slice.reachable do
    throwError "the control failed: Slice.reachable is not seen as well-founded"
  unless overridden env ``Array.size do
    throwError "the control failed: Array.size is not seen as overridden"

end FrozenKernelTests
