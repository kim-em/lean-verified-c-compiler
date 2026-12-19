/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontendEmbed.IncludeC
import VerifiedCCSpec.Frontend.SystemFiles

/-! The specification's classification of a frozen unit's files
(`VerifiedCC.Frontend.SystemFiles`) reduced by the kernel on an
`include_c` literal (issue #731): what a consumer that states a property
of a frozen unit's intake relies on. The unit, `frozen-kernel/src/k.c`,
includes the system header `<sh.h>`, which includes `"inner.h"` beside
itself (system through the beside-includer fixed point), and the user
header `"local.h"`; each header has a static helper, and the system
headers' unused ones (`spare`, `inner_spare`) are pruned. Its expected
record (`frozen-kernel/m.records/k.c.json`) is written by
`vcc-frozen-fixture frozen-kernel/m.json k.c OUT` (`OUT.record.json`),
which elaborates as `include_c` does. -/

namespace FrozenKernelTests

open LeanCFrontend VerifiedCC.Frontend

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

#guard manifest.digest == k.record.manifest

-- The classification, by the kernel: `inner.h`, found beside the system
-- header `sh.h`, is system through the fixed point.
theorem kernel_system_files :
    SystemFiles.systemFiles manifest k.record = ["sys/sh.h", "sys/inner.h"] := by
  decide +kernel

-- A user file and an unrecorded name are not system.
example : SystemFiles.isSystem manifest k.record "src/local.h" = false := by decide +kernel
example : SystemFiles.isSystem manifest k.record "src/k.c" = false := by decide +kernel

-- The intake itself (`Slice.intake`: the pruning and the slice's
-- rejections), by the kernel: the system headers' unused helpers are
-- pruned, the user header's is kept, and the unit is in the slice.
theorem kernel_intake_pruned :
    (SystemFiles.intake manifest k.record k.elaborated.program).1.functions.map (·.name) =
      #["used", "local", "f"] := by decide +kernel
theorem kernel_intake_in_slice :
    (SystemFiles.intake manifest k.record k.elaborated.program).2.size = 0 := by decide +kernel
-- The control: the frozen program has all five.
example : k.elaborated.program.functions.map (·.name) =
    #["inner_spare", "spare", "used", "local", "f"] := by decide +kernel

end FrozenKernelTests
