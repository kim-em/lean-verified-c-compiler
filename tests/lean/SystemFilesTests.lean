/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.SystemFiles

/-! The specification's classification of a frozen unit's files
(`VerifiedCC.Frontend.SystemFiles`, issue #731) on records written by
hand, reduced by the kernel. tests/lean/FrozenTests.lean checks the
rules by evaluation on more records, and is complementary: the
first-observation precedence (`first_identity_counts`,
`first_digest_counts`) and the lookup-spelling identity fallback
(`missing_identity_veto`) are checked only here. Those three,
`absolute_name_user`, and the
ports of FrozenTests' second-veto and user-propagation cases, are
supplementary kernel regression checks that no registered mutation
names. The others are the named tests of the mutations of `SystemFiles`.
The mutations are listed in docs/design/MUTATIONS.md, *The
classification of a frozen unit's files*. All are reduced by the kernel
(`decide +kernel`). This module imports no
command-defining module, as the mutation check requires of a named
test's; tests/lean/FrozenKernelTests.lean reduces the same definitions
on an `include_c` literal. -/

namespace SystemFilesTests

open LeanCFrontend VerifiedCC.Frontend

/-- Roots: the frontend's, a system root `sys` and the source root `src`
(tests/lean/frozen-kernel/m.json's). -/
def manifest : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend },
               { name := "sys", system := true, kind := .package "sys" },
               { name := "src", kind := .package "src" }],
    dialect := { std := .c17, gnu := false },
    source := "src" }
def find (n : String) (quoted : Bool) (dir : Option String) (found : String) (start := 0) :
    Pinned.Event :=
  .query (.find "#include" n quoted dir start (some found))

/-- A record of `src/m.c` (identity and bytes known) with the events `evs`. -/
def record (evs : Array Pinned.Event) : Pinned.Record :=
  { manifest := manifest.digest, main := "src/m.c",
    events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "src/m.c"] ++ evs }

-- A quoted search whose includer's directory has no candidate falls back
-- to the search list (FrozenTests): the system entry's, so system.
theorem quoted_fallback_system :
    SystemFiles.systemFiles manifest (record #[find "h.h" true (some "src/") "sys/h.h"]) =
      ["sys/h.h"] := by decide +kernel
-- A frontend header, found under the frontend's system root, is named as
-- locations name it on entry (`presumedName`, #290), and its lookup
-- spelling is not system. (The lookups here are synthetic: the pinned
-- frontend bundles no `h.h`.)
theorem frontend_presumed_name :
    SystemFiles.systemFiles manifest (record #[find "h.h" false none "frontend/h.h"]) =
      ["<cfrontend-include>/h.h"] := by decide +kernel
example : SystemFiles.isSystem manifest (record #[find "h.h" false none "frontend/h.h"]) "frontend/h.h" = false := by
  decide +kernel
-- The rest of the lookup path is kept as it is, as the frontend's
-- preprocessor keeps it (`<./h.h>`), and only the root `frontend` itself
-- is renamed (a root `frontend-tools` is not).
example : SystemFiles.systemFiles manifest (record #[find "./h.h" false none "frontend/./h.h"]) =
    ["<cfrontend-include>/./h.h"] := by decide +kernel
def toolsManifest : Pinned.Manifest :=
  { manifest with roots := (manifest.roots.push
      ({ name := "frontend-tools", system := true, kind := .package "tools" } : Pinned.Root)) }
example : SystemFiles.systemFiles toolsManifest
    { record #[find "h.h" false none "frontend-tools/h.h"] with manifest := toolsManifest.digest } =
      ["frontend-tools/h.h"] := by decide +kernel
-- A user root named as the frontend's presumed directory gives its
-- `math.h` the name the frontend's `math.h` has: the name is user, so
-- neither file's definitions are pruned (and the name is not listed
-- twice when both are system).
def collide (system : Bool) : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend },
               { name := "<cfrontend-include>", system, kind := .package "vendor" },
               { name := "src", kind := .package "src" }],
    dialect := { std := .c17, gnu := false },
    source := "src" }
def collideRecord (m : Pinned.Manifest) : Pinned.Record :=
  { manifest := m.digest, main := "src/m.c",
    events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "src/m.c",
                find "math.h" false none "frontend/math.h",
                .query (.find "#include_next" "math.h" false none 1 (some "<cfrontend-include>/math.h"))] }
theorem presumed_collision_user :
    SystemFiles.systemFiles (collide false) (collideRecord (collide false)) = [] := by decide +kernel
-- With both roots system, a veto of the vendor header (it has the primary
-- file's identity) makes the shared name user too: the names are taken
-- after the vetoes settle.
example : SystemFiles.systemFiles (collide true)
    { collideRecord (collide true) with
      events := (collideRecord (collide true)).events.push (.identity "<cfrontend-include>/math.h" "src/m.c") } =
      [] := by decide +kernel
example : SystemFiles.systemFiles (collide true) (collideRecord (collide true)) =
    ["<cfrontend-include>/math.h"] := by decide +kernel
-- So is the primary file's, in a source root of that name.
def vendorSource : Pinned.Manifest :=
  { manifest with roots := (manifest.roots.push
      ({ name := "<cfrontend-include>", kind := .package "vendor" } : Pinned.Root)), source := "<cfrontend-include>" }
example : SystemFiles.systemFiles vendorSource
    { manifest := vendorSource.digest, main := "<cfrontend-include>/float.h",
      events := #[.read "<cfrontend-include>/float.h" (some "aa"),
                  .identity "<cfrontend-include>/float.h" "<cfrontend-include>/float.h",
                  find "float.h" false none "frontend/float.h"] } = [] := by decide +kernel

-- A system file with the primary file's identity is kept (user).
theorem main_identity_veto :
    SystemFiles.systemFiles manifest
      (record #[find "m.c" false none "sys/m.c", .identity "sys/m.c" "src/m.c"]) = [] := by
  decide +kernel

-- ... and so is one with its bytes when the record lacks its identity.
theorem main_bytes_veto :
    SystemFiles.systemFiles manifest
      (record #[find "m.h" false none "sys/m.h", .read "sys/m.h" (some "aa")]) = [] := by
  decide +kernel

-- An absolute name is user before anything else: joining the system
-- root `sys` and `/h.h` spells the hit `sys//h.h`, which a search through
-- that entry would otherwise give (control: the relative name).
theorem absolute_name_user :
    SystemFiles.roleOf manifest "/h.h" none 0 "sys//h.h" = .user ∧
    SystemFiles.roleOf manifest "/h.h" (some "sys") 0 "sys//h.h" = .user := by
  decide +kernel

example : SystemFiles.roleOf manifest "h.h" none 0 "sys/h.h" ≠ .user := by
  decide +kernel

-- A recorded hit the search list from its start cannot give (a
-- deliberately inconsistent record: `#include` from start 3, past every
-- search entry, with a hit in `sys`) has a role the classification cannot
-- place: user, so the file is not system although another search found it
-- through the system entry.
theorem conflicting_user_role :
    SystemFiles.systemFiles manifest
      (record #[find "h.h" false none "sys/h.h", find "h.h" false none "sys/h.h" (start := 3)]) =
      [] := by decide +kernel

-- The first identity observation of a path counts: here the primary
-- file's, so the header is vetoed (a last-wins lookup would make it
-- system).
theorem first_identity_counts :
    SystemFiles.systemFiles manifest
      (record #[find "h.h" false none "sys/h.h", .identity "sys/h.h" "src/m.c",
                .identity "sys/h.h" "sys/h.h"]) = [] := by decide +kernel

-- The first available digest of a path counts: a read without one, then
-- the primary file's bytes, then other bytes. With no identity for the
-- header, the primary file's bytes veto it (a last-wins lookup would not).
theorem first_digest_counts :
    SystemFiles.systemFiles manifest
      (record #[find "m.h" false none "sys/m.h", .read "sys/m.h" none,
                .read "sys/m.h" (some "aa"), .read "sys/m.h" (some "bb")]) = [] := by
  decide +kernel

-- The controls: the header with only the second identity, or only the
-- second available digest, is system.
example :
    SystemFiles.systemFiles manifest
      (record #[find "h.h" false none "sys/h.h", .identity "sys/h.h" "sys/h.h"]) =
      ["sys/h.h"] := by decide +kernel
example :
    SystemFiles.systemFiles manifest
      (record #[find "m.h" false none "sys/m.h", .read "sys/m.h" (some "bb")]) =
      ["sys/m.h"] := by decide +kernel

-- The lookup-spelling identity fallback: a user path with no identity
-- observation is its own identity, so a
-- system path the record maps to that spelling is vetoed. The control,
-- without the user hit, is system.
theorem missing_identity_veto :
    SystemFiles.systemFiles manifest
      (record #[find "x.h" true (some "src/") "src/x.h",
                find "x.h" false none "sys/x.h", .identity "sys/x.h" "src/x.h"]) = [] := by
  decide +kernel
example :
    SystemFiles.systemFiles manifest
      (record #[find "x.h" false none "sys/x.h", .identity "sys/x.h" "src/x.h"]) = ["sys/x.h"] := by
  decide +kernel

-- `dirOf`, by the kernel (FrozenTests compares it with the frontend's).
theorem dirOf_cases :
    SystemFiles.dirOf "sys/sub/a.h" = "sys/sub/" ∧ SystemFiles.dirOf "a.h" = "" ∧
      SystemFiles.dirOf "/" = "/" ∧ SystemFiles.dirOf "é/ü/ß.h" = "é/ü/" := by decide +kernel

-- A second veto pass (FrozenTests' case): `<./sub/b.h>`, then `<a.h>`,
-- which quotes `"sub/b.h"`, and `a.h` also reached through a user path.
-- The first veto makes `a.h` user, the recomputation its child
-- `sys/sub/b.h`, and a second veto the other spelling `sys/./sub/b.h` of
-- that child's identity. A single veto pass would keep that spelling.
theorem second_veto_pass :
    SystemFiles.systemFiles manifest
      (record #[find "./sub/b.h" false none "sys/./sub/b.h", .identity "sys/./sub/b.h" "sys/sub/b.h",
                find "a.h" false none "sys/a.h", .identity "sys/a.h" "sys/a.h",
                find "sub/b.h" true (some "sys/") "sys/sub/b.h", .identity "sys/sub/b.h" "sys/sub/b.h",
                find "../sys/a.h" true (some "src/") "src/../sys/a.h",
                .identity "src/../sys/a.h" "sys/a.h"]) = [] := by decide +kernel
example :
    SystemFiles.systemFiles manifest
      (record #[find "./sub/b.h" false none "sys/./sub/b.h", .identity "sys/./sub/b.h" "sys/sub/b.h",
                find "a.h" false none "sys/a.h", .identity "sys/a.h" "sys/a.h",
                find "sub/b.h" true (some "sys/") "sys/sub/b.h",
                .identity "sys/sub/b.h" "sys/sub/b.h"]) =
      ["sys/./sub/b.h", "sys/a.h", "sys/sub/b.h"] := by decide +kernel

/-- The source root itself a system search root (FrozenTests'
`manifestSrcSys`). -/
def manifestSrcSys : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend },
               { name := "src", system := true, kind := .package "src" }], source := "src" }

/-- A record of `src/m.c` under `manifestSrcSys`. -/
def recordSrcSys (evs : Array Pinned.Event) : Pinned.Record :=
  { manifest := manifestSrcSys.digest, main := "src/m.c",
    events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "src/m.c"] ++ evs }

-- User propagation beyond the seed (FrozenTests' case): the primary file
-- quotes `"sub/a.h"`, which quotes `"b.h"`, which the primary file also
-- includes as `<sub/b.h>` through the system entry `src`. `b.h` may have
-- `a.h`, a user file, as its includer, so it is user. A user closure that
-- stopped at its seed would make it system.
theorem user_propagation :
    SystemFiles.systemFiles manifestSrcSys
      (recordSrcSys #[find "sub/a.h" true (some "src/") "src/sub/a.h",
                      find "b.h" true (some "src/sub/") "src/sub/b.h",
                      find "sub/b.h" false none "src/sub/b.h"]) = [] := by decide +kernel
example :
    SystemFiles.systemFiles manifestSrcSys
      (recordSrcSys #[find "sub/a.h" true (some "src/") "src/sub/a.h",
                      find "sub/b.h" false none "src/sub/b.h"]) = ["src/sub/b.h"] := by
  decide +kernel

-- The inclusions of tests/lean/frozen-kernel/src/k.c (its record's
-- searches): `<sh.h>`, which includes `"inner.h"` beside itself (system
-- through the fixed point), and `"local.h"` beside the primary file.
theorem beside_chain_system :
    SystemFiles.systemFiles manifest
      (record #[find "sh.h" false none "sys/sh.h", .identity "sys/sh.h" "sys/sh.h",
                find "inner.h" true (some "sys/") "sys/inner.h",
                .identity "sys/inner.h" "sys/inner.h",
                find "local.h" true (some "src/") "src/local.h",
                .identity "src/local.h" "src/local.h"]) =
      ["sys/sh.h", "sys/inner.h"] := by decide +kernel

end SystemFilesTests
