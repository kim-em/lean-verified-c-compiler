/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frozen
import Driver.AstRecord

/-! Unit tests for the frozen-AST compile's intake inputs
(`Driver.FrozenIntake.systemFiles`, the interim classification) and its
tags (`Driver.Frozen.tagOf`), checked at build time. -/

open Driver LeanCFrontend

namespace FrozenTests

/-- Roots: the frontend's, a system root `sys`, a user root `usr` on the
search list, the source root `src`, and a system root `inc` nested in
`src`'s directory (listed after it, so its files' identities are
`src/...`). -/
def manifest : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend },
               { name := "src", kind := .package "src" },
               { name := "sys", system := true, kind := .package "sys" },
               { name := "usr", kind := .package "usr" },
               { name := "inc", system := true, kind := .package "src/include" }],
    source := "src" }

def find (n : String) (quoted : Bool) (dir : Option String) (found : String) (start := 0) : Pinned.Event :=
  .query (.find "#include" n quoted dir start (some found))

def record (evs : Array Pinned.Event) : Pinned.Record :=
  { manifest := manifest.digest, main := "src/m.c",
    events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "src/m.c"] ++ evs }

def sys (evs : Array Pinned.Event) : Array String := FrozenIntake.systemFiles manifest (record evs)

-- The search list is the roots with `search`, in manifest order.
#guard FrozenIntake.roleOf manifest "h.h" none 0 "sys/h.h" == .entry true
#guard FrozenIntake.roleOf manifest "h.h" none 0 "usr/h.h" == .entry false
#guard FrozenIntake.roleOf manifest "h.h" (some "sys/") 0 "sys/h.h" == .beside "sys/"
-- `#include_next` from after `sys`: not the `sys` entry.
#guard FrozenIntake.roleOf manifest "h.h" none 3 "sys/h.h" == .user

-- An aliased system include (`<./h.h>`) and a quoted include beside it:
-- both system (the second through its includer, by the fixed point).
#guard sys #[find "./h.h" false none "sys/./h.h", .identity "sys/./h.h" "sys/h.h",
             find "g.h" true (some "sys/./") "sys/./g.h", .identity "sys/./g.h" "sys/g.h"] ==
  #["sys/./g.h", "sys/./h.h"]

-- A file reached both through the system root and, beside the primary
-- file, through a user path: conflicting roles, so kept (user).
#guard sys #[find "./h.h" false none "sys/./h.h", .identity "sys/./h.h" "sys/h.h",
             find "../sys/h.h" true (some "src/") "src/../sys/h.h", .identity "src/../sys/h.h" "sys/h.h"] ==
  #[]

-- A quoted include beside a user root's header: user.
#guard sys #[find "a.h" false none "usr/a.h", find "b.h" true (some "usr/") "usr/b.h"] == #[]

-- The role, not the identity's root, decides: a header found through
-- the system root `inc`, nested in `src`, is system though its identity
-- is in `src`.
#guard sys #[find "x.h" false none "inc/x.h", .identity "inc/x.h" "src/include/x.h"] == #["inc/x.h"]

-- ... unless that identity is also reached as a user file.
#guard sys #[find "x.h" false none "inc/x.h", .identity "inc/x.h" "src/include/x.h",
             find "include/x.h" true (some "src/") "src/include/x.h",
             .identity "src/include/x.h" "src/include/x.h"] == #[]

-- A system file with the primary file's identity, or its bytes, is kept.
#guard sys #[find "m.c" false none "sys/m.c", .identity "sys/m.c" "src/m.c"] == #[]
#guard sys #[find "m.h" false none "sys/m.h", .read "sys/m.h" (some "aa")] == #[]

-- A found path no candidate gives, and a name the record has no search
-- for (a `#line` name), are user.
#guard sys #[find "h.h" false none "elsewhere/h.h"] == #[]
#guard !(sys #[find "h.h" false none "sys/h.h"]).contains "sys/line.h"

-- A beside hit whose directory has no other file the record names:
-- the classification cannot tell, so it is user.
#guard sys #[find "lone.h" true (some "sys/sub/") "sys/sub/lone.h"] == #[]

-- Tags: the namespace (package name and manifest digest), the root and
-- the path all count; equal inputs give equal tags.
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" != Frozen.tagOf (Frozen.namespaceOf "p" "d2") "src" "m.c"
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" != Frozen.tagOf (Frozen.namespaceOf "q" "d1") "src" "m.c"
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" == Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c"
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" != Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "n/m.c"
#guard (Frozen.tagOf "p@d" "src" "m.c").startsWith "m_"

-- The frozen unit record round-trips, and a source record's reader
-- refuses it by name.
def note : UnitRecord.FrozenNote := { tag := "m_1", hash := "00", pie := 2, ns := "p@d", root := "src", path := "m.c" }
#guard (UnitRecord.decodeFrozen note.encode).toOption == some note
#guard match UnitRecord.decode note.encode with
  | .error e => e == UnitRecord.frozenRefusal
  | .ok _ => false

-- The type-tree bound of the round trip (`Frozen.typeTreeSizes`).
#guard (Frozen.typeTreeSizes (Json.obj #[("types", .arr #[
    .obj #[("kind", .str "int")],
    .obj #[("kind", .str "function"), ("f", .obj #[("ret", .num 0 0), ("params", .arr #[.num 0 0, .num 0 0])])],
    .obj #[("kind", .str "pointer"), ("pointee", .num 1 0)]])])).toOption == some #[1, 4, 5]

-- The round trip (`Frozen.roundTrip`, #480): a program whose encoding
-- reads back as itself is recorded; one whose enumeration's compatible
-- type is a bit-field's (`IntKind.bits`, whose width the encoding drops)
-- is refused.
def roundTripOk (dialect src : String) : Option Bool :=
  match LeanCFrontend.elaborate { dialect := (Dialect.parse? dialect).getD default } src "m.c" with
  | .ok e => some (match Frozen.roundTrip "the program" e.program with | .ok _ => true | .error _ => false)
  | .error _ => none
#guard roundTripOk "c17" "enum E { A }; int f(int x) { return x + A; }\n" == some true
#guard roundTripOk "gnu23" "struct S { unsigned long b : 40; };\ntypedef __typeof__((0, ((struct S *)0)->b)) W;\nenum E : W { A = 1 };\nint f(void) { return 7; }\n" == some false

end FrozenTests
