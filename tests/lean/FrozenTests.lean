/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frozen
import Driver.AstRecord

/-! Unit tests for the frozen-AST compile's intake inputs
(`Driver.FrozenIntake.systemFiles`, the interim classification,
`VerifiedCC.Frontend.SystemFiles.systemFiles` sorted) and its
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

-- The specification's `dirOf`, by characters, is the frontend's.
#guard ["sys/sub/a.h", "a.h", "/", "", "a/", "//x", "/a/b", "sys/./g.h", "../h.h",
        "é/ü/ß.h", "a//b/", "./x"].all fun p => VerifiedCC.Frontend.SystemFiles.dirOf p == InternalCpp.dirOf p

-- The search list is the roots with `search`, in manifest order.
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifest "h.h" none 0 "sys/h.h" == .entry true
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifest "h.h" none 0 "usr/h.h" == .entry false
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifest "h.h" (some "sys/") 0 "sys/h.h" == .beside "sys/"
-- `#include_next` from after `sys`: not the `sys` entry.
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifest "h.h" none 3 "sys/h.h" == .user
-- A quoted search whose includer's directory has no candidate falls back
-- to the search list. C17 6.10.2p3 leaves the quoted search
-- implementation-defined and, where it fails, reprocesses the directive
-- as an angled one (6.10.2p2); the includer's directory first, then the
-- manifest's search list, is the pinned frontend's policy, which this
-- pins: `"h.h"` from `src/m.c`, found in `sys`, is that system entry's,
-- and the header is system.
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifest "h.h" (some "src/") 0 "sys/h.h" == .entry true
#guard sys #[find "h.h" true (some "src/") "sys/h.h"] == #["sys/h.h"]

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

-- A system file with the primary file's identity is kept; so is one
-- with its bytes when the record lacks either identity (the header's,
-- or the primary file's).
#guard sys #[find "m.c" false none "sys/m.c", .identity "sys/m.c" "src/m.c"] == #[]
-- ... also where the primary file's canonical identity is not its lookup
-- path (`src/m.c` a symlink to `sys/body.c`, which `<body.c>` includes):
-- the identity, not the path, is compared.
#guard FrozenIntake.systemFiles manifest
    { manifest := manifest.digest, main := "src/m.c",
      events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "sys/body.c",
                  find "body.c" false none "sys/body.c", .read "sys/body.c" (some "bb"),
                  .identity "sys/body.c" "sys/body.c"] } == #[]
#guard sys #[find "m.h" false none "sys/m.h", .read "sys/m.h" (some "aa")] == #[]
#guard FrozenIntake.systemFiles manifest
    { manifest := manifest.digest, main := "src/m.c",
      events := #[.read "src/m.c" (some "aa"), find "m.h" false none "sys/m.h",
                  .read "sys/m.h" (some "aa"), .identity "sys/m.h" "sys/m.h"] } == #[]
-- With both recorded identities known and distinct, equal bytes are
-- taken as two files: the header is system. (A recorded identity is the
-- canonical path, not the physical file: two hard links have distinct
-- recorded identities.)
#guard sys #[find "m.h" false none "sys/m.h", .read "sys/m.h" (some "aa"),
             .identity "sys/m.h" "sys/m.h"] == #["sys/m.h"]

-- A found path no candidate gives, and a name the record has no search
-- for (a `#line` name), are user.
#guard sys #[find "h.h" false none "elsewhere/h.h"] == #[]
#guard !(sys #[find "h.h" false none "sys/h.h"]).contains "sys/line.h"

-- A beside hit no system entry leads to (its only possible includer is
-- itself, which no system-entry hit seeds): the classification cannot
-- tell, so it is user; so are quoted siblings no system entry leads to.
#guard sys #[find "lone.h" true (some "sys/sub/") "sys/sub/lone.h"] == #[]
#guard sys #[find "one.h" true (some "sys/") "sys/one.h", find "two.h" true (some "sys/") "sys/two.h"] == #[]
-- A system header that includes itself (quoted, inside its include
-- guard): its own includer, so system.
#guard sys #[find "h.h" false none "sys/h.h", find "h.h" true (some "sys/") "sys/h.h"] == #["sys/h.h"]

-- A beside hit in a directory with no included file has an empty set of
-- possible includers, so it is user, though the same path is also found
-- through a system entry.
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifest "sub/../h.h" none 0 "sys/sub/../h.h" == .entry true
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifest "../h.h" (some "sys/sub/") 0 "sys/sub/../h.h" == .beside "sys/sub/"
#guard sys #[find "sub/../h.h" false none "sys/sub/../h.h", find "../h.h" true (some "sys/sub/") "sys/sub/../h.h"] == #[]

-- Quoted siblings of a system header that include each other: every
-- includer they can have is system, so both are (no user origin).
#guard sys #[find "wrap.h" false none "sys/wrap.h", find "one.h" true (some "sys/") "sys/one.h",
             find "two.h" true (some "sys/") "sys/two.h"] == #["sys/one.h", "sys/two.h", "sys/wrap.h"]
-- ... and with a user entry into one of them (its identity reached
-- through the user root `usr`): it and the sibling it may include are
-- user, the system header stays system.
#guard sys #[find "wrap.h" false none "sys/wrap.h", find "one.h" true (some "sys/") "sys/one.h",
             .identity "sys/one.h" "sys/one.h", find "two.h" true (some "sys/") "sys/two.h",
             find "one.h" false none "usr/one.h", .identity "usr/one.h" "sys/one.h"] == #["sys/wrap.h"]

/-- The roots of `manifest` with a system root `hid` off the search list
before `sys`. -/
def manifestHid : Pinned.Manifest :=
  { manifest with roots := #[manifest.roots[0]!, manifest.roots[1]!,
      { name := "hid", system := true, search := false, kind := .package "hid" }] ++ manifest.roots.extract 2 }

-- A root off the search list gives no search hit, and `start` indexes
-- the search list (where `sys` is the third entry).
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifestHid "h.h" none 0 "hid/h.h" == .user
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifestHid "h.h" none 2 "sys/h.h" == .entry true
#guard VerifiedCC.Frontend.SystemFiles.roleOf manifestHid "h.h" none 3 "sys/h.h" == .user

-- A quoted child of a system header that is later vetoed (also reached
-- as a user file) is not left system: the fixed point is recomputed
-- without the vetoed includer (Codex round 1 on #483).
#guard sys #[find "wrap.h" false none "sys/wrap.h", find "nested.h" true (some "sys/") "sys/nested.h",
             find "../sys/wrap.h" true (some "src/") "src/../sys/wrap.h",
             .identity "src/../sys/wrap.h" "sys/wrap.h", .identity "sys/wrap.h" "sys/wrap.h"] == #[]
-- The same with the primary file's bytes as the veto.
#guard sys #[find "wrap.h" false none "sys/wrap.h", .read "sys/wrap.h" (some "aa"),
             find "nested.h" true (some "sys/") "sys/nested.h"] == #[]
-- Without a veto, the child is system through its includer.
#guard sys #[find "wrap.h" false none "sys/wrap.h", find "nested.h" true (some "sys/") "sys/nested.h"] ==
  #["sys/nested.h", "sys/wrap.h"]
-- A second veto: `<./sub/b.h>` first, then `<a.h>`, which quotes
-- `"sub/b.h"`, and `a.h` also reached through a user path. The first
-- veto makes `a.h` user, the recomputation its child `sys/sub/b.h`, and
-- a second veto the first spelling of that child's identity.
#guard sys #[find "./sub/b.h" false none "sys/./sub/b.h", .identity "sys/./sub/b.h" "sys/sub/b.h",
             find "a.h" false none "sys/a.h", .identity "sys/a.h" "sys/a.h",
             find "sub/b.h" true (some "sys/") "sys/sub/b.h", .identity "sys/sub/b.h" "sys/sub/b.h",
             find "../sys/a.h" true (some "src/") "src/../sys/a.h", .identity "src/../sys/a.h" "sys/a.h"] == #[]
-- ... and without the user path, all three are system.
#guard sys #[find "./sub/b.h" false none "sys/./sub/b.h", .identity "sys/./sub/b.h" "sys/sub/b.h",
             find "a.h" false none "sys/a.h", .identity "sys/a.h" "sys/a.h",
             find "sub/b.h" true (some "sys/") "sys/sub/b.h", .identity "sys/sub/b.h" "sys/sub/b.h"] ==
  #["sys/./sub/b.h", "sys/a.h", "sys/sub/b.h"]
-- Two steps of system reachability, through two directories: `<a.h>`
-- quotes `"sub/b.h"`, which quotes `"leaf.h"`.
#guard sys #[find "a.h" false none "sys/a.h", find "sub/b.h" true (some "sys/") "sys/sub/b.h",
             find "leaf.h" true (some "sys/sub/") "sys/sub/leaf.h"] ==
  #["sys/a.h", "sys/sub/b.h", "sys/sub/leaf.h"]

-- Only searches that include their file are evidence of its role: a
-- `#pragma GCC dependency`, `__has_include` or `#embed` of a system
-- header by a user path does not make it user.
#guard sys #[find "h.h" false none "sys/h.h", .identity "sys/h.h" "sys/h.h",
             .query (.find "#pragma GCC dependency" "../sys/h.h" true (some "src/") 0 (some "src/../sys/h.h")),
             .query (.find "__has_include" "../sys/h.h" true (some "src/") 0 (some "src/../sys/h.h")),
             .identity "src/../sys/h.h" "sys/h.h"] == #["sys/h.h"]
-- ... nor do `#embed`, `__has_embed` and `__has_include_next`.
#guard sys #[find "h.h" false none "sys/h.h", .identity "sys/h.h" "sys/h.h",
             .query (.find "#embed" "../sys/h.h" true (some "src/") 0 (some "src/../sys/h.h")),
             .query (.find "__has_embed" "../sys/h.h" true (some "src/") 0 (some "src/../sys/h.h")),
             .query (.find "__has_include_next" "h.h" false none 3 (some "usr/h.h")),
             .identity "usr/h.h" "sys/h.h",
             .identity "src/../sys/h.h" "sys/h.h"] == #["sys/h.h"]
-- `#include_next` and `#import` are inclusions: an `#include_next` from
-- after `sys` (start 3, the entry `usr`) that finds the header through
-- the later system entry `inc` is system, and one that finds it through
-- `usr` is user.
#guard sys #[.query (.find "#import" "h.h" false none 0 (some "sys/h.h"))] == #["sys/h.h"]
#guard sys #[.query (.find "#include_next" "h.h" false none 3 (some "inc/h.h"))] == #["inc/h.h"]
#guard sys #[.query (.find "#include_next" "h.h" false none 3 (some "usr/h.h"))] == #[]

-- The primary file is a user seed: with the source root itself a system
-- search root, a header the primary file includes both as `"h.h"`
-- (beside it) and as `<h.h>` (through the system entry `src`) may have
-- the primary file as its includer, so it is user.
def manifestSrcSys : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend },
               { name := "src", system := true, kind := .package "src" }], source := "src" }
#guard FrozenIntake.systemFiles manifestSrcSys
  { manifest := manifestSrcSys.digest, main := "src/m.c",
    events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "src/m.c",
                find "h.h" true (some "src/") "src/h.h", find "h.h" false none "src/h.h"] } == #[]
-- ... and two steps of user propagation, through two directories: the
-- primary file quotes `"sub/a.h"`, which quotes `"b.h"`, which the
-- primary file also includes as `<sub/b.h>`: `b.h` may have `a.h`, a user
-- file, as its includer, so it is user.
#guard FrozenIntake.systemFiles manifestSrcSys
  { manifest := manifestSrcSys.digest, main := "src/m.c",
    events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "src/m.c",
                find "sub/a.h" true (some "src/") "src/sub/a.h", find "b.h" true (some "src/sub/") "src/sub/b.h",
                find "sub/b.h" false none "src/sub/b.h"] } == #[]
-- (Without the quoted include of `b.h`, the angled hit alone is system.)
#guard FrozenIntake.systemFiles manifestSrcSys
  { manifest := manifestSrcSys.digest, main := "src/m.c",
    events := #[.read "src/m.c" (some "aa"), .identity "src/m.c" "src/m.c",
                find "sub/a.h" true (some "src/") "src/sub/a.h",
                find "sub/b.h" false none "src/sub/b.h"] } == #["src/sub/b.h"]

-- Tags: the namespace (package name and manifest digest), the root and
-- the path all count (equal inputs from independent compiles giving equal
-- tags is tested in tests/driver/frozen-ast.sh).
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" != Frozen.tagOf (Frozen.namespaceOf "p" "d2") "src" "m.c"
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" != Frozen.tagOf (Frozen.namespaceOf "q" "d1") "src" "m.c"
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" != Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "n/m.c"
#guard (Frozen.tagOf "p@d" "src" "m.c").startsWith "m_"
#guard Frozen.tagOf (Frozen.namespaceOf "p" "d1") "src" "m.c" != Frozen.tagOf (Frozen.namespaceOf "p" "d1") "lib" "m.c"
-- A stem `__vcc` (or one sanitized to it) gives no tag with the reserved
-- prefix `__vcc_` (`Opts.TagOk`).
#guard (Frozen.tagOf "p@d" "src" "__vcc.c").startsWith "u___vcc_"
#guard !(Frozen.tagOf "p@d" "src" "?_vcc.c").startsWith "__vcc_" && !(Frozen.tagOf "p@d" "src" "__vcc.c").startsWith "__vcc_"

-- The primary file in the pinned frontend's normal form only.
#guard (Frozen.rootAndPath manifest "src/m.c").toOption == some ("src", "m.c")
#guard (Frozen.rootAndPath manifest "src/a/m.c").toOption == some ("src", "a/m.c")
#guard (Frozen.rootAndPath manifest "src/./m.c").toOption.isNone
#guard (Frozen.rootAndPath manifest "src/../sys/m.c").toOption.isNone
#guard (Frozen.rootAndPath manifest "src//m.c").toOption.isNone
#guard (Frozen.rootAndPath manifest "src/").toOption.isNone
#guard (Frozen.rootAndPath manifest "sys/m.c").toOption.isNone
-- A NUL byte in the path, or in the logical root alone, is refused.
#guard match Frozen.rootAndPath manifest "src/m\x00.c" with
  | .error e => e == "the primary file's name has a NUL byte" | .ok _ => false
#guard match Frozen.rootAndPath { manifest with source := "src\x00" } "src\x00/m.c" with
  | .error e => e == "the primary file's name has a NUL byte" | .ok _ => false

-- The frozen unit record round-trips, and a source record's reader
-- refuses it by name.
def note : UnitRecord.FrozenNote := { tag := "m_1", hash := "00", pie := 2, ns := "p@d", root := "src", path := "m.c" }
#guard (UnitRecord.decodeFrozen note.encode).toOption == some note
#guard match UnitRecord.decode note.encode with
  | .error e => e == UnitRecord.frozenRefusal
  | .ok _ => false
-- Each guard of the frozen reader: another format word (the previous
-- ones', and their eight- and seven-field layouts), a PIE level spelled
-- `02` or out of range, an optimisation level that is no spelling, a
-- stack-clash field that is no spelling, an empty tag, namespace, root or
-- path, a trailing field, a missing final NUL.
def noteText (fs : List String) : String := String.join (fs.map (· ++ "\x00"))
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-1", "m_1", "00", "2", "O0", "p@d", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-1", "m_1", "00", "2", "p@d", "src", "m.c"])).toOption.isNone
-- The previous format's genuine layout is named by its format word.
#guard match UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-2", "m_1", "00", "2", "O0", "p@d", "src", "m.c"]) with
  | .error e => e == "a frozen unit record of format 'vcc-unit-frozen-2', not this lean-cc's 'vcc-unit-frozen-3' (rebuild the frozen objects an older lean-cc compiled)"
  | .ok _ => false
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-2", "m_1", "00", "2", "O0", "", "p@d", "src", "m.c"])).toOption.isNone
-- The source decoder, which the checked link and the image check
-- dispatch every other format word to, names it as a frozen one too.
#guard match UnitRecord.decode (noteText ["vcc-unit-frozen-2", "m_1", "00", "2", "O0", "p@d", "src", "m.c"]) with
  | .error e => e == "a frozen unit record of format 'vcc-unit-frozen-2', not this lean-cc's 'vcc-unit-frozen-3' (rebuild the frozen objects an older lean-cc compiled)"
  | .ok _ => false
-- A format word this lean-cc does not know is another lean-cc's, not
-- necessarily an older one's.
#guard match UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-4", "m_1", "00", "2", "O0", "", "p@d", "src", "m.c"]) with
  | .error e => e == "a frozen unit record of format 'vcc-unit-frozen-4', not this lean-cc's 'vcc-unit-frozen-3' (rebuild the frozen objects another lean-cc compiled)"
  | .ok _ => false
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "p@d", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "02", "O0", "", "p@d", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "-O1", "", "p@d", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "3", "O0", "", "p@d", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "scp", "p@d", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "", "00", "2", "O0", "", "p@d", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "", "", "src", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "", "p@d", "", "m.c"])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "", "p@d", "src", ""])).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "", "p@d", "src", "m.c", "x"])).toOption.isNone
#guard (UnitRecord.decodeFrozen ((noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "", "p@d", "src", "m.c"]).dropEnd 1).toString).toOption.isNone
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "", "p@d", "src", "m.c"])).toOption == some note
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O1", "", "p@d", "src", "m.c"])).toOption == some { note with level := .O1 }
#guard (UnitRecord.decodeFrozen (noteText ["vcc-unit-frozen-3", "m_1", "00", "2", "O0", "stack-clash", "p@d", "src", "m.c"])).toOption == some { note with stackClash := true }
#guard (UnitRecord.decodeFrozen ({ note with stackClash := true }).encode).toOption == some { note with stackClash := true }
#guard (UnitRecord.decodeFrozen ({ note with level := .Os }).encode).toOption == some { note with level := .Os }

-- The type-tree bound of the round trip (`Frozen.typeTreeSizes`).
#guard (Frozen.typeTreeSizes (Json.obj #[("types", .arr #[
    .obj #[("kind", .str "int")],
    .obj #[("kind", .str "function"), ("f", .obj #[("ret", .num 0 0), ("params", .arr #[.num 0 0, .num 0 0])])],
    .obj #[("kind", .str "pointer"), ("pointee", .num 1 0)],
    .obj #[("kind", .str "array"), ("elem", .num 2 0)],
    .obj #[("kind", .str "atomic"), ("base", .num 3 0)]])])).toOption == some #[1, 4, 5, 6, 7]
-- At the bound: a chain of pointers whose last tree has exactly
-- `maxTypeTree` nodes, then one over it, then the saturated size.
def chain (n : Nat) : Json := .obj #[("types", .arr <| #[.obj #[("kind", .str "int")]] ++
  (List.range n).toArray.map fun i => .obj #[("kind", .str "pointer"), ("pointee", .num i 0)])]
#guard ((Frozen.typeTreeSizes (chain (Frozen.maxTypeTree + 1))).toOption.map (·.extract (Frozen.maxTypeTree - 1) (Frozen.maxTypeTree + 2))) ==
  some #[Frozen.maxTypeTree, Frozen.maxTypeTree + 1, Frozen.maxTypeTree + 1]
-- A program with a type over the bound is refused by the round trip
-- (function types of function types: T9 has 6 * 3^9 - 1 nodes as a tree).
#guard match LeanCFrontend.elaborate {} ("typedef int (*T0)(int, int);\n" ++
    String.join ((List.range 9).map fun i => s!"typedef T{i} (*T{i+1})(T{i}, T{i});\n") ++ "T9 v;\n") "src/m.c" with
  | .ok e => match Frozen.roundTrip "p" e.program with
    | .error m => (m.splitOn s!"more than {Frozen.maxTypeTree} nodes").length == 2
    | .ok _ => false
  | .error _ => false

-- The round trip (`Frozen.roundTrip`, #480), through the library entry
-- `Frozen.compile`: a program whose encoding reads back as itself
-- compiles; its structural comparison, which the pinned codec gives no
-- program to fail, is reached below with a decoder that loses a field
-- (`Frozen.roundTripWith`).
def plainManifest : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend }, { name := "src", kind := .package "src" }],
    source := "src" }
def compileSrc (dialect src : String) (target := Target.x86_64_linux) (pie := 2)
    (events : Array Pinned.Event := #[]) (optLevel : OptLevel := .O0) : Except String Frozen.Output :=
  match LeanCFrontend.elaborate { dialect := (Dialect.parse? dialect).getD default } src "src/m.c" with
  | .ok e =>
    -- The manifest of the same dialect the program was elaborated in.
    let m := { plainManifest with target, dialect := (Dialect.parse? dialect).getD default }
    Frozen.compile { program := e.program, manifest := m, package := "p",
                     record := { manifest := m.digest, main := "src/m.c", events } } { pie, optLevel }
  | .error _ => .error "not elaborated"
/-- The frozen gate's reachable case today (Codex round 1 on #879): a
VLA in an inline definition of `sharedFunctions` (its symbol's external
definition is another identifier's, `g`), which the intake does not
check, so the post-intake unit has a dynamic allocation; the gate
refuses it under `-fstack-clash-protection` and lets it through without. -/
def sharedVlaSrc : String :=
  "int g(int n) __asm__(\"f\");\nint g(int n) { return n; }\ninline int f(int n) { int a[n]; return (int)sizeof(a); }\n"
def compileScp (src : String) (scp : Bool) : Except String Frozen.Output :=
  match LeanCFrontend.elaborate {} src "src/m.c" with
  | .ok e => Frozen.compile { program := e.program, manifest := plainManifest, package := "p",
                              record := { manifest := plainManifest.digest, main := "src/m.c", events := #[] } }
                            { pie := 2, stackClashProtection := scp }
  | .error _ => .error "not elaborated"
#guard (compileScp sharedVlaSrc false).toOption.map (fun o => (VerifiedCC.C.hasDynAlloc o.unit, o.unit.sharedFunctions.size)) == some (true, 1)
#guard match compileScp sharedVlaSrc true with
  | .error e => e.startsWith "lean-cc: src/m.c (frozen): a dynamic allocation" && (e.splitOn "under -fstack-clash-protection").length == 2
  | .ok _ => false
/-- The replay's gate (`AstRecord.checkFrozen`, which the standalone
frozen record check, the checked link and `CheckImage.replaySidecar`
share): the flag-off compile's record replays; the same record naming the
setting on is refused by the gate, before any note comparison. -/
def sharedVlaReplay (scp : Bool) (src : String := sharedVlaSrc) : Except String String :=
  match compileScp src false with
  | .ok o =>
    let src : AstRecord.FrozenSource := { version := "v", executableSha256 := String.ofList (List.replicate 64 (Char.ofNat 48)), object := .empty, out := o }
    -- The record's Boolean edited in its text (the writer takes it from
    -- the note, which says off); the member occurs once.
    let text := (AstRecord.frozenToJson src).render ++ "\n"
    let off := "\"stackClashProtection\":false"
    let rec_ := if scp then text.replace off "\"stackClashProtection\":true" else text
    if (text.splitOn off).length != 2 then .error "the record's stack-clash member is not written once" else
    match AstRecord.producerOf rec_ with
    | .ok (j, input) => match (AstRecord.replayFrozen j input "v").2 with
      | .ok _ => .ok "replayed"
      | .error e => .error e
    | .error e => .error e
  | .error e => .error e
#guard (sharedVlaReplay false).toOption == some "replayed"
#guard match sharedVlaReplay true with
  | .error e => e.startsWith "lean-cc: the record's unit: a dynamic allocation" && (e.splitOn "under -fstack-clash-protection").length == 2
  | .ok _ => false
/-- The same route with a plain `alloca` (the frontend's native node,
`Builtin.alloca none none`) in the retained inline definition: the
intake does not check that body either, so the unit keeps the node,
`hasDynAlloc` counts it, and the gate and the replay's gate treat it as
the VLA: accepted without the flag, refused with it. -/
def sharedAllocaSrc : String :=
  "int g(int n) __asm__(\"f\");\nint g(int n) { return n; }\ninline int f(int n) { void *p = __builtin_alloca(n); return p != 0; }\n"
#guard (compileScp sharedAllocaSrc false).toOption.map (fun o =>
    (VerifiedCC.C.hasDynAlloc o.unit, o.unit.sharedFunctions.size,
      o.unit.sharedFunctions.any fun f => (reprStr f).contains "Builtin.alloca none none")) == some (true, 1, true)
#guard match compileScp sharedAllocaSrc true with
  | .error e => e.startsWith "lean-cc: src/m.c (frozen): a dynamic allocation" && (e.splitOn "under -fstack-clash-protection").length == 2
  | .ok _ => false
#guard (sharedVlaReplay false sharedAllocaSrc).toOption == some "replayed"
#guard match sharedVlaReplay true sharedAllocaSrc with
  | .error e => e.startsWith "lean-cc: the record's unit: a dynamic allocation" && (e.splitOn "under -fstack-clash-protection").length == 2
  | .ok _ => false
-- The writer takes the record's Boolean from the note, so a hand-built
-- output whose settings disagree with its note still writes the note's.
#guard match compileScp sharedVlaSrc false with
  | .ok o =>
    let out : Frozen.Output := { o with settings := { o.settings with stackClashProtection := true } }
    let src : AstRecord.FrozenSource := { version := "v", executableSha256 := "", object := .empty, out }
    ((AstRecord.frozenToJson src).render.splitOn "\"stackClashProtection\":false").length == 2
  | .error _ => false
-- The PIE levels the library takes, and the code model it returns.
#guard ((compileSrc "c17" "int f(int x) { return x; }\n" (pie := 0)).toOption.map (·.opts.codeModel)) == some .nonPic
#guard ((compileSrc "c17" "int f(int x) { return x; }\n" (pie := 1)).toOption.map (·.opts.codeModel)) == some .pie
#guard ((compileSrc "c17" "int f(int x) { return x; }\n" (pie := 2)).toOption.map (·.opts.codeModel)) == some .pie
#guard match compileSrc "c17" "int f(int x) { return x; }\n" (pie := 3) with
  | .error e => (e.splitOn "PIE level is not 0, 1 or 2").length == 2
  | .ok _ => false
-- The optimisation level: the unit is compiled at it (`p[i]`'s scaled
-- index `lea (…,8)` at `-O1`, which `-O0` does not emit), and the returned
-- theorem options, the settings and the note all name it.
#guard match compileSrc "c17" "long at(long *p, long i) { return p[i]; }\n" (optLevel := .O1),
             compileSrc "c17" "long at(long *p, long i) { return p[i]; }\n" with
  | .ok o1, .ok o0 => o1.opts.optLevel == .O1 && o1.settings.optLevel == .O1 && o1.note.level == .O1 &&
      o0.opts.optLevel == .O0 && o0.note.level == .O0 &&
      ((o1.asm.splitOn "\n").any fun l => (l.splitOn "lea").length > 1 && (l.splitOn ",8), ").length > 1) &&
      (o0.asm.splitOn ",8), ").length == 1
  | _, _ => false
-- The output names the compile's inputs and settings, and the AST's
-- digest is that of its canonical encoding.
#guard match compileSrc "c17" "int f(int x) { return x; }\n" (pie := 1) with
  | .ok o => o.settings.pie == 1 && o.note.pie == 1 && o.input.package == "p" &&
      o.astSha256 == Sha256.hashString o.astDocument &&
      some o.astDocument == (Ast.JsonCodec.encodeChecked o.input.program).toOption
  | .error _ => false
-- The theorem inputs it returns are the compile's, as a pair: the tag of
-- `opts` is the compiled object's and the note's, and `unitDocument`
-- encodes `unit` (a unit with a global too).
#guard match compileSrc "c17" "int g = 3;
int f(int x) { return x + g; }
" with
  | .ok o => o.opts.unitTag == o.obj.tag && o.opts.unitTag == o.note.tag &&
      (Ast.JsonCodec.encodeChecked o.unit).toOption == some o.unitDocument &&
      o.unit.globals.any (·.name == "g")
  | .error _ => false
-- With no system header, the intake still prunes: the string literal of
-- an unevaluated `sizeof` operand (C17 6.5.3.4p2), in the program, is
-- not in the unit, which compiles.
#guard match compileSrc "c17" "int f(void) { return sizeof \"abc\"; }\n" with
  | .ok o => o.input.program.strings.size > 0 && o.unit.strings.size == 0
  | .error _ => false
-- An in-memory manifest that fails the frontend's validation (its
-- frontend root not a system root) is refused, though its canonical text
-- reads back as a valid manifest's (the text omits the frontend root's
-- `system`).
#guard match LeanCFrontend.elaborate {} "int f(int x) { return x; }\n" "src/m.c" with
  | .ok e =>
    let m := { plainManifest with roots := #[{ name := "frontend", kind := .frontend }, plainManifest.roots[1]!] }
    let i : Frozen.Input := { program := e.program, manifest := m, package := "p",
                              record := { manifest := m.digest, main := "src/m.c", events := #[] } }
    match Frozen.compile i { pie := 2 } with
    | .error e => (e.splitOn "the manifest: the root 'frontend' is a system root on the search list").length == 2
    | .ok _ => false
  | .error _ => false
#guard (compileSrc "c17" "enum E { A }; int f(int x) { return x + A; }\n").toOption.isSome
-- The enumeration whose compatible type is a bit-field's (C23's fixed
-- underlying type), lossy under the earlier pin, reads back as itself
-- (lean-c-frontend#276 keeps the width), and two that differ only in that
-- width, 40 and 48 bits, have different encodings, so `Pinned.sameProgram`
-- tells them apart (#483's settled ruling 15).
def bitsEnum (w : Nat) : Option Ast.Program :=
  (LeanCFrontend.elaborate { dialect := (Dialect.parse? "gnu23").getD default }
    s!"struct S \{ unsigned long b : {w}; };\ntypedef __typeof__((0, ((struct S *)0)->b)) W;\nenum E : W \{ A = 1 };\nenum E x;\nint f(void) \{ return 7; }\n"
    "src/m.c").toOption.map (·.program)
#guard ((bitsEnum 40).map fun p => p.enums.toList.map (·.compatible)) == some [.bits false 40]
#guard ((bitsEnum 40).map fun p => (Frozen.roundTrip "p" p).toOption.isSome) == some true
#guard (do let a ← bitsEnum 40; let b ← bitsEnum 48
           return (!Pinned.sameProgram a b, (Frozen.roundTrip "a" a).toOption != (Frozen.roundTrip "b" b).toOption)) == some (true, true)
-- A decoder that loses a field (here every function) makes the comparison
-- refuse, by the round trip's diagnostic, where the frontend's decoder
-- accepts the same program.
#guard match LeanCFrontend.elaborate {} "int f(int x) { return x; }\n" "src/m.c" with
  | .ok e =>
    (Frozen.roundTrip "p" e.program).toOption.isSome &&
    match Frozen.roundTripWith (fun j => (Ast.JsonCodec.decode j).map ({ · with functions := #[] })) "p" e.program with
    | .error m => (m.splitOn "p is not the program its encoding reads back as (at functions").length == 2
    | .ok _ => false
  | .error _ => false
-- The frontend's checker runs before the pruning: a program it rejects
-- (an unused internal function of a system header defined twice, which
-- elaboration never gives, and which the pruning would remove) is
-- refused by its diagnostic.
def sysEvents : Array Pinned.Event := #[.query (.find "#include" "h.h" false none 0 (some "frontend/h.h"))]
-- A pinned run names a frontend header found at `frontend/N` as
-- `<cfrontend-include>/N` (`SystemFiles.presumedName`, #290), so this
-- synthetic lookup and location pair (the frontend bundles no `h.h`) is
-- named so too.
def sysSrc : String := "#line 1 \"<cfrontend-include>/h.h\"\nstatic int g(int x) { return x; }\n#line 3 \"src/m.c\"\nint f(int x) { return x; }\n"
def compileProgram' (p : Ast.Program) : Except String Frozen.Output :=
  Frozen.compile { program := p, manifest := plainManifest, package := "p",
                   record := { manifest := plainManifest.digest, main := "src/m.c", events := sysEvents } } { pie := 2 }
-- (Without the duplicate, the pruning removes `g`.)
#guard ((compileSrc "c17" sysSrc (events := sysEvents)).toOption.map (·.unit.functions.map (·.name))) == some #["f"]
-- The checks of the definitions the pruning removes run as on the source
-- path (`FrozenIntake.prunedRefs`, `Driver.prunedRefRefusal?`; issue
-- #1133): an unused static function of a system header that is not
-- inline, which GCC at -O0 emits, refers to `h`, a name with external
-- linkage, so the unit is refused; one with an asm statement is refused
-- for its assembly; a `static inline` one, which GCC does not emit
-- unreferenced, is pruned and the unit accepted.
def sysRefSrc (g : String) : String :=
  s!"#line 1 \"<cfrontend-include>/h.h\"\nint h(int x);\n{g}\n#line 4 \"src/m.c\"\nint f(int x) \{ return x; }\n"
#guard match compileSrc "c17" (sysRefSrc "static int g(int x) { return h(x); }") (events := sysEvents) with
  | .error e => e.startsWith "lean-cc: src/m.c (frozen): " && (e.splitOn "refers to h, a name with external linkage").length == 2 &&
      (e.splitOn "[driver.hidden-sysdef]").length == 2
  | .ok _ => false
#guard match compileSrc "c17" (sysRefSrc "static void g(void) { __asm__(\"nop\"); }") (events := sysEvents) with
  | .error e => e.startsWith "lean-cc: src/m.c (frozen): " && (e.splitOn "has assembly (an asm statement)").length == 2 &&
      (e.splitOn "[driver.hidden-sysdef]").length == 2
  | .ok _ => false
#guard ((compileSrc "c17" (sysRefSrc "static inline int g(int x) { return h(x); }") (events := sysEvents)).toOption.map
  (·.unit.functions.filter (·.body.isSome) |>.map (·.name))) == some #["f"]
-- `prunedHiddenRef`: `h` declared hidden and not defined, referred to by
-- an unused `static inline` helper (which `prunedEmittedRef` does not
-- count), is refused; with a helper that is not inline, both checks find
-- it, and the hidden reference's diagnostic is the one given.
def sysHidSrc (g : String) : String :=
  s!"#line 1 \"<cfrontend-include>/h.h\"\n__attribute__((visibility(\"hidden\"))) int h(int x);\n{g}\n#line 4 \"src/m.c\"\nint f(int x) \{ return x; }\n"
#guard ["static inline int g(int x) { return h(x); }", "static int g(int x) { return h(x); }"].all fun g =>
  match compileSrc "c17" (sysHidSrc g) (events := sysEvents) with
  | .error e => (e.splitOn "refers to h, which this unit declares visibility(\"hidden\")").length == 2 &&
      (e.splitOn "a name with external linkage").length == 1 && (e.splitOn "[driver.hidden-sysdef]").length == 2
  | .ok _ => false
-- The checks run before the checks of the pruned unit: with a kept
-- definition the slice refuses (a `long double` function), the pruned
-- helper's refusal is the one given.
def sysRefSlice : String :=
  "#line 1 \"<cfrontend-include>/h.h\"\nint h(int x);\nstatic int g(int x) { return h(x); }\n#line 4 \"src/m.c\"\nlong double f(long double x) { return x; }\n"
#guard match compileSrc "c17" sysRefSlice (events := sysEvents) with
  | .error e => (e.splitOn "[driver.hidden-sysdef]").length == 2 && (e.splitOn "outside the slice (").length == 1
  | .ok _ => false
-- The frozen record's replay (`AstRecord.checkFrozen`) runs them whatever
-- the record's unit: with the unit the replay recomputes (the branch that
-- skips the checks of the pruned unit), and with another valid unit (the
-- branch that runs them first).
def replayRefused (src : String) (equalUnit : Bool) : Bool :=
  match LeanCFrontend.elaborate {} src "src/m.c" with
  | .ok e =>
    let r : Pinned.Record := { manifest := plainManifest.digest, main := "src/m.c", events := sysEvents }
    match FrozenIntake.pruned "the record's AST" plainManifest r e.program with
    | .ok u =>
      let other := match LeanCFrontend.elaborate {} "int f(int x) { return x; }\n" "src/m.c" with
        | .ok o => (Ast.JsonCodec.encodeChecked o.program).toOption.getD ""
        | .error _ => ""
      let doc := if equalUnit then (Ast.JsonCodec.encodeChecked u).toOption.getD "" else other
      !doc.isEmpty && match AstRecord.checkFrozen LeanCFrontend.Json.null plainManifest r e.program u doc none with
        | .error msg => (msg.splitOn "[driver.hidden-sysdef]").length == 2
        | .ok _ => false
    | .error _ => false
  | .error _ => false
#guard replayRefused (sysRefSrc "static int g(int x) { return h(x); }") true
#guard replayRefused (sysRefSrc "static int g(int x) { return h(x); }") false
#guard replayRefused sysRefSlice false
-- The controls: without the helper's reference the replay passes the
-- checks (its refusal, if any, is not theirs).
#guard !replayRefused (sysRefSrc "static inline int g(int x) { return h(x); }") true
-- A location spelled as the lookup path, `frontend/h.h`, is not the
-- frontend's header as a pinned run names it, so `g` there is user and kept.
#guard ((compileSrc "c17" ("#line 1 \"frontend/h.h\"\nstatic int g(int x) { return x; }\n#line 3 \"src/m.c\"\nint f(int x) { return x; }\n")
    (events := sysEvents)).toOption.map (·.unit.functions.map (·.name))) == some #["g", "f"]
-- The frontend's own `<math.h>`, elaborated in a pinned environment
-- (`Pinned.Manifest.env`, the frontend's headers under `frontend/`) over
-- a system `<math.h>` that defines only the number classification macros
-- (`FP_NAN`, `FP_INFINITE`, `FP_ZERO`, `FP_SUBNORMAL`, `FP_NORMAL`, C17 7.12p6), for
-- its `#include_next`: its locations are
-- `<cfrontend-include>/math.h` (#290), and its unused static inline
-- helpers (`__lean_cfront_isnan` and the rest, several of whose bodies
-- the slice refuses for their pragmas) are pruned as system ones, as
-- the record's lookup of `frontend/math.h` through the frontend's system
-- root makes them (`SystemFiles.presumedName`). The pinned run's record
-- of the two lookups is written by hand here; FrozenKernelTests
-- (`kernel_frontend_system_files`, `kernel_frontend_pruned`) checks the
-- same unit on the record a pinned run writes (#1112), which
-- tests/driver/frozen-kernel.sh keeps fresh.
def mathManifest : Pinned.Manifest :=
  { roots := #[{ name := "frontend", system := true, kind := .frontend },
               { name := "sys", system := true, kind := .package "sys" },
               { name := "src", kind := .package "src" }],
    source := "src" }
def mathRecord : Pinned.Record :=
  { manifest := mathManifest.digest, main := "src/m.c",
    events := #[.query (.find "#include" "math.h" false none 0 (some "frontend/math.h")),
                .query (.find "#include_next" "math.h" false none 1 (some "sys/math.h"))] }
def mathProgram : Option Ast.Program :=
  let sysMath := "#define FP_NAN 0\n#define FP_INFINITE 1\n#define FP_ZERO 2\n#define FP_SUBNORMAL 3\n#define FP_NORMAL 4\n"
  let env := { mathManifest.env with
    files := ({} : Std.HashMap String FileEntry).insert "sys/math.h" { contents := sysMath.toUTF8 } }
  (LeanCFrontend.elaborate env "#include <math.h>\nint f(int x) { return x; }\n" "src/m.c").toOption.map (·.program)
-- The control: the frozen program has the helpers, with their bodies, at
-- the presumed name, and the slice refuses the unpruned program for them
-- (several carry `#pragma STDC FENV_ACCESS ON`, C17 7.6.1p2, and
-- `#pragma STDC FENV_ROUND FE_DYNAMIC`, C23 7.6.2).
#guard (mathProgram.map fun p => p.functions.any fun g =>
  g.name == "__lean_cfront_isnan" && g.body.isSome && g.loc.file == "<cfrontend-include>/math.h") == some true
#guard (mathProgram.map fun p => (VerifiedCC.Frontend.Slice.check p).any fun r =>
  r.id == "slice.pragma" && (r.message.splitOn "STDC FENV_ACCESS ON").length == 2 &&
    r.loc.map (·.file) == some "<cfrontend-include>/math.h") == some true
#guard VerifiedCC.Frontend.SystemFiles.systemFiles mathManifest mathRecord == ["<cfrontend-include>/math.h", "sys/math.h"]
-- The intake prunes every helper with a body (the header's bodiless
-- declarations of its long double comparisons stay, as declarations) and
-- rejects nothing, by the specification's intake and by the driver's
-- frozen compile.
#guard (mathProgram.map fun p =>
  let (q, rs) := VerifiedCC.Frontend.SystemFiles.intake mathManifest mathRecord p
  ((q.functions.filter (·.body.isSome)).map (·.name), rs.size)) == some (#["f"], 0)
#guard (mathProgram.bind fun p =>
  (Frozen.compile { program := p, manifest := mathManifest, package := "p", record := mathRecord } { pie := 2 }).toOption.map
    fun o => (o.unit.functions.filter (·.body.isSome)).map (·.name)) == some #["f"]
-- A used helper is kept, and the slice refuses its pragmas: the pruning
-- removes only what nothing reaches.
#guard (do
  let env := { mathManifest.env with
    files := ({} : Std.HashMap String FileEntry).insert "sys/math.h"
      { contents := "#define FP_NAN 0\n#define FP_INFINITE 1\n#define FP_ZERO 2\n#define FP_SUBNORMAL 3\n#define FP_NORMAL 4\n".toUTF8 } }
  let e ← (LeanCFrontend.elaborate env "#include <math.h>\nint f(double x) { return isnan(x); }\n" "src/m.c").toOption
  let (q, rs) := VerifiedCC.Frontend.SystemFiles.intake mathManifest mathRecord e.program
  return (q.functions.any fun g => g.name == "__lean_cfront_isnan" && g.body.isSome,
    rs.any (·.id == "slice.pragma"))) == some (true, true)
-- The header's declarations stay.
#guard (mathProgram.map fun p =>
  ((VerifiedCC.Frontend.SystemFiles.intake mathManifest mathRecord p).1.functions.any fun g =>
    g.name == "__lean_cfront_isgreaterl" && g.body.isNone)) == some true
-- The frozen compile's record replays (`AstRecord.replayFrozen`, which
-- computes the classification again from the manifest and the record).
#guard (mathProgram.bind fun p =>
  match Frozen.compile { program := p, manifest := mathManifest, package := "p", record := mathRecord } { pie := 2 } with
  | .ok o =>
    let src : AstRecord.FrozenSource := { version := "v", executableSha256 := String.ofList (List.replicate 64 (Char.ofNat 48)), object := .empty, out := o }
    match AstRecord.producerOf ((AstRecord.frozenToJson src).render ++ "\n") with
    | .ok (j, input) => some (AstRecord.replayFrozen j input "v").2.toOption.isSome
    | .error _ => some false
  | .error _ => some false) == some true
#guard match LeanCFrontend.elaborate {} sysSrc "src/m.c" with
  | .ok e => match compileProgram' { e.program with functions := e.program.functions.filter (·.name == "g") ++ e.program.functions } with
    | .error m => (m.splitOn "the frontend's checker rejects the program").length == 2
    | .ok _ => false
  | .error _ => false
-- A system-header object that only a typed initialiser names (a `_Bool`
-- initialised from its address, whose flattened form is the byte 1) is
-- kept by the pruning, whose reference scan reads the typed initialisers
-- too (`Slice.globalRefs`, #922; before, it was pruned and the checker's
-- second run refused the unit, #503).
#guard match compileSrc "c17" "#line 1 \"<cfrontend-include>/h.h\"\nstatic int hidden;\n#line 3 \"src/m.c\"\n_Bool b = &hidden;\n" (events := sysEvents) with
  | .error _ => false
  | .ok o => o.unit.globals.map (fun (g : Ast.GlobalVar) => g.name) == #["hidden", "b"]
-- A manifest built in memory whose text does not read back as itself (the
-- profile's list out of order) is refused before any record could embed
-- it.
#guard match LeanCFrontend.elaborate {} "int f(int x) { return x; }\n" "src/m.c" with
  | .ok e =>
    let m := { plainManifest with profile := { rejected := #[.atomics, .vla] } }
    let i : Frozen.Input := { program := e.program, manifest := m, package := "p",
                              record := { manifest := m.digest, main := "src/m.c", events := #[] } }
    match Frozen.compile i { pie := 2 } with
    | .error e => (e.splitOn "does not read back from its canonical text").length == 2
    | .ok _ => false
  | .error _ => false
-- The round trip accepts a type of exactly `maxTypeTree` nodes (a pointer
-- to a function returning int and taking 63 copies of a 64-node type and
-- 61 ints: 2 + 1 + 63 * 64 + 61), and refuses one more.
def boundSrc (extra : Nat) : String :=
  let ints (n : Nat) := ", ".intercalate (List.replicate n "int")
  let as := ", ".intercalate (List.replicate 63 "A")
  let a := ints 61
  let b := ints (61 + extra)
  s!"typedef int (*A)({a});\ntypedef int (*B)({as}, {b});\nB v;\n"
#guard match LeanCFrontend.elaborate {} (boundSrc 0) "src/m.c" with
  | .ok e => (Frozen.roundTrip "p" e.program).toOption.isSome
  | .error _ => false
#guard match LeanCFrontend.elaborate {} (boundSrc 1) "src/m.c" with
  | .ok e => match Frozen.roundTrip "p" e.program with
    | .error m => (m.splitOn s!"more than {Frozen.maxTypeTree} nodes").length == 2
    | .ok _ => false
  | .error _ => false
-- The stack-clash setting (milestone 9, 7a): a static unit compiles
-- under it, and the note and the record's settings name it.
#guard match LeanCFrontend.elaborate {} "int f(int x) { return x; }\n" "src/m.c" with
  | .ok e =>
    let i : Frozen.Input := { program := e.program, manifest := plainManifest, package := "p",
                              record := { manifest := plainManifest.digest, main := "src/m.c", events := #[] } }
    match Frozen.compile i { pie := 2, stackClashProtection := true }, Frozen.compile i { pie := 2 } with
    | .ok o, .ok o' => o.note.stackClash && o.settings.codegen.stackClashProtection && !o'.note.stackClash &&
        (UnitRecord.decodeFrozen o.note.encode).toOption == some o.note
    | _, _ => false
  | .error _ => false
-- A definition of a symbol GNU ld's script assigns (`_edata`) is refused
-- (issue #984, `CUnit.ldAssignedGate`); a static one is the unit's own.
#guard match compileScp "int x __asm__(\"_edata\") = 5;\nint f(void) { return x; }\n" false with
  | .error e => (e.splitOn "a name lean-cc reserves because GNU ld may assign it").length == 2
  | .ok _ => false
#guard (compileScp "static int x __asm__(\"_edata\") = 5;\nint f(void) { return x; }\n" false).toOption.isSome
-- The profile's edition is the manifest dialect's: C99 for `c99`, C17
-- for `gnu11`; a C23 manifest has none lean-cc implements.
def compileDialect (d : Dialect) : Except String Frozen.Output :=
  match LeanCFrontend.elaborate { dialect := d } "int f(int x) { return x; }\n" "src/m.c" with
  | .ok e =>
    let m := { plainManifest with dialect := d }
    let i : Frozen.Input := { program := e.program, manifest := m, package := "p",
                              record := { manifest := m.digest, main := "src/m.c", events := #[] } }
    Frozen.compile i { pie := 2 }
  | .error _ => .error "not elaborated"
#guard ((compileDialect ⟨.c99, false⟩).toOption.map (·.opts.profile.std)) == some .c99
#guard ((compileDialect ⟨.c11, true⟩).toOption.map (·.opts.profile.std)) == some .c17
#guard match compileDialect ⟨.c23, false⟩ with
  | .error e => (e.splitOn "has no edition lean-cc implements").length == 2
  | .ok _ => false
-- The trailing-array level (S2a): a frozen unit is compiled at level 0
-- (its manifest has no level yet, and an absent one means 0), and the
-- replay of its record (`AstRecord.checkFrozen`) accepts that record and
-- refuses one whose profile names level 3, by name.
#guard ((compileDialect ⟨.c11, true⟩).toOption.map (·.opts.profile.flexArrays)) == some 0
def frozenReplayAt (fx : Fin 4) : Except String Unit := do
  let o ← compileDialect ⟨.c11, true⟩
  let o := { o with opts := { o.opts with profile := { o.opts.profile with flexArrays := fx } } }
  let j := AstRecord.frozenToJson { version := "v", executableSha256 := "", out := o, object := ByteArray.empty }
  discard <| AstRecord.checkFrozen j o.input.manifest o.input.record o.input.program o.unit o.unitDocument none
#guard (frozenReplayAt 0).toOption.isSome
#guard match frozenReplayAt 3 with
  | .error e => e == "the record's profile names trailing-array level 3 (-fstrict-flex-arrays), but a frozen unit is compiled at level 0: its manifest has no trailing-array field yet, and an absent one means 0"
  | .ok _ => false
-- A manifest target with the supported name but other facts is refused.
#guard match compileSrc "c17" "int f(int x) { return x; }\n" { Target.x86_64_linux with charSigned := false } with
  | .error e => (e.splitOn "must be for the target").length == 2
  | .ok _ => false
-- ... and so is a program elaborated for another target with the stock
-- x86-64 manifest (the program's half of the guard), by the intake's
-- target diagnostic, not the frontend checker's.
#guard match LeanCFrontend.elaborate { target := Target.aarch64_linux } "int f(int x) { return x; }\n" "src/m.c" with
  | .ok e =>
    e.program.target != Target.x86_64_linux.name &&
    match Frozen.compile { program := e.program, manifest := plainManifest, package := "p",
                           record := { manifest := plainManifest.digest, main := "src/m.c", events := #[] } } { pie := 2 } with
    | .error e => (e.splitOn "must be for the target").length == 2
    | .ok _ => false
  | .error _ => false

end FrozenTests
