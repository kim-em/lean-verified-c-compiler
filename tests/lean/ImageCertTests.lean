/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.ImageCert

/-!
# Tests of the image certificate (`Driver.ImageCert`)

The comparison of an image's replayed frozen units with a certificate
(`ImageCert.check`): the unit list it gives, with the records' tags and
code models; a digest collision injected at the lookup boundary (the
`key` seam), which the structural comparison refuses; and the reader
(`ImageCert.parse`). The CLI tests are tests/driver/image-ast.sh.
-/

open Driver LeanCFrontend VerifiedCC

namespace ImageCertTests

def progOf (src : String) : Option Ast.Program :=
  (LeanCFrontend.elaborate {} src "src/m.c").toOption.map (·.program)

def c17 : C.Profile := C.Profile.ofStd .c17

def entryOf (p : Ast.Program) : Option ImageCert.Entry :=
  (Frozen.roundTrip "p" p).toOption.map fun doc => { doc, program := p, profile := c17 }

def replayOf (p : Ast.Program) (tag : String) (pie : Nat) (lvl : Compile.OptLevel := .O0) : Option ImageCert.Replay :=
  (Frozen.roundTrip "p" p).toOption.map fun doc =>
    { name := tag, tag, codeModel := CUnit.codeModelOf pie 0, doc, unit := p, profile := c17, optLevel := lvl }

def p1 : Option Ast.Program := progOf "int f(int x) { return x; }\n"
def p2 : Option Ast.Program := progOf "int f(int x) { return x + 1; }\n"

-- The list `LinkedFrom` takes: each program with its record's tag, code
-- model and profile, in order (the units under two profiles).
def c99 : C.Profile := C.Profile.ofStd .c99
#guard (do
    let a ← p1; let b ← p2
    let ea ← entryOf a; let eb ← entryOf b
    let ra ← replayOf a "ta" 0; let rb ← replayOf b "tb" 2
    let l ← (ImageCert.check [ea, { eb with profile := c99 }] [ra, { rb with profile := c99 }]).toOption
    return l.map fun (o, p) => (o.unitTag, o.codeModel == .nonPic, o.codeModel == .pie, o.profile == c17, o.profile == c99,
      p == a, p == b)) ==
  some [("ta", true, false, true, false, true, false), ("tb", false, true, false, true, false, true)]

-- The code model of each PIE level a frozen unit is compiled at: 0 gives
-- `.nonPic`, 1 and 2 `.pie`.
#guard (do
    let a ← p1
    let rs := [← replayOf a "t0" 0, ← replayOf a "t1" 1, ← replayOf a "t2" 2]
    let cs := [← entryOf a, ← entryOf a, ← entryOf a]
    let l ← (ImageCert.check cs rs).toOption
    return l.map fun (o, _) => o.codeModel == .nonPic) == some [true, false, false]
#guard (do
    let a ← p1
    let rs := [← replayOf a "t1" 1, ← replayOf a "t2" 2]
    let l ← (ImageCert.check [← entryOf a, ← entryOf a] rs).toOption
    return l.map fun (o, _) => o.codeModel == .pie) == some [true, true]

-- The optimisation level each replay compiled at, and the default
-- visibility of a frozen compile: the options returned are the replay's
-- (an -O1 unit is not handed on at the default -O0), and a frozen unit's
-- line rows are off (`debugLines`, D1b3a).
#guard (do
    let a ← p1
    let rs := [← replayOf a "t0" 0 .O1, ← replayOf a "t1" 0 .O0, ← replayOf a "t2" 2 .Os]
    let l ← (ImageCert.check [← entryOf a, ← entryOf a, ← entryOf a] rs).toOption
    return l.map fun (o, _) => (o.optLevel, o.hiddenDefault, o.debugLines)) ==
  some [(.O1, false, false), (.O0, false, false), (.Os, false, false)]

-- Another program is refused, and so it is when the lookup key collides
-- (`key` giving every text one digest): the structural comparison decides.
def refusesAnother (key : String → String) : Option Bool := do
  let a ← p1; let b ← p2
  return match ImageCert.check [← entryOf b] [← replayOf a "ta" 0] key with
    | .error e => (e.splitOn "is not the certificate's unit 1 (another post-intake program)").length == 2
    | .ok _ => false
#guard refusesAnother Sha256.hashString == some true
#guard refusesAnother (fun _ => "collision") == some true
-- ... while the same program passes under the colliding key too.
#guard (do
    let a ← p1
    return (ImageCert.check [← entryOf a] [← replayOf a "ta" 0] (fun _ => "collision")).toOption.isSome) == some true

-- Another profile is refused (a C99 entry for a C17 unit).
#guard (do
    let a ← p1
    let e ← entryOf a
    return match ImageCert.check [{ e with profile := C.Profile.ofStd .c99 }] [← replayOf a "ta" 0] with
      | .error m => (m.splitOn "under another profile").length == 2
      | .ok _ => false) == some true

-- The reader: an empty certificate, and the refusals of its format.
#guard (ImageCert.parse "{\"format\":\"vcc-image-certificate\",\"version\":2,\"units\":[]}").toOption.map (·.length) == some 0
#guard match ImageCert.parse "{\"format\":\"vcc-image-certificate\",\"version\":3,\"units\":[]}" with
  | .error e => (e.splitOn "another version").length == 2 | .ok _ => false
#guard match ImageCert.parse "{\"version\":2,\"format\":\"vcc-image-certificate\",\"units\":[]}" with
  | .error e => (e.splitOn "not exactly").length == 2 | .ok _ => false
#guard match ImageCert.parse "{\"format\":\"vcc-image-certificate\",\"version\":2,\"units\":[{\"program\":\"x\",\"profile\":{}}]}" with
  | .error e => (e.splitOn "unit 1's program does not decode").length == 2 | .ok _ => false
-- A repeated member, and a unit's members in another order.
#guard match ImageCert.parse "{\"format\":\"vcc-image-certificate\",\"version\":2,\"units\":[{\"program\":\"x\",\"profile\":{\"std\":\"c17\",\"std\":\"c17\"}}]}" with
  | .error e => (e.splitOn "repeats a member name").length == 2 | .ok _ => false
#guard match ImageCert.parse "{\"format\":\"vcc-image-certificate\",\"version\":2,\"units\":[{\"profile\":{},\"program\":\"x\"}]}" with
  | .error e => (e.splitOn "unit 1 has not exactly the members").length == 2 | .ok _ => false
-- A `format` that is not a string.
#guard match ImageCert.parse "{\"format\":null,\"version\":2,\"units\":[]}" with
  | .error e => (e.splitOn "certificate's `format` is not a string").length == 2 | .ok _ => false
-- A version-1 certificate (its profiles without the trailing-array
-- level) is refused by its version, before its programs and profiles
-- are decoded (after the JSON and its repeated members are checked).
#guard (do
    let a ← p1
    let doc ← (Frozen.roundTrip "p" a).toOption
    let v1 := Json.obj #[("aliasing", .str "unchecked"), ("restrict", .str "ignored"), ("fpContract", .str "off"),
      ("loops", .str "preserved"), ("overflow", .str "undefined"), ("std", .str "c17")]
    let text (v : Nat) (prof : Json) := (Json.obj #[("format", .str "vcc-image-certificate"), ("version", .num v),
      ("units", .arr #[.obj #[("program", .str doc), ("profile", prof)]])]).render
    return (match ImageCert.parse (text 1 v1) with
      | .error e => (e.splitOn "of another version than this lean-cc's (2)").length == 2
      | .ok _ => false) &&
      (ImageCert.parse (text 2 (AstRecord.profileJson (C.Profile.ofStd .c17)))).toOption.map (·.length) == some 1) == some true
-- A version-2 certificate whose profile lacks only the trailing-array
-- level, or names level 4, is refused by its profile.
#guard (do
    let a ← p1
    let doc ← (Frozen.roundTrip "p" a).toOption
    let base := #[("aliasing", Json.str "unchecked"), ("restrict", .str "ignored"), ("fpContract", .str "off"),
      ("loops", .str "preserved"), ("overflow", .str "undefined"), ("std", .str "c17")]
    let text (prof : Json) := (Json.obj #[("format", .str "vcc-image-certificate"), ("version", .num 2),
      ("units", .arr #[.obj #[("program", .str doc), ("profile", prof)]])]).render
    return [Json.obj base, .obj (base.push ("flexArrays", .num 4))].all fun prof =>
      match ImageCert.parse (text prof) with
      | .error e => (e.splitOn "unit 1's profile is not one").length == 2
      | .ok _ => false) == some true
-- A unit whose profile is not one lean-cc compiles under.
#guard (do
    let a ← p1
    let doc ← (Frozen.roundTrip "p" a).toOption
    let text := (Json.obj #[("format", .str "vcc-image-certificate"), ("version", .num 2),
      ("units", .arr #[.obj #[("program", .str doc), ("profile", .obj #[])]])]).render
    return match ImageCert.parse text with
      | .error e => (e.splitOn "unit 1's profile is not one").length == 2
      | .ok _ => false) == some true

end ImageCertTests
