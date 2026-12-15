/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The constants a theorem's *statement* depends on (PLAN.md, *The correctness
theorems*; docs/design/HYGIENE.md, *Statement dependencies*).

Starting from the theorem's type, collect every constant it mentions and
close under:
- a definition or opaque constant: the constants of its type and its value;
- an inductive type: its type, its constructors and the other types of its
  mutual block; a constructor or recursor: its type and its inductive type;
- an axiom or `Quot` primitive: its type.

The listing starts with the theorem itself, as `NAME statement
FINGERPRINT MODULE`, the fingerprint a digest of its universe
parameters and its type only, never its proof (PR 10, second review): a
change to the statement that keeps the same constants, say an added
hypothesis identical to the conclusion, changes this line. Other theorems
are not followed and not listed: by proof irrelevance no proof
contributes to what a statement means, so the listing does not change when
a proof does. Every other constant reached is listed, one per line, as
`NAME KIND FINGERPRINT MODULE`, sorted by name. A definition the statement
uses (a `Prop`-valued statement definition, say) is fingerprinted by its
type and its body, like every other listed definition. The fingerprint is
the SHA-256 digest (64 hex digits) of a canonical structural encoding of the
constant's kind, universe parameters, type and (for definitions) value
(see *The canonical encoding* below; PR 10, third review: it was Lean's
32-bit `hash Expr`, which collides), so a changed definition body changes
the file even when the set of names does not. Binder names and metadata
are not encoded; proofs that
occur inside definition bodies (termination arguments, subtype witnesses) do,
so a changed proof inside a definition is reported too, which errs on the
safe side.

**Elided bodies.** A statement of the form "if `compile P = .ok out` then
`out` refines `P`" is about whatever function `compile` is: its meaning, in
terms of the semantics, does not depend on how `compile` computes. So the
compiler's entry point is listed with kind `elided`, by name and the
fingerprint of its type only, and its body is not followed. The elided
constants are named in a committed file (`--elide=FILE`, lines
`THEOREM CONSTANT`, `#` comments), per theorem, itself under review: eliding a semantic definition would hide
it from this check. That the hypothesis `compile P = .ok out` is satisfiable
is the totality theorem's business, not this check's. An elided constant
may occur only in the statement itself, in other elided types and in a
statement wrapper that elides it too (a tracked statement, named in the
elision file, that the statement is an application of, or one such
wrapper is, with no other use: `wrapped`), used by no listed definition
that is not a wrapper: if any other listed definition uses it, its body
matters and the listing fails (PR #43's first review). A wrapper may
occur only once, as the head of the value it wraps, not in an argument
or a binder type (`constCount`), and only the wrappers up to the last
that elides something the statement elides are wrappers (PR #43's
second review). (Issue #27: `TotalIntakeStatement` is
`TotalStatement` of the intake predicates; `TotalStatement` elides
`compileUnit` in its own listing, so `TotalIntakeStatement` may elide it
as well, and its listing no longer follows the compiler's
implementation.)

**Renaming** (`--rename=FILE`; `scripts/rename-equiv.sh`). A rename of
trusted definitions changes every listing it reaches: the names, and the
fingerprint of every constant that refers to a renamed one. To review such
a change as a rename, the listing of the tree before it is computed with
the map `FILE` applied: to every constant name the encoding records and
the listing prints, to the module column, and to the string literals
(see *The rename map* below). The tree after the rename must then list
exactly its committed golden files. The renamed listing fails if two
different names get the same name, across all the statements listed
together: the statements, the constants their listings name and the
elisions (a map that merges two constants is no rename; PR #124's first
review: within one listing only, two statements renamed to one name
would have overwritten each other's file).

Usage:
`lake env lean --run scripts/StatementDeps.lean OUTDIR MODULES [--elide=FILE] [--rename=FILE] NAME...`,
where `MODULES` is a comma-separated list of modules to import. Writes
`OUTDIR/NAME.txt` for each theorem `NAME` (renamed, with `--rename`, and
then also `OUTDIR/elided.renamed`, the elisions `THEOREM CONSTANT` renamed
and sorted).
`lake env lean --run scripts/StatementDeps.lean --selftest` checks the
SHA-256 implementation against known answers.
-/

open Lean

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-! ## SHA-256 (FIPS 180-4, section 6.2), in Lean

The fingerprints are SHA-256 digests of a canonical encoding of the
constant (PR 10's third review: Lean's `hash Expr` is a cached 32-bit
hash, so two different literals, say `116525` and `190205`, could give
byte-for-byte identical listings). Checked against the FIPS 180-2
examples by `--selftest`. -/

namespace Sha256

def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def init : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- One compression of the 64-byte block of `m` at `off` into the state `h`. -/
def compress (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    let j := off + 4 * i
    w := w.push ((m[j]!.toUInt32 <<< 24) ||| (m[j+1]!.toUInt32 <<< 16) |||
      (m[j+2]!.toUInt32 <<< 8) ||| m[j+3]!.toUInt32)
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + s0 + w[i-7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for i in [0:64] do
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) + k[i]! + w[i]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

/-- The SHA-256 digest of `msg`, as 64 lowercase hex digits. -/
def digest (msg : ByteArray) : String := Id.run do
  let len := msg.size
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  let bits := 8 * len
  for i in [0:8] do
    m := m.push (bits >>> (8 * (7 - i))).toUInt8
  let mut h := init
  for blk in [0:m.size / 64] do
    h := compress h m (64 * blk)
  let hex (x : UInt32) : String :=
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    String.ofList (List.replicate (8 - s.length) '0') ++ s
  return String.join (h.toList.map hex)

/-- FIPS 180-2's examples (appendix B), and a two-block message. -/
def selftest : Bool :=
  digest "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
  digest "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
  digest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" &&
  digest (ByteArray.mk (Array.replicate 1000 0x61)) ==
    "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

end Sha256

/-! ## The canonical encoding

A constant is encoded as a byte string, tag bytes first: names and
universe levels structurally, natural numbers in LEB128, strings by their
UTF-8 length and bytes. An expression is encoded in post-order with
sharing: a subterm equal (`Expr.equal`) to one already encoded is a
reference to that one's index, so the encoding is linear in the size of
the term's DAG. The encoding records constants by name with their
universe levels, binder types and binder info, de Bruijn indices,
literals and projections; it omits binder names and metadata (`mdata`).
It is injective on what it records: a decoder rebuilds the term (up to
binder names and metadata) from the bytes, since each reference names a
subterm already decoded. (Sharing is decided by `Expr.equal`, which also
compares binder names, so a renamed binder can change the encoding: a
spurious change, on the safe side, never a missed one.) -/

/-! ## The rename map

Lines `KIND OLD => NEW` (`#` comments, blank lines ignored):
- `name OLD => NEW`: a constant whose name has the components of `OLD`
  as a prefix gets them replaced by `NEW` (`Name.replacePrefix`), so a
  rule for a namespace or a definition also renames its auxiliary
  constants (`match_1`, `eq_1`, the declarations under it); of the rules
  that apply, the one with the longest `OLD` wins;
- `module OLD => NEW`: the same, for the module column;
- `string OLD => NEW`: every occurrence of `OLD` in a string literal is
  replaced by `NEW`, the rules in file order. A string rule changes text
  the definitions compute with (a diagnostic id, a message), so each one
  is part of what the reviewer reads.
Universe parameter names are not renamed. The encoding shares equal
subterms, so a map that makes two different subterms equal changes the
encoding's shape and the listing differs: a spurious failure, never a
missed change. -/

structure Rename where
  names : Array (Name × Name) := #[]
  mods : Array (Name × Name) := #[]
  strs : Array (String × String) := #[]

/-- `n` under the longest applicable prefix rule of `rules`. -/
def Rename.prefix (rules : Array (Name × Name)) (n : Name) : Name :=
  let best := rules.foldl (init := none) fun acc (o, nw) =>
    if o.isPrefixOf n then
      match acc with
      | some (o', _) => if o.getNumParts > o'.getNumParts then some (o, nw) else acc
      | none => some (o, nw)
    else acc
  match best with
  | some (o, nw) => n.replacePrefix o nw
  | none => n

def Rename.name (r : Rename) (n : Name) : Name := Rename.prefix r.names n
def Rename.mod (r : Rename) (n : Name) : Name := Rename.prefix r.mods n
def Rename.str (r : Rename) (s : String) : String := r.strs.foldl (fun s (o, nw) => s.replace o nw) s

/-- Parse a rename map. -/
def Rename.parse (file : System.FilePath) : IO (Except String Rename) := do
  let mut r : Rename := {}
  for l in (← IO.FS.lines file) do
    let l := (l.splitOn "#").head!.trimAscii.toString
    if l.isEmpty then continue
    let bad := s!"{file}: malformed line (KIND OLD => NEW): {l}"
    let some kind := (l.splitOn " ").head? | return .error bad
    let rest := (l.drop (kind.length + 1)).toString
    let [o, nw] := rest.splitOn " => " | return .error bad
    let o := o.trimAscii.toString; let nw := nw.trimAscii.toString
    if o.isEmpty || nw.isEmpty || o == nw then return .error bad
    match kind with
    | "name" | "module" =>
      if o.contains ' ' || nw.contains ' ' then return .error bad
      -- A name must read back as itself: `.` or `a..b` would parse to
      -- another name (the anonymous one, a prefix of every name).
      for x in [o, nw] do
        let n := x.toName
        if n.isAnonymous || n.toString (escape := false) != x then
          return .error s!"{file}: '{x}' is not a name: {l}"
      let rules := if kind == "name" then r.names else r.mods
      if rules.any (·.1 == o.toName) then return .error s!"{file}: two {kind} rules for {o}"
      if kind == "name" then r := { r with names := r.names.push (o.toName, nw.toName) }
      else r := { r with mods := r.mods.push (o.toName, nw.toName) }
    | "string" =>
      if r.strs.any (·.1 == o) then return .error s!"{file}: two string rules for {o}"
      r := { r with strs := r.strs.push (o, nw) }
    | _ => return .error bad
  return .ok r

/-- A key comparing expressions by `Expr.equal` (`Expr`'s `BEq`, `eqv`,
ignores binder info, which the encoding records). -/
structure ExprKey where
  e : Expr

instance : BEq ExprKey := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable ExprKey := ⟨fun a => hash a.e⟩

structure EncState where
  ren : Rename := {}
  out : ByteArray := .empty
  seen : Std.HashMap ExprKey Nat := {}
  next : Nat := 0

abbrev EncM := StateM EncState

def encByte (b : UInt8) : EncM Unit := modify fun s => { s with out := s.out.push b }

def leb (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: leb (n / 128)
termination_by n
decreasing_by omega

def encNat (n : Nat) : EncM Unit := (leb n).forM encByte

def encStr (s : String) : EncM Unit := do
  let b := s.toUTF8
  encNat b.size
  modify fun st => { st with out := st.out ++ b }

def encName : Name → EncM Unit
  | .anonymous => encByte 0
  | .str p s => do encByte 1; encName p; encStr s
  | .num p n => do encByte 2; encName p; encNat n

/-- A constant's name, renamed. -/
def encConst (n : Name) : EncM Unit := do encName ((← get).ren.name n)

def encConsts (ns : List Name) : EncM Unit := do encNat ns.length; ns.forM encConst

def encLevel : Level → EncM Unit
  | .zero => encByte 0
  | .succ u => do encByte 1; encLevel u
  | .max u v => do encByte 2; encLevel u; encLevel v
  | .imax u v => do encByte 3; encLevel u; encLevel v
  | .param n => do encByte 4; encName n
  | .mvar m => do encByte 5; encName m.name

def encBinder : BinderInfo → UInt8
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

partial def encExpr (e : Expr) : EncM Unit := do
  if let .mdata _ b := e then return (← encExpr b)
  let key : ExprKey := ⟨e⟩
  if let some i := (← get).seen.get? key then
    encByte 0; encNat i
    return
  match e with
  | .bvar i => encByte 1; encNat i
  | .fvar x => encByte 2; encName x.name
  | .mvar x => encByte 3; encName x.name
  | .sort u => encByte 4; encLevel u
  | .const n us => encByte 5; encConst n; encNat us.length; us.forM encLevel
  | .app f a => encByte 6; encExpr f; encExpr a
  | .lam _ t b bi => encByte 7; encByte (encBinder bi); encExpr t; encExpr b
  | .forallE _ t b bi => encByte 8; encByte (encBinder bi); encExpr t; encExpr b
  | .letE _ t v b _ => encByte 9; encExpr t; encExpr v; encExpr b
  | .lit (.natVal n) => encByte 10; encNat n
  | .lit (.strVal s) => encByte 11; encStr ((← get).ren.str s)
  | .proj s i b => encByte 12; encConst s; encNat i; encExpr b
  | .mdata _ b => encExpr b
  modify fun st => { st with seen := st.seen.insert key st.next, next := st.next + 1 }

def encNames (ns : List Name) : EncM Unit := do encNat ns.length; ns.forM encName

def encBool (b : Bool) : EncM Unit := encByte (if b then 1 else 0)

/-- The digest of an encoding, under the rename map `R`. -/
def digestOf (R : Rename) (act : EncM Unit) : String := Sha256.digest (act.run { ren := R }).2.out

/-- The universe parameters and type of `ci`, tagged with `tag`: the
fingerprint of a statement or an elided constant. -/
def typeFingerprint (R : Rename) (tag : String) (ci : ConstantInfo) : String := digestOf R do
  encStr tag; encNames ci.levelParams; encExpr ci.type

/-- Structural fingerprint of a constant: its kind, universe parameters
and type, and (by kind) its value, its constructors and mutual block, or
its inductive type and index. -/
def fingerprint (R : Rename) (ci : ConstantInfo) : String := digestOf R do
  encStr (kindOf ci); encNames ci.levelParams; encExpr ci.type
  match ci with
  | .defnInfo d =>
    encExpr d.value
    encByte (match d.safety with | .safe => 0 | .unsafe => 1 | .partial => 2)
  | .opaqueInfo d => encExpr d.value; encBool d.isUnsafe
  | .inductInfo i =>
    encNat i.numParams; encNat i.numIndices; encConsts i.all; encConsts i.ctors
    encNat i.numNested; encBool i.isRec; encBool i.isUnsafe; encBool i.isReflexive
  | .ctorInfo c => encConst c.induct; encNat c.cidx; encNat c.numParams; encNat c.numFields; encBool c.isUnsafe
  | .recInfo r => encConsts r.all; encNat r.numParams; encNat r.numIndices; encNat r.numMotives; encNat r.numMinors
  | .axiomInfo a => encBool a.isUnsafe
  | .quotInfo q => encByte (match q.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3)
  | .thmInfo _ => pure ()

/-- The constants that `ci` refers to, for the closure (empty for theorems). -/
def successors (ci : ConstantInfo) : Array Name :=
  match ci with
  | .thmInfo _ => #[]
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo c => c.type.getUsedConstants.push c.induct
  | .recInfo r => r.type.getUsedConstants ++ r.all.toArray
  | .axiomInfo a => a.type.getUsedConstants
  | .quotInfo q => q.type.getUsedConstants

/-- `e` under its `fun` binders and metadata. -/
partial def lamBody : Expr → Expr
  | .lam _ _ b _ => lamBody b
  | .mdata _ b => lamBody b
  | e => e

/-- The tracked statement that the statement `e` (a theorem's type, or
the value of a statement definition, under its `fun` binders) wraps: the
head constant of `e`, if it is one of `tracked` and occurs in none of
the arguments (PR #43's first review). `TotalIntakeStatement :=
TotalStatement (fun p => …)` wraps `TotalStatement`; `¬ S`, `S ∧ T`,
`∀ n, S n` and `S (… S …)` wrap nothing. -/
def wrapped (tracked : Name → Bool) (e : Expr) : Option Name :=
  let b := lamBody e
  match b.getAppFn with
  | .const n _ =>
    if tracked n && b.getAppArgs.all (fun a => !(a.getUsedConstants.contains n)) then some n else none
  | _ => none

/-- The number of occurrences of the constant `n` in `e`, binder types
included (PR #43's second review: a wrapper may occur only once, as the
head of the value it wraps). -/
partial def constCount (n : Name) : Expr → Nat
  | .const m _ => if m == n then 1 else 0
  | .app f a => constCount n f + constCount n a
  | .lam _ t b _ | .forallE _ t b _ => constCount n t + constCount n b
  | .letE _ t v b _ => constCount n t + constCount n v + constCount n b
  | .mdata _ e | .proj _ _ e => constCount n e
  | _ => 0

/-- The listing for theorem `thm`, or an error; with the names, modules
and strings renamed by `R`; and the names it lists, before the rename. -/
def depsOf (R : Rename) (env : Environment) (elideAll : NameMap NameSet) (thm : Name) : Except String (Array String × Array Name) := do
  let elide := (elideAll.find? thm).getD {}
  -- A theorem's statement is its type. A statement not yet proved is a
  -- definition of it (`VerifiedCCSpec/Correctness.lean`, `…Statement : Prop`, or a
  -- function to `Prop` of its parameters): its type and value. The
  -- definition itself is not listed. The statement's own fingerprint is
  -- of its type (a theorem's, not its proof) or of the whole definition
  -- (its type and value).
  let (start, tfp) ← match env.find? thm with
    | some ci@(.thmInfo t) => pure (t.type.getUsedConstants, typeFingerprint R "statement" ci)
    | some ci@(.defnInfo d) =>
      if (d.type.getForallBody).isProp then pure (d.type.getUsedConstants ++ d.value.getUsedConstants, fingerprint R ci)
      else throw s!"{thm} is a definition, but not of a statement (its type does not end in Prop)"
    | _ => throw s!"{thm} is not a theorem, or the definition of a statement, in the imported modules"
  -- The statement wrappers (PR #43's first and second reviews): the
  -- tracked statements (named in the elision file) that the statement
  -- wraps, and those they wrap in turn (`wrapped`), as far as one of them
  -- elides something the statement elides (past the last, no elision is
  -- inherited: PR #43's second review, an unelided statement lists every
  -- body, so nothing is to be guarded). Each wrapper may occur only once
  -- in the whole listing: as the head of the value of the statement or of
  -- the wrapper before it, and nowhere else (not in an argument, a binder
  -- type or another listed definition).
  let tracked (c : Name) : Bool := (elideAll.find? c).isSome
  let exprsOf (c : Name) : List Expr := match env.find? c with
    | some (.thmInfo t) => [t.type]
    | some (.defnInfo d) => [d.type, d.value]
    | _ => []
  let valueOf (c : Name) : Option Expr := match env.find? c with
    | some (.thmInfo t) => some t.type
    | some (.defnInfo d) => some d.value
    | _ => none
  let mut heads : Array Name := #[]
  let mut cur := (valueOf thm).bind (wrapped tracked)
  -- Each wrapper is a distinct tracked statement: at most that many steps.
  for _ in [0:elideAll.toList.length + 1] do
    let some w := cur | break
    if heads.contains w || w == thm then break
    heads := heads.push w
    cur := match env.find? w with
      | some (.defnInfo d) => wrapped tracked d.value
      | _ => none
  let inherits (w : Name) : Bool := ((elideAll.find? w).getD {}).toList.any elide.contains
  let chain := (heads.toList.reverse.dropWhile (!inherits ·)).reverse.toArray
  let wrappers : NameSet := chain.foldl (·.insert ·) {}
  -- The occurrences of each wrapper in the statement (`thm`) or a wrapper
  -- (`n`, at `i` in the chain): one, the head, for the next wrapper; none
  -- for any other.
  let exact (n : Name) (next : Option Name) : Except String Unit := do
    for w in chain do
      let k := (exprsOf n).foldl (fun a e => a + constCount w e) 0
      let want := if next == some w then 1 else 0
      unless k == want do
        throw s!"the statement wrapper {w} occurs in {n} other than as the head of its value, so what {w} elides is part of the statement's meaning"
  exact thm chain[0]?
  -- An elided constant that a wrapper elides (inherited, PR #43's third
  -- review) is elided only as that wrapper uses it: it may not occur
  -- directly in the statement, nor in a wrapper before the first that
  -- elides it (`Top := Inner (fun _ => impl 0 = 0)` uses `impl`
  -- semantically, in the argument). A constant no wrapper elides is the
  -- statement's own elision, which it may use directly.
  for c in elide.toList do
    let some i := chain.findIdx? (fun w => ((elideAll.find? w).getD {}).contains c) | continue
    for n in [thm] ++ (chain.toList.take i) do
      unless (exprsOf n).all (constCount c · == 0) do
        throw s!"the elided constant {c}, inherited from the statement wrapper {chain[i]!}, occurs directly in {n}, so its body is part of the statement's meaning"
  let mut seen : NameSet := {}
  let mut work : Array Name := start
  let mut out : Array (String × String) := #[]
  let mut listed : Array Name := #[thm]
  while h : work.size > 0 do
    let n := work[work.size - 1]
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw s!"{thm}: constant {n} not found"
    if ci matches .thmInfo _ then continue
    let mod := match env.getModuleIdxFor? n with
      | some i => toString (R.mod env.header.moduleNames[i.toNat]!)
      | none => "(current)"
    let rn := R.name n
    listed := listed.push n
    if elide.contains n then
      unless ci matches .defnInfo _ do throw s!"elided constant {n} is not a definition"
      out := out.push (toString rn, s!"{rn} elided {typeFingerprint R "elided" ci} {mod}")
      -- Its type is retained and followed: a wrapper used there is a use
      -- outside the wrapper path (PR #43's fourth review).
      if let some w := ci.type.getUsedConstants.find? wrappers.contains then
        throw s!"the statement wrapper {w} is used by the type of {n}, which is not a statement wrapper, so what {w} elides is part of the statement's meaning"
      work := work ++ ci.type.getUsedConstants
    else
      out := out.push (toString rn, s!"{rn} {kindOf ci} {fingerprint R ci} {mod}")
      let succ := successors ci
      -- An elided body may matter only where the statement itself uses it,
      -- or another tracked statement that elides it too (issue #27:
      -- `TotalIntakeStatement` unfolds to `TotalStatement`, whose own
      -- listing elides `compileUnit`; that definition is listed here with
      -- its body, which names `compileUnit` only).
      if let some i := chain.findIdx? (· == n) then exact n chain[i + 1]?
      let ownElide := if wrappers.contains n then (elideAll.find? n).getD {} else {}
      if let some e := succ.find? fun c => elide.contains c && !ownElide.contains c then
        throw s!"elided constant {e} is used by {n}, so its body is part of the statement's meaning"
      -- A wrapper used by a definition that is no wrapper (`¬ S` inside a
      -- semantic predicate) is not on a wrapper path there: what it elides
      -- would matter, so the listing fails.
      unless wrappers.contains n do
        if let some w := succ.find? wrappers.contains then
          throw s!"the statement wrapper {w} is used by {n}, which is not a statement wrapper, so what {w} elides is part of the statement's meaning"
      work := work ++ succ
  let sorted := out.qsort (fun a b => a.1 < b.1)
  -- Renamed, two constants may meet (a map that merges them is no rename).
  for i in [1:sorted.size] do
    if sorted[i]!.1 == sorted[i-1]!.1 then
      throw s!"{thm}: the rename map gives two listed constants the name {sorted[i]!.1}"
  let rthm := R.name thm
  if sorted.any (·.1 == toString rthm) then
    throw s!"{thm}: the rename map gives a listed constant the statement's name {rthm}"
  let tmod := match env.getModuleIdxFor? thm with
    | some i => toString (R.mod env.header.moduleNames[i.toNat]!)
    | none => "(current)"
  return (#[s!"{rthm} statement {tfp} {tmod}"] ++ sorted.map (·.2), listed)

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--selftest"] then
    if Sha256.selftest then IO.println "statement-deps: SHA-256 known answers ok"; return 0
    else IO.eprintln "statement-deps: SHA-256 known answers WRONG"; return 1
  let outDir :: mods :: names := args
    | IO.eprintln "usage: StatementDeps OUTDIR MODULES [--elide=FILE] [--rename=FILE] NAME..."; return 2
  let (opts, names) := names.partition (·.startsWith "--")
  let mut elide : NameMap NameSet := {}
  let mut ren : Option Rename := none
  for o in opts do
    if let some file := o.dropPrefix? "--rename=" then
      if ren.isSome then IO.eprintln "statement-deps: --rename given twice"; return 2
      match ← Rename.parse file.toString with
      | .ok r => ren := some r
      | .error e => IO.eprintln s!"statement-deps: {e}"; return 2
      continue
    let some file := o.dropPrefix? "--elide=" | IO.eprintln s!"statement-deps: unknown option {o}"; return 2
    for l in (← IO.FS.lines file.toString) do
      let l := (l.splitOn "#").head!.trimAscii.toString
      if l.isEmpty then continue
      let [t, c] := (l.splitOn " ").filter (· ≠ "")
        | IO.eprintln s!"statement-deps: {file}: malformed line: {l}"; return 2
      elide := elide.insert t.toName (((elide.find? t.toName).getD {}).insert c.toName)
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := (mods.splitOn ",").toArray.map fun m => { module := m.toName }
  let env ← importModules imports {} (loadExts := true)
  for (t, cs) in elide do
    unless names.contains (toString t) do
      IO.eprintln s!"statement-deps: elision for {t}, which is not listed"; return 1
    for c in cs do
      unless env.contains c do IO.eprintln s!"statement-deps: elided constant {c} not found"; return 1
  IO.FS.createDirAll outDir
  let R := ren.getD {}
  -- Every listing first: the map must be injective on all the names they
  -- list together (PR #124's first review), before any file is written.
  let mut ok := true
  let mut results : Array (String × Array String) := #[]
  let mut origin : NameMap Name := {}
  let mut clash := false
  let mut all : Array Name := #[]
  for (t, cs) in elide do all := all.push t ++ cs.toList.toArray
  for s0 in names do
    let s := if ren.isSome then toString (R.name s0.toName) else s0
    match depsOf R env elide s0.toName with
    | .error e => IO.eprintln s!"statement-deps: {e}"; ok := false
    | .ok (lines, listed) => results := results.push (s, lines); all := all ++ listed
  for n in all do
    let rn := R.name n
    match origin.find? rn with
    | some o =>
      if o != n then
        IO.eprintln s!"statement-deps: the rename map gives {o} and {n} the same name {rn}"; clash := true
    | none => origin := origin.insert rn n
  if clash then return 1
  if ren.isSome then
    let rows := elide.toList.flatMap fun (t, cs) => cs.toList.map fun c => s!"{R.name t} {R.name c}"
    let rows := rows.toArray.qsort (· < ·)
    IO.FS.writeFile (System.FilePath.mk outDir / "elided.renamed") (String.join (rows.toList.map (· ++ "\n")))
  for (s, lines) in results do
      let header := s!"# Constants the statement of {s} depends on (scripts/StatementDeps.lean).\n\
        # NAME KIND FINGERPRINT MODULE; the first line is the statement itself (its type).\n\
        # Changes need human review (PLAN.md, *Ground rules*).\n"
      IO.FS.writeFile (System.FilePath.mk outDir / s!"{s}.txt")
        (header ++ "\n".intercalate lines.toList ++ "\n")
      IO.println s!"statement-deps: {s}: the statement and {lines.size - 1} constants"
  return if ok then 0 else 1
