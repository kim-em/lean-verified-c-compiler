/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Parameters of enumerated type (docs/design/ENUMS.md, E2c)

A parameter of a complete enumerated type wider than a byte, not
bit-precise, is an automatic object with its compatible integer type's
chunk (`chunkOf`'s `.enum` arm), so `BindParams.cons` allocates and
initialises it (C17 6.9.1p10), with its argument converted as if by
assignment to the enumerated type (`entryVal`, 6.5.16.1p2, 6.7.2.2p4),
all in the enum table of the callee's unit. The parameters no rule binds
(`EnumParams`) are the atomic ones and those without a chunk (one byte
wide, bit-precise or incomplete): a call into a definition with one
that could be valid (`IntEnumCall`), or a call in by the environment
(`DefCovered`), is outside the domain, not undefined.

The unit is a copy of `SemTestsEnumConv.unitE` (entry 0 `enum U`, compatible with
`unsigned int`; 1 `S`, `int`; 2 the packed `P`, `unsigned char`; 3 the
incomplete `F`; 5 `W`, `__int128`) with entry 7 added, the packed
`enum H`, compatible with `unsigned short`. The file restates those
fixtures and imports the semantics only, so that the mutations are
judged here and not first by another test file. The `ep-*` mutations of
`scripts/mutation_check.py` (docs/design/MUTATIONS.md, *Enumerated
types: parameters (ENUMS.md E2c)*) name `entry_vals`,
`enumParams_narrowed`, `intEnumCall_u_none`, `defCovered_enum`,
`collide_call_binds`, `collide_not_enumCall` and `callIn_collide_binds`; the other tests pin
the bindings, their bytes and the refusals:

* binding (`BindParams.cons`): `bind_enum_u` (`void f(enum U e)` bound to
  7: four bytes, `07 00 00 00`), `bind_enum_p` (the packed `enum P`
  bound to 200: one byte, `c8`, E5a), `bind_enum_w` (a 128-bit `enum W`
  parameter, sixteen bytes), `bind_knr_s` (the K&R `f(e) enum S e;` bound
  to the `int` -1: `ff ff ff ff`), `bind_knr_h` (`f(h) enum H h;` bound
  to 65537: two bytes, `01 00`);
* the conversion at entry (`entryVal`): `entry_vals` (an `int` -1 into
  `enum U` is 4294967295, 65537 into `enum H` is 1, -5 into `enum S`
  stays, and an incomplete `enum F` has no conversion), `entry_vals_signed`
  (32768 into the packed `enum K`, `short`, is -32768, -32769 is 32767);
* the parameters no rule binds (`EnumParams`, `IntEnumCall`):
  `enumParams_narrowed` (atomic, `bool`-backed and incomplete ones are,
  `enum U`, `enum W`, the K&R `enum S` and since E5a the packed `enum P`
  are not), `intEnumCall_atomic` (a
  call into `void fa(_Atomic enum U)` is outside the domain, not
  undefined), `intEnumCall_u_none` (one into `void g(enum U)` is not
  outside the domain), and the negatives `unbound_bool` and
  `unbound_incomplete` (a `bool`-backed or incomplete parameter has no
  binding: stuck, with `intEnumCall_bool`, not undefined);
* the call in (`DefCovered`, `Step.callIn`): `defCovered_enum` (`int
  cb(enum U)` is covered, and since E5a the packed `enum P`; `_Atomic
  enum U` and `enum B : bool` are not), `callIn_binds_enum` (the environment's call of `void cb(enum U)`
  with the 32 bits `0xFFFFFFFF` reads 4294967295, `OfAbi.enum`, and binds
  `e` to `ff ff ff ff`);
* the callee's table, not the caller's: `collide_call_binds` (from unit
  1, whose enum 0 is `enum B : bool`, a call of unit 0's `void g(enum U e)`
  through `void (unsigned)` with 256 steps into `g`, `e` four bytes
  holding `00 01 00 00`, `CallStep.internal`), `collide_not_enumCall`
  (nor is that call outside the domain, `IntEnumCall`),
  `callIn_collide_binds` (a call in to unit 1's `void cb(enum U e)`,
  unit 0's enum 0 being `enum B : bool`, is covered and binds `e` in unit
  1's table).
-/

namespace VerifiedCC.C.SemTestsEnumParams

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

abbrev T : Target := Target.x86_64_linux

theorem noConflict_nil : NoConflict [[], []] := by
  intro i j f g _ hf _ ⟨x, hx, _⟩
  rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp at hx

/-! ### The fixtures -/

/-- `SemTestsEnumConv`'s enumerations (not imported, so that this file
depends on the semantics only): `enum U` (`unsigned int`) is entry 0, `S`
(`int`) 1, `P` (packed, `unsigned char`) 2, `F` (incomplete) 3, `B`
(`bool`) 4, `W` (`__int128`) 5, `C` (`signed char`) 6. -/
def eU : EnumInfo :=
  { tag := some "U", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0), ("B", 1)], complete := true }
def eS : EnumInfo :=
  { tag := some "S", compatible := .int, fixedUnderlying := false, enumerators := #[("M", -1), ("N", 0)], complete := true }
def eP : EnumInfo :=
  { tag := some "P", compatible := .uchar, fixedUnderlying := false, enumerators := #[("PA", 0)], complete := true }
def eF : EnumInfo :=
  { tag := some "F", compatible := .uint, fixedUnderlying := false, enumerators := #[], complete := false }
def eB : EnumInfo :=
  { tag := some "B", compatible := .bool, fixedUnderlying := true, enumerators := #[("BF", 0), ("BT", 1)], complete := true }
def eW : EnumInfo :=
  { tag := some "W", compatible := .int128, fixedUnderlying := true, enumerators := #[("X", 0)], complete := true }
def eC : EnumInfo :=
  { tag := some "C", compatible := .schar, fixedUnderlying := false, enumerators := #[("CM", -1)], complete := true }

def unitE : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[eU, eS, eP, eF, eB, eW, eC]
  strings := #[]
  globals := #[]
  functions := #[]


/-- `enum __attribute__((packed)) H { H0 = 300 }`: GCC's compatible type
`unsigned short`, two bytes. -/
def eH : EnumInfo :=
  { tag := some "H", compatible := .ushort, fixedUnderlying := false, enumerators := #[("H0", 300)], complete := true }

/-- `unitE`'s enumerations, with `enum H` as entry 7. -/
def enums7 : Array EnumInfo := unitE.enums.push eH

def qe (e : Nat) : QualType := .mk (.enum e) {} none
def intQ : QualType := .mk (.int .int) {} none
def uintQ : QualType := .mk (.int .uint) {} none
def voidQ : QualType := .mk .void {} none
def aeQ : QualType := .mk (.atomic (.enum 0) 4 4) {} none

/-- A parameter `x` declared `decl`, passed as `inc`, aligned to `al`. -/
def prm (x : String) (decl inc : QualType) (al : Nat) : Param :=
  ⟨{ name := x, type := decl, align := al, loc := default }, inc, false, none⟩

def body1 (p : Param) (knr : Bool := false) : FunctionBody :=
  { params := #[p], locals := #[], knr, body := .ret none }

/-- `void f(enum U e)`. -/
def bU : FunctionBody := body1 (prm "e" (qe 0) (qe 0) 4)
/-- The old-style `void f(e) enum S e;`, `e` passed as `int`. -/
def bS : FunctionBody := body1 (prm "e" (qe 1) intQ 4) true
/-- The old-style `void f(h) enum H h;`, `h` passed as `int` (the promoted
type of `unsigned short`). -/
def bH : FunctionBody := body1 (prm "h" (qe 7) intQ 2) true
/-- `void f(enum W w)`, 128 bits. -/
def bW : FunctionBody := body1 (prm "w" (qe 5) (qe 5) 16)
/-- `void f(enum P p)`, one byte (packed, `unsigned char`). -/
def bP : FunctionBody := body1 (prm "p" (qe 2) (qe 2) 1)
/-- `void f(enum B b)`, C23 `enum B : bool`, one byte with no chunk. -/
def bB : FunctionBody := body1 (prm "b" (qe 4) (qe 4) 1)
/-- `void f(enum F g)`, `F` incomplete (hand-built). -/
def bF : FunctionBody := body1 (prm "g" (qe 3) (qe 3) 4)
/-- `void f(_Atomic enum U a)`. -/
def bA : FunctionBody := body1 (prm "a" aeQ aeQ 4)

def fnTy (ps : List QualType) : FunType := .mk voidQ ps false true

def fdOf (n : String) (ps : List QualType) (b : FunctionBody) : FunctionDecl :=
  { name := n, symbol := n, type := fnTy ps, linkage := .external, definition := .external, isInline := false,
    noreturn := false, body := some b, loc := default }

def gFd : FunctionDecl := fdOf "g" [qe 0] bU
def faFd : FunctionDecl := fdOf "fa" [aeQ] bA
def fbFd : FunctionDecl := fdOf "fb" [qe 4] bB

/-- One unit with these enumerations and `g`, `fa` and `fb`. -/
def unitP : Program := { unitE with enums := enums7, functions := #[gFd, faFd, fbFd] }

def LP : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitP] }

/-- An activation of unit 0 with body `b`, before its parameters. -/
def act (b : FunctionBody) : Act := Act.start 0 default b

/-- One block allocated in the empty memory, placed at 16. -/
theorem empty_alloc_consistent {n al : Nat} {ty : DeclTy} (hal : 16 % al = 0) (h0 : 0 < al) (h16 : al ≤ 16)
    (hn : n ≤ 64) :
    Mem.Consistent (Mem.empty.alloc n al ty (.object true) .unit false).1 (fun _ => 16) := by
  refine ⟨fun b bk hb => ?_, fun b b' bk bk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [Mem.alloc, Mem.update, Mem.empty] at hc⟩
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      refine ⟨hal, by decide, ⟨h0, ?_, fun a ha => by cases ha⟩, fun a ha => by cases ha⟩
      simp only [Mem.addrBound]; omega
    · simp [Mem.alloc, Mem.update, Mem.empty, hb0] at hb
  · by_cases hb0 : b = 0
    · by_cases hb1 : b' = 0
      · exact absurd (hb0.trans hb1.symm) hne
      · simp [Mem.alloc, Mem.update, Mem.empty, hb1] at hb'
    · simp [Mem.alloc, Mem.update, Mem.empty, hb0] at hb

/-- The `n` bytes of block `b` of `m`, if it has one. -/
def bytesAt (m : Mem) (b n : Nat) : Option (List AByte) := (m.blocks b).map fun blk => (List.range n).map blk.contents

def ints (ns : List Nat) : List AByte := ns.map fun n => .int (BitVec.ofNat 8 n)

/-! ### Binding -/

/-- **`void f(enum U e)` bound to 7** (C17 6.9.1p10): `e`'s object, block
0, is four bytes with `unsigned int`'s chunk (`chunkOf`, in the unit's
table), holding `07 00 00 00`. -/
theorem bind_enum_u :
    ∃ a' m', BindParams LP (act bU) Mem.empty bU.params.toList [.int 7] a' m' [0] ∧
      (m'.blocks 0).map (·.size) = some 4 ∧ bytesAt m' 0 4 = some (ints [7, 0, 0, 0]) :=
  ⟨_, _, .cons (v := .int 7) rfl rfl ⟨_, empty_alloc_consistent (by decide) (by decide) (by decide) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (fun pl hc => (hc.1.1 0 _ rfl).1)) rfl rfl) .nil, rfl, by decide⟩

/-- **A one-byte enumerated parameter** (E5a): `void f(enum P p)`, `enum
P` packed and compatible with `unsigned char`, bound to 200 holds the one
byte `c8`. -/
theorem bind_enum_p :
    ∃ a' m', BindParams LP (act bP) Mem.empty bP.params.toList [.int 200] a' m' [0] ∧
      (m'.blocks 0).map (·.size) = some 1 ∧ bytesAt m' 0 1 = some (ints [200]) :=
  ⟨_, _, .cons (v := .int 200) rfl rfl ⟨_, empty_alloc_consistent (by decide) (by decide) (by decide) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (fun pl hc => (hc.1.1 0 _ rfl).1)) rfl rfl) .nil, rfl, by decide⟩

/-- **A 128-bit enumerated parameter** (`enum W : __int128`, C23 6.7.2.2):
`void f(enum W w)` bound to 2^64 holds sixteen bytes, the ninth 1. -/
theorem bind_enum_w :
    ∃ a' m', BindParams LP (act bW) Mem.empty bW.params.toList [.int (2 ^ 64)] a' m' [0] ∧
      (m'.blocks 0).map (·.size) = some 16 ∧
      bytesAt m' 0 16 = some (ints [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) :=
  ⟨_, _, .cons (v := .int (2 ^ 64)) rfl rfl ⟨_, empty_alloc_consistent (by decide) (by decide) (by decide) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (fun pl hc => (hc.1.1 0 _ rfl).1)) rfl rfl) .nil, rfl, by decide⟩

/-- **The K&R `f(e) enum S e;` bound to the `int` -1**: `e` holds `ff ff
ff ff`, -1 of `enum S`'s compatible `int`. -/
theorem bind_knr_s :
    ∃ a' m', BindParams LP (act bS) Mem.empty bS.params.toList [.int (-1)] a' m' [0] ∧
      bytesAt m' 0 4 = some (ints [255, 255, 255, 255]) :=
  ⟨_, _, .cons (v := .int (-1)) rfl rfl ⟨_, empty_alloc_consistent (by decide) (by decide) (by decide) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (fun pl hc => (hc.1.1 0 _ rfl).1)) rfl rfl) .nil, by decide⟩

/-- **The K&R `f(h) enum H h;` bound to the `int` 65537**: `h`'s object is
two bytes (`unsigned short`'s), holding `01 00`. -/
theorem bind_knr_h :
    ∃ a' m', BindParams LP (act bH) Mem.empty bH.params.toList [.int 65537] a' m' [0] ∧
      (m'.blocks 0).map (·.size) = some 2 ∧ bytesAt m' 0 2 = some (ints [1, 0]) :=
  ⟨_, _, .cons (v := .int 65537) rfl rfl ⟨_, empty_alloc_consistent (by decide) (by decide) (by decide) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (fun pl hc => (hc.1.1 0 _ rfl).1)) rfl rfl) .nil, rfl, by decide⟩

/-! ### The conversion at entry -/

/-- **The argument converts to the enumerated type** (C17 6.9.1p10,
6.5.16.1p2: as if by assignment, to the compatible type, 6.7.2.2p4): an
`int` -1 into `enum U` is 4294967295, 65537 into `enum H` (`unsigned
short`) is 1, -5 into `enum S` (`int`) stays -5, and a prototyped `enum
U`'s 7 stays 7; an incomplete `enum F` has no compatible type, and no
conversion. -/
theorem entry_vals :
    entryVal T enums7 intQ.ty (qe 0).ty (.int (-1)) = .int 4294967295 ∧
      entryVal T enums7 intQ.ty (qe 7).ty (.int 65537) = .int 1 ∧
      entryVal T enums7 intQ.ty (qe 1).ty (.int (-5)) = .int (-5) ∧
      entryVal T enums7 (qe 0).ty (qe 0).ty (.int 7) = .int 7 ∧
      entryVal T enums7 intQ.ty (qe 3).ty (.int (-1)) = .int (-1) := by
  decide

/-- `enum __attribute__((packed)) K { K0 = -300 }`: GCC's compatible type
`short`, two bytes, signed. -/
def eK : EnumInfo :=
  { tag := some "K", compatible := .short, fixedUnderlying := false, enumerators := #[("K0", -300)], complete := true }

/-- `enums7` with `enum K` as entry 8. -/
def enums8 : Array EnumInfo := enums7.push eK

/-- **An out-of-range `int` into a signed enumerated parameter wraps**
(C17 6.9.1p10, 6.5.16.1p2 to `enum K`'s compatible `short`; 6.3.1.3p3,
implementation-defined, GCC reduces modulo 2^16): the K&R `f(k) enum K
k;` called with 32768 holds -32768, with -32769 holds 32767. -/
theorem entry_vals_signed :
    entryVal T enums8 intQ.ty (qe 8).ty (.int 32768) = .int (-32768) ∧
      entryVal T enums8 intQ.ty (qe 8).ty (.int (-32769)) = .int 32767 := by
  decide

/-! ### The parameters no rule binds -/

/-- **`EnumParams` is the enumerated parameters with no chunk only**,
for example `_Atomic enum U`, the C23 `enum B : bool` and the incomplete
`enum F` (a bit-precise one has none either), so no rule binds them;
`enum U`, `enum W`, the K&R `enum S` and, since E5a, the packed `enum P`
have their compatible type's. -/
theorem enumParams_narrowed :
    EnumParams T enums7 bA ∧ EnumParams T enums7 bB ∧ EnumParams T enums7 bF ∧
      ¬ EnumParams T enums7 bU ∧ ¬ EnumParams T enums7 bW ∧ ¬ EnumParams T enums7 bS ∧
      ¬ EnumParams T enums7 bP := by
  have hno : ∀ b : FunctionBody, ∀ p : Param, b.params.toList = [p] → chunkOf T enums7 p.var.type.ty ≠ none →
      ¬ EnumParams T enums7 b := by
    rintro b p hb hc ⟨q, hq, e, -, hq'⟩
    rw [hb, List.mem_singleton] at hq
    subst hq; exact hc hq'
  exact ⟨⟨_, List.mem_singleton_self _, 0, rfl, rfl⟩, ⟨_, List.mem_singleton_self _, 4, rfl, rfl⟩,
    ⟨_, List.mem_singleton_self _, 3, rfl, rfl⟩, hno bU _ rfl (by decide), hno bW _ rfl (by decide),
    hno bS _ rfl (by decide), hno bP _ rfl (by decide)⟩

/-- **A call into `void fa(_Atomic enum U a)` that could be valid is
outside the domain**: its parameter is one no rule binds, so
`IntEnumCall` holds and the guard of `Step.callUB` fails. -/
theorem intEnumCall_atomic (E : EnvSpec) (log : List Event) {m args kids p fps b blk}
    (hargs : args.toList.map (·.ty.ty) = [.enum 0])
    (hv : valsOf kids = some (.ptr p :: [.int 1], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hk : blk.kind = .function (some 0) "fa") :
    IntEnumCall LP 0 m args faFd.type kids ∧ ¬ CallUBGuard LP E log 0 m args faFd.type kids := by
  have hx : IntEnumCall LP 0 m args faFd.type kids := by
    refine ⟨p, [.int 1], fps, b, .whole, blk, 0, "fa", faFd, bA, hv, hnc, hn, hb, hal, ?_, hk, rfl,
      ⟨_, List.mem_singleton_self _, 0, rfl, rfl⟩, Linked.compatTy_none (by decide), ?_⟩
    · intro v hv'
      simp only [List.mem_singleton] at hv'
      subst hv'
      exact ⟨by simp, by simp [Passable, Val.Indet]⟩
    · rw [hargs]
      exact .cons (.inl (.inl (Linked.compatTy_none (by decide)))) .nil
  exact ⟨hx, fun ⟨_, h⟩ => h hx⟩

/-- **And one into `void fb(enum B b)`** (C23 `enum B : bool`, which has
no chunk): also outside the domain, stuck, not undefined. -/
theorem intEnumCall_bool (E : EnvSpec) (log : List Event) {m args kids p fps b blk}
    (hargs : args.toList.map (·.ty.ty) = [.enum 4])
    (hv : valsOf kids = some (.ptr p :: [.int 1], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hk : blk.kind = .function (some 0) "fb") :
    IntEnumCall LP 0 m args fbFd.type kids ∧ ¬ CallUBGuard LP E log 0 m args fbFd.type kids := by
  have hx : IntEnumCall LP 0 m args fbFd.type kids := by
    refine ⟨p, [.int 1], fps, b, .whole, blk, 0, "fb", fbFd, bB, hv, hnc, hn, hb, hal, ?_, hk, rfl,
      ⟨_, List.mem_singleton_self _, 4, rfl, rfl⟩, Linked.compatTy_none (by decide), ?_⟩
    · intro v hv'
      simp only [List.mem_singleton] at hv'
      subst hv'
      exact ⟨by simp, by simp [Passable, Val.Indet]⟩
    · rw [hargs]
      exact .cons (.inl (.inl (Linked.compatTy_none (by decide)))) .nil
  exact ⟨hx, fun ⟨_, h⟩ => h hx⟩

/-- **No call into `void g(enum U e)` is outside the domain**: `e` has a
chunk, so `IntEnumCall` fails whatever the call (`Step.callUB` judges
one that cannot step as any call). -/
theorem intEnumCall_u_none {u₀ m args fty kids p vs fps b s blk}
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b s .whole) (hb : m.blocks b = some blk)
    (hk : blk.kind = .function (some 0) "g") : ¬ IntEnumCall LP u₀ m args fty kids := by
  rintro ⟨p', vs', fps', b', s', blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', he, -⟩
  rw [hv] at hv'; cases hv'
  rw [hn] at hn'; cases hn'
  rw [hb] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  rw [show LP.funDefIn 0 "g" = some (gFd, bU) from rfl] at hd'; cases hd'
  exact enumParams_narrowed.2.2.2.1 he

/-- **A `bool`-backed enumerated parameter has no binding** (C23 `enum
B : bool`: no chunk, so `accessOf` has none): stuck at entry, for any
argument. -/
theorem unbound_bool (m : Mem) (v : Val) :
    ¬ ∃ a' m' bs, BindParams LP (act bB) m bB.params.toList [v] a' m' bs := by
  rintro ⟨a', m', bs, h⟩
  cases h with
  | cons _ hacc => cases hacc
  | consFlt _ hacc => cases hacc
  | consAgg hc => cases hc

/-- **Nor has an incomplete one** (`enum F`). -/
theorem unbound_incomplete (m : Mem) (v : Val) :
    ¬ ∃ a' m' bs, BindParams LP (act bF) m bF.params.toList [v] a' m' bs := by
  rintro ⟨a', m', bs, h⟩
  cases h with
  | cons _ hacc => cases hacc
  | consFlt _ hacc => cases hacc
  | consAgg hc => cases hc

/-! ### The call in -/

/-- **A call in to `int cb(enum U e)` is covered** (`DefCovered`); one to
`int cb(_Atomic enum U a)` or to `int cb(enum B b)` (`bool`-backed) is
not; since E5a one to `int cb(enum P p)` (one byte, packed) is. -/
theorem defCovered_enum :
    DefCovered T #[] enums7 (.mk intQ [qe 0] false true) bU = true ∧
      DefCovered T #[] enums7 (.mk intQ [aeQ] false true) bA = false ∧
      DefCovered T #[] enums7 (.mk intQ [qe 4] false true) bB = false ∧
      DefCovered T #[] enums7 (.mk intQ [qe 2] false true) bP = true := by
  decide

/-- `void cb(enum U e)`, the only function of `LC`, at block 0 of `mC`,
address 64, visible to the environment. -/
def cbFd : FunctionDecl := fdOf "cb" [qe 0] bU

def LC : Linked := { LP with units := [{ unitP with functions := #[cbFd] }] }

def cbBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 0, alive := true, addr := some 64, exposed := true, born := 0,
    died := none, shared := true, kind := .function (some 0) "cb", owner := .unit, ty := .untyped }

/-- A memory holding one block, `blk`, as block 0. -/
def memWith (blk : Block) : Mem :=
  { blocks := fun b => if b = 0 then some blk else none, next := 1, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def mC : Mem := memWith cbBlk

/-- The environment's call of `cb` with the 32 bits `0xFFFFFFFF`. -/
def cbCall : Event := .callIn 64 [.mk 32 0xFFFFFFFF] [] 0 0

/-- A function block at 0 and one more block, of size at most 16, placed
apart. -/
theorem two_consistent {n al : Nat} {ty : DeclTy} (blk : Block) (pl0 : Nat)
    (h0 : pl0 % blk.align = 0 ∧ 0 < pl0 ∧ blk.Fits ∧ ∀ a, blk.addr = some a → pl0 = a)
    (hs : pl0 + blk.size ≤ 128) (hal : 128 % al = 0) (hal0 : 0 < al) (hal1 : al ≤ 128) (hn : n ≤ 16) :
    Mem.Consistent ((memWith blk).alloc n al ty (.object true) .unit false).1 (fun b => if b = 0 then pl0 else 128) := by
  refine ⟨fun b bk hb => ?_, fun b b' bk bk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [Mem.alloc, Mem.update, memWith] at hc⟩
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [Mem.alloc, Mem.update, memWith, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at hb
      subst hb; exact h0
    · by_cases hb1 : b = 1
      · subst hb1
        simp only [Mem.alloc, Mem.update, memWith, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        refine ⟨by simpa using hal, by simp, ⟨hal0, ?_, fun a ha => by cases ha⟩, fun a ha => by cases ha⟩
        simp only [Mem.addrBound]; omega
      · simp [Mem.alloc, Mem.update, memWith, hb0, hb1] at hb
  · have hb01 : ∀ x bk, ((memWith blk).alloc n al ty (.object true) .unit false).1.blocks x = some bk →
        x = 0 ∨ x = 1 := by
      intro x bk h
      by_cases h0 : x = 0
      · exact .inl h0
      · by_cases h1 : x = 1
        · exact .inr h1
        · simp [Mem.alloc, Mem.update, memWith, h0, h1] at h
    rcases hb01 _ _ hb with rfl | rfl <;> rcases hb01 _ _ hb' with rfl | rfl
    · exact absurd rfl hne
    · left
      simp only [Mem.alloc, Mem.update, memWith, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at hb
      subst hb; simpa using hs
    · right
      simp only [Mem.alloc, Mem.update, memWith, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'; simpa using hs
    · exact absurd rfl hne

/-- **The environment's call of `void cb(enum U e)` with `0xFFFFFFFF`
enters `cb` with `e` bound** (`Step.callIn`): the definition is covered
(`DefCovered`), the 32 bits are read as `enum U`'s compatible `unsigned
int`, 4294967295 (`OfAbi.enum`, `InArgs`), and `e`, block 1, holds `ff ff
ff ff`. -/
theorem callIn_binds_enum :
    ∃ a' m', Step LC EnvSpec.any [] (.wait [] mC) (some cbCall)
        (.stmt bU.body (.endBlock ([] ++ [1]) .stop) a' (recordEv [] cbCall) m') ∧
      bytesAt m' 1 4 = some (ints [255, 255, 255, 255]) := by
  have hc := two_consistent (n := 4) (al := 4) (ty := LC.declTy 0 (qe 0)) cbBlk 64
    ⟨rfl, by decide, by decide, fun a ha => by cases ha; rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, _, Step.callIn (u := 0) (d := cbFd) (body := bU) trivial
    ⟨0, _, "cb", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil
    (.scalar rfl (.cons (OfAbi.enum rfl rfl (OfAbi.int (n := 4) (v := 4294967295) (by decide) rfl rfl)) .nil))
    rfl
    (.cons (v := .int 4294967295) rfl rfl ⟨_, hc⟩
      (.mk (.blk rfl rfl rfl (by decide) (fun pl hc' => (hc'.1.1 1 _ rfl).1)) rfl rfl) .nil)
    (Mem.not_envMeets_zero _ _), by decide⟩

/-! ### The callee's table, not the caller's -/

/-- Unit 1, the caller: its enum 0 is the C23 `enum B : bool` (one byte,
no chunk). -/
def unitQ : Program := { unitE with enums := #[eB], functions := #[] }

/-- Unit 0 defines `void g(enum U e)`; unit 1's index 0 is another,
narrower, enumeration. -/
def LX : Linked := { LP with units := [{ unitP with functions := #[gFd] }, unitQ] }

/-- An activation of unit 1. -/
def actQ : Act := Act.start 1 default default

/-- `g`'s block, 0. -/
def gBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 0, alive := true, addr := none, exposed := false, born := 0,
    died := none, shared := false, kind := .function (some 0) "g", owner := .unit, ty := .untyped }

def mG : Mem := memWith gBlk

/-- `void (unsigned)`, unit 1's declaration of `g` (compatible with `void
(enum U)`, C17 6.7.2.2p4, 6.7.6.3p15). -/
def gUTy : FunType := fnTy [uintQ]

def gFn : Ast.Expr := .mk (.var (.global "g")) (.mk (.function gUTy) {} none) .rvalue default
def gArgs : Array Ast.Expr := #[.mk (.var (.local "x")) uintQ .rvalue default]

/-- `g(256u)` from unit 1, its operands evaluated. -/
def gCall : RExpr := .op (.call gFn gArgs gUTy false) voidQ [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 256) []]

/-- **From unit 1, `g(256u)` steps into unit 0's `g` with `e` bound in
unit 0's table** (`CallStep.internal`, `BindParams`, `entryVal`): `e` is
four bytes (`unsigned int`'s), holding `00 01 00 00`, though unit 1's
enum 0 is `enum B : bool`, one byte, in which 256 would convert to 1 and
no rule binds a parameter. -/
theorem collide_call_binds (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m', CallStep LX E log gCall c k actQ stk mG none
        (.stmt bU.body (.endBlock [1] .stop) a' (.internal (.hole []) c k actQ :: stk) m') ∧
      (m'.blocks 1).map (·.size) = some 4 ∧ bytesAt m' 1 4 = some (ints [0, 1, 0, 0]) := by
  have hc := two_consistent (n := 4) (al := 4) (ty := LX.declTy 0 (qe 0)) gBlk 8
    ⟨rfl, by decide, by decide, fun a ha => by cases ha⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, _, .internal (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "g") .here rfl noConflict_nil rfl rfl rfl
      rfl rfl rfl (Linked.compatTy_none (by decide))
      (.cons (.inl (Linked.compatTy_none (by decide))) .nil) (by simp [Passable, Val.Indet]) rfl rfl
      (.cons (v := .int 256) rfl rfl ⟨_, hc⟩
        (.mk (.blk rfl rfl rfl (by decide) (fun pl hc' => (hc'.1.1 1 _ rfl).1)) rfl rfl) .nil),
    rfl, by decide⟩

/-- **Nor is that call outside the domain** (`IntEnumCall` reads `g`'s
parameter in its own unit's table, where `enum U` has a chunk, not in
unit 1's, where enum 0 is `enum B : bool`, which has none). -/
theorem collide_not_enumCall (m : Mem) (kids : List RExpr) {p vs fps b s blk}
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b s .whole) (hb : m.blocks b = some blk)
    (hk : blk.kind = .function (some 0) "g") : ¬ IntEnumCall LX 1 m gArgs gUTy kids := by
  rintro ⟨p', vs', fps', b', s', blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', he, -⟩
  rw [hv] at hv'; cases hv'
  rw [hn] at hn'; cases hn'
  rw [hb] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  rw [show LX.funDefIn 0 "g" = some (gFd, bU) from rfl] at hd'; cases hd'
  exact enumParams_narrowed.2.2.2.1 he

/-- `void cb(enum U e)` in unit 1, whose enum 0 is `enum U`; unit 0's
enum 0 is `enum B : bool`, which has no chunk. -/
def LY : Linked := { LP with units := [unitQ, { unitP with functions := #[cbFd] }] }

/-- `cb`'s block, of unit 1, at 64, visible to the environment. -/
def cbBlk1 : Block := { cbBlk with kind := .function (some 1) "cb" }

def mC1 : Mem := memWith cbBlk1

/-- **A call in to unit 1's `cb` reads and binds `e` in unit 1's table**
(`Step.callIn`): `DefCovered` holds there (`enum U` has a chunk), though
in unit 0's table, where enum 0 is `enum B : bool`, it fails; the 32 bits
are read as `unsigned int` (`InArgs`, `OfAbi.enum`) and `e` holds `ff ff
ff ff`. -/
theorem callIn_collide_binds :
    DefCovered T #[] (LY.enums 0) cbFd.type bU = false ∧
      ∃ a' m', Step LY EnvSpec.any [] (.wait [] mC1) (some cbCall)
        (.stmt bU.body (.endBlock ([] ++ [1]) .stop) a' (recordEv [] cbCall) m') ∧
      bytesAt m' 1 4 = some (ints [255, 255, 255, 255]) := by
  have hc := two_consistent (n := 4) (al := 4) (ty := LY.declTy 1 (qe 0)) cbBlk1 64
    ⟨rfl, by decide, by decide, fun a ha => by cases ha; rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by decide, _, _, Step.callIn (u := 1) (d := cbFd) (body := bU) trivial
    ⟨0, _, "cb", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil
    (.scalar rfl (.cons (OfAbi.enum rfl rfl (OfAbi.int (n := 4) (v := 4294967295) (by decide) rfl rfl)) .nil))
    rfl
    (.cons (v := .int 4294967295) rfl rfl ⟨_, hc⟩
      (.mk (.blk rfl rfl rfl (by decide) (fun pl hc' => (hc'.1.1 1 _ rfl).1)) rfl rfl) .nil)
    (Mem.not_envMeets_zero _ _), by decide⟩

end VerifiedCC.C.SemTestsEnumParams
