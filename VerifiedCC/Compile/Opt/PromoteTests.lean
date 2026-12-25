/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Promote
import VerifiedCC.Compile.SsaTests

/-!
# Tests of slot promotion's checker (`Compile/Opt/Promote.lean`, M3-b)

C programs through the middle end (`SsaTests.middleOf`). A parameter has
a slot of its own, bound to the argument on entry (`BindParams`), which is
refused as a parameter's (`ignoreParam`, whose slot nothing else refuses);
the other C guards check the resulting slot lists.

* promotable: `int x = 1; x += 2; return x;` (`inc`), a pointer local
  (`ptrLocal`), a loop's counter and sum (`loop`), a `_Bool` local
  (`boolLocal`, the size check at one byte), a `char` local (`charLocal`),
  a local stored on both arms of a branch (`bothArms`), a block-scope
  local stored on each iteration after its `alloc` (`inner`, its `t`),
  a local kept across a call that is not given its address (`keepCall`),
  an `int`-sized enumeration (`enumLocal`) and a two-byte packed one
  (`enumQ`, whose compatible type is two bytes, C17 6.7.2.2p4; `packed`
  is a GNU extension);
* refused: `&x` passed to a call (`addrCall`) or stored (`addrStored`),
  a `double` local (`dblLocal`), a structure (`structLocal`), a `const`
  local (`constLocal`), a parameter (`ignoreParam`), a local read
  through a character pointer (`charRead`, whose `unsigned char` local is
  promotable), a local passed to `memcpy` (`memcpyInto`, an ordinary
  call's argument), both operands of the IR's copy (`builtinCopy`,
  `__builtin_memcpy`) and `__int128` (refused by the slice);
* refused, read where the memory semantics may pick: a local read on a
  path with no store since its `alloc` (`readFirst`, and `innerU`'s `t`,
  stored on one path of an iteration). In this model `x` of `readFirst`
  is not `register`-like (`regLikeIn`: it is assigned), so such a read
  picks a value and keeps it (`Mem.LoadV`); a temporary cannot. (In
  C17, 6.3.2.1p2 makes the read on the `c == 0` path undefined only for
  an object that could have been declared `register`; one with an
  alignment specifier (C17 6.7.5p2), such as `_Alignas(4) int x`, which
  the slice accepts, or whose address is taken, is not, and its read
  gives an unspecified value, this target's `int` having no trap
  representation, 6.2.6.1p5.)

An automatic volatile object and a volatile parameter lower (since the
third volatile flip), and their slots are refused (`volL`, `volP`). The
slice refuses `_Atomic` objects, variable length arrays, a one-byte packed enumeration
(`enumP`, of a compatible type of one byte) and `asm` statements before
the middle end; those refusals are checked, by rejection identifier, and
the checker's exclusions are tested on hand-built functions too
(`oneBlock`): each refused function differs from an accepted one in one
respect, but for `atomF true` (an `_Atomic` declaration and an atomic
store together: combined coverage, which `atomF false` and
`atomStoreIntF` isolate).

* the declared type: volatile (`volF`), `_Atomic` with no atomic access
  (`atomF false`) and with an atomic store (`atomF true`), `const`
  (`constF`), `double` and a structure accessed at an integer type of
  their size (`dblF`, `structF`);
* the accesses: the slot's address as an atomic assignment's destination
  (`armwF`, `atomStoreIntF`; #1554), a dynamic slot (`dynF`), accesses
  of another size than the slot's (`sizeF`, and a 16-byte slot accessed
  at 8, `wideF`), a floating access of the
  slot's size (`fltF`), an alignment of `0`, one not dividing the slot's
  and a proper divisor (`alF`), accesses of two signednesses
  (`signF`), `fnPtr` and `entry` loads at a pointer type (`fnPtrF`,
  `entryF`), loads of two kinds (`kindF`), `x := &s` (`setAddrF`), a
  store or initialisation of `&s` into `s` (`storeSelfF`, `initSelfF`),
  and `&s` in each other operand
  of an instruction (`opndF`) or terminator (`jumpF`, `branchF`,
  `retF`, `calleeF`);
* lifetime and initialisation: no `alloc` (`noAllocF`), a load after a
  `free` (`freeLoadF`), a second `free` (`freeFreeF`), a load after a
  second `alloc` (`reallocF`), a load before the store (`loadFirstF`), a
  store or initialisation before the `alloc` or after a `free`, each
  followed by a valid store and load (`writeDeadF`), a `free` at a join
  only one of whose arms allocated (`joinFreeF`), a store on one arm
  only (`arms`) and a loop loading before its store (`loopF`);
* enumeration slots of a declared size `n` (no enumeration table, so the
  size is all the fixture supplies), stored and loaded at one byte or at
  four: promotable only where the accesses are of its size (`enumF`).
* `asm` with `&x` as an operand is refused by the lowering
  (`asmAddr`): no `Cfg` code has an `asm` operand; the checker's
  exhaustive count (`instrCount`) must cover one if `asm` is ever
  lowered.
-/

namespace VerifiedCC.Compile.Opt.PromoteTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.SsaTests

/-- The promotable slots of the named function of a C program. -/
def promo (src fname : String) : Option (List SlotId) :=
  match middleOf src with
  | .ok g => (g.funcs.find? (·.name.name == fname)).map promotableSlots
  | .error _ => none

/-- Of slot `s` of the named function: its declared size, whether its
accesses are all of one size equal to it, and its loads' kinds. -/
def facts (src fname : String) (s : SlotId) : Option (Nat × Bool × List LoadKind) :=
  match middleOf src with
  | .ok g => (g.funcs.find? (·.name.name == fname)).bind fun f =>
      (f.slotDecl s).map fun d =>
        (d.size, ((accesses f s).map fun as => as.all fun a => a.1.bytes == d.size).getD false, kinds f s)
  | .error _ => none

/-- The program parses and the lowering rejects it, with a rejection of
identifier `id` whose message contains `what`. -/
def rejectedWith (src id what : String) : Bool :=
  match Lc.LowerTests.parse src with
  | .error _ => false
  | .ok p => match VerifiedCC.Compile.lower p with
    | .error (.rejected rs) => rs.any fun r => r.id == id && (r.message.splitOn what).length > 1
    | _ => false

/-! ### Promotable -/

def inc := "int inc(void) { int x = 1; x += 2; return x; }"
def ptrLocal := "int ptrLocal(int *q) { int *p = q; return *p; }"
def loop := "int loop(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }"
def boolLocal := "int boolLocal(int c) { _Bool t = c; return t; }"
def charLocal := "int charLocal(void) { char c = 'a'; c++; return c; }"
def bothArms := "int bothArms(int c) { int x; if (c) x = 1; else x = 2; return x; }"
def inner := "int inner(int n) { int s = 0; for (int i = 0; i < n; i++) { int t; t = i; s += t; } return s; }"
def enumLocal := "enum E { A, B }; int enumLocal(int c) { enum E v = c ? A : B; return v; }"
def enumQ := "enum __attribute__((packed)) Q { QA = 256 }; int enumQ(void) { enum Q v = QA; return v; }"
def keepCall := "void g(void); int keepCall(void) { int x = 1; g(); return x; }"

#guard promo inc "inc" == some [0]
#guard promo ptrLocal "ptrLocal" == some [1]
#guard promo loop "loop" == some [1, 2]
#guard promo boolLocal "boolLocal" == some [1]
#guard promo charLocal "charLocal" == some [0]
#guard promo bothArms "bothArms" == some [1]
#guard promo inner "inner" == some [1, 2, 3]
#guard promo enumLocal "enumLocal" == some [1]
/- The widths: `_Bool`'s slot is of one byte, accessed at one byte, its
load a `plain` one;
`char`'s at one byte, its loads `char` loads; the enumeration's at four. -/
#guard facts boolLocal "boolLocal" 1 == some (1, true, [.plain])
#guard match middleOf boolLocal with
  | .ok g => g.funcs.any fun f => f.name.name == "boolLocal" &&
      (accesses f 1).any fun as => !as.isEmpty && as.all fun a => a.1 == .int .b8 false
  | .error _ => false
#guard facts charLocal "charLocal" 0 == some (1, true, [.char, .char])
#guard match middleOf charLocal with
  | .ok g => g.funcs.any fun f => f.name.name == "charLocal" &&
      (accesses f 0).any fun as => !as.isEmpty && as.all fun a => a.1 == .int .b8 true
  | .error _ => false
#guard (facts enumLocal "enumLocal" 1).map (·.1) == some 4
#guard promo enumQ "enumQ" == some [0]
#guard promo keepCall "keepCall" == some [0]
/- `enumQ`'s slot is of two bytes. -/
#guard match middleOf enumQ with
  | .ok g => g.funcs.any fun f => f.name.name == "enumQ" && f.slots.map (·.size) == [2]
  | .error _ => false

/-! ### Refused -/

def addrCall := "void use(int *); int addrCall(void) { int x = 1; use(&x); return x; }"
def addrStored := "int *gp; int addrStored(void) { int x = 1; gp = &x; return x; }"
def dblLocal := "double dblLocal(double y) { double x = y; return x; }"
def structLocal := "struct S { int a; }; int structLocal(void) { struct S x; x.a = 1; return x.a; }"
def constLocal := "int constLocal(void) { const int x = 3; return x; }"
def charRead := "int charRead(void) { int x = 1; unsigned char c = *(unsigned char *)&x; return c; }"
def memcpyInto :=
  "void *memcpy(void *, const void *, unsigned long); int memcpyInto(int y) { int x = 0; memcpy(&x, &y, 4); return x; }"
def ignoreParam := "int ignoreParam(int p) { return 1; }"
def builtinCopy := "int builtinCopy(void) { int y = 1; int x = 2; __builtin_memcpy(&x, &y, sizeof x); return x + y; }"
def readFirst := "int readFirst(int c) { int x; if (c) x = 1; return x; }"
def innerU := "int innerU(int n) { int s = 0; for (int i = 0; i < n; i++) { int t; if (i) t = i; s += t; } return s; }"

#guard promo addrCall "addrCall" == some []
#guard promo addrStored "addrStored" == some []
#guard promo dblLocal "dblLocal" == some []
#guard promo structLocal "structLocal" == some []
#guard promo constLocal "constLocal" == some []
/- `x` (slot 0) is read through a character pointer; `c` (slot 1) is
promotable. -/
#guard promo charRead "charRead" == some [1]
/- `x` (slot 1) is initialised, then its address is an ordinary call's
argument. -/
#guard match middleOf memcpyInto with
  | .ok g => g.funcs.any fun f => f.blocks.any fun lb => lb.2.body.any fun
    | .op (.call _ _ _ args) => args.any fun a => slotCount 1 a.2 == 1
    | _ => false
  | .error _ => false
#guard promo memcpyInto "memcpyInto" == some []
/- `p` has a slot, and nothing but the parameter exclusion refuses it. -/
#guard match middleOf ignoreParam with
  | .ok g => g.funcs.any fun f => f.name.name == "ignoreParam" && f.slots.length == 1 && f.params.length == 1
  | .error _ => false
#guard promo ignoreParam "ignoreParam" == some []
/- The IR's copy, with `&x` and `&y` its operands. -/
#guard match middleOf builtinCopy with
  | .ok g => g.funcs.any fun f => f.blocks.any fun lb => lb.2.body.any fun
    | .op (.copy (.slot _) (.slot _) _ _) => true
    | _ => false
  | .error _ => false
#guard promo builtinCopy "builtinCopy" == some []
#guard promo readFirst "readFirst" == some []
/- With `_Alignas(4)` (not `register`-like in C17, 6.7.5p2), the read
before any store on the `c == 0` path is defined in C; it lowers, and
the slot is still refused. -/
def readFirstAl := "int readFirstAl(int c) { _Alignas(4) int x; if (c) x = 1; return x; }"
#guard match middleOf readFirstAl with
  | .ok _ => true
  | .error _ => false
#guard promo readFirstAl "readFirstAl" == some []
/- `s` and `i` are promotable; `t` is not. -/
#guard promo innerU "innerU" == some [1, 2]
/- An automatic volatile object and a volatile parameter (in the slice
since the third volatile flip): they lower, and their slots are refused
(the declared type is volatile, as `volF`'s). -/
def volL := "int volL(void) { volatile int x = 1; return x; }"
def volP := "int volP(volatile int p) { return p; }"
/- Each has its volatile slot, so `some []` is a refusal, not an empty
function. -/
#guard [volL, volP].all fun src => match middleOf src with
  | .ok g => g.funcs.any fun f => f.slots.any fun d => VerifiedCC.C.hasVolatile d.type
  | .error _ => false
#guard promo volL "volL" == some []
#guard promo volP "volP" == some []

/-! ### Refused before the middle end -/

#guard rejectedWith "int atomL(void) { _Atomic int x; x = 2; return x; }" "slice.type" "'x' in 'atomL' has type '_Atomic int'"
#guard rejectedWith "int vlaL(int n) { int a[n]; a[0] = 1; return a[0]; }" "slice.vla" "'a' in 'vlaL' has the variably modified type"
#guard rejectedWith "enum __attribute__((packed)) P { PA, PB }; int enumP(int c) { enum P v = c ? PA : PB; return v; }"
  "slice.type" "'v' in 'enumP' has type 'enum P'"
/-- `asm` with the address of a local as an operand: refused by the
lowering, so no `Cfg` code has an `asm` operand (the obligation on
`instrCount` if it ever has). -/
def asmAddr := "int asmAddr(void) { int x = 1; __asm__ volatile (\"\" : : \"r\"(&x)); return x; }"
#guard rejectedWith asmAddr "slice.asm" "asm statements"
#guard rejectedWith "long f128(void) { __int128 x = 1; return (long)x; }" "slice.type" "__int128"

/-! ### Hand-built functions -/

def qt (ty : LeanCFrontend.Ast.CType) (q : LeanCFrontend.Ast.Quals := {}) : LeanCFrontend.Ast.QualType := .mk ty q none
def intTy : LeanCFrontend.Ast.CType := .int .int

def xi : Temp .cint := ⟨0⟩
def yi : Temp .cint := ⟨1⟩
def pp : Temp .ptr := ⟨2⟩
def xp : Temp .ptr := ⟨3⟩
def one : Expr .cint := .const (s := true) (w := .b32) (BitVec.ofNat 32 1)
def ret1 : Term := .ret (some ⟨.cint, one⟩) []

/-- A function with result type `ret` (`int` by default), of slots `ds`
and the blocks `bl`. -/
def fn (ds : List SlotDecl) (bl : List (IR.Label × Block)) (dyns : List DynDecl := []) (ret : Sty := .cint) : Func :=
  { name := ⟨"h", false⟩, sig := { params := [], ret := some ret }, slots := ds, params := [], dyns,
    entry := 0, blocks := bl }

/-- A function of the one slot `0`, declared `d`, and one block: `pp`
set to null, then the body `body`, then `1` returned. -/
def oneBlock (d : SlotDecl) (body : List Inst) (dyns : List DynDecl := []) : Func :=
  fn [d] [(0, { params := [], body := .op (.set pp .null) :: body, term := ret1 })] dyns

def plainStore : IR.Instr := .store (.slot 0) one 4
def plainLoad : IR.Instr := .load xi (.slot 0) 4 .char
def decl (ty : LeanCFrontend.Ast.QualType) (size : Nat := 4) : SlotDecl := { id := 0, size, align := size, type := ty }

/-- `alloc`, the store `st`, the load `ld`, then the instructions
`more`, of the slot `0` declared `d`. -/
def oneSlot (d : SlotDecl) (st : IR.Instr := plainStore) (ld : IR.Instr := plainLoad) (more : List IR.Instr := [])
    (dyns : List DynDecl := []) : Func :=
  oneBlock d ([.alloc [0], .op st, .op ld] ++ more.map .op) dyns

/- The baseline: an `int` slot stored and loaded is promotable, and so is
a `free` of its live instance. -/
#guard promotable (oneSlot (decl (qt intTy))) 0
#guard promotable (oneBlock (decl (qt intTy)) [.alloc [0], .op plainStore, .op plainLoad, .free [0]]) 0

/-! #### The declared type -/

def volF := oneSlot (decl (qt intTy { volatile := true }))
def constF := oneSlot (decl (qt intTy { const := true }))
def atomF (atomicStore : Bool) : Func :=
  oneSlot (decl (qt (.atomic intTy 4 4))) (if atomicStore then .astore (.slot 0) one 4 .seqCst else plainStore)
/- `double` and a structure, of 8 and 4 bytes, accessed at integer types
of those sizes: only the declared type refuses them. -/
def i64 : Sty := .int .b64 true
def x64 : Temp i64 := ⟨4⟩
def dblF := oneSlot (decl (qt (.float .double)) 8) (.store (.slot 0) (.const (w := .b64) (s := true) (BitVec.ofNat 64 1)) 8)
  (.load x64 (.slot 0) 8 .char)
def structF := oneSlot (decl (qt (.composite 0)))
#guard !promotable volF 0
#guard !promotable constF 0
#guard !promotable (atomF false) 0
#guard !promotable (atomF true) 0
#guard !promotable dblF 0
#guard !promotable structF 0
/- The same accesses of an `long` slot are accepted. -/
#guard promotable (oneSlot (decl (qt (.int .long)) 8) (.store (.slot 0) (.const (w := .b64) (s := true) (BitVec.ofNat 64 1)) 8)
  (.load x64 (.slot 0) 8 .char)) 0

/-! #### The accesses -/

/- The slot's address as an atomic update's or atomic store's destination
(#1554). -/
def armwF : Func := oneSlot (decl (qt intTy)) (more := [.armw .add yi (.slot 0) one 4 .seqCst .plain])
def atomStoreIntF : Func := oneSlot (decl (qt intTy)) (more := [.astore (.slot 0) one 4 .seqCst])
#guard !promotable armwF 0
#guard !promotable atomStoreIntF 0
/- A dynamic slot. The same identifier is declared static and dynamic
(which `FuncOk.disjoint` forbids) on purpose, so that `slotDecl`
succeeds and the explicit `dynIds` check is what refuses it. -/
def dynF : Func := oneSlot (decl (qt intTy)) (dyns := [{ id := 0 }])
#guard !promotable dynF 0
/- Accesses of one type, not the slot's size: a one-byte store and load
of a four-byte slot. -/
def b8 (n : Nat) : Expr (.int .b8 false) := .const (BitVec.ofNat 8 n)
def xb : Temp (.int .b8 false) := ⟨5⟩
def sizeF : Func := oneSlot (decl (qt intTy)) (.store (.slot 0) (b8 1) 1) (.load xb (.slot 0) 1 .char)
#guard !promotable sizeF 0
/- A 16-byte slot (`__int128`'s size; the IR has no 16-byte integer)
accessed at 8. -/
def wideF : Func := oneSlot (decl (qt (.int .long)) 16) (.store (.slot 0) (.const (w := .b64) (s := true) (BitVec.ofNat 64 1)) 8)
  (.load x64 (.slot 0) 8 .char)
#guard !promotable wideF 0
/- Floating accesses of the slot's size. -/
def xf : Temp (.flt .f32) := ⟨6⟩
def fltF : Func :=
  oneSlot (decl (qt intTy)) (.store (.slot 0) (.fconst (f := .f32) 0) 4) (.load xf (.slot 0) 4 .plain)
#guard !promotable fltF 0
/- The accesses' alignment: `0` and `3` are refused, `2` (a proper
divisor of the slot's `4`) is accepted. -/
def alF (al : Nat) : Func := oneSlot (decl (qt intTy)) (.store (.slot 0) one al) (.load xi (.slot 0) al .char)
#guard !promotable (alF 0) 0
/- Positivity alone: a synthetic slot of declared alignment `0` (so that
`0 % 0 = 0` divides), accessed at alignment `0`. -/
#guard !promotable (oneSlot { decl (qt intTy) with align := 0 } (.store (.slot 0) one 0) (.load xi (.slot 0) 0 .char)) 0
#guard !promotable (alF 3) 0
#guard promotable (alF 2) 0
/- Accesses of one width and two signednesses. -/
def xu : Temp (.int .b32 false) := ⟨7⟩
def signF : Func := oneSlot (decl (qt intTy)) (ld := .load xu (.slot 0) 4 .char)
/- The same, the store and the load in two blocks: only agreement across
blocks refuses it; with the same load in both, accepted. -/
def acrossF (ld : IR.Instr) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0], .op plainStore], term := .jump { target := 1, args := [] } }),
     (1, { params := [], body := [.op ld], term := ret1 })]
#guard !promotable (acrossF (.load xu (.slot 0) 4 .char)) 0
#guard promotable (acrossF plainLoad) 0
#guard !promotable signF 0
/- `fnPtr` and `entry` loads of a pointer slot, and the accepted `plain`
and `char` ones. -/
def ptrSlot (k : LoadKind) : Func :=
  oneSlot (decl (qt (.pointer (qt intTy))) 8) (.store (.slot 0) (.temp pp) 8) (.load xp (.slot 0) 8 k)
def fnPtrF := ptrSlot .fnPtr
def entryF := ptrSlot .entry
#guard !promotable fnPtrF 0
#guard !promotable entryF 0
#guard promotable (ptrSlot .plain) 0
/- Pointer accesses of a four-byte slot (aligned to 8, so only the size
refuses them). -/
#guard !promotable (oneSlot { decl (qt (.pointer (qt intTy))) 4 with align := 8 } (.store (.slot 0) (.temp pp) 8)
  (.load xp (.slot 0) 8 .char)) 0
#guard promotable (ptrSlot .char) 0
/- Loads of two kinds, `plain` and `char`. -/
def kindF : Func := oneSlot (decl (qt intTy)) (more := [.load yi (.slot 0) 4 .plain])
/- Two loads of different kinds in two blocks, and of the same kind. -/
def kindAcrossF (k : LoadKind) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0], .op plainStore, .op plainLoad], term := .jump { target := 1, args := [] } }),
     (1, { params := [], body := [.op (.load yi (.slot 0) 4 k)], term := ret1 })]
#guard !promotable (kindAcrossF .plain) 0
#guard promotable (kindAcrossF .char) 0
#guard !promotable kindF 0
#guard promotable (oneSlot (decl (qt intTy)) (more := [.load yi (.slot 0) 4 .char])) 0
/- `x := &s`, and a stored value that is `&s` itself. -/
def setAddrF : Func := oneSlot (decl (qt intTy)) (more := [.set xp (.slot 0)])
#guard !promotable setAddrF 0
def storeSelfF : Func :=
  oneSlot (decl (qt (.pointer (qt intTy))) 8) (.store (.slot 0) (.slot 0) 8) (.load xp (.slot 0) 8 .char)
#guard !promotable storeSelfF 0
def initSelfF : Func :=
  oneSlot (decl (qt (.pointer (qt intTy))) 8) (.init (.slot 0) (.slot 0) 8) (.load xp (.slot 0) 8 .char)
#guard !promotable initSelfF 0
#guard promotable (oneSlot (decl (qt (.pointer (qt intTy))) 8) (.init (.slot 0) (.temp pp) 8) (.load xp (.slot 0) 8 .char)) 0

/- `&s` in each other operand of an instruction, after an accepted store
and load: each is refused. -/
def zOff : Expr .offset := .const 0
def zSize : Expr .size := .const 4
def xo : Temp .offset := ⟨8⟩
def xs : Temp .size := ⟨9⟩
def gSig : Sig := { params := [.ptr, .ptr], ret := none }
def opnds : List IR.Instr :=
  let s : Expr .ptr := .slot 0
  [.init (.temp pp) s 8, .store (.temp pp) s 8,
   .ptrAdd xp s zOff 1 none, .ptrCmp yi .eq s .null, .ptrCmp yi .eq .null s,
   .ptrDiff xo s .null 1, .ptrDiff xo .null s 1, .ptrToInt xs s, .ptrTruth yi s,
   .copy s (.temp pp) 4 [], .copy (.temp pp) s 4 [], .vaCopy s (.temp pp), .vaCopy (.temp pp) s,
   .call none (.direct ⟨"g", false⟩) gSig [⟨.ptr, .temp pp⟩, ⟨.ptr, s⟩],
   .vload yi s 4 .plain, .vstore s one 4, .vstore (.temp pp) s 8,
   .ptrAddDyn xp s zOff false zSize, .ptrDiffDyn xo s .null zSize, .ptrDiffDyn xo .null s zSize,
   .aload yi s 4 .seqCst .plain, .astore (.temp pp) s 8 .seqCst, .armw .xchg xp (.temp pp) s 8 .seqCst .plain,
   .vaStart s, .vaEnd s, .vaArg yi s false]
def opndF (i : IR.Instr) : Func := oneSlot (decl (qt intTy)) (more := [i])
#guard opnds.length == 26
#guard opnds.all fun i => !promotable (opndF i) 0

/- `&s` as an indirect callee. -/
def calleeF : Func := oneSlot (decl (qt intTy)) (more := [.call none (.indirect (.slot 0)) { params := [], ret := none } []])
#guard !promotable calleeF 0
#guard promotable (oneSlot (decl (qt intTy)) (more := [.call none (.indirect (.temp pp)) { params := [], ret := none } []])) 0

/- `&s` in a terminator: a jump's argument, either branch edge's (the
second of two), a returned value. Block `1` has two pointer
parameters. -/
def toOne (a : Expr .ptr) : Edge := { target := 1, args := [⟨.ptr, .temp pp⟩, ⟨.ptr, a⟩] }
def two (t : Term) (ret : Sty := .cint) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.op (.set pp .null), .alloc [0], .op plainStore, .op plainLoad], term := t }),
     (1, { params := [⟨.ptr, xp⟩, ⟨.ptr, ⟨10⟩⟩], body := [], term := ret1 })] (ret := ret)
def jumpF := two (.jump (toOne (.slot 0)))
def branchF (onTrue : Bool) : Func :=
  let e := toOne (.slot 0)
  let e' := toOne (.temp pp)
  two (if onTrue then .branch (.temp xi) e e' else .branch (.temp xi) e' e)
def retF : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0], .op plainStore, .op plainLoad], term := .ret (some ⟨.ptr, .slot 0⟩) [] })]
    (ret := .ptr)
#guard promotable (two (.jump (toOne (.temp pp)))) 0
#guard !promotable jumpF 0
#guard !promotable (branchF true) 0
#guard !promotable (branchF false) 0
#guard !promotable retF 0

/-! #### Lifetime and initialisation -/

def noAllocF := oneBlock (decl (qt intTy)) [.op plainStore, .op plainLoad]
def freeLoadF := oneBlock (decl (qt intTy)) [.alloc [0], .op plainStore, .free [0], .op plainLoad]
def freeFreeF := oneBlock (decl (qt intTy)) [.alloc [0], .op plainStore, .free [0], .free [0]]
def reallocF := oneBlock (decl (qt intTy)) [.alloc [0], .op plainStore, .free [0], .alloc [0], .op plainLoad]
def loadFirstF := oneBlock (decl (qt intTy)) [.alloc [0], .op plainLoad, .op plainStore]
#guard !promotable noAllocF 0
#guard !promotable freeLoadF 0
#guard !promotable freeFreeF 0
#guard !promotable reallocF 0
#guard !promotable loadFirstF 0
/- A write with no live instance (`Step.opUB` in the source), before the
`alloc` or after a `free`, then a valid store and load: refused for the
write alone. -/
def plainInit : IR.Instr := .init (.slot 0) one 4
def writeDeadF (w : IR.Instr) (afterFree : Bool) : Func :=
  oneBlock (decl (qt intTy))
    ((if afterFree then [.alloc [0], .op plainStore, .free [0], .op w] else [.op w]) ++
      [.alloc [0], .op plainStore, .op plainLoad])
#guard !promotable (writeDeadF plainStore false) 0
#guard !promotable (writeDeadF plainStore true) 0
#guard !promotable (writeDeadF plainInit false) 0
#guard !promotable (writeDeadF plainInit true) 0
/- A `free` of a live instance never written: accepted (liveness alone,
and no accesses). -/
#guard promotable (oneBlock (decl (qt intTy)) [.alloc [0], .free [0]]) 0
/- A second `alloc` stored into again is accepted. -/
#guard promotable (oneBlock (decl (qt intTy))
  [.alloc [0], .op plainStore, .free [0], .alloc [0], .op plainStore, .op plainLoad]) 0
/- Across blocks: a store on one branch arm only, then a load at the join
(refused), and on both arms (accepted). -/
def arms (both : Bool) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0]], term := .branch one { target := 1, args := [] } { target := 2, args := [] } }),
     (1, { params := [], body := [.op plainStore], term := .jump { target := 3, args := [] } }),
     (2, { params := [], body := if both then [.op plainStore] else [], term := .jump { target := 3, args := [] } }),
     (3, { params := [], body := [.op plainLoad], term := ret1 })]
#guard !promotable (arms false) 0
#guard promotable (arms true) 0
/- A `free` at a join only one of whose syntactic predecessors allocated
(refused: the analysis takes every edge, whatever the branch condition,
here a constant), and both (accepted). -/
def joinFreeF (both : Bool) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [], term := .branch one { target := 1, args := [] } { target := 2, args := [] } }),
     (1, { params := [], body := [.alloc [0], .op plainStore], term := .jump { target := 3, args := [] } }),
     (2, { params := [], body := if both then [.alloc [0], .op plainStore] else [], term := .jump { target := 3, args := [] } }),
     (3, { params := [], body := [.free [0]], term := ret1 })]
#guard !promotable (joinFreeF false) 0
#guard promotable (joinFreeF true) 0
/- A loop back to a block that loads before the iteration's store, the
store following the load (refused), and the same operations with the
store first (accepted). -/
def loopF (storeFirst : Bool) : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0], .op plainStore], term := .jump { target := 1, args := [] } }),
     (1, { params := [], body := if storeFirst then [.op plainStore, .op plainLoad, .free [0], .alloc [0]]
                                else [.op plainLoad, .op plainStore, .free [0], .alloc [0]],
           term := .branch one { target := 1, args := [] } { target := 2, args := [] } }),
     (2, { params := [], body := [], term := ret1 })]
#guard !promotable (loopF false) 0
#guard promotable (loopF true) 0
/- A `free` in a loop with no `alloc` (refused: the second iteration
frees no live instance; the solver's states fall to a fixed point, a
failed body giving `bot`). -/
def loopFreeF : Func :=
  fn [decl (qt intTy)]
    [(0, { params := [], body := [.alloc [0], .op plainStore], term := .jump { target := 1, args := [] } }),
     (1, { params := [], body := [.free [0]], term := .branch one { target := 1, args := [] } { target := 2, args := [] } }),
     (2, { params := [], body := [], term := ret1 })]
#guard !promotable loopFreeF 0

/-! #### Enumeration slots -/

/- An enumeration slot of a declared size `n` (aligned to `n`), stored
and loaded at one byte or at four, at alignment 1 (so only the size
refuses): promotable only where the accesses are of its size.
No enumeration table is populated: the fixture supplies the size alone
(the C packed enumeration `enumP` is refused by the slice). -/
def enumF (n : Nat) (byte : Bool) : Func :=
  if byte then oneSlot (decl (qt (.enum 0)) n) (.store (.slot 0) (b8 1) 1) (.load xb (.slot 0) 1 .char)
  else oneSlot (decl (qt (.enum 0)) n) (.store (.slot 0) one 1) (.load xi (.slot 0) 1 .char)
#guard promotable (enumF 1 true) 0
#guard !promotable (enumF 1 false) 0
#guard promotable (enumF 4 false) 0
#guard !promotable (enumF 4 true) 0
#guard !promotable (enumF 8 false) 0

end VerifiedCC.Compile.Opt.PromoteTests
