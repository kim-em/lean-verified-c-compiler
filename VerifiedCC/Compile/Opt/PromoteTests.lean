/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Promote
import VerifiedCC.Compile.SsaTests

/-!
# Tests of slot promotion's checker (`Compile/Opt/Promote.lean`, M3-b)

C programs through the middle end (`SsaTests.middleOf`). A parameter is
copied to a slot of its own, which is refused as a parameter's.

* promotable: `int x = 1; x += 2; return x;` (`inc`), a pointer local
  (`ptrLocal`), a loop's counter and sum (`loop`), a `_Bool` local
  (`boolLocal`, the size check at one byte), a `char` local (`charLocal`),
  and a local read before any store on one path (`readFirst`: M3-c must
  give the temporary the slot's initial, indeterminate contents, as the
  memory semantics reads them, `Proof/Opt/PromoteCheck.lean`);
* refused: `&x` passed to a call (`addrCall`) or stored (`addrStored`),
  a `double` local (`dblLocal`), a structure (`structLocal`), a `const`
  local (`constLocal`), a parameter (each function's parameter copy), a local read
  through a character pointer (`charRead`, whose `char` local is
  promotable) and a local copied into by `memcpy` (`memcpyInto`).

The slice refuses volatile and `_Atomic` objects, variable length arrays,
enumerations and `asm` statements before the middle end, so those
exclusions are tested on hand-built functions, and the lowering's
refusals are checked too:

* refused: a volatile local (`volF`), an `_Atomic` local with no atomic
  access (`atomF false`) and one with an atomic store (`atomF true`),
  the slot's address as an atomic assignment's destination (`armwF`,
  `atomStoreIntF`; #1554), a dynamic slot (`dynF`), an access at another
  size than the slot's (`sizeF`), a `fnPtr` load (`fnPtrF`), `x := &s`
  (`setAddrF`) and a store of `&s` into `s` (`storeSelfF`);
* enumerations of an underlying type other than `int`, which the slice
  refuses in C (`enumP`): a one-byte enumeration slot is promotable when
  accessed at one byte and refused at four, a four-byte one the other
  way round (`enumF`); an `int`-sized enumeration in C is promotable
  (`enumLocal`).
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

/-- The lowering refuses the program, with a message naming `what`. -/
def refusedFor (src what : String) : Bool :=
  match middleOf src with
  | .ok _ => false
  | .error e => (e.splitOn what).length > 1

/-! ### Promotable -/

def inc := "int inc(void) { int x = 1; x += 2; return x; }"
def ptrLocal := "int ptrLocal(int *q) { int *p = q; return *p; }"
def loop := "int loop(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }"
def boolLocal := "int boolLocal(int c) { _Bool t = c; return t; }"
def charLocal := "int charLocal(void) { char c = 'a'; c++; return c; }"
def readFirst := "int readFirst(int c) { int x; if (c) x = 1; return x; }"
def enumLocal := "enum E { A, B }; int enumLocal(int c) { enum E v = c ? A : B; return v; }"

#guard promo inc "inc" == some [0]
#guard promo ptrLocal "ptrLocal" == some [1]
#guard promo loop "loop" == some [1, 2]
#guard promo boolLocal "boolLocal" == some [1]
#guard promo charLocal "charLocal" == some [0]
#guard promo readFirst "readFirst" == some [1]
#guard promo enumLocal "enumLocal" == some [1]

/-! ### Refused -/

def addrCall := "void use(int *); int addrCall(void) { int x = 1; use(&x); return x; }"
def addrStored := "int *gp; int addrStored(void) { int x = 1; gp = &x; return x; }"
def dblLocal := "double dblLocal(double y) { double x = y; return x; }"
def structLocal := "struct S { int a; }; int structLocal(void) { struct S x; x.a = 1; return x.a; }"
def constLocal := "int constLocal(void) { const int x = 3; return x; }"
def charRead := "int charRead(void) { int x = 1; unsigned char c = *(unsigned char *)&x; return c; }"
def memcpyInto :=
  "void *memcpy(void *, const void *, unsigned long); int memcpyInto(int y) { int x; memcpy(&x, &y, 4); return x; }"

#guard promo addrCall "addrCall" == some []
#guard promo addrStored "addrStored" == some []
#guard promo dblLocal "dblLocal" == some []
#guard promo structLocal "structLocal" == some []
#guard promo constLocal "constLocal" == some []
/- `x` (slot 0) is read through a character pointer; `c` (slot 1) is
promotable. -/
#guard promo charRead "charRead" == some [1]
#guard promo memcpyInto "memcpyInto" == some []

/-! ### Refused before the middle end -/

#guard refusedFor "int volL(void) { volatile int x = 1; return x; }" "slice.volatile"
#guard refusedFor "int atomL(void) { _Atomic int x; x = 2; return x; }" "_Atomic int"
#guard refusedFor "int vlaL(int n) { int a[n]; a[0] = 1; return a[0]; }" "slice.vla"
#guard refusedFor "enum __attribute__((packed)) P { PA, PB }; int enumP(int c) { enum P v = c ? PA : PB; return v; }" "enum P"
/-- `asm` with the address of a local as an operand: refused by the
lowering, so no `Cfg` code has an `asm` operand (the obligation on
`instrCount` if it ever has). -/
def asmAddr := "int asmAddr(void) { int x = 1; __asm__ volatile (\"\" : : \"r\"(&x)); return x; }"
#guard refusedFor asmAddr "slice.asm"

/-! ### Hand-built functions -/

def qt (ty : LeanCFrontend.Ast.CType) (q : LeanCFrontend.Ast.Quals := {}) : LeanCFrontend.Ast.QualType := .mk ty q none
def intTy : LeanCFrontend.Ast.CType := .int .int

def xi : Temp .cint := ⟨0⟩
def one : Expr .cint := .const (s := true) (w := .b32) (BitVec.ofNat 32 1)

/-- A function with one slot `0` of declaration `d`, which stores `1`
with the instruction `st` and loads it back. -/
def oneSlot (d : SlotDecl) (st : IR.Instr) (ld : IR.Instr := .load xi (.slot 0) 4 .char) (dyns : List DynDecl := []) : Func :=
  { name := ⟨"h", false⟩, sig := { params := [], ret := some .cint }, slots := [d], params := [], dyns,
    entry := 0,
    blocks := [(0, { params := [], body := [.alloc [0], .op st, .op ld], term := .ret (some ⟨.cint, .temp xi⟩) [] })] }

def plainStore : IR.Instr := .store (.slot 0) one 4
def decl (ty : LeanCFrontend.Ast.QualType) (size : Nat := 4) : SlotDecl := { id := 0, size, align := size, type := ty }

/- The baseline: an `int` slot stored and loaded is promotable. -/
#guard promotable (oneSlot (decl (qt intTy)) plainStore) 0
/- Volatile and `_Atomic` declared types are refused, whatever the
accesses; an atomic store, or the slot as an atomic update's
destination, is a mention of another kind. -/
def volF := oneSlot (decl (qt intTy { volatile := true })) plainStore
def atomF (atomicStore : Bool) : Func :=
  oneSlot (decl (qt (.atomic intTy 4 4)))
    (if atomicStore then .astore (.slot 0) one 4 .seqCst else plainStore)
def armwF : Func := oneSlot (decl (qt intTy)) (.armw .add xi (.slot 0) one 4 .seqCst false)
def atomStoreIntF : Func := oneSlot (decl (qt intTy)) (.astore (.slot 0) one 4 .seqCst)
#guard !promotable volF 0
#guard !promotable (atomF false) 0
#guard !promotable (atomF true) 0
#guard !promotable armwF 0
#guard !promotable atomStoreIntF 0
/- A dynamic slot. -/
def dynF : Func := oneSlot (decl (qt intTy)) plainStore (dyns := [{ id := 0 }])
#guard !promotable dynF 0
/- An access at another size than the slot's: a one-byte store into a
four-byte slot. -/
def sizeF : Func :=
  oneSlot (decl (qt intTy)) (.store (.slot 0) (.const (w := .b8) (s := false) (BitVec.ofNat 8 1)) 1)
#guard !promotable sizeF 0
/- An enumeration slot of size `n` (an underlying type other than `int`,
which the slice refuses in C, `enumP` above), stored and loaded at one
byte or at four: promotable only where the accesses are of its size. -/
def b8 (n : Nat) : Expr (.int .b8 false) := .const (BitVec.ofNat 8 n)
def xb : Temp (.int .b8 false) := ⟨0⟩
def enumF (n : Nat) (byte : Bool) : Func :=
  if byte then
    oneSlot (decl (qt (.enum 0)) n) (.store (.slot 0) (b8 1) 1) (ld := .load xb (.slot 0) 1 .char)
  else oneSlot (decl (qt (.enum 0)) n) plainStore
#guard promotable (enumF 1 true) 0
#guard !promotable (enumF 1 false) 0
#guard promotable (enumF 4 false) 0
#guard !promotable (enumF 4 true) 0
#guard !promotable (enumF 8 false) 0
/- A function-pointer load. -/
def fnPtrF : Func := oneSlot (decl (qt intTy)) plainStore (ld := .load xi (.slot 0) 4 .fnPtr)
#guard !promotable fnPtrF 0
/- `x := &s`, and a stored value that is `&s` itself. -/
def setAddrF : Func := oneSlot (decl (qt intTy)) plainStore (ld := .set (t := .ptr) ⟨1⟩ (.slot 0))
#guard !promotable setAddrF 0
def storeSelfF : Func := oneSlot (decl (qt (.pointer (qt intTy))) 8) (.store (.slot 0) (.slot 0) 8)
  (ld := .load (t := .ptr) ⟨1⟩ (.slot 0) 8 .char)
#guard !promotable storeSelfF 0

end VerifiedCC.Compile.Opt.PromoteTests
