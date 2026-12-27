/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import TrackerTheorems.Logic.Frame
import LeanCFrontend.Frontend

/-! Tests of `VerifiedCCLogic`'s lvalues other than variables (`locVal`,
`VerifiedCCLogic/Lvalue.lean`): a member read through a pointer, `&` of
a member, and a pointer conversion, each checked against the frontend's
AST and evaluated against `C.Step` with `exec_ret`; and checks that the
side conditions of `memberPtr` and `castPtr` bite. -/

namespace VerifiedCC.LvalueTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def parse' (file src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect file src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def src : String :=
  "struct s { int a; long b; }; long f(struct s *p) { return p->b; } long g(struct s *p) { return *&p->b; } " ++
  "unsigned char h(unsigned *w) { return *(unsigned char *)w; }"

def parsed : Option Ast.Program := match parse' "s.c" src with
  | .ok p => some p
  | .error _ => none

def bodyOf (name : String) : Option Stmt :=
  parsed.bind fun p => ((p.functions.toList.find? (·.name == name)).bind (·.body)).map (·.body)

def ps (c : Nat) : SrcPos := { file := "s.c", line := 1, col := c, offset := c - 1 }
def tInt : QualType := .mk (.int .int) {} none
def tLong : QualType := .mk (.int .long) {} none
def tUInt : QualType := .mk (.int .uint) {} none
def tUChar : QualType := .mk (.int .uchar) {} none
def tS : QualType := .mk (.composite 1) {} none
def tPS : QualType := .mk (.pointer tS) {} none
def tPLong : QualType := .mk (.pointer tLong) {} none
def tPUInt : QualType := .mk (.pointer tUInt) {} none
def tPUChar : QualType := .mk (.pointer tUChar) {} none

/-- `p`, read. -/
def rdPtr (x : String) (t : QualType) (c : Nat) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue (ps c)) false false []) t .rvalue (ps c)
/-- `p->b`, the lvalue: the frontend's `(*p).b`. -/
def pb (c : Nat) : Expr := .mk (.member (.mk (.deref (rdPtr "p" tPS c) false) tS .lvalue (ps (c + 1))) 1 1) tLong .lvalue (ps (c + 1))
/-- `return p->b;` -/
def fE : Expr := .mk (.conv .lvalue (pb 59) false false []) tLong .rvalue (ps 60)
/-- `&p->b` and `*&p->b`. -/
def gAddr : Expr := .mk (.addrOf (pb 98)) tPLong .rvalue (ps 97)
def gE : Expr := .mk (.conv .lvalue (.mk (.deref gAddr false) tLong .lvalue (ps 96)) false false []) tLong .rvalue (ps 96)
/-- `(unsigned char *)w` and `*(unsigned char *)w`. -/
def hCast : Expr := .mk (.conv .pointerToPointer (rdPtr "w" tPUInt 162) true false []) tPUChar .rvalue (ps 162)
def hE : Expr := .mk (.conv .lvalue (.mk (.deref hCast false) tUChar .lvalue (ps 144)) false false []) tUChar .rvalue (ps 144)

/-! The frontend's ASTs and layout. (Positions from its output.) -/

def retOf (e : Expr) : Option Stmt := some (.block #[] #[.ret (some e)])

/-- The composite table entry of `struct s`: `b` at offset 8 of 16. -/
def compS? : Option Composite := parsed.bind (·.composites[1]?)

#guard (compS?.map fun c => (c.size, c.align, c.complete, c.members.toList.map (·.offset))) ==
  some (16, 8, true, [0, 8])

#guard bodyOf "f" == retOf fE
#guard bodyOf "g" == retOf gE
#guard bodyOf "h" == retOf hE

/-! ### The context: one unit with `struct s` at entry 1 -/

def mS : Member := { name := some "b", type := tLong, offset := 8, align := 8 }
def cS : Composite :=
  { tag := some "s", isUnion := false, members := #[{ name := some "a", type := tInt, offset := 0, align := 4 }, mS],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }
def P : Ast.Program :=
  { target := "x86_64-linux", composites := #[default, cS], enums := #[], globals := #[], functions := #[],
    strings := #[] }
def L : Linked := { target := .x86_64_linux, units := [P], profile := fun _ => Profile.base }

theorem memberOf_b : memberOf (L.comps 0) 1 1 = some mS := rfl
theorem compSize_s : compSize (L.comps 0) 1 = some 16 := rfl

section
variable {a : Act} {m : Mem} {bp b : BlockId} {blk : Block}

/-- `p`'s value. -/
theorem rdPtr_val {x : String} {t : QualType} {c : Nat} {q : Ptr} (ht : ptrTy t = true)
    (hacc : accessOf L.target (L.enums a.unit) t = some (.ptr, 8)) (hbp : a.locals x = some bp)
    (hd : declVol ⟨L, a⟩ (.local x) = false) (hp : ptrCellAt m bp 0 8 = some q) :
    ptrVal ⟨L, a⟩ m (rdPtr x t c) = some q := by
  simp [rdPtr, ptrVal, readPtr, ht, hd, refBlock, hbp, hacc, hp]

/-- The location of `p->b`: 8 bytes into the structure `p` points to. -/
theorem pb_loc {c : Nat} {off : Nat} (hu : a.unit = 0) (hbp : a.locals "p" = some bp)
    (hd : declVol ⟨L, a⟩ (.local "p") = false) (hp : ptrCellAt m bp 0 8 = some (.blk b off .whole))
    (hblk : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hin : off + 16 ≤ blk.size) :
    locVal ⟨L, a⟩ m (pb c) = some (.blk b (off + 8) .whole) := by
  have hr := rdPtr_val (c := c) (t := tPS) rfl rfl hbp hd hp
  have hmb : memberOf (L.comps a.unit) 1 1 = some mS := by rw [hu]; rfl
  have hsz : compSize (L.comps a.unit) 1 = some 16 := by rw [hu]; rfl
  rw [pb, locVal_member, locVal_deref, hr]
  exact memberPtr_blk (X := ⟨L, a⟩) (mb := mS) hmb hsz (by decide) hblk hal hobj hin

theorem volFree_pb {c : Nat} : volFree ⟨L, a⟩ (pb c) = true := by
  simp [volFree, namedObj, ptrObj, pb, rdPtr]

/-- **`return p->b;`** returns the `long` 8 bytes into `*p`, evaluated
against `C.Step` (`exec_ret`: `PE.mloc`, `PE.member`, `PE.mload`). -/
theorem f_exec {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {off : Nat} {v : Int}
    (hu : a.unit = 0) (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b off .whole)) (hblk : m.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hin : off + 16 ≤ blk.size) (hc : cellValAt m b (off + 8) 8 true 8 = some v) :
    Exec L E log (fun st => st = .ret (.int v) k a stk m) (.stmt (.ret (some fE)) k a stk m) := by
  have hv := volFree_pb (a := a) (c := 59)
  have hl := pb_loc (c := 59) hu hbp hd hp hblk hal hobj hin
  rw [pb] at hv hl
  refine exec_ret ?_ (.done rfl)
  rw [fE, pb, pureVal_memberInt (n := 8) (s := true) (al := 8) rfl hv hl rfl, hc]

/-- **`return *&p->b;`**: `&p->b` is the member's location as a pointer
(`PE.addrOf`), read through. -/
theorem g_exec {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {off : Nat} {v : Int}
    (hu : a.unit = 0) (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b off .whole)) (hblk : m.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hin : off + 16 ≤ blk.size) (hc : cellValAt m b (off + 8) 8 true 8 = some v) :
    Exec L E log (fun st => st = .ret (.int v) k a stk m) (.stmt (.ret (some gE)) k a stk m) := by
  have ha : ptrVal ⟨L, a⟩ m gAddr = some (.blk b (off + 8) .whole) := by
    rw [gAddr, ptrVal_addrOf, pb_loc hu hbp hd hp hblk hal hobj hin]
  have hv : volFree ⟨L, a⟩ (.mk (.deref gAddr false) tLong .lvalue (ps 96)) = true := by
    simp [volFree, namedObj, ptrObj, gAddr, pb, rdPtr, pendAcc, subscriptObj]
  refine exec_ret ?_ (.done rfl)
  rw [gE, pureVal_derefInt (n := 8) (s := true) (al := 8) rfl hv ha rfl, hc]

/-- **`return *(unsigned char *)w;`**: the conversion keeps the pointer
(any offset is aligned for a character type, `PE.pconv`), and the byte
there is read. -/
theorem h_exec {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {bw off : Nat} {v : Int}
    (hu : a.unit = 0) (hbw : a.locals "w" = some bw) (hd : declVol ⟨L, a⟩ (.local "w") = false)
    (hp : ptrCellAt m bw 0 8 = some (.blk b off .whole)) (hblk : m.blocks b = some blk) (hal : blk.alive = true)
    (hc : cellValAt m b off 1 false 1 = some v) :
    Exec L E log (fun st => st = .ret (.int v) k a stk m) (.stmt (.ret (some hE)) k a stk m) := by
  have hr := rdPtr_val (c := 162) (t := tPUInt) rfl rfl hbw hd hp
  have hcast : ptrVal ⟨L, a⟩ m hCast = some (.blk b off .whole) := by
    rw [hCast, ptrVal_pconv hr]
    have h1 : ptrAlign L.target (L.prog a.unit) tUChar = 1 := by rw [hu]; rfl
    exact castPtr_aligned hblk hal (by rw [h1]; exact Nat.one_dvd _) (.inl (by rw [h1]; exact Nat.one_dvd _))
  have hv : volFree ⟨L, a⟩ (.mk (.deref hCast false) tUChar .lvalue (ps 144)) = true := by
    simp [volFree, namedObj, ptrObj, hCast, rdPtr]
  refine exec_ret ?_ (.done rfl)
  rw [hE, pureVal_derefInt (n := 1) (s := false) (al := 1) rfl hv hcast rfl, hc]
end

/-! ### Assignment through an lvalue

`void f(struct s *p, long x) { p->b = x; }` and
`void k(long **pp, long *q) { *pp = q; }`, as the frontend gives them:
an integer stored into a member, and a pointer stored through a pointer
(`exec_assignLStmt`); the member reads back the value, and the other
member is as it was (`cellValAt_setMem_disjoint`). -/

def src2 : String :=
  "struct s { int a; long b; }; void f(struct s *p, long x) { p->b = x; } void k(long **pp, long *q) { *pp = q; }"

def bodyOf2 (name : String) : Option Stmt := match parse' "s.c" src2 with
  | .ok p => ((p.functions.toList.find? (·.name == name)).bind (·.body)).map (·.body)
  | .error _ => none

def tPPLong : QualType := .mk (.pointer tPLong) {} none
def fAsg : Expr := .mk (.assign (pb 60) (rdPtr "x" tLong 67)) tLong .rvalue (ps 65)
def kLhs : Expr := .mk (.deref (rdPtr "pp" tPPLong 102) false) tPLong .lvalue (ps 101)
def kAsg : Expr := .mk (.assign kLhs (rdPtr "q" tPLong 107)) tPLong .rvalue (ps 105)

#guard bodyOf2 "f" == some (.block #[] #[.expr fAsg])
#guard bodyOf2 "k" == some (.block #[] #[.expr kAsg])

section
variable {a : Act} {m : Mem} {bp b : BlockId} {blk : Block}

/-- **`p->b = x;`** writes `x`'s eight bytes 8 bytes into `*p`. -/
theorem f_assign {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {bx off : Nat} {v : Int}
    (hu : a.unit = 0) (hbp : a.locals "p" = some bp) (hd : declVol ⟨L, a⟩ (.local "p") = false)
    (hp : ptrCellAt m bp 0 8 = some (.blk b off .whole)) (hblk : m.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hin : off + 16 ≤ blk.size) (hs : SlotAt m b (off + 8) 8 8)
    (hbx : a.locals "x" = some bx) (hdx : declVol ⟨L, a⟩ (.local "x") = false)
    (hx : cellVal m bx 8 true 8 = some v) :
    Exec L E log (fun st => st = .stmt .null k a stk
        (setMem m b (off + 8) ((bytesOfInt 8 v).map VerifiedCC.C.AByte.int)))
      (.stmt (.expr fAsg) k a stk m) := by
  have hl := pb_loc (c := 60) hu hbp hd hp hblk hal hobj hin
  have hr : pureVal ⟨L, a⟩ m (rdPtr "x" tLong 67) = some v := by
    have ha : accessOf L.target (L.enums a.unit) tLong = some (.int 8 true, 8) := rfl
    have ht : intTy tLong = true := rfl
    show readVal ⟨L, a⟩ m (.local "x") tLong = some v
    simp only [readVal, ht, hdx, refBlock, hbx, ha, Bool.not_false, Bool.and_self, ↓reduceIte]
    exact hx
  exact exec_assignLStmt (asgL_int (n := 8) (s := true) hl volFree_pb rfl rfl hs hr) (.done rfl)

/-- What `p->b = x;` leaves: `p->b` is `x` (a `long` holds any `long`),
and `p->a`, 8 bytes before, is as it was. -/
example {off : Nat} {v : Int} (hs : SlotAt m b (off + 8) 8 8) (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) :
    cellValAt (setMem m b (off + 8) ((bytesOfInt 8 v).map VerifiedCC.C.AByte.int)) b (off + 8) 8 true 8 =
      some v ∧
    cellValAt (setMem m b (off + 8) ((bytesOfInt 8 v).map VerifiedCC.C.AByte.int)) b off 4 true 4 =
      cellValAt m b off 4 true 4 := by
  refine ⟨?_, cellValAt_setMem_disjoint (.inl (by omega))⟩
  rw [cellValAt_setMem_self hs.readAt, wrapInt_signed (by simpa using hv.1) (by simpa using hv.2) (by decide)]

/-- **`*pp = q;`** stores the pointer `q` where `pp` points; it reads
back whole (`ptrCellAt_storePtrMem`). -/
theorem k_assign {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {bpp bq off : Nat} {q : Ptr}
    (hbpp : a.locals "pp" = some bpp) (hdpp : declVol ⟨L, a⟩ (.local "pp") = false)
    (hpp : ptrCellAt m bpp 0 8 = some (.blk b off .whole)) (hs : SlotAt m b off 8 8)
    (hbq : a.locals "q" = some bq) (hdq : declVol ⟨L, a⟩ (.local "q") = false)
    (hq : ptrCellAt m bq 0 8 = some q) :
    Exec L E log (fun st => st = .stmt .null k a stk (storePtrMem m b off q) ∧
        ptrCellAt (storePtrMem m b off q) b off 8 = some q)
      (.stmt (.expr kAsg) k a stk m) := by
  have hl : locVal ⟨L, a⟩ m kLhs = some (.blk b off .whole) := by
    rw [kLhs, locVal_deref]; exact rdPtr_val rfl rfl hbpp hdpp hpp
  have hv : volFree ⟨L, a⟩ kLhs = true := by simp [volFree, namedObj, ptrObj, kLhs, rdPtr]
  exact exec_assignLStmt (asgL_ptr hl hv rfl rfl hs (rdPtr_val rfl rfl hbq hdq hq))
    (.done ⟨rfl, ptrCellAt_storePtrMem hs.readAt q⟩)
end

/-! ### Declarations of local arrays

`void f(void) { struct r rs[2] = {0}; unsigned d[3]; }`, as the frontend
gives it: `rs`'s steps are a store of `0` into `rs[0].k` and zero steps
for `rs[0].v` and `rs[1]` (`exec_initZeroAgg`: every byte zero after,
on both the in-turn path, `Step.initStore` then `Step.initV`, and the
held-value path, `Step.initEarly`), and `d` has none (`exec_initNone`, an array of
integers). -/

def src3 : String := "struct r { unsigned k; unsigned v; }; void f(void) { struct r rs[2] = {0}; unsigned d[3]; }"

def bodyOf3 : Option FunctionBody := match parse' "s.c" src3 with
  | .ok p => (p.functions.toList.find? (·.name == "f")).bind (·.body)
  | .error _ => none

def tR : QualType := .mk (.composite 1) {} none
def tRs : QualType := .mk (.array tR (.fixed 2)) {} none
def tD : QualType := .mk (.array tUInt (.fixed 3)) {} none
def zeroE : Expr := .mk (.conv .assign (.mk (.intConst 0) tInt .rvalue (ps 72)) false false []) tUInt .rvalue (ps 72)
def rsSteps : Array InitStep :=
  #[.store #[.element 0, .member 1 0] zeroE, .zero #[.element 0, .member 1 1], .zero #[.element 1]]
def lvRs : LocalVar := { name := "rs", source := "rs", type := tRs, align := 4, loc := ps 63 }
def lvD : LocalVar := { name := "d", source := "d", type := tD, align := 4, loc := ps 85 }
def fBody : FunctionBody :=
  { params := #[], locals := #[lvRs, lvD], body := .block #["rs", "d"] #[.init "rs" rsSteps, .init "d" #[]] }

#guard bodyOf3 == some fBody

def cR : Composite :=
  { tag := some "r", isUnion := false,
    members := #[{ name := some "k", type := tUInt, offset := 0, align := 4 },
      { name := some "v", type := tUInt, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def P3 : Ast.Program :=
  { target := "x86_64-linux", composites := #[default, cR], enums := #[], globals := #[], functions := #[],
    strings := #[] }
def L3 : Linked := { target := .x86_64_linux, units := [P3], profile := fun _ => Profile.base }
def a3 : Act := { unit := 0, fn := default, body := fBody, locals := fun x => if x = "rs" then some 0 else
  if x = "d" then some 1 else none, va := none }

/-- **`struct r rs[2] = {0};`** leaves `rs`'s 16 bytes zero, in a live
object block of at least 16 bytes, recorded alignment a multiple of 4,
with no volatile range (`ReadOK`). -/
theorem rs_init {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {m : Mem} {blk : Block}
    (hblk : m.blocks 0 = some blk) (hok : ReadOK blk 0 4 4) (hsz : 16 ≤ blk.size) :
    Exec L3 E log (fun st => st = .stmt .null k a3 stk (zeroMem m 0 16)) (.stmt (.init "rs" rsSteps) k a3 stk m) := by
  have hz : ∀ s ∈ [InitStep.zero #[.element 0, .member 1 1], .zero #[.element 1]], ZeroStepOK L3 a3 tRs 16 s := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, 4, tUInt, 4, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
    · exact ⟨_, 8, tR, 8, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
  exact exec_initZeroAgg (lv := lvRs) (off := 0) (sty := tUInt) (kk := 4) (sg := false) (al := 4) rfl rfl rfl rfl rfl rfl
    hblk hok.2.1 hsz rfl rfl rfl rfl hok (by decide) rfl rfl hz (.done rfl)

/-- **`unsigned d[3];`**: its 12 bytes are kept as they are or reset to
indeterminate (`ResetOf`; C17 6.7.9p10 makes the initial value
indeterminate). -/
theorem d_init {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {m : Mem} :
    Exec L3 E log (fun st => ∃ m', ResetOf m 1 12 m' ∧ st = .stmt .null k a3 stk m') (.stmt (.init "d" #[]) k a3 stk m) :=
  exec_initNone_post (lv := lvD) rfl rfl rfl rfl

/-! ### Entering a block with an array local

`void f(void) { unsigned w[8]; int i; }`, as the frontend gives it: `w`
is an array of 32 bytes, so its block is aligned to 16, not to its
declared 4 (`localAlign`, System V AMD64 ABI §3.1.2), and `i` a scalar
of 4 bytes. Both are automatic objects (`LocalObj`), and the block is
entered from any stack slot (`allocLocals_slots`, placing `w` at the
slot rounded up to 16) or any sound memory (`allocLocals_memOK`), `w`'s
block a cell of 32 bytes aligned to 16. -/

def src4 : String := "void f(void) { unsigned w[8]; int i; }"

def bodyOf4 : Option FunctionBody := match parse' "s.c" src4 with
  | .ok p => (p.functions.toList.find? (·.name == "f")).bind (·.body)
  | .error _ => none

def tW : QualType := .mk (.array tUInt (.fixed 8)) {} none
def lvW : LocalVar := { name := "w", source := "w", type := tW, align := 4, loc := ps 25 }
def lvI : LocalVar := { name := "i", source := "i", type := tInt, align := 4, loc := ps 35 }
def fBody4 : FunctionBody :=
  { params := #[], locals := #[lvW, lvI], body := .block #["w", "i"] #[.init "w" #[], .init "i" #[]] }

#guard bodyOf4 == some fBody4

def a4 : Act := { unit := 0, fn := default, body := fBody4, locals := fun _ => none, va := none }

/-- `w`'s block is aligned to 16, though its declaration's alignment is 4. -/
example (cs : Array Composite) : localAlign .x86_64_linux cs #[] lvW = 16 := rfl

theorem lvW_obj (cs : Array Composite) : LocalObj .x86_64_linux cs #[] lvW 32 16 :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide, .inr (by decide), by decide⟩

theorem lvI_obj (cs : Array Composite) : LocalObj .x86_64_linux cs #[] lvI 4 4 :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide, .inl (by decide), by decide⟩

theorem w_locals : ∀ x ∈ ["w", "i"], ∃ lv n al, a4.localVar x = some lv ∧
    LocalObj L3.target (L3.comps a4.unit) #[] lv n al := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨lvW, 32, 16, rfl, lvW_obj _⟩
  · exact ⟨lvI, 4, 4, rfl, lvI_obj _⟩

/-- **The block entered from a stack slot**: `w` at `m.next`, a cell of
32 bytes aligned to 16, `i` after it, and a stack slot after both. -/
example {m : Mem} {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    ∃ m', AllocLocals L3 a4 m ["w", "i"] (bindFrom a4 ["w", "i"] m.next) m' [m.next, m.next + 1] ∧
      CellAt m' m.next 32 16 ∧ CellAt m' (m.next + 1) 4 4 ∧ ∃ pl' X', CallSlot m' pl' X' := by
  obtain ⟨m', hal, -, hc, pl', X', hs', -⟩ := allocLocals_slots w_locals hs
  exact ⟨m', hal, by simpa using hc 0 (by decide) rfl (lvW_obj _), hc 1 (by decide) rfl (lvI_obj _), pl', X', hs'⟩

/-- **The block entered from a sound memory**, as `main`'s entry is. -/
example {m : Mem} (hok : MemOK m) :
    ∃ m', AllocLocals L3 a4 m ["w", "i"] (bindFrom a4 ["w", "i"] m.next) m' [m.next, m.next + 1] ∧
      CellAt m' m.next 32 16 ∧ MemOK m' := by
  obtain ⟨m', hal, -, hc, hok'⟩ := allocLocals_memOK w_locals hok
  exact ⟨m', hal, by simpa using hc 0 (by decide) rfl (lvW_obj _), hok'⟩

/-- A stack slot at 8 rounds up to 16 for `w`'s block. -/
example : alignUp 8 16 = 16 ∧ alignUp 16 16 = 16 ∧ slotSize 32 = 32 ∧ slotSize 4 = 8 := by decide

/-! ### The side conditions bite

`memberPtr` refuses a structure that does not fit the object from the
pointer on (C17 6.5.2.3p4 designates a member of an object of the
structure's type), even when the selected member alone would fit, and a
block that is dead or not an object, and `castPtr`, outside the
qualifier-only and from-`void *` cases (6.3.2.3p2, p1, tried first), refuses a pointer whose
offset is not a multiple of the new pointee's alignment, or whose block
is aligned to it neither by its recorded alignment nor by its fixed
address (`BlkAligned`), or whose block is dead. These are the helpers'
checks, not C's: a block whose recorded alignment is 1 and that has no
fixed address may still be placed at an address aligned for the
pointee, where 6.3.2.3p7 permits the conversion; outside the qualifier-only case, `castPtr` covers only
the conversions that are aligned in every placement (6.3.2.3p7). Dropping any of these checks makes one of them
fail. -/

/-- A block of 12 bytes holds no `struct s` (16 bytes). -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (hs : blk.size = 12) : memberPtr ⟨L, a⟩ m 1 1 (.blk b 0 .whole) = none := by
  simp [memberPtr, hu, L, P, Linked.comps, memberOf, compSize, cS, addPtr, hblk, hs]

/-- The first member `int a` (offset 0, 4 bytes) fits a 12-byte block,
but the whole `struct s` (16 bytes) does not: still refused. -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (hs : blk.size = 12) : memberPtr ⟨L, a⟩ m 1 0 (.blk b 0 .whole) = none := by
  simp [memberPtr, hu, L, P, Linked.comps, memberOf, compSize, cS, addPtr, hblk, hs]

/-- A `struct s` from offset 16 of a 24-byte block: its first member
`int a` (bytes 16 to 19) fits, but the whole structure (16 bytes, to 32)
does not: refused, the check made from the pointer's offset (C17
6.5.2.3p3-4). -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (hs : blk.size = 24) : memberPtr ⟨L, a⟩ m 1 0 (.blk b 16 .whole) = none := by
  simp [memberPtr, hu, L, P, Linked.comps, memberOf, compSize, cS, addPtr, hblk, hs]

/-- Offset 0 of a live block whose recorded alignment is 1 and that has
no fixed address: `castPtr` gives no conversion of `unsigned char *` to
`unsigned *` (its check that the block is aligned to 4, `BlkAligned`;
the block may still be placed at an address that is a multiple of 4). -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (hal : blk.align = 1) (hna : blk.addr = none) :
    castPtr ⟨L, a⟩ m tPUChar.ty tPUInt.ty (.blk b 0 .whole) = none := by
  have h4 : ptrAlign L.target (L.prog a.unit) tUInt = 4 := by rw [hu]; rfl
  have hq : addsQuals (.pointer tUChar) tUInt = false := rfl
  have hv : fromVoidPtr (.pointer tUChar) = false := rfl
  simp only [castPtr, tPUChar, tPUInt, QualType.ty, hq, hv, hblk]
  simp (config := { decide := true }) [h4, hal, BlkAligned, hna]

/-- Adding `const` keeps even a misaligned pointer, of any block: the
qualifier-only case is tried before the alignment check. -/
example {a : Act} {m : Mem} {b : BlockId} :
    castPtr ⟨L, a⟩ m tPUInt.ty (.pointer (.mk (.int .uint) { const := true } none)) (.blk b 2 .whole) =
      some (.blk b 2 .whole) :=
  castPtr_addsQuals (by decide)

/-- Adding `const` keeps a null pointer too (`.addr 0`, a non-block
pointer, C17 6.3.2.3p2, p4): the qualifier-only case asks for no block. -/
example {a : Act} {m : Mem} :
    castPtr ⟨L, a⟩ m tPUInt.ty (.pointer (.mk (.int .uint) { const := true } none)) (.addr 0) =
      some (.addr 0) :=
  castPtr_addsQuals (by decide)

/-- The implicit removal of `const` the frontend makes for an operand of
a comparison (`p == q` for `unsigned *p` and `const unsigned *q`, C17
6.5.9p2, p6: a `.pointerToPointer` node, `Red.convQualImplicit` in the
semantics) gets `castPtr`'s ordinary checks: offset 0 of a live block of
recorded alignment 4 is kept. -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hba : blk.align = 4) :
    castPtr ⟨L, a⟩ m (.pointer (.mk (.int .uint) { const := true } none)) tPUInt.ty (.blk b 0 .whole) =
      some (.blk b 0 .whole) := by
  have h4 : ptrAlign L.target (L.prog a.unit) tUInt = 4 := by rw [hu]; rfl
  exact castPtr_aligned (q := tUInt) hblk hal (by rw [h4]; exact Nat.dvd_zero _)
    (.inl (by rw [h4, hba]; exact Nat.dvd_refl 4))

/-- Offset 2 is not a multiple of `unsigned`'s alignment (4): `castPtr`
gives no conversion of `unsigned char *` to `unsigned *` there (its
offset check fails; whether the resulting address can be aligned
depends on the block's permitted placements: never for a recorded
alignment of 4; a weaker recorded alignment can permit an aligned
placement, depending on the block's address, if one is revealed, and its
placement constraints). -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk) :
    castPtr ⟨L, a⟩ m tPUChar.ty tPUInt.ty (.blk b 2 .whole) = none := by
  have h4 : ptrAlign L.target (L.prog a.unit) tUInt = 4 := by rw [hu]; rfl
  have hq : addsQuals (.pointer tUChar) tUInt = false := rfl
  have hv : fromVoidPtr (.pointer tUChar) = false := rfl
  simp only [castPtr, tPUChar, tPUInt, QualType.ty, hq, hv, hblk]
  simp (config := { decide := true }) [h4]

/-- A dead block of 16 bytes holds no `struct s`, though it is big
enough: refused (the liveness check). -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (hs : blk.size = 16) (hd : blk.alive = false) : memberPtr ⟨L, a⟩ m 1 1 (.blk b 0 .whole) = none := by
  simp [memberPtr, hu, L, P, Linked.comps, memberOf, compSize, cS, addPtr, hblk, hs, hd]

/-- A live block of 16 bytes that is not an object holds no `struct s`:
refused (the object check). The block is synthetic: a function's block
has size 1 in the model (`Mem`), and the 16 bytes let the extent check
pass so that only `isObject` refuses it. -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (hs : blk.size = 16) (ho : blk.isObject = false) : memberPtr ⟨L, a⟩ m 1 1 (.blk b 0 .whole) = none := by
  simp [memberPtr, hu, L, P, Linked.comps, memberOf, compSize, cS, addPtr, hblk, hs, ho]

/-- Offset 0 of a dead block whose recorded alignment is 4: no
conversion of `unsigned char *` to `unsigned *` (the liveness check). -/
example {a : Act} {m : Mem} {b : BlockId} {blk : Block} (hu : a.unit = 0) (hblk : m.blocks b = some blk)
    (_hal : blk.align = 4) (hd : blk.alive = false) :
    castPtr ⟨L, a⟩ m tPUChar.ty tPUInt.ty (.blk b 0 .whole) = none := by
  have h4 : ptrAlign L.target (L.prog a.unit) tUInt = 4 := by rw [hu]; rfl
  have hq : addsQuals (.pointer tUChar) tUInt = false := rfl
  have hv : fromVoidPtr (.pointer tUChar) = false := rfl
  simp only [castPtr, tPUChar, tPUInt, QualType.ty, hq, hv, hblk]
  simp [hd]

end VerifiedCC.LvalueTests
