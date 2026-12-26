/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Params
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.MemOK

/-!
# The frame of a call whose parameters and locals are integers and pointers

A function whose parameters are of integer types (`int`, `unsigned`,
`long`, …: `IntParam`, each an unqualified integer object of `n` bytes,
`IntVar`) or of pointer types to objects (`int *`, …: `PtrParam`, each
an unqualified pointer object, `PtrVar`), called with integer arguments
in their types' ranges and pointer arguments (`ArgsFit`, `Fits`):

* binding them pushes one cell per parameter, holding its argument
  (`pushArgs`, `pushVal`), at the next blocks `m.next`, `m.next + 1`, …
  (`bindParams_args`, and the only binding, `bindParams_args_inv`), into
  the activation that names them in turn (`bindFrom`);
* the cells read back the arguments (`pushArgs_cell`, `pushArgs_ptr`),
  the caller's blocks are unchanged (`pushArgs_blocks_lt`), and the
  entry memory is the caller's with the blocks pushed (`pushArgs_pushed`,
  `Pushed`);
* a placement of the caller's memory with its live blocks below a stack
  slot `X` (`CallSlot`) places the cells at `X`, `X + 8`, … (one slot of
  8 bytes each, which the alignment of every integer kind of `x86Ints`
  and a pointer's divide: `CallSlot.pushArgs`).

A block of integer and pointer locals (`ObjVar`, each `n` bytes aligned
to `n`) allocates its objects at the next blocks, in the same slots
(`allocLocals_objs`), each with an initializer initialised by
`exec_initInt` or `exec_initPtrVar`; at the return the locals' blocks
die, then the parameters', and if the body's memory after the entry
kept the frame's (`Keeps M M₂`), the result keeps the caller's memory
(`Keeps.frame`, `Keeps.frame_consistent`; a body that compares pointers
records placement constraints and keeps it only up to them, `KeepsP`, as
`find`'s does). (Sketch; the definition is normative.) A block may also hold other automatic objects
(`LocalObj`: writable, so not `const`, with no `volatile` bytes, of an
alignment that divides 8 or that 8 divides; an array, `unsigned
data[8];`, of 32 bytes aligned to 16, `localAlign`): the proof places
each at the next slot rounded up to its alignment (`alignUp`,
`CallSlot.allocAligned`; the results expose a `CallSlot` at or above
the start, not these exact addresses), and the block is entered from a
stack slot (`allocLocals_slots`) or from a sound memory
(`allocLocals_memOK`, with no slot witness), at any entry meeting its
premises: `main`'s, and the loop block of each `checksum` in words and
records. `CallSlot`'s
placements are `Mem.Consistent` ones; it asks no `Bounded`, so reading
them as realizable addresses needs a separate bound. `IntVar.x86` gives the x86-64 layout of every integer
kind of `x86Ints` (the integer types other than `_Bool` and the 128-bit
kinds), `PtrVar.x86` of every pointer, to an object or a function.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

/-! ### Integer objects -/

/-- `x` is a value of an integer type of `n` bytes, signed if `sg`. -/
def Fits (sg : Bool) (n : Nat) (x : Int) : Prop :=
  if sg then -2 ^ (8 * n - 1) ≤ x ∧ x < 2 ^ (8 * n - 1) else 0 ≤ x ∧ x < 2 ^ (8 * n)

theorem fits_unsigned {n : Nat} {x : Nat} (h : x < 2 ^ (8 * n)) : Fits false n (x : Int) := by
  simp only [Fits, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by omega, by exact_mod_cast h⟩

/-- **A scalar object** declared `lv`, of `n` bytes aligned to `n`
(which divides 8), writable, not an array, with no volatile bytes: an
integer object (`IntVar.obj`) or a pointer object (`PtrVar.obj`), as a
block of locals allocates it (`allocLocals_objs`). -/
structure ObjVar (T : Target) (lv : LocalVar) (n : Nat) : Prop where
  size : ∀ es, sizeOf T es lv.type.ty = some n
  objSize : ∀ cs es, objSize T cs es lv.type.ty = some n
  align : lv.align = n
  noVol : qtNoVol lv.type = true
  noConst : qtNoConst lv.type = true
  noComp : qtReachesComp lv.type = false
  notArray : ∀ e l, lv.type.ty ≠ .array e l
  dvd : 8 % n = 0
  pos : 0 < n

theorem ObjVar.align_eq {T : Target} {lv : LocalVar} {n : Nat} (h : ObjVar T lv n) (cs : Array Composite) (es : Array EnumInfo) :
    localAlign T cs es lv = n := by
  unfold localAlign
  split
  · rename_i e l _ he _; exact absurd he (h.notArray e l)
  · exact h.align

theorem ObjVar.unique {T : Target} {lv : LocalVar} {n n' : Nat} (h : ObjVar T lv n) (h' : ObjVar T lv n') : n = n' := by
  have := (h.size #[]).symm.trans (h'.size #[]); simpa using this

/-- **An integer object** declared `lv`, of `n` bytes, signed if `sg`:
an unqualified integer type other than `_Bool`, of size and alignment
`n` (which divides 8), with no volatile bytes, whatever its written
spelling (`written`: a typedef's name, say). -/
structure IntVar (T : Target) (lv : LocalVar) (n : Nat) (sg : Bool) : Prop where
  kind : ∃ k an, lv.type = .mk (.int k) {} an ∧ k ≠ .bool ∧ T.isSigned k = sg ∧ T.intWidth k = 8 * n
  size : ∀ es, sizeOf T es lv.type.ty = some n
  objSize : ∀ cs es, objSize T cs es lv.type.ty = some n
  access : ∀ es, accessOf T es lv.type = some (.int n sg, n)
  align : lv.align = n
  dvd : 8 % n = 0
  pos : 0 < n

/-- **An integer parameter**: an integer object (`IntVar`), passed as its
own type, whatever either's written spelling (a K&R definition's
parameter `I x;`, `I` a typedef of `int`, comes in as the promoted,
unspelled `int`). -/
structure IntParam (T : Target) (p : Param) (n : Nat) (sg : Bool) : Prop where
  var : IntVar T p.var n sg
  incoming : p.incoming.ty = p.var.type.ty

/-- The integer kinds of x86-64 other than `_Bool`, with their sizes and
signedness. -/
def x86Ints : List (IntKind × Nat × Bool) :=
  [(.char, 1, true), (.schar, 1, true), (.uchar, 1, false), (.short, 2, true), (.ushort, 2, false),
    (.int, 4, true), (.uint, 4, false), (.long, 8, true), (.ulong, 8, false), (.llong, 8, true),
    (.ullong, 8, false)]

namespace IntVar

variable {T : Target} {lv : LocalVar} {n : Nat} {sg : Bool}

/-- **The x86-64 integer objects.** -/
theorem x86 {k : IntKind} {an} (ht : lv.type = .mk (.int k) {} an) (ha : lv.align = n) (hk : (k, n, sg) ∈ x86Ints) :
    IntVar Target.x86_64_linux lv n sg := by
  simp only [x86Ints, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨⟨_, _, ht, by decide, rfl, rfl⟩, fun _ => by rw [ht]; rfl, fun _ _ => by rw [ht]; rfl, fun _ => by rw [ht]; rfl, ha,
    rfl, by decide⟩

theorem le_eight (h : IntVar T lv n sg) : n ≤ 8 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h.dvd)

theorem noConst (h : IntVar T lv n sg) : qtNoConst lv.type = true := by
  obtain ⟨k, an, ht, -⟩ := h.kind; rw [ht]; rfl

theorem noComp (h : IntVar T lv n sg) : qtReachesComp lv.type = false := by
  obtain ⟨k, an, ht, -⟩ := h.kind; rw [ht]; rfl

theorem noVol (h : IntVar T lv n sg) : qtNoVol lv.type = true := by
  obtain ⟨k, an, ht, -⟩ := h.kind; rw [ht]; rfl

theorem not_comp (h : IntVar T lv n sg) : holdsComp lv.type.ty = false := by
  obtain ⟨k, an, ht, -⟩ := h.kind; rw [ht]; rfl

theorem no_bf (h : IntVar T lv n sg) (cs : Array Composite) (es : Array EnumInfo) : bfSubobject T cs es lv.type [] = none := by
  obtain ⟨k, an, ht, -⟩ := h.kind; rw [ht]; rfl

theorem not_vol (h : IntVar T lv n sg) : lv.type.quals.volatile = false := by
  obtain ⟨k, an, ht, -⟩ := h.kind; rw [ht]; rfl

theorem align_eq (h : IntVar T lv n sg) (cs : Array Composite) (es : Array EnumInfo) : localAlign T cs es lv = n := by
  obtain ⟨k, an, ht, -⟩ := h.kind
  unfold localAlign; rw [ht]; split <;> simp_all [QualType.ty, h.align]

theorem intTy (h : IntVar T lv n sg) : VerifiedCC.Logic.intTy lv.type = true := by
  obtain ⟨k, an, ht, hb, -⟩ := h.kind; rw [ht]; cases k <;> first | exact absurd rfl hb | rfl

/-- A value in range is stored as itself. -/
theorem wrap (h : IntVar T lv n sg) {x : Int} (hx : Fits sg n x) : wrapInt sg n x = x := by
  cases sg with
  | true => simp only [Fits, ↓reduceIte] at hx; exact wrapInt_signed hx.1 hx.2 h.pos
  | false =>
    simp only [Fits, Bool.false_eq_true, ↓reduceIte] at hx
    simp only [wrapInt, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_ofInt]
    have : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by push_cast; rfl
    rw [← this, Int.emod_eq_of_lt hx.1 hx.2]
    exact Int.toNat_of_nonneg hx.1

/-- A value in range converts to itself. -/
theorem conv (h : IntVar T lv n sg) {x : Int} (hx : Fits sg n x) : ∃ k, lv.type.ty = .int k ∧ convInt T k x = x := by
  obtain ⟨k, an, ht, hb, hs, hw⟩ := h.kind
  refine ⟨k, by simp [ht, QualType.ty], ?_⟩
  cases sg with
  | true =>
    simp only [Fits, ↓reduceIte] at hx
    exact convInt_signed hb hs (by rw [hw]; have := h.pos; omega) (by rw [hw]; exact hx.1) (by rw [hw]; exact hx.2)
  | false =>
    simp only [Fits, Bool.false_eq_true, ↓reduceIte] at hx
    exact convInt_unsigned hb hs hx.1 (by rw [hw]; exact hx.2)

/-- The layout of an object is its type's. -/
theorem unique {n' : Nat} {sg' : Bool} (h : IntVar T lv n sg) (h' : IntVar T lv n' sg') : n = n' ∧ sg = sg' := by
  have := (h.access #[]).symm.trans (h'.access #[])
  simp only [Option.some.injEq, Prod.mk.injEq, Chunk.int.injEq] at this
  exact ⟨this.1.1, this.1.2⟩

/-- An integer object is a scalar object. -/
theorem obj (h : IntVar T lv n sg) : ObjVar T lv n where
  size := h.size
  objSize := h.objSize
  align := h.align
  noVol := h.noVol
  noConst := h.noConst
  noComp := h.noComp
  notArray e l := by obtain ⟨k, an, ht, -⟩ := h.kind; rw [ht]; simp [QualType.ty]
  dvd := h.dvd
  pos := h.pos

end IntVar

/-- **A pointer object** declared `lv`: an unqualified pointer type, to
an object type (its chunk `.ptr`) or a function type (`.fnPtr`), of 8
bytes aligned to 8, with no volatile bytes. -/
structure PtrVar (T : Target) (lv : LocalVar) : Prop where
  kind : ∃ t an, lv.type = .mk (.pointer t) {} an
  access : ∃ c, (c = .ptr ∨ c = .fnPtr) ∧ ∀ es, accessOf T es lv.type = some (c, 8)
  obj : ObjVar T lv 8

namespace PtrVar

variable {T : Target} {lv : LocalVar}

/-- **The x86-64 pointer objects**: a pointer to any object or function
type. -/
theorem x86 {t : QualType} {an} (ht : lv.type = .mk (.pointer t) {} an) (ha : lv.align = 8) :
    PtrVar Target.x86_64_linux lv := by
  have hc : ∃ c, (c = .ptr ∨ c = .fnPtr) ∧ ∀ es, chunkOf Target.x86_64_linux es (.pointer t) = some c := by
    obtain ⟨ty, q, an⟩ := t
    cases ty
    case function => exact ⟨_, .inr rfl, fun _ => rfl⟩
    all_goals exact ⟨_, .inl rfl, fun _ => rfl⟩
  obtain ⟨c, hc, hch⟩ := hc
  refine ⟨⟨t, an, ht⟩, ⟨c, hc, ?_⟩, ⟨fun _ => by rw [ht]; rfl, fun _ _ => by rw [ht]; rfl, ha, by rw [ht]; rfl,
    by rw [ht]; rfl, by rw [ht]; rfl, fun e l => by rw [ht]; simp [QualType.ty], rfl, by decide⟩⟩
  intro es; rw [ht]; simp only [accessOf, QualType.ty, hch]; rfl

theorem not_comp (h : PtrVar T lv) : holdsComp lv.type.ty = false := by
  obtain ⟨t, an, ht⟩ := h.kind; rw [ht]; rfl

theorem no_bf (h : PtrVar T lv) (cs : Array Composite) (es : Array EnumInfo) : bfSubobject T cs es lv.type [] = none := by
  obtain ⟨t, an, ht⟩ := h.kind; rw [ht]; rfl

theorem not_vol (h : PtrVar T lv) : lv.type.quals.volatile = false := by
  obtain ⟨t, an, ht⟩ := h.kind; rw [ht]; rfl

end PtrVar

namespace IntParam

variable {T : Target} {p : Param} {n : Nat} {sg : Bool}

/-- **The x86-64 integer parameters.** -/
theorem x86 {k : IntKind} {an} (ht : p.var.type = .mk (.int k) {} an) (hi : p.incoming.ty = .int k)
    (ha : p.var.align = n) (hk : (k, n, sg) ∈ x86Ints) : IntParam Target.x86_64_linux p n sg :=
  ⟨IntVar.x86 ht ha hk, by rw [ht, hi]; rfl⟩

/-- An argument in range enters as itself. -/
theorem entry (h : IntParam T p n sg) {es : Array EnumInfo} {x : Int} (hx : Fits sg n x) :
    entryVal T es p.incoming.ty p.var.type.ty (.int x) = .int x := by
  obtain ⟨k, hk, hc⟩ := h.var.conv hx
  rw [h.incoming, hk]
  show Val.int (convInt T k x) = _
  rw [hc]

/-- The block of the parameter, as `BindParams` allocates it. -/
theorem alloc (h : IntParam T p n sg) (L : Linked) (a : Act) (m : Mem) (hT : L.target = T) :
    paramAlloc L a m p n = m.alloc n n (L.declTy a.unit p.var.type) (.object true) .unit false := by
  subst hT
  simp only [paramAlloc, h.var.align]

end IntParam

/-- **A pointer parameter**: a pointer object (`PtrVar`), passed as its
own type, whatever either's written spelling. -/
structure PtrParam (T : Target) (p : Param) : Prop where
  var : PtrVar T p.var
  incoming : p.incoming.ty = p.var.type.ty

namespace PtrParam

variable {T : Target} {p : Param}

/-- **The x86-64 pointer parameters.** -/
theorem x86 {t : QualType} {an} (ht : p.var.type = .mk (.pointer t) {} an) (hi : p.incoming.ty = .pointer t)
    (ha : p.var.align = 8) : PtrParam Target.x86_64_linux p :=
  ⟨PtrVar.x86 ht ha, by rw [ht, hi]; rfl⟩

/-- A pointer argument enters as itself. -/
theorem entry (h : PtrParam T p) {es : Array EnumInfo} (q : Ptr) : entryVal T es p.incoming.ty p.var.type.ty (.ptr q) = .ptr q := by
  obtain ⟨t, an, ht⟩ := h.var.kind
  rw [h.incoming, ht]; rfl

/-- The block of the parameter, as `BindParams` allocates it. -/
theorem alloc (h : PtrParam T p) (L : Linked) (a : Act) (m : Mem) (hT : L.target = T) :
    paramAlloc L a m p 8 = m.alloc 8 8 (L.declTy a.unit p.var.type) (.object true) .unit false := by
  subst hT
  simp only [paramAlloc, h.var.obj.align]

end PtrParam

/-! ### Pushed cells -/

/-- An integer cell of `n` bytes, of declared type `ty`, pushed, holding `x`. -/
abbrev pushCell (m : Mem) (n : Nat) (ty : DeclTy) (x : Int) : Mem :=
  storeMem (m.alloc n n ty (.object true) .unit false).1 m.next n x

/-- A pointer cell, of declared type `ty`, pushed, holding `q`. -/
abbrev pushPtr (m : Mem) (ty : DeclTy) (q : Ptr) : Mem :=
  storePtrMem (m.alloc 8 8 ty (.object true) .unit false).1 m.next 0 q

/-- A cell of declared type `ty` pushed, holding the integer or pointer
`v`: of `n` bytes for an integer, of 8 bytes, whatever `n`, for a
pointer. -/
def pushVal (m : Mem) (n : Nat) (ty : DeclTy) : Val → Mem
  | .int x => pushCell m n ty x
  | .ptr q => pushPtr m ty q
  | _ => m

/-- **The entry memory of a call**: a cell per parameter, of its size,
holding its argument, pushed in turn, when the arguments fit the
parameters (`ArgsFit`; otherwise it stops at the first missing argument
and skips a value neither an integer nor a pointer), each of the declared
type `dt` gives its parameter's type (`Linked.declTy` of the callee's
unit, as `BindParams` gives it). -/
def pushArgs (dt : QualType → DeclTy) : Mem → List Param → List Val → Mem
  | m, p :: ps, v :: vs => pushArgs dt (pushVal m p.var.align (dt p.var.type) v) ps vs
  | m, _, _ => m

/-- The activation `a` with the names `xs` given the blocks `b`, `b + 1`, … -/
def bindFrom (a : Act) : List String → BlockId → Act
  | [], _ => a
  | x :: xs, b => bindFrom (a.bind x b) xs (b + 1)

/-- **Arguments for integer and pointer parameters**: an integer in its
parameter's range for each integer parameter, a pointer for each pointer
parameter. -/
inductive ArgsFit (T : Target) : List Param → List Val → Prop
  | nil : ArgsFit T [] []
  | int {p ps x vs n sg} : IntParam T p n sg → Fits sg n x → ArgsFit T ps vs → ArgsFit T (p :: ps) (.int x :: vs)
  | ptr {p ps q vs} : PtrParam T p → ArgsFit T ps vs → ArgsFit T (p :: ps) (.ptr q :: vs)

theorem pushCell_next (m : Mem) (n : Nat) (ty : DeclTy) (x : Int) : (pushCell m n ty x).next = m.next + 1 := by
  simp [pushCell, storeMem_next]

theorem pushPtr_next (m : Mem) (ty : DeclTy) (q : Ptr) : (pushPtr m ty q).next = m.next + 1 := by
  simp [pushPtr]

theorem pushCell_blocks_ne {m : Mem} {b : BlockId} (hb : b ≠ m.next) (n : Nat) (ty : DeclTy) (x : Int) :
    (pushCell m n ty x).blocks b = m.blocks b := by
  simp [pushCell, storeMem_blocks_ne hb, alloc_blocks_ne hb]

theorem pushPtr_blocks_ne {m : Mem} {b : BlockId} (hb : b ≠ m.next) (ty : DeclTy) (q : Ptr) :
    (pushPtr m ty q).blocks b = m.blocks b := by
  simp [pushPtr, setMem_blocks_ne hb, alloc_blocks_ne hb]

/-- The pushed pointer cell holds its pointer, and is a slot. -/
theorem pushPtr_cell (m : Mem) (ty : DeclTy) (q : Ptr) (hvty : tyVolFree ty = true) (hty : tyConstFree ty = true) :
    ptrCellAt (pushPtr m ty q) m.next 0 8 = some q ∧ SlotAt (pushPtr m ty q) m.next 0 8 8 := by
  have hs : SlotAt (m.alloc 8 8 ty (.object true) .unit false).1 m.next 0 8 8 :=
    slotAt_of_cellAt (cellAt_alloc (by decide) (Nat.le_refl _) (Nat.dvd_refl _) (by decide) hvty hty)
  exact ⟨ptrCellAt_storePtrMem hs.readAt q, slotAt_storePtrMem hs⟩

section
variable {T : Target} {ps : List Param} {vs : List Val} {dt : QualType → DeclTy}

theorem ArgsFit.length (h : ArgsFit T ps vs) : vs.length = ps.length := by
  induction h with
  | nil => rfl
  | int _ _ _ ih => simp [ih]
  | ptr _ _ ih => simp [ih]

/-- Integer arguments in range for parameters all of one integer layout. -/
theorem ArgsFit.of_ints {n : Nat} {sg : Bool} :
    ∀ {ps : List Param} {xs : List Int}, (∀ p ∈ ps, IntParam T p n sg) → (∀ x ∈ xs, Fits sg n x) →
      xs.length = ps.length → ArgsFit T ps (xs.map .int)
  | [], [], _, _, _ => .nil
  | p :: ps, x :: xs, hp, hx, hl =>
    .int (hp p (by simp)) (hx x (by simp)) (ArgsFit.of_ints (fun q hq => hp q (by simp [hq]))
      (fun y hy => hx y (by simp [hy])) (by simpa using hl))
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem pushArgs_pushed' (h : ArgsFit T ps vs) :
    ∀ {m₀ m : Mem} {k : Nat}, Pushed m₀ m k → Pushed m₀ (pushArgs dt m ps vs) (k + vs.length) := by
  induction h with
  | nil => intro m₀ m k hp; exact hp
  | @int p ps x vs n sg hp' _ _ ih =>
    intro m₀ m k hp
    have := ih (hp.push n n (dt p.var.type) (.object true) n x)
    simp only [pushArgs, pushVal, hp'.var.align, List.length_cons]
    rwa [show k + 1 + vs.length = k + (vs.length + 1) by omega] at this
  | @ptr p ps q vs hp' _ ih =>
    intro m₀ m k hp
    have := ih (hp.pushBytes 8 8 (dt p.var.type) (.object true) 0 (ptrFrags q))
    simp only [pushArgs, pushVal, List.length_cons]
    rwa [show k + 1 + vs.length = k + (vs.length + 1) by omega] at this

/-- **The entry memory is the caller's with a block per parameter
pushed.** -/
theorem pushArgs_pushed (h : ArgsFit T ps vs) (m : Mem) : Pushed m (pushArgs dt m ps vs) vs.length := by
  have := pushArgs_pushed' (dt := dt) h (Pushed.refl m); rwa [Nat.zero_add] at this

theorem pushArgs_next (h : ArgsFit T ps vs) (m : Mem) : (pushArgs dt m ps vs).next = m.next + vs.length :=
  (pushArgs_pushed h m).next

theorem pushArgs_blocks_lt (h : ArgsFit T ps vs) {m : Mem} {b : BlockId} (hb : b < m.next) :
    (pushArgs dt m ps vs).blocks b = m.blocks b :=
  (pushArgs_pushed h m).old b hb

theorem pushArgs_cellVal_lt (h : ArgsFit T ps vs) {m : Mem} {b : BlockId} (hb : b < m.next) (n : Nat) (s : Bool)
    (al : Nat) : cellVal (pushArgs dt m ps vs) b n s al = cellVal m b n s al := by
  simp only [cellVal, pushArgs_blocks_lt h hb]

theorem pushArgs_ptrCellAt_lt (h : ArgsFit T ps vs) {m : Mem} {b : BlockId} (hb : b < m.next) (off al : Nat) :
    ptrCellAt (pushArgs dt m ps vs) b off al = ptrCellAt m b off al := by
  simp only [ptrCellAt, pushArgs_blocks_lt h hb]

theorem pushArgs_slotAt_lt (h : ArgsFit T ps vs) {m : Mem} {b : BlockId} (hb : b < m.next) {off n al : Nat}
    (hs : SlotAt m b off n al) : SlotAt (pushArgs dt m ps vs) b off n al := by
  obtain ⟨blk, hbk, hok⟩ := hs
  exact ⟨blk, by rw [pushArgs_blocks_lt h hb, hbk], hok⟩

/-- The declared types `dt` gives have no `const` bit for a type with
none and no structure or union (`Linked.declTy`'s, `dtConstFree_declTy`). -/
def DtConstFree (dt : QualType → DeclTy) : Prop :=
  ∀ t, qtNoConst t = true → qtReachesComp t = false → tyConstFree (dt t) = true

theorem dtConstFree_declTy (L : Linked) (u : Nat) : DtConstFree (L.declTy u) :=
  fun _ h1 h2 => tyConstFree_declared h1 h2

/-- The declared types `dt` gives have no volatile bit for a type with
none and no structure or union (`Linked.declTy`'s, `dtVolFree_declTy`). -/
def DtVolFree (dt : QualType → DeclTy) : Prop :=
  ∀ t, qtNoVol t = true → qtReachesComp t = false → tyVolFree (dt t) = true

theorem dtVolFree_declTy (L : Linked) (u : Nat) : DtVolFree (L.declTy u) :=
  fun _ h1 h2 => tyVolFree_declared h1 h2

/-- **An integer parameter's cell holds its argument.** -/
theorem pushArgs_cell_of (h : ArgsFit T ps vs) (hdv : DtVolFree dt) (hdt : DtConstFree dt) :
    ∀ (m : Mem) (i : Nat) (hi : i < vs.length) {n : Nat} {sg : Bool} {x : Int}, vs[i] = .int x →
      IntParam T (ps[i]'(h.length ▸ hi)) n sg → cellVal (pushArgs dt m ps vs) (m.next + i) n sg n = some x := by
  induction h with
  | nil => intro m i hi; simp at hi
  | @int p ps x₀ vs n₀ sg₀ hp hx hr ih =>
    intro m i hi n sg x hvi hpi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Val.int.injEq] at hvi; subst hvi
      obtain ⟨rfl, rfl⟩ := hpi.var.unique hp.var
      simp only [pushArgs, pushVal, Nat.add_zero]
      rw [pushArgs_cellVal_lt hr (by rw [pushCell_next]; bomega), hp.var.align,
        cellVal_storeMem' (cellAt_alloc hp.var.pos (Nat.le_refl _) (Nat.dvd_refl _) hp.var.pos
          (hdv _ hp.var.noVol hp.var.noComp) (hdt _ hp.var.noConst hp.var.noComp)), hp.var.wrap hx]
    | succ i =>
      simp only [pushArgs, pushVal, List.getElem_cons_succ] at hvi hpi ⊢
      rw [show m.next + (i + 1) = (pushCell m p.var.align (dt p.var.type) x₀).next + i by rw [pushCell_next]; bomega]
      exact ih _ i (by simp at hi; omega) hvi hpi
  | @ptr p ps q vs hp hr ih =>
    intro m i hi n sg x hvi hpi
    cases i with
    | zero => simp at hvi
    | succ i =>
      simp only [pushArgs, pushVal, List.getElem_cons_succ] at hvi hpi ⊢
      rw [show m.next + (i + 1) = (pushPtr m (dt p.var.type) q).next + i by rw [pushPtr_next]; bomega]
      exact ih _ i (by simp at hi; omega) hvi hpi

/-- **A pointer parameter's cell holds its argument**, and is a slot. -/
theorem pushArgs_ptr_of (h : ArgsFit T ps vs) (hdv : DtVolFree dt) (hdt : DtConstFree dt) :
    ∀ (m : Mem) (i : Nat) (hi : i < vs.length) {q : Ptr}, vs[i] = .ptr q →
      ptrCellAt (pushArgs dt m ps vs) (m.next + i) 0 8 = some q ∧ SlotAt (pushArgs dt m ps vs) (m.next + i) 0 8 8 := by
  induction h with
  | nil => intro m i hi; simp at hi
  | @int p ps x₀ vs n₀ sg₀ hp hx hr ih =>
    intro m i hi q hvi
    cases i with
    | zero => simp at hvi
    | succ i =>
      simp only [pushArgs, pushVal, List.getElem_cons_succ] at hvi ⊢
      rw [show m.next + (i + 1) = (pushCell m p.var.align (dt p.var.type) x₀).next + i by rw [pushCell_next]; bomega]
      exact ih _ i (by simp at hi; omega) hvi
  | @ptr p ps q₀ vs hp hr ih =>
    intro m i hi q hvi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Val.ptr.injEq] at hvi; subst hvi
      simp only [pushArgs, pushVal, Nat.add_zero]
      have hlt : m.next < (pushPtr m (dt p.var.type) q₀).next := by rw [pushPtr_next]; bomega
      rw [pushArgs_ptrCellAt_lt hr hlt]
      have hv := hdv _ hp.var.obj.noVol hp.var.obj.noComp
      have hc := hdt _ hp.var.obj.noConst hp.var.obj.noComp
      exact ⟨(pushPtr_cell m _ q₀ hv hc).1, pushArgs_slotAt_lt hr hlt (pushPtr_cell m _ q₀ hv hc).2⟩
    | succ i =>
      simp only [pushArgs, pushVal, List.getElem_cons_succ] at hvi ⊢
      rw [show m.next + (i + 1) = (pushPtr m (dt p.var.type) q₀).next + i by rw [pushPtr_next]; bomega]
      exact ih _ i (by simp at hi; omega) hvi


/-- `pushArgs_cell_of`, the declared types `Linked.declTy`'s by default. -/
theorem pushArgs_cell (h : ArgsFit T ps vs) :
    ∀ (m : Mem) (i : Nat) (hi : i < vs.length) {n : Nat} {sg : Bool} {x : Int}, vs[i] = .int x →
      IntParam T (ps[i]'(h.length ▸ hi)) n sg → (hdv : DtVolFree dt := by exact dtVolFree_declTy _ _) →
        (hdt : DtConstFree dt := by exact dtConstFree_declTy _ _) →
        cellVal (pushArgs dt m ps vs) (m.next + i) n sg n = some x :=
  fun m i hi _ _ _ hv hp hdv hdt => pushArgs_cell_of h hdv hdt m i hi hv hp

/-- `pushArgs_ptr_of`, the declared types `Linked.declTy`'s by default. -/
theorem pushArgs_ptr (h : ArgsFit T ps vs) :
    ∀ (m : Mem) (i : Nat) (hi : i < vs.length) {q : Ptr}, vs[i] = .ptr q →
      (hdv : DtVolFree dt := by exact dtVolFree_declTy _ _) →
      (hdt : DtConstFree dt := by exact dtConstFree_declTy _ _) →
      ptrCellAt (pushArgs dt m ps vs) (m.next + i) 0 8 = some q ∧ SlotAt (pushArgs dt m ps vs) (m.next + i) 0 8 8 :=
  fun m i hi _ hv hdv hdt => pushArgs_ptr_of h hdv hdt m i hi hv
end

/-! ### The activation -/

section
variable {a : Act}

@[simp] theorem Act.bind_unit (x : String) (b : BlockId) : (a.bind x b).unit = a.unit := rfl
@[simp] theorem Act.bind_fn (x : String) (b : BlockId) : (a.bind x b).fn = a.fn := rfl
@[simp] theorem Act.bind_body (x : String) (b : BlockId) : (a.bind x b).body = a.body := rfl
@[simp] theorem Act.bind_localVar (x : String) (b : BlockId) : (a.bind x b).localVar = a.localVar := rfl

@[simp] theorem bindFrom_unit : ∀ {a : Act} (xs : List String) (b : BlockId), (bindFrom a xs b).unit = a.unit
  | _, [], _ => rfl
  | a, _ :: xs, b => bindFrom_unit (a := a.bind _ b) xs (b + 1)

@[simp] theorem bindFrom_fn : ∀ {a : Act} (xs : List String) (b : BlockId), (bindFrom a xs b).fn = a.fn
  | _, [], _ => rfl
  | a, _ :: xs, b => bindFrom_fn (a := a.bind _ b) xs (b + 1)

@[simp] theorem bindFrom_body : ∀ {a : Act} (xs : List String) (b : BlockId), (bindFrom a xs b).body = a.body
  | _, [], _ => rfl
  | a, _ :: xs, b => bindFrom_body (a := a.bind _ b) xs (b + 1)

@[simp] theorem bindFrom_localVar :
    ∀ {a : Act} (xs : List String) (b : BlockId), (bindFrom a xs b).localVar = a.localVar
  | _, [], _ => rfl
  | a, _ :: xs, b => bindFrom_localVar (a := a.bind _ b) xs (b + 1)


/-- A name not bound keeps its block. -/
theorem bindFrom_locals_not : ∀ {a : Act} {xs : List String} {y : String} (b : BlockId), y ∉ xs →
    (bindFrom a xs b).locals y = a.locals y
  | _, [], _, _, _ => rfl
  | a, x :: xs, y, b, hy => by
    simp only [List.mem_cons, not_or] at hy
    rw [bindFrom, bindFrom_locals_not (a := a.bind x b) (b + 1) hy.2]
    simp [Act.bind, hy.1]

/-- **The `i`-th of distinct names designates the block `b + i`.** -/
theorem bindFrom_locals : ∀ {a : Act} {xs : List String} (b : BlockId) (i : Nat) (hi : i < xs.length), xs.Nodup →
    (bindFrom a xs b).locals xs[i] = some (b + i)
  | _, [], _, _, hi, _ => by simp at hi
  | a, x :: xs, b, 0, _, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, bindFrom]
    rw [bindFrom_locals_not (a := a.bind x b) (b + 1) hnd.1]
    simp [Act.bind]
  | a, x :: xs, b, i + 1, hi, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ, bindFrom]
    rw [bindFrom_locals (a := a.bind x b) (b + 1) i (by simp at hi; omega) hnd.2]
    simp; bomega
end

/-! ### Stack slots -/

/-- **A memory placed with its live blocks below the slot `X`**, `X`
aligned to 8. -/
structure CallSlot (m : Mem) (pl : BlockId → Nat) (X : Nat) : Prop where
  cons : Consistent m pl
  fresh : VerifiedCC.Logic.Mem.Fresh m
  clocked : Clocked m
  below : Below m pl X
  consBelow : ConsBelow m m.next
  align : X % 8 = 0
  pos : 0 < X

/-- The end of the block `b` as `pl` places it, if any. -/
def slotEnd (m : Mem) (pl : BlockId → Nat) (b : BlockId) : Nat :=
  match m.blocks b with
  | some blk => pl b + blk.size
  | none => 0

theorem slot_bound (m : Mem) (pl : BlockId → Nat) :
    ∀ n, ∃ B, ∀ b blk, b < n → m.blocks b = some blk → pl b + blk.size ≤ B
  | 0 => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨B, hB⟩ := slot_bound m pl n
    refine ⟨B + slotEnd m pl n, fun b blk hb h => ?_⟩
    by_cases e : b = n
    · subst e
      have : slotEnd m pl b = pl b + blk.size := by simp [slotEnd, h]
      omega
    · have := hB b blk (by bomega) h; omega

/-- **A memory that is `MemOK` has a slot for a call**, aligned to 16,
above its blocks. -/
theorem CallSlot.of_memOK {m : Mem} (hok : MemOK m) : ∃ pl X, CallSlot m pl X ∧ X % 16 = 0 := by
  obtain ⟨pl, hc⟩ := hok.minv.consistent
  obtain ⟨B, hB⟩ := slot_bound m pl m.next
  refine ⟨pl, 16 * (B + 1), ⟨hc, hok.fresh, hok.clocked, fun b blk h _ => ?_, hok.cons, by omega, by omega⟩, by omega⟩
  have hb : b < m.next := Nat.lt_of_not_le fun hle => by rw [hok.fresh b hle] at h; cases h
  have := hB b blk hb h; omega

section
variable {m : Mem} {pl : BlockId → Nat} {X : Nat}

/-- `X` rounded up to a multiple of `al`, for `0 < al`: the least
multiple of `al` at or above `X` (`alignUp X 0` is 0, so the allocation
lemmas ask `0 < al`; `alignUp 0 al` is 0, no block address, and the
allocation lemmas take a positive `X` from `CallSlot.pos`). -/
def alignUp (X al : Nat) : Nat := (X + al - 1) / al * al

theorem le_alignUp (X : Nat) {al : Nat} (h : 0 < al) : X ≤ alignUp X al := by
  unfold alignUp
  have h1 := Nat.div_add_mod (X + al - 1) al
  have h2 := Nat.mod_lt (X + al - 1) h
  rw [Nat.mul_comm]
  omega

theorem alignUp_mod (X al : Nat) : alignUp X al % al = 0 := Nat.mul_mod_left _ _

/-- An address already aligned is its own rounding. -/
theorem alignUp_of_mod {X al : Nat} (h : 0 < al) (hX : X % al = 0) : alignUp X al = X := by
  unfold alignUp
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hX
  rw [show al * k + al - 1 = (al - 1) + k * al by rw [Nat.mul_comm]; omega, Nat.add_mul_div_right _ _ h,
    Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mul_comm]

/-- An address aligned to 8, rounded up to an alignment that divides 8
or that 8 divides, stays aligned to 8. -/
theorem alignUp_mod8 {X al : Nat} (h : 0 < al) (hX : X % 8 = 0) (h8 : al ∣ 8 ∨ 8 ∣ al) : alignUp X al % 8 = 0 := by
  rcases h8 with h8 | h8
  · rw [alignUp_of_mod h (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8 (Nat.dvd_of_mod_eq_zero hX)))]; exact hX
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8 (Nat.dvd_of_mod_eq_zero (alignUp_mod X al)))

/-- The increment from a block's aligned placement to the next slot in
`CallSlot.allocAligned`: `n` rounded up to a multiple of 8, so that the
next slot is aligned to 8 again (the proof's placement, not the
backend's frame layout, which may pack slots more tightly). -/
def slotSize (n : Nat) : Nat := 8 * ((n + 7) / 8)

theorem le_slotSize (n : Nat) : n ≤ slotSize n := by unfold slotSize; omega

/-- **An allocation of any object, placed at `X` rounded up to its
alignment** (`alignUp`): of `n` bytes aligned to `al`, an alignment that
divides 8 or that 8 divides (conditions on `al`, not object kinds: a
scalar's natural alignment is an example of the first, an array of 16
bytes or more, aligned to at least 16 on x86-64, `localAlign`, of the
second), with room for it
from its alignment (`al + n ≤ addrBound`), its type,
kind, owner and register-likeness any. The next slot is `slotSize n`
bytes on. The placement is a `Mem.Consistent` one (`CallSlot` asks no
`Bounded`). (Sketch; the definition is normative.) -/
theorem CallSlot.allocAligned (h : CallSlot m pl X) {n al : Nat} (hal : 0 < al) (h8 : al ∣ 8 ∨ 8 ∣ al)
    (hfit : al + n ≤ addrBound) (ty : DeclTy) (kd : BlockKind) (o : Owner) (rl : Bool) :
    CallSlot (m.alloc n al ty kd o rl).1 (plAt m pl (alignUp X al)) (alignUp X al + slotSize n) := by
  have hle := le_alignUp X hal
  obtain ⟨hc, hb⟩ := consistent_allocAt (size := n) (align := al) (ty := ty) (k := kd) (o := o) (rl := rl)
    h.cons h.fresh h.clocked (below_mono h.below hle) h.consBelow (Nat.le_refl _) (alignUp_mod X al)
    (Nat.lt_of_lt_of_le h.pos hle) hfit
  have h8' := alignUp_mod8 hal h.align h8
  exact ⟨hc, fresh_alloc h.fresh, clocked_alloc h.clocked, below_mono hb (by have := le_slotSize n; omega),
    (consBelow_alloc h.consBelow).mono (by rw [alloc_next]; bomega), by unfold slotSize; omega,
    by have := h.pos; omega⟩

/-- An allocation of an integer object of `n` bytes, placed at `X`. -/
theorem CallSlot.alloc (h : CallSlot m pl X) {n : Nat} (hn : 0 < n) (h8 : 8 % n = 0) (ty : DeclTy) (o : Owner)
    (rl : Bool) : CallSlot (m.alloc n n ty (.object true) o rl).1 (plAt m pl X) (X + 8) := by
  have hle : n ≤ 8 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h8)
  have hXn : X % n = 0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h8) (Nat.dvd_of_mod_eq_zero h.align))
  have := h.allocAligned (n := n) (al := n) hn (.inl (Nat.dvd_of_mod_eq_zero h8)) (by unfold addrBound; omega) ty (.object true) o rl
  rwa [alignUp_of_mod hn hXn, show slotSize n = 8 by unfold slotSize; omega] at this

theorem CallSlot.setMem (h : CallSlot m pl X) (b : BlockId) (off : Nat) (bs : List AByte) :
    CallSlot (VerifiedCC.Logic.setMem m b off bs) pl X :=
  ⟨consistent_setMem h.cons _ _ _, fresh_setMem h.fresh _ _ _, clocked_setMem h.clocked _ _ _,
    below_setMem h.below _ _ _, by rw [setMem_next]; exact consBelow_setMem h.consBelow _ _ _, h.align, h.pos⟩

theorem CallSlot.store (h : CallSlot m pl X) (b : BlockId) (n : Nat) (v : Int) : CallSlot (storeMem m b n v) pl X :=
  h.setMem _ _ _

theorem CallSlot.push (h : CallSlot m pl X) {n : Nat} (hn : 0 < n) (h8 : 8 % n = 0) (ty : DeclTy) (x : Int) :
    CallSlot (pushCell m n ty x) (plAt m pl X) (X + 8) :=
  (h.alloc hn h8 ty .unit false).store _ _ _

theorem CallSlot.pushPtr (h : CallSlot m pl X) (ty : DeclTy) (q : Ptr) :
    CallSlot (pushPtr m ty q) (plAt m pl X) (X + 8) :=
  (h.alloc (n := 8) (by decide) (by decide) ty .unit false).setMem _ _ _

/-- A pushed pointer parameter's block is a cell of 8 bytes, aligned to 8. -/
theorem pushPtr_cellAt (m : Mem) (ty : DeclTy) (q : Ptr)
    (hvty : tyVolFree ty = true := by exact tyVolFree_declared rfl rfl)
    (hty : tyConstFree ty = true := by exact tyConstFree_declared rfl rfl) :
    CellAt (pushPtr m ty q) m.next 8 8 :=
  cellAt_storePtrMem (cellAt_alloc (by decide) (Nat.le_refl _) (Nat.dvd_refl _) (by decide) hvty hty)

theorem MemOK.pushPtr {m : Mem} (h : MemOK m) (ty : DeclTy) (q : Ptr)
    (hq : AmbJoin m (BytesAmb (ptrFrags q)) := by amb_none) : MemOK (VerifiedCC.Logic.pushPtr m ty q) :=
  (h.alloc (by decide) (by decide)).setMem (fun blk hb => by simp [Mem.alloc, Mem.update] at hb; rw [← hb]) _ _
    (hq.sub rfl rfl (KeepsAddr.alloc (h.fresh _ (Nat.le_refl _))) fun _ _ _ => AmbAt.alloc)

theorem MemOK.pushCell {m : Mem} (h : MemOK m) {n : Nat} (hn : 0 < n) (h8 : n ≤ 8) (ty : DeclTy) (x : Int) :
    MemOK (VerifiedCC.Logic.pushCell m n ty x) :=
  (h.alloc hn (Nat.le_trans (by omega : n + n ≤ 16) (by decide))).storeMem
    (fun blk hb => by simp [Mem.alloc, Mem.update] at hb; rw [← hb]) _ _

theorem MemOK.pushArgs_aux {T : Target} {ps : List Param} {vs : List Val} {dt : QualType → DeclTy}
    (hargs : ArgsFit T ps vs) : ∀ {m : Mem}, MemOK m → AmbJoin m (ValsAmb vs) →
      MemOK (VerifiedCC.Logic.pushArgs dt m ps vs) := by
  induction hargs with
  | nil => intro m h _; exact h
  | @int p ps x vs n sg hp _ _ ih =>
    intro m h hv
    simp only [VerifiedCC.Logic.pushArgs, pushVal, hp.var.align]
    refine ih (h.pushCell hp.var.pos hp.var.le_eight _ x) ?_
    refine (hv.mono fun _ _ _ ⟨v, hm, ha⟩ => ⟨v, List.mem_cons_of_mem _ hm, ha⟩).sub
      (by rw [VerifiedCC.Logic.pushCell, storeMem_eq_setMem, setMem_ambRep]; rfl)
      (by rw [VerifiedCC.Logic.pushCell, storeMem_eq_setMem, setMem_ambNext]; rfl)
      (by rw [VerifiedCC.Logic.pushCell, storeMem_eq_setMem]
          exact (KeepsAddr.alloc (h.fresh _ (Nat.le_refl _))).trans (KeepsAddr.setMem _ _ _ _)) fun _ _ _ ha => ?_
    rw [VerifiedCC.Logic.pushCell, storeMem_eq_setMem] at ha
    exact AmbAt.alloc ((AmbAt.setMem ha).resolve_right fun ⟨s, k, hm⟩ => by simp at hm)
  | @ptr p ps q vs hp _ ih =>
    intro m h hv
    simp only [VerifiedCC.Logic.pushArgs, pushVal]
    refine ih (h.pushPtr _ q (hv.mono fun _ _ _ ha => ⟨_, List.mem_cons_self, BytesAmb.ptrFrags ha⟩)) ?_
    refine AmbJoin.shift (m := (m.alloc 8 8 (dt p.var.type) (.object true) .unit false).1)
      (Y := BytesAmb (ptrFrags q)) ?_ (by simp) (by simp) (KeepsAddr.setMem _ _ _ _) fun _ _ _ ha => ?_
    · refine (hv.sub (m' := (m.alloc 8 8 (dt p.var.type) (.object true) .unit false).1) rfl rfl
        (KeepsAddr.alloc (h.fresh _ (Nat.le_refl _))) fun _ _ _ => AmbAt.alloc).mono fun _ _ _ ha => ?_
      rcases ha with ha | ⟨v, hm, ha⟩
      · exact ⟨_, List.mem_cons_self, BytesAmb.ptrFrags ha⟩
      · exact ⟨v, List.mem_cons_of_mem _ hm, ha⟩
    · exact AmbAt.setMem ha

/-- **Pushed arguments keep the memory sound**, their ambiguities joining
it (`AmbJoin`; none for integers and block pointers). -/
theorem MemOK.pushArgs {T : Target} {ps : List Param} {vs : List Val} {dt : QualType → DeclTy}
    (hargs : ArgsFit T ps vs) {m : Mem} (h : MemOK m) (hv : AmbJoin m (ValsAmb vs) := by amb_none) :
    MemOK (VerifiedCC.Logic.pushArgs dt m ps vs) :=
  MemOK.pushArgs_aux hargs h hv

/-- **The entry memory's slot**, 8 bytes per parameter on, its placement
agreeing with `pl` below `m.next`. -/
theorem CallSlot.pushArgs {T : Target} {ps : List Param} {vs : List Val} {dt : QualType → DeclTy}
    (hargs : ArgsFit T ps vs) :
    ∀ {m : Mem} {pl : BlockId → Nat} {X : Nat}, CallSlot m pl X →
      ∃ pl', CallSlot (VerifiedCC.Logic.pushArgs dt m ps vs) pl' (X + 8 * vs.length) ∧ ∀ b, b < m.next → pl' b = pl b := by
  induction hargs with
  | nil => intro m pl X h; exact ⟨pl, by simpa [VerifiedCC.Logic.pushArgs] using h, fun _ _ => rfl⟩
  | @int p ps x vs n sg hp _ _ ih =>
    intro m pl X h
    obtain ⟨pl', h', hag⟩ := ih (h.push hp.var.pos hp.var.dvd (dt p.var.type) x)
    refine ⟨pl', ?_, fun b hb => ?_⟩
    · simp only [VerifiedCC.Logic.pushArgs, pushVal, hp.var.align, List.length_cons]
      rwa [show X + 8 * (vs.length + 1) = X + 8 + 8 * vs.length by omega]
    · rw [hag b (by rw [pushCell_next]; bomega)]; simp [plAt, show b ≠ m.next by bomega]
  | @ptr p ps q vs hp _ ih =>
    intro m pl X h
    obtain ⟨pl', h', hag⟩ := ih (h.pushPtr (dt p.var.type) q)
    refine ⟨pl', ?_, fun b hb => ?_⟩
    · simp only [VerifiedCC.Logic.pushArgs, pushVal, List.length_cons]
      rwa [show X + 8 * (vs.length + 1) = X + 8 + 8 * vs.length by omega]
    · rw [hag b (by rw [pushPtr_next]; bomega)]; simp [plAt, show b ≠ m.next by bomega]
end

/-! ### Binding the parameters -/

section
variable {L : Linked}

/-- **Integer and pointer parameters bound**: a cell per parameter,
holding its argument, at the next blocks. -/
theorem bindParams_args {ps : List Param} {vs : List Val} (h : ArgsFit L.target ps vs) :
    ∀ {a : Act} {m : Mem} {pl : BlockId → Nat} {X : Nat}, CallSlot m pl X →
      BindParams L a m ps vs (bindFrom a (ps.map (·.var.name)) m.next) (pushArgs (L.declTy a.unit) m ps vs)
        (List.range' m.next vs.length) := by
  induction h with
  | nil => intro a m pl X _; exact .nil
  | @int p ps x vs n sg hp hx _ ih =>
    intro a m pl X hs
    have hrest := ih (a := a.bind p.var.name m.next) (hs.push hp.var.pos hp.var.dvd (L.declTy a.unit p.var.type) x)
    rw [pushCell_next] at hrest
    simp only [List.map_cons, pushArgs, pushVal, bindFrom, List.length_cons, List.range'_succ, hp.var.align]
    refine bindParams_cons_int_exists (hp.var.size _) (hp.var.access _) (hp.entry hx) ?_ ?_ ?_
    · rw [hp.alloc L a m rfl]
      exact cellAt_alloc hp.var.pos (Nat.le_refl _) (Nat.dvd_refl _) hp.var.pos
        (tyVolFree_declared hp.var.noVol hp.var.noComp) (tyConstFree_declared hp.var.noConst hp.var.noComp)
    · rw [hp.alloc L a m rfl]; exact ⟨_, (hs.alloc hp.var.pos hp.var.dvd _ .unit false).cons⟩
    · rw [hp.alloc L a m rfl]; exact hrest
  | @ptr p ps q vs hp _ ih =>
    intro a m pl X hs
    have hrest := ih (a := a.bind p.var.name m.next) (hs.pushPtr (L.declTy a.unit p.var.type) q)
    rw [pushPtr_next] at hrest
    simp only [List.map_cons, pushArgs, pushVal, bindFrom, List.length_cons, List.range'_succ]
    obtain ⟨c, hc, hacc⟩ := hp.var.access
    refine bindParams_cons_ptr_exists hc (hp.var.obj.size _) (hacc _) (hp.entry q) ?_ ?_ ?_
    · rw [hp.alloc L a m rfl]
      exact slotAt_of_cellAt (cellAt_alloc (by decide) (Nat.le_refl _) (Nat.dvd_refl _) (by decide)
        (tyVolFree_declared hp.var.obj.noVol hp.var.obj.noComp)
        (tyConstFree_declared hp.var.obj.noConst hp.var.obj.noComp))
    · rw [hp.alloc L a m rfl]; exact ⟨_, (hs.alloc (n := 8) (by decide) (by decide) _ .unit false).cons⟩
    · rw [hp.alloc L a m rfl]; exact hrest

/-- **The only binding of integer and pointer parameters** is
`bindParams_args`'s. -/
theorem bindParams_args_inv {ps : List Param} {vs : List Val} (h : ArgsFit L.target ps vs) :
    ∀ {a : Act} {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}, BindParams L a m ps vs a' m' bs →
      bs = List.range' m.next vs.length ∧ a' = bindFrom a (ps.map (·.var.name)) m.next ∧
        m' = pushArgs (L.declTy a.unit) m ps vs := by
  induction h with
  | nil => intro a m a' m' bs hb; cases hb; exact ⟨rfl, rfl, rfl⟩
  | @int p ps x vs n sg hp hx _ ih =>
    intro a m a' m' bs hb
    obtain ⟨bs', rfl, hb'⟩ := bindParams_cons_int hb (hp.var.size _) (hp.var.access _) (hp.entry hx)
      (by rw [hp.alloc L a m rfl]
          exact cellAt_alloc hp.var.pos (Nat.le_refl _) (Nat.dvd_refl _) hp.var.pos
            (tyVolFree_declared hp.var.noVol hp.var.noComp) (tyConstFree_declared hp.var.noConst hp.var.noComp))
    rw [hp.alloc L a m rfl] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := ih hb'
    simp [pushCell_next, pushArgs, pushVal, bindFrom, List.range'_succ, hp.var.align]
  | @ptr p ps q vs hp _ ih =>
    intro a m a' m' bs hb
    obtain ⟨c, hc, hacc⟩ := hp.var.access
    obtain ⟨bs', rfl, hb'⟩ := bindParams_cons_ptr hc hb (hp.var.obj.size _) (hacc _) (hp.entry q)
      (by rw [hp.alloc L a m rfl]
          exact slotAt_of_cellAt (cellAt_alloc (by decide) (Nat.le_refl _) (Nat.dvd_refl _) (by decide)
            (tyVolFree_declared hp.var.obj.noVol hp.var.obj.noComp)
        (tyConstFree_declared hp.var.obj.noConst hp.var.obj.noComp)))
    rw [hp.alloc L a m rfl] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := ih hb'
    simp [pushArgs, pushVal, bindFrom, List.range'_succ]
end

/-! ### Pushed blocks: allocations, stores, and in turn -/

namespace Pushed

/-- One more block allocated, of any kind, owner and register-likeness
(a local's). -/
theorem alloc {m m' : Mem} {k : Nat} (h : Pushed m m' k) (size align : Nat) (ty : DeclTy)
    (kd : BlockKind) (o : Owner) (rl : Bool) : Pushed m (m'.alloc size align ty kd o rl).1 (k + 1) where
  next := by rw [alloc_next, h.next]; bomega
  clock := by simp only [Mem.alloc, Mem.update, h.clock]; bomega
  old b hb := by
    have hne : b ≠ m'.next := by rw [h.next]; bomega
    rw [alloc_blocks_ne hne, h.old b hb]
  new b h1 h2 := by
    by_cases e : b = m'.next
    · subst e; simp [Mem.alloc, Mem.update]
    · rw [alloc_blocks_ne e]; exact h.new b h1 (by rw [h.next] at e; bomega)
  rest := by
    have e := h.rest
    cases m; cases m'
    simp only [Mem.alloc, Mem.update, Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by simp [Mem.alloc, Mem.update, h.ext]

/-- A write into a pushed block (a store of an integer or a pointer). -/
theorem setNew {m m' : Mem} {k : Nat} (h : Pushed m m' k) {b : BlockId} (hb : m.next ≤ b) (off : Nat)
    (bs : List AByte) : Pushed m (VerifiedCC.Logic.setMem m' b off bs) k where
  next := by rw [setMem_next, h.next]
  clock := by rw [setMem_clock, h.clock]
  old b' hb' := by rw [setMem_blocks_ne (by bomega), h.old b' hb']
  new b' h1 h2 := by
    obtain ⟨blk, hblk, hs, he, hd⟩ := h.new b' h1 h2
    rw [setMem_blocks]
    split
    · subst b'; rw [hblk]; exact ⟨_, rfl, hs, he, hd⟩
    · exact ⟨blk, hblk, hs, he, hd⟩
  rest := by
    have e := h.rest
    rw [setMem_eq]
    cases m; cases m'
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by rw [setMem_extCalls, h.ext]

/-- A store into a pushed block. -/
theorem store {m m' : Mem} {k : Nat} (h : Pushed m m' k) {b : BlockId} (hb : m.next ≤ b) (n : Nat) (v : Int) :
    Pushed m (VerifiedCC.Logic.storeMem m' b n v) k := h.setNew hb _ _

/-- `k₁` blocks pushed, then `k₂` more. -/
theorem trans {m m' m'' : Mem} {k₁ k₂ : Nat} (h₁ : Pushed m m' k₁) (h₂ : Pushed m' m'' k₂) :
    Pushed m m'' (k₁ + k₂) where
  next := by rw [h₂.next, h₁.next]; bomega
  clock := by rw [h₂.clock, h₁.clock]; bomega
  old b hb := by rw [h₂.old b (by rw [h₁.next]; bomega), h₁.old b hb]
  new b hb1 hb2 := by
    by_cases hlt : b < m'.next
    · rw [h₂.old b hlt]; exact h₁.new b hb1 (by rw [h₁.next] at hlt; exact hlt)
    · exact h₂.new b (by bomega) (by rw [h₁.next] at hlt ⊢; bomega)
  rest := by
    have e₁ := h₁.rest; have e₂ := h₂.rest
    cases m; cases m'; cases m''
    simp only [Mem.mk.injEq] at e₁ e₂ ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11⟩ := e₁
    obtain ⟨-, -, -, g1, g2, g3, g4, -, g6, g7, g8, g9, g10, g11⟩ := e₂
    exact ⟨trivial, trivial, trivial, g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, trivial, g6.trans h6,
      g7.trans h7, g8.trans h8, g9.trans h9, g10.trans h10, g11.trans h11⟩
  ext := h₂.ext.trans h₁.ext

end Pushed

/-! ### Blocks of integer locals -/

section
variable {L : Linked}

/-- **A block of integer and pointer locals entered**: its objects
allocated at the next blocks (`AllocLocals`), the memory the old one with
them pushed, each a cell of its size, placed in the next slots. -/
theorem allocLocals_objs : ∀ {xs : List String} {a : Act} {m : Mem} {pl : BlockId → Nat} {X : Nat},
    (∀ x ∈ xs, ∃ lv n, a.localVar x = some lv ∧ ObjVar L.target lv n) → CallSlot m pl X →
    ∃ m', AllocLocals L a m xs (bindFrom a xs m.next) m' (List.range' m.next xs.length) ∧
      Pushed m m' xs.length ∧
      (∀ i (hi : i < xs.length) {lv : LocalVar} {n : Nat}, a.localVar xs[i] = some lv →
        ObjVar L.target lv n → CellAt m' (m.next + i) n n) ∧
      ∃ pl', CallSlot m' pl' (X + 8 * xs.length) ∧ ∀ b, b < m.next → pl' b = pl b
  | [], a, m, pl, X, _, hs => ⟨m, .nil, Pushed.refl m, fun i hi => by simp at hi, pl, by simpa using hs, fun _ _ => rfl⟩
  | x :: xs, a, m, pl, X, hx, hs => by
    obtain ⟨lv, n, hlv, hi⟩ := hx x (by simp)
    have hal : m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type)
        (.object true) .unit (regLikeIn a.body lv) =
        m.alloc n n (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv) := by
      rw [hi.align_eq]
    have hs₁ := hs.alloc hi.pos hi.dvd (L.declTy a.unit lv.type) .unit (regLikeIn a.body lv)
    obtain ⟨m', hal', hp', hc', pl', hs', hag'⟩ := allocLocals_objs (xs := xs) (a := a.bind x m.next)
      (fun y hy => by simpa using hx y (by simp [hy])) hs₁
    refine ⟨m', ?_, ?_, fun i hi' lv' n' hlv' hi'' => ?_, pl', ?_, fun b hb => ?_⟩
    · show AllocLocals L a m (x :: xs) _ m' (m.next :: List.range' (m.next + 1) xs.length)
      refine AllocLocals.cons hlv (hi.objSize _ _) (by rw [hal]; exact ⟨_, hs₁.cons⟩) ?_
      rw [hal]; exact hal'
    · have := (Pushed.refl m).alloc n n (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)
      have := this.trans hp'
      rwa [Nat.zero_add, Nat.add_comm] at this
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hlv'
        rw [hlv] at hlv'; cases hlv'
        obtain rfl := hi''.unique hi
        obtain ⟨blk, hblk, hok⟩ := cellAt_alloc (m := m) (ty := L.declTy a.unit lv.type) (owner := .unit) (rl := regLikeIn a.body lv) hi.pos
          (Nat.le_refl _) (Nat.dvd_refl _) hi.pos (tyVolFree_declared hi.noVol hi.noComp)
          (tyConstFree_declared hi.noConst hi.noComp)
        exact ⟨blk, by rw [Nat.add_zero, hp'.old _ (by rw [alloc_next]; bomega), hblk], hok⟩
      | succ i =>
        simp only [List.getElem_cons_succ] at hlv'
        have := hc' i (by simp at hi'; omega) (by simpa using hlv') hi''
        rwa [alloc_next, show m.next + 1 + i = m.next + (i + 1) by bomega] at this
    · simp only [List.length_cons]; rwa [show X + 8 * (xs.length + 1) = X + 8 + 8 * xs.length by omega]
    · rw [hag' b (by rw [alloc_next]; bomega)]; simp [plAt, show b ≠ m.next by bomega]

/-- **An automatic object** declared `lv`, in a unit whose
composite table is `cs`: of `n` bytes, its block aligned to `al` (its
`localAlign`: for an array of at least 16 bytes at least 16, System V
AMD64 ABI §3.1.2), an alignment that divides 8 or that 8 divides,
writable with no `const` part (`constFreeIn`: its type, and the
members of the structures and unions it contains), with no volatile bytes (so not `volatile`),
and fitting the address space. A scalar of `ObjVar` (`n` bytes already
aligned to `n`: not, say, an `_Alignas(8) unsigned`) is one
(`ObjVar.local`), and so is a fixed-size array of them meeting these
conditions (`objSize` gives no size for a variable length array such as
`unsigned data[n];`): `unsigned data[8];` is one of 32 bytes aligned to
16. (Sketch; the definition is normative.) -/
structure LocalObj (T : Target) (cs : Array Composite) (es : Array EnumInfo) (lv : LocalVar) (n al : Nat) : Prop where
  size : objSize T cs es lv.type.ty = some n
  align : localAlign T cs es lv = al
  vf : volFreeIn cs lv.type = true
  cf : constFreeIn cs lv.type = true
  pos : 0 < n
  alPos : 0 < al
  dvd8 : al ∣ 8 ∨ 8 ∣ al
  fit : al + n ≤ addrBound

/-- A scalar of `ObjVar` (of `n` bytes, aligned to `n`) is an automatic
object of size and alignment `n`. -/
theorem ObjVar.local {T : Target} {lv : LocalVar} {n : Nat} (h : ObjVar T lv n) (cs : Array Composite) (es : Array EnumInfo) :
    LocalObj T cs es lv n n where
  size := h.objSize cs es
  align := h.align_eq cs es
  vf := volFreeIn_of_noComp h.noVol h.noComp
  cf := constFreeIn_of_noComp h.noConst h.noComp
  pos := h.pos
  alPos := h.pos
  dvd8 := .inl (Nat.dvd_of_mod_eq_zero h.dvd)
  fit := by have := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h.dvd); unfold addrBound; omega

theorem LocalObj.unique {T : Target} {cs : Array Composite} {es : Array EnumInfo} {lv : LocalVar} {n al n' al' : Nat}
    (h : LocalObj T cs es lv n al) (h' : LocalObj T cs es lv n' al') : n = n' ∧ al = al' := by
  have e := h.size.symm.trans h'.size
  simp only [Option.some.injEq] at e
  exact ⟨e, h.align.symm.trans h'.align⟩

/-- The allocation `AllocLocals` makes of an automatic object. -/
theorem LocalObj.alloc_eq {T : Target} {cs : Array Composite} {es : Array EnumInfo} {lv : LocalVar} {n al : Nat}
    (h : LocalObj T cs es lv n al) (m : Mem) (ty : DeclTy) (rl : Bool) :
    m.alloc n (localAlign T cs es lv) ty (.object true) .unit rl =
      m.alloc n al ty (.object true) .unit rl := by
  rw [h.align]

/-- **A block of automatic objects entered, placed on the stack**: as
`allocLocals_objs`, for objects of `LocalObj` (an array of 16 bytes or
more among them). The proof places each at the slot rounded up to its
alignment (`CallSlot.allocAligned`); the result gives the `AllocLocals`
witness (which `exec_block` takes), `Pushed` (the old blocks kept and
`xs.length` fresh ones pushed), the cells, and a stack slot after them
at or above `X`, a `Mem.Consistent` placement that agrees with `pl` on
the old blocks' placements. -/
theorem allocLocals_slots : ∀ {xs : List String} {a : Act} {m : Mem} {pl : BlockId → Nat} {X : Nat},
    (∀ x ∈ xs, ∃ lv n al, a.localVar x = some lv ∧ LocalObj L.target (L.comps a.unit) (L.enums a.unit) lv n al) → CallSlot m pl X →
    ∃ m', AllocLocals L a m xs (bindFrom a xs m.next) m' (List.range' m.next xs.length) ∧
      Pushed m m' xs.length ∧
      (∀ i (hi : i < xs.length) {lv : LocalVar} {n al : Nat}, a.localVar xs[i] = some lv →
        LocalObj L.target (L.comps a.unit) (L.enums a.unit) lv n al → CellAt m' (m.next + i) n al) ∧
      ∃ pl' X', CallSlot m' pl' X' ∧ X ≤ X' ∧ ∀ b, b < m.next → pl' b = pl b
  | [], a, m, pl, X, _, hs =>
    ⟨m, .nil, Pushed.refl m, fun i hi => by simp at hi, pl, X, hs, Nat.le_refl _, fun _ _ => rfl⟩
  | x :: xs, a, m, pl, X, hx, hs => by
    obtain ⟨lv, n, al, hlv, hi⟩ := hx x (by simp)
    have hal := hi.alloc_eq m (L.declTy a.unit lv.type) (regLikeIn a.body lv)
    have hs₁ := hs.allocAligned hi.alPos hi.dvd8 hi.fit (L.declTy a.unit lv.type) (.object true) .unit
      (regLikeIn a.body lv)
    obtain ⟨m', hal', hp', hc', pl', X', hs', hX', hag'⟩ := allocLocals_slots (xs := xs) (a := a.bind x m.next)
      (fun y hy => by simpa using hx y (by simp [hy])) hs₁
    refine ⟨m', ?_, ?_, fun i hi' lv' n' al' hlv' hi'' => ?_, pl', X', hs', ?_, fun b hb => ?_⟩
    · show AllocLocals L a m (x :: xs) _ m' (m.next :: List.range' (m.next + 1) xs.length)
      refine AllocLocals.cons hlv hi.size (by rw [hal]; exact ⟨_, hs₁.cons⟩) ?_
      rw [hal]; exact hal'
    · have := (Pushed.refl m).alloc n al (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)
      have := this.trans hp'
      rwa [Nat.zero_add, Nat.add_comm] at this
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hlv'
        rw [hlv] at hlv'; cases hlv'
        obtain ⟨rfl, rfl⟩ := hi''.unique hi
        obtain ⟨blk, hblk, hok⟩ := cellAt_alloc (m := m) (ty := L.declTy a.unit lv.type) (owner := .unit) (rl := regLikeIn a.body lv) hi.pos
          (Nat.le_refl _) (Nat.dvd_refl _) hi.alPos (tyVolFree_of_volFreeIn hi.vf)
          (tyConstFree_of_constFreeIn hi.cf)
        exact ⟨blk, by rw [Nat.add_zero, hp'.old _ (by rw [alloc_next]; bomega), hblk], hok⟩
      | succ i =>
        simp only [List.getElem_cons_succ] at hlv'
        have := hc' i (by simp at hi'; omega) (by simpa using hlv') (by simpa using hi'')
        rwa [alloc_next, show m.next + 1 + i = m.next + (i + 1) by bomega] at this
    · have := le_alignUp X hi.alPos; have := le_slotSize n; omega
    · rw [hag' b (by rw [alloc_next]; bomega)]; simp [plAt, show b ≠ m.next by bomega]

/-- **A block of automatic objects entered, in a sound memory**: as
`allocLocals_slots`, from a memory with `MemOK` (any entry: `main`'s,
or a callee's inner block), the
memory after the allocations sound (`MemOK`). It requires no slot
witness: soundness is carried through each allocation (`MemOK.alloc`),
though `CallSlot.of_memOK` would give one from the same premise. -/
theorem allocLocals_memOK : ∀ {xs : List String} {a : Act} {m : Mem},
    (∀ x ∈ xs, ∃ lv n al, a.localVar x = some lv ∧ LocalObj L.target (L.comps a.unit) (L.enums a.unit) lv n al) → MemOK m →
    ∃ m', AllocLocals L a m xs (bindFrom a xs m.next) m' (List.range' m.next xs.length) ∧
      Pushed m m' xs.length ∧
      (∀ i (hi : i < xs.length) {lv : LocalVar} {n al : Nat}, a.localVar xs[i] = some lv →
        LocalObj L.target (L.comps a.unit) (L.enums a.unit) lv n al → CellAt m' (m.next + i) n al) ∧ MemOK m'
  | [], a, m, _, hok => ⟨m, .nil, Pushed.refl m, fun i hi => by simp at hi, hok⟩
  | x :: xs, a, m, hx, hok => by
    obtain ⟨lv, n, al, hlv, hi⟩ := hx x (by simp)
    have hal := hi.alloc_eq m (L.declTy a.unit lv.type) (regLikeIn a.body lv)
    have hok₁ : MemOK (m.alloc n al (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).1 :=
      hok.alloc hi.alPos hi.fit
    obtain ⟨m', hal', hp', hc', hok'⟩ := allocLocals_memOK (xs := xs) (a := a.bind x m.next)
      (fun y hy => by simpa using hx y (by simp [hy])) hok₁
    refine ⟨m', ?_, ?_, fun i hi' lv' n' al' hlv' hi'' => ?_, hok'⟩
    · show AllocLocals L a m (x :: xs) _ m' (m.next :: List.range' (m.next + 1) xs.length)
      refine AllocLocals.cons hlv hi.size (by rw [hal]; exact hok₁.minv.consistent) ?_
      rw [hal]; exact hal'
    · have := (Pushed.refl m).alloc n al (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)
      have := this.trans hp'
      rwa [Nat.zero_add, Nat.add_comm] at this
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hlv'
        rw [hlv] at hlv'; cases hlv'
        obtain ⟨rfl, rfl⟩ := hi''.unique hi
        obtain ⟨blk, hblk, hok⟩ := cellAt_alloc (m := m) (ty := L.declTy a.unit lv.type) (owner := .unit) (rl := regLikeIn a.body lv) hi.pos
          (Nat.le_refl _) (Nat.dvd_refl _) hi.alPos (tyVolFree_of_volFreeIn hi.vf)
          (tyConstFree_of_constFreeIn hi.cf)
        exact ⟨blk, by rw [Nat.add_zero, hp'.old _ (by rw [alloc_next]; bomega), hblk], hok⟩
      | succ i =>
        simp only [List.getElem_cons_succ] at hlv'
        have := hc' i (by simp at hi'; omega) (by simpa using hlv') (by simpa using hi'')
        rwa [alloc_next, show m.next + 1 + i = m.next + (i + 1) by bomega] at this

/-- **A declaration of an integer local with a pure initialiser**,
`unsigned r = e;` (`exec_init` for an `IntVar`). -/
theorem exec_initInt {E : EnvSpec} {log : List Event} {Q : State → Prop} {x : String} {e : Ast.Expr} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {b : BlockId} {lv : LocalVar} {n : Nat} {sg : Bool} {v : Int}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hi : IntVar L.target lv n sg) (hc : CellAt m b n n)
    (hv : pureVal ⟨L, a⟩ m e = some v) (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n v))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) :=
  exec_init hb hlv hi.not_comp (hi.no_bf _ _) (hi.access _) hi.not_vol hc hv h

/-- **A declaration of a pointer local with a pure initialiser**,
`int *end = table + 12;` (`exec_initPtr` for a `PtrVar`). -/
theorem exec_initPtrVar {E : EnvSpec} {log : List Event} {Q : State → Prop} {x : String} {e : Ast.Expr} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {b : BlockId} {lv : LocalVar} {q : Ptr}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hi : PtrVar L.target lv) (hc : CellAt m b 8 8)
    (hv : ptrVal ⟨L, a⟩ m e = some q) (h : Exec L E log Q (.stmt .null k a stk (storePtrMem m b 0 q))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) := by
  obtain ⟨c, hch, hacc⟩ := hi.access
  exact exec_initPtr hch hb hlv hi.not_comp (hi.no_bf _ _) (hacc _) hi.not_vol hc.readAt hv h

/-- The read of an integer local or parameter whose cell holds `x`. -/
theorem readVal_intVar {a : Act} {m : Mem} {y : String} {b : BlockId} {lv : LocalVar} {n : Nat} {sg : Bool} {x : Int}
    (hb : a.locals y = some b) (hlv : a.localVar y = some lv) (hi : IntVar L.target lv n sg)
    (hc : cellVal m b n sg n = some x) : readVal ⟨L, a⟩ m (.local y) lv.type = some x := by
  rw [readVal_eq (X := ⟨L, a⟩) (r := .local y) hi.intTy (by simp [declVol, hlv, hi.not_vol]) (by exact hb) (hi.access _)]
  exact hc
end

/-! ### The frame at the return -/

/-- **A call's frame dies at its return**: the caller's memory `m`, the
parameters' `k` blocks pushed (`E`), then a block's `j` locals (`M`),
whatever the body does in between that keeps `M`; the locals die, then
the parameters, and the caller's memory is kept. -/
theorem Keeps.frame {m E M M₂ : Mem} {k j : Nat} (hf : VerifiedCC.Logic.Mem.Fresh m)
    (hfE : VerifiedCC.Logic.Mem.Fresh E) (hp : Pushed m E k) (hl : Pushed E M j) (hk : Keeps M M₂) :
    Keeps m ((M₂.freeAll (List.range' E.next j)).freeAll (List.range' m.next k)) :=
  Keeps.callN hf hp (Keeps.callN hfE hl hk)

/-- The frame's blocks die keeping a consistent placement. -/
theorem Keeps.frame_consistent {m E M M₂ : Mem} {k j : Nat} {pl : BlockId → Nat}
    (hfE : VerifiedCC.Logic.Mem.Fresh E) (hp : Pushed m E k) (hl : Pushed E M j) (hk : Keeps M M₂)
    (hc : Consistent M₂ pl) : Consistent ((M₂.freeAll (List.range' E.next j)).freeAll (List.range' m.next k)) pl :=
  Keeps.callN_consistent hp (Keeps.callN hfE hl hk) (Keeps.callN_consistent hl hk hc)

end VerifiedCC.Logic
