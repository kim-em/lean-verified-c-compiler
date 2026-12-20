/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Params
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.MemOK

/-!
# The frame of a call whose parameters and locals are integers

A function whose parameters are all of integer types (`int`,
`unsigned`, `long`, …: `IntParam`, each an unqualified integer object of
`n` bytes, `IntVar`), called with argument values in their types' ranges
(`IntArgs`, `Fits`):

* binding them pushes one cell per parameter, holding its argument
  (`pushArgs`), at the next blocks `m.next`, `m.next + 1`, …
  (`bindParams_ints`, and the only binding, `bindParams_ints_inv`), into
  the activation that names them in turn (`bindFrom`);
* the cells read back the arguments (`pushArgs_cell`), the caller's
  blocks are unchanged (`pushArgs_blocks_lt`), and the entry memory is
  the caller's with the blocks pushed (`pushArgs_pushed`, `Pushed`);
* a placement of the caller's memory with its live blocks below a stack
  slot `X` (`CallSlot`) places the cells at `X`, `X + 8`, … (one slot of
  8 bytes each, which every integer type's alignment divides:
  `CallSlot.pushArgs`).

A block of integer locals with initialisers (`int r = e;`) allocates its
objects at the next blocks, in the same slots (`allocLocals_ints`), each
initialised by `exec_initInt`; at the return the locals' blocks die,
then the parameters', and the frame keeps the caller's memory
(`Keeps.frame`, `Keeps.frame_consistent`). `IntVar.x86` gives the
x86-64 layout of every integer type other than `_Bool`.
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

/-- **An integer object** declared `lv`, of `n` bytes, signed if `sg`:
an unqualified integer type other than `_Bool`, of size and alignment
`n` (which divides 8), with no volatile bytes. -/
structure IntVar (T : Target) (lv : LocalVar) (n : Nat) (sg : Bool) : Prop where
  kind : ∃ k, lv.type = .mk (.int k) {} none ∧ k ≠ .bool ∧ T.isSigned k = sg ∧ T.intWidth k = 8 * n
  size : sizeOf T lv.type.ty = some n
  objSize : ∀ cs, objSize T cs lv.type.ty = some n
  access : accessOf T lv.type = some (.int n sg, n)
  align : lv.align = n
  vol : ∀ cs, volRanges T cs n lv.type = []
  dvd : 8 % n = 0
  pos : 0 < n

/-- **An integer parameter**: an integer object (`IntVar`), passed as its
own type. -/
structure IntParam (T : Target) (p : Param) (n : Nat) (sg : Bool) : Prop where
  var : IntVar T p.var n sg
  incoming : p.incoming = p.var.type

/-- The integer kinds of x86-64 other than `_Bool`, with their sizes and
signedness. -/
def x86Ints : List (IntKind × Nat × Bool) :=
  [(.char, 1, true), (.schar, 1, true), (.uchar, 1, false), (.short, 2, true), (.ushort, 2, false),
    (.int, 4, true), (.uint, 4, false), (.long, 8, true), (.ulong, 8, false), (.llong, 8, true),
    (.ullong, 8, false)]

namespace IntVar

variable {T : Target} {lv : LocalVar} {n : Nat} {sg : Bool}

/-- **The x86-64 integer objects.** -/
theorem x86 {k : IntKind} (ht : lv.type = .mk (.int k) {} none) (ha : lv.align = n) (hk : (k, n, sg) ∈ x86Ints) :
    IntVar Target.x86_64_linux lv n sg := by
  simp only [x86Ints, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨⟨_, ht, by decide, rfl, rfl⟩, by rw [ht]; rfl, fun _ => by rw [ht]; rfl, by rw [ht]; rfl, ha,
    fun _ => by rw [ht]; rfl, rfl, by decide⟩

theorem le_eight (h : IntVar T lv n sg) : n ≤ 8 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h.dvd)

theorem kind_eq (h : IntVar T lv n sg) : localKind lv.type = .object true := by
  obtain ⟨k, ht, -⟩ := h.kind; rw [ht]; rfl

theorem not_comp (h : IntVar T lv n sg) : holdsComp lv.type.ty = false := by
  obtain ⟨k, ht, -⟩ := h.kind; rw [ht]; rfl

theorem no_bf (h : IntVar T lv n sg) (cs : Array Composite) : bfSubobject T cs lv.type [] = none := by
  obtain ⟨k, ht, -⟩ := h.kind; rw [ht]; rfl

theorem not_vol (h : IntVar T lv n sg) : lv.type.quals.volatile = false := by
  obtain ⟨k, ht, -⟩ := h.kind; rw [ht]; rfl

theorem align_eq (h : IntVar T lv n sg) (cs : Array Composite) : localAlign T cs lv = n := by
  obtain ⟨k, ht, -⟩ := h.kind
  unfold localAlign; rw [ht]; split <;> simp_all [QualType.ty, h.align]

theorem intTy (h : IntVar T lv n sg) : VerifiedCC.Logic.intTy lv.type = true := by
  obtain ⟨k, ht, hb, -⟩ := h.kind; rw [ht]; cases k <;> first | exact absurd rfl hb | rfl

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
  obtain ⟨k, ht, hb, hs, hw⟩ := h.kind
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
  have := h.access.symm.trans h'.access
  simp only [Option.some.injEq, Prod.mk.injEq, Chunk.int.injEq] at this
  exact ⟨this.1.1, this.1.2⟩

end IntVar

namespace IntParam

variable {T : Target} {p : Param} {n : Nat} {sg : Bool}

/-- **The x86-64 integer parameters.** -/
theorem x86 {k : IntKind} (ht : p.var.type = .mk (.int k) {} none) (hi : p.incoming = .mk (.int k) {} none)
    (ha : p.var.align = n) (hk : (k, n, sg) ∈ x86Ints) : IntParam Target.x86_64_linux p n sg :=
  ⟨IntVar.x86 ht ha hk, by rw [ht, hi]⟩

/-- An argument in range enters as itself. -/
theorem entry (h : IntParam T p n sg) {x : Int} (hx : Fits sg n x) :
    entryVal T p.incoming.ty p.var.type.ty (.int x) = .int x := by
  obtain ⟨k, hk, hc⟩ := h.var.conv hx
  rw [h.incoming, hk]
  show Val.int (convInt T k x) = _
  rw [hc]

/-- The block of the parameter, as `BindParams` allocates it. -/
theorem alloc (h : IntParam T p n sg) (L : Linked) (a : Act) (m : Mem) (hT : L.target = T) :
    paramAlloc L a m p n = m.alloc n n (L.declTy a.unit p.var.type) [] (.object true) .unit false := by
  subst hT
  simp only [paramAlloc, h.var.align, h.var.vol, h.var.kind_eq]

end IntParam

/-! ### Pushed cells -/

/-- An integer cell of `n` bytes, of declared type `ty`, pushed, holding `x`. -/
abbrev pushCell (m : Mem) (n : Nat) (ty : DeclTy) (x : Int) : Mem :=
  storeMem (m.alloc n n ty [] (.object true) .unit false).1 m.next n x

/-- **The entry memory of a call**: a cell per parameter, of its size,
holding its argument, pushed in turn, each of the declared type `dt`
gives its parameter's type (`Linked.declTy` of the callee's unit, as
`BindParams` gives it). -/
def pushArgs (dt : QualType → DeclTy) : Mem → List Param → List Int → Mem
  | m, p :: ps, x :: xs => pushArgs dt (pushCell m p.var.align (dt p.var.type) x) ps xs
  | m, _, _ => m

/-- The activation `a` with the names `xs` given the blocks `b`, `b + 1`, … -/
def bindFrom (a : Act) : List String → BlockId → Act
  | [], _ => a
  | x :: xs, b => bindFrom (a.bind x b) xs (b + 1)

/-- **Integer arguments for integer parameters**, each in its
parameter's range. -/
inductive IntArgs (T : Target) : List Param → List Int → Prop
  | nil : IntArgs T [] []
  | cons {p ps x xs n sg} : IntParam T p n sg → Fits sg n x → IntArgs T ps xs → IntArgs T (p :: ps) (x :: xs)

theorem pushCell_next (m : Mem) (n : Nat) (ty : DeclTy) (x : Int) : (pushCell m n ty x).next = m.next + 1 := by
  simp [pushCell, storeMem_next]

theorem pushCell_blocks_ne {m : Mem} {b : BlockId} (hb : b ≠ m.next) (n : Nat) (ty : DeclTy) (x : Int) :
    (pushCell m n ty x).blocks b = m.blocks b := by
  simp [pushCell, storeMem_blocks_ne hb, alloc_blocks_ne hb]

section
variable {T : Target} {ps : List Param} {xs : List Int} {dt : QualType → DeclTy}

theorem IntArgs.length (h : IntArgs T ps xs) : xs.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Arguments in range for parameters all of one layout. -/
theorem IntArgs.of_all {n : Nat} {sg : Bool} :
    ∀ {ps : List Param} {xs : List Int}, (∀ p ∈ ps, IntParam T p n sg) → (∀ x ∈ xs, Fits sg n x) →
      xs.length = ps.length → IntArgs T ps xs
  | [], [], _, _, _ => .nil
  | p :: ps, x :: xs, hp, hx, hl =>
    .cons (hp p (by simp)) (hx x (by simp)) (IntArgs.of_all (fun q hq => hp q (by simp [hq]))
      (fun y hy => hx y (by simp [hy])) (by simpa using hl))
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem pushArgs_pushed' (h : IntArgs T ps xs) :
    ∀ {m₀ m : Mem} {k : Nat}, Pushed m₀ m k → Pushed m₀ (pushArgs dt m ps xs) (k + xs.length) := by
  induction h with
  | nil => intro m₀ m k hp; exact hp
  | @cons p ps x xs n sg hp' _ _ ih =>
    intro m₀ m k hp
    have := ih (hp.push n n (dt p.var.type) [] (.object true) n x)
    simp only [pushArgs, hp'.var.align, List.length_cons]
    rwa [show k + 1 + xs.length = k + (xs.length + 1) by omega] at this

/-- **The entry memory is the caller's with a block per parameter
pushed.** -/
theorem pushArgs_pushed (h : IntArgs T ps xs) (m : Mem) : Pushed m (pushArgs dt m ps xs) xs.length := by
  have := pushArgs_pushed' (dt := dt) h (Pushed.refl m); rwa [Nat.zero_add] at this

theorem pushArgs_next (h : IntArgs T ps xs) (m : Mem) : (pushArgs dt m ps xs).next = m.next + xs.length :=
  (pushArgs_pushed h m).next

theorem pushArgs_blocks_lt (h : IntArgs T ps xs) {m : Mem} {b : BlockId} (hb : b < m.next) :
    (pushArgs dt m ps xs).blocks b = m.blocks b :=
  (pushArgs_pushed h m).old b hb

theorem pushArgs_cellVal_lt (h : IntArgs T ps xs) {m : Mem} {b : BlockId} (hb : b < m.next) (n : Nat) (s : Bool)
    (al : Nat) : cellVal (pushArgs dt m ps xs) b n s al = cellVal m b n s al := by
  simp only [cellVal, pushArgs_blocks_lt h hb]

/-- **The parameters' cells hold the arguments.** -/
theorem pushArgs_cell (h : IntArgs T ps xs) :
    ∀ (m : Mem) (i : Nat) (hi : i < xs.length) {n : Nat} {sg : Bool}, IntParam T (ps[i]'(h.length ▸ hi)) n sg →
      cellVal (pushArgs dt m ps xs) (m.next + i) n sg n = some xs[i] := by
  induction h with
  | nil => intro m i hi; simp at hi
  | @cons p ps x xs n₀ sg₀ hp hx hr ih =>
    intro m i hi n sg hpi
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := hpi.var.unique hp.var
      simp only [pushArgs, List.getElem_cons_zero, Nat.add_zero]
      rw [pushArgs_cellVal_lt hr (by rw [pushCell_next]; bomega), hp.var.align,
        cellVal_storeMem' (cellAt_alloc hp.var.pos (Nat.le_refl _) (Nat.dvd_refl _) hp.var.pos), hp.var.wrap hx]
    | succ i =>
      simp only [pushArgs, List.getElem_cons_succ]
      rw [show m.next + (i + 1) = (pushCell m p.var.align (dt p.var.type) x).next + i by rw [pushCell_next]; bomega]
      exact ih _ i (by simp at hi; omega) hpi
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

/-- An allocation of an integer object of `n` bytes, placed at `X`. -/
theorem CallSlot.alloc (h : CallSlot m pl X) {n : Nat} (hn : 0 < n) (h8 : 8 % n = 0) (ty : DeclTy) (o : Owner) (rl : Bool) :
    CallSlot (m.alloc n n ty [] (.object true) o rl).1 (plAt m pl X) (X + 8) := by
  have hle : n ≤ 8 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h8)
  have hXn : X % n = 0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h8) (Nat.dvd_of_mod_eq_zero h.align))
  obtain ⟨hc, hb⟩ := consistent_allocAt (size := n) (align := n) (ty := ty) (k := .object true) (vr := []) (o := o) (rl := rl)
    h.cons h.fresh h.clocked h.below h.consBelow (Nat.le_refl _) hXn h.pos (by unfold addrBound; omega)
  exact ⟨hc, fresh_alloc h.fresh, clocked_alloc h.clocked, below_mono hb (by omega),
    (consBelow_alloc h.consBelow).mono (by rw [alloc_next]; bomega), by have := h.align; omega, by omega⟩

theorem CallSlot.store (h : CallSlot m pl X) (b : BlockId) (n : Nat) (v : Int) : CallSlot (storeMem m b n v) pl X :=
  ⟨consistent_storeMem h.cons _ _ _, fresh_storeMem h.fresh _ _ _, clocked_storeMem h.clocked _ _ _,
    below_storeMem h.below _ _ _, by rw [storeMem_next]; exact consBelow_storeMem h.consBelow _ _ _, h.align, h.pos⟩

theorem CallSlot.push (h : CallSlot m pl X) {n : Nat} (hn : 0 < n) (h8 : 8 % n = 0) (ty : DeclTy) (x : Int) :
    CallSlot (pushCell m n ty x) (plAt m pl X) (X + 8) :=
  (h.alloc hn h8 ty .unit false).store _ _ _

/-- **The entry memory's slot**, 8 bytes per parameter on, its placement
agreeing with `pl` below `m.next`. -/
theorem CallSlot.pushArgs {T : Target} {ps : List Param} {xs : List Int} {dt : QualType → DeclTy} (hargs : IntArgs T ps xs) :
    ∀ {m : Mem} {pl : BlockId → Nat} {X : Nat}, CallSlot m pl X →
      ∃ pl', CallSlot (VerifiedCC.Logic.pushArgs dt m ps xs) pl' (X + 8 * xs.length) ∧ ∀ b, b < m.next → pl' b = pl b := by
  induction hargs with
  | nil => intro m pl X h; exact ⟨pl, by simpa [VerifiedCC.Logic.pushArgs] using h, fun _ _ => rfl⟩
  | @cons p ps x xs n sg hp _ _ ih =>
    intro m pl X h
    obtain ⟨pl', h', hag⟩ := ih (h.push hp.var.pos hp.var.dvd (dt p.var.type) x)
    refine ⟨pl', ?_, fun b hb => ?_⟩
    · simp only [VerifiedCC.Logic.pushArgs, hp.var.align, List.length_cons]
      rwa [show X + 8 * (xs.length + 1) = X + 8 + 8 * xs.length by omega]
    · rw [hag b (by rw [pushCell_next]; bomega)]; simp [plAt, show b ≠ m.next by bomega]
end

/-! ### Binding the parameters -/

section
variable {L : Linked}

/-- **Integer parameters bound**: a cell per parameter, holding its
argument, at the next blocks. -/
theorem bindParams_ints {ps : List Param} {xs : List Int} (h : IntArgs L.target ps xs) :
    ∀ {a : Act} {m : Mem} {pl : BlockId → Nat} {X : Nat}, CallSlot m pl X →
      BindParams L a m ps (xs.map .int) (bindFrom a (ps.map (·.var.name)) m.next) (pushArgs (L.declTy a.unit) m ps xs)
        (List.range' m.next xs.length) := by
  induction h with
  | nil => intro a m pl X _; exact .nil
  | @cons p ps x xs n sg hp hx _ ih =>
    intro a m pl X hs
    have hrest := ih (a := a.bind p.var.name m.next) (hs.push hp.var.pos hp.var.dvd (L.declTy a.unit p.var.type) x)
    rw [pushCell_next] at hrest
    simp only [List.map_cons, pushArgs, bindFrom, List.length_cons, List.range'_succ, hp.var.align]
    refine bindParams_cons_int_exists hp.var.size hp.var.access (hp.entry hx) ?_ ?_ ?_
    · rw [hp.alloc L a m rfl]; exact cellAt_alloc hp.var.pos (Nat.le_refl _) (Nat.dvd_refl _) hp.var.pos
    · rw [hp.alloc L a m rfl]; exact ⟨_, (hs.alloc hp.var.pos hp.var.dvd _ .unit false).cons⟩
    · rw [hp.alloc L a m rfl]; exact hrest

/-- **The only binding of integer parameters** is `bindParams_ints`'s. -/
theorem bindParams_ints_inv {ps : List Param} {xs : List Int} (h : IntArgs L.target ps xs) :
    ∀ {a : Act} {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}, BindParams L a m ps (xs.map .int) a' m' bs →
      bs = List.range' m.next xs.length ∧ a' = bindFrom a (ps.map (·.var.name)) m.next ∧ m' = pushArgs (L.declTy a.unit) m ps xs := by
  induction h with
  | nil => intro a m a' m' bs hb; cases hb; exact ⟨rfl, rfl, rfl⟩
  | @cons p ps x xs n sg hp hx _ ih =>
    intro a m a' m' bs hb
    obtain ⟨bs', rfl, hb'⟩ := bindParams_cons_int hb hp.var.size hp.var.access (hp.entry hx)
      (by rw [hp.alloc L a m rfl]; exact cellAt_alloc hp.var.pos (Nat.le_refl _) (Nat.dvd_refl _) hp.var.pos)
    rw [hp.alloc L a m rfl] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := ih hb'
    simp [pushCell_next, pushArgs, bindFrom, List.range'_succ, hp.var.align]
end

/-! ### Pushed blocks: allocations, stores, and in turn -/

namespace Pushed

/-- One more block allocated, of any kind, owner and register-likeness
(a local's). -/
theorem alloc {m m' : Mem} {k : Nat} (h : Pushed m m' k) (size align : Nat) (ty : DeclTy) (vr : List (Nat × Nat)) (kd : BlockKind)
    (o : Owner) (rl : Bool) : Pushed m (m'.alloc size align ty vr kd o rl).1 (k + 1) where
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

/-- A store into a pushed block. -/
theorem store {m m' : Mem} {k : Nat} (h : Pushed m m' k) {b : BlockId} (hb : m.next ≤ b) (n : Nat) (v : Int) :
    Pushed m (VerifiedCC.Logic.storeMem m' b n v) k where
  next := by rw [storeMem_next, h.next]
  clock := by rw [storeMem_clock, h.clock]
  old b' hb' := by rw [storeMem_blocks_ne (by bomega), h.old b' hb']
  new b' h1 h2 := by
    obtain ⟨blk, hblk, hs, he, hd⟩ := h.new b' h1 h2
    rw [storeMem_blocks]
    split
    · subst b'; rw [hblk]; exact ⟨_, rfl, hs, he, hd⟩
    · exact ⟨blk, hblk, hs, he, hd⟩
  rest := by
    have e := h.rest
    rw [storeMem_eq]
    cases m; cases m'
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by rw [storeMem_extDefs', h.ext]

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
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7, h8⟩ := e₁
    obtain ⟨-, -, -, g1, g2, g3, g4, -, g6, g7, g8⟩ := e₂
    exact ⟨trivial, trivial, trivial, g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, trivial, g6.trans h6,
      g7.trans h7, g8.trans h8⟩
  ext := h₂.ext.trans h₁.ext

end Pushed

/-! ### Blocks of integer locals -/

section
variable {L : Linked}

/-- **A block of integer locals entered**: its objects allocated at the
next blocks (`AllocLocals`), the memory the old one with them pushed, each
a cell of its size, placed in the next slots. -/
theorem allocLocals_ints : ∀ {xs : List String} {a : Act} {m : Mem} {pl : BlockId → Nat} {X : Nat},
    (∀ x ∈ xs, ∃ lv n sg, a.localVar x = some lv ∧ IntVar L.target lv n sg) → CallSlot m pl X →
    ∃ m', AllocLocals L a m xs (bindFrom a xs m.next) m' (List.range' m.next xs.length) ∧
      Pushed m m' xs.length ∧
      (∀ i (hi : i < xs.length) {lv : LocalVar} {n : Nat} {sg : Bool}, a.localVar xs[i] = some lv →
        IntVar L.target lv n sg → CellAt m' (m.next + i) n n) ∧
      ∃ pl', CallSlot m' pl' (X + 8 * xs.length) ∧ ∀ b, b < m.next → pl' b = pl b
  | [], a, m, pl, X, _, hs => ⟨m, .nil, Pushed.refl m, fun i hi => by simp at hi, pl, by simpa using hs, fun _ _ => rfl⟩
  | x :: xs, a, m, pl, X, hx, hs => by
    obtain ⟨lv, n, sg, hlv, hi⟩ := hx x (by simp)
    have hal : m.alloc n (localAlign L.target (L.comps a.unit) lv) (L.declTy a.unit lv.type) (volRanges L.target (L.comps a.unit) n lv.type)
        (localKind lv.type) .unit (regLikeIn a.body lv) =
        m.alloc n n (L.declTy a.unit lv.type) [] (.object true) .unit (regLikeIn a.body lv) := by
      rw [hi.align_eq, hi.vol, hi.kind_eq]
    have hs₁ := hs.alloc hi.pos hi.dvd (L.declTy a.unit lv.type) .unit (regLikeIn a.body lv)
    obtain ⟨m', hal', hp', hc', pl', hs', hag'⟩ := allocLocals_ints (xs := xs) (a := a.bind x m.next)
      (fun y hy => by simpa using hx y (by simp [hy])) hs₁
    refine ⟨m', ?_, ?_, fun i hi' lv' n' sg' hlv' hi'' => ?_, pl', ?_, fun b hb => ?_⟩
    · show AllocLocals L a m (x :: xs) _ m' (m.next :: List.range' (m.next + 1) xs.length)
      refine AllocLocals.cons hlv (hi.objSize _) (by rw [hal]; exact ⟨_, hs₁.cons⟩) ?_
      rw [hal]; exact hal'
    · have := (Pushed.refl m).alloc n n (L.declTy a.unit lv.type) [] (.object true) .unit (regLikeIn a.body lv)
      have := this.trans hp'
      rwa [Nat.zero_add, Nat.add_comm] at this
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hlv'
        rw [hlv] at hlv'; cases hlv'
        obtain ⟨rfl, -⟩ := hi''.unique hi
        obtain ⟨blk, hblk, hok⟩ := cellAt_alloc (m := m) (ty := L.declTy a.unit lv.type) (owner := .unit) (rl := regLikeIn a.body lv) hi.pos
          (Nat.le_refl _) (Nat.dvd_refl _) hi.pos
        exact ⟨blk, by rw [Nat.add_zero, hp'.old _ (by rw [alloc_next]; bomega), hblk], hok⟩
      | succ i =>
        simp only [List.getElem_cons_succ] at hlv'
        have := hc' i (by simp at hi'; omega) (by simpa using hlv') hi''
        rwa [alloc_next, show m.next + 1 + i = m.next + (i + 1) by bomega] at this
    · simp only [List.length_cons]; rwa [show X + 8 * (xs.length + 1) = X + 8 + 8 * xs.length by omega]
    · rw [hag' b (by rw [alloc_next]; bomega)]; simp [plAt, show b ≠ m.next by bomega]

/-- **A declaration of an integer local with a pure initialiser**,
`unsigned r = e;` (`exec_init` for an `IntVar`). -/
theorem exec_initInt {E : EnvSpec} {log : List Event} {Q : State → Prop} {x : String} {e : Ast.Expr} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {b : BlockId} {lv : LocalVar} {n : Nat} {sg : Bool} {v : Int}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hi : IntVar L.target lv n sg) (hc : CellAt m b n n)
    (hv : pureVal ⟨L, a⟩ m e = some v) (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n v))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) :=
  exec_init hb hlv hi.not_comp (hi.no_bf _) hi.access hi.not_vol hc hv h

/-- The read of an integer local or parameter whose cell holds `x`. -/
theorem readVal_intVar {a : Act} {m : Mem} {y : String} {b : BlockId} {lv : LocalVar} {n : Nat} {sg : Bool} {x : Int}
    (hb : a.locals y = some b) (hlv : a.localVar y = some lv) (hi : IntVar L.target lv n sg)
    (hc : cellVal m b n sg n = some x) : readVal ⟨L, a⟩ m (.local y) lv.type = some x := by
  rw [readVal_eq (X := ⟨L, a⟩) (r := .local y) hi.intTy (by simp [declVol, hlv, hi.not_vol]) (by exact hb) hi.access]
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
