/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FreeFrame
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.ItePtr
import TrackerTheorems.VCG.IteZeroBytes

/-!
# nauty's `DYNALLOC1` and `DYNALLOC2`, on `Reach`, generic

`DYNALLOC1(T, name, name_sz, sz, msg)` and
`DYNALLOC2(T, name, name_sz, sz1, sz2, msg)` (nauty 2.9.3, nauty.h:1293-1301)
both expand, in the tracker's configuration (without `NAUTY_IN_MAGMA`,
under which `ALLOCS` and `FREES` are `mem_malloc` and `mem_free`,
nauty.h:1257), to

```c
if (c) { if (name_sz) free(name); name_sz = eA;
         if ((name = (T *)malloc(eM)) == NULL) {alloc_error(msg);} }
```

with `c` the test `(size_t)(sz) > name_sz` (for `DYNALLOC2`,
`(size_t)(sz1)*(sz2) > name_sz`, the product against `name_sz`), `eA` the
new size and `eM` its byte count. `dynallocS` is the
statement's shape, every leaf's syntax left free (casts, typedef names,
positions, the dead `alloc_error` branch `err`). The rule takes the
leaves' meaning as value premises:

* `c` has value `1` if the old size `z` is below the new `v`, else `0`;
* the guard `g` (`name_sz`) has value `z`;
* `eA` has value `v` at every memory after the inner `if (name_sz)
  free(name)`, the `free` skipped (`z = 0`) or returned (`DynFreeSite`);
* `malloc`'s arguments have values `vsM`, converting to the byte count
  `v * w` (`w` the element size), at every memory `malloc` is called in
  (`DynMallocSite`).

* `reach_vcg_dynalloc`: from the heap mode's frame (`FrB true`) at the
  statement, every execution whose calls return (`Reach.wait`: the
  environment may idle at a call, or break its contract, `MallocW`,
  `FreeW`) reaches its end, at a frame over some `m₁`, in `DynPost`.
  If `z < v`, the old block is freed (when `z ≠ 0`),
  `name_sz` holds `v`, and `name` points to the start of a fresh live
  block of the environment's heap of `v * w` bytes, 16-aligned and live
  in the trace. Otherwise nothing changes. The trace grows by
  `malloc`/`free` events only (`AllocEvs`); every choice made before is
  kept; the entry memory's blocks change only at the statics and the
  freed block, and its recorded comparisons grow by the null test's
  (`KeepsOn`, given the entry memory has no block at or above its
  `next`). `alloc_error` is not reached: the installed contract
  (`Libc.malloc`, its memory-enough premise) returns a non-null pointer
  for the rule's positive byte count `v * w`, below `2 ^ 64` so not
  wrapped (`reach_vcg_iteAllocNullStatic`); C17 7.22.3.4p3 itself allows
  `malloc` to fail.
* `DynPost.keptK`: the protected blocks are as they were.
* `pv_dynCond`, `abi_ulong`: the value premises for the frontend's
  shapes of `c` and of `malloc`'s argument.
* `reach_vcg_assignStaticPtr`: `name = e;` for an object or `void`
  pointer static (accessed with the `.ptr` chunk; a function pointer's is
  `.fnPtr`) and a pure pointer `e` (`ptrVal_null`, `ptrVal_null0`:
  `NULL`).
* `reach_vcg_dynfree`: `DYNFREE(name, name_sz)` (`dynfreeS`), from
  `name` null, holding the startup's zero bytes, or the start of a live
  heap block (freed), to `DynFreePost` once `free` returns: `name` null,
  `name_sz` 0, the blocks of the entry memory and of the memory changed
  only at the statics and the freed block (the memory's `ambNext`, clock
  and call record may change), choices kept, `free`'s events only.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### Memory -/

section
variable {M : Mem}

theorem setMem_choiceOf (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (i : Nat) :
    (VerifiedCC.Logic.setMem m b off bs).choiceOf i = m.choiceOf i := by
  rw [setMem_eq]; rfl

theorem setMem_blk {m : Mem} {b x : BlockId} {off : Nat} {bs : List AByte} {blk' : Block}
    (h : (VerifiedCC.Logic.setMem m b off bs).blocks x = some blk') :
    ∃ blk, m.blocks x = some blk ∧ blk'.alive = blk.alive ∧ blk'.size = blk.size ∧ blk'.isObject = blk.isObject ∧
      blk'.exposed = blk.exposed ∧ blk'.shared = blk.shared := by
  by_cases e : x = b
  · subst e
    cases hb : m.blocks x with
    | none => simp [VerifiedCC.Logic.setMem, hb] at h
    | some blk =>
      rw [setMem_blocks_self hb] at h; cases h
      exact ⟨blk, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [setMem_blocks_ne e] at h; exact ⟨_, h, rfl, rfl, rfl, rfl, rfl⟩

/-- A byte write keeps the written block's shape. -/
theorem blkShape_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    BlkShape (m.blocks b) ((VerifiedCC.Logic.setMem m b off bs).blocks b) := by
  cases hb : m.blocks b with
  | none => simp [VerifiedCC.Logic.setMem, hb, BlkShape]
  | some blk => rw [setMem_blocks_self hb]; exact BlkShape.setBytes _ _ _

/-- A block's shape against itself. -/
theorem blkShape_refl : ∀ (o : Option Block), BlkShape o o
  | none => rfl
  | some _ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

theorem freeMem_choiceOf (hh : Nat) (c : ExtCall) (b : BlockId) (blk : Block) (i : Nat) :
    (freeMem M hh c b blk).choiceOf i = M.choiceOf i := rfl

theorem freeMem_ambNext (hh : Nat) (c : ExtCall) (b : BlockId) (blk : Block) :
    (freeMem M hh c b blk).ambNext = M.ambNext := rfl

end

section
variable {M M₁ : Mem} {hh : Nat} {c : ExtCall} {x : BitVec 64} {b : BlockId}

theorem FreeRet.blocks_ne (h : FreeRet M hh c x b M₁) {b' : BlockId} (hne : b' ≠ b) : M₁.blocks b' = M.blocks b' := by
  rcases h with ⟨-, e, -⟩ | ⟨-, blk, -, -, ho, -⟩
  · rw [e]
  · exact ho b' hne

theorem FreeRet.choiceOf (h : FreeRet M hh c x b M₁) (i : Nat) : M₁.choiceOf i = M.choiceOf i := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, blk, -, -, -, rfl⟩ <;> rfl

theorem FreeRet.ambNext (h : FreeRet M hh c x b M₁) : M₁.ambNext = M.ambNext := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, blk, -, -, -, rfl⟩ <;> rfl

theorem FreeRet.next (h : FreeRet M hh c x b M₁) : M₁.next = M.next := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, blk, -, -, -, rfl⟩ <;> rfl

/-- **`free` of a nonzero address kills the block.** -/
theorem FreeRet.dead (h : FreeRet M hh c x b M₁) (hx : x ≠ 0) : ¬ M₁.isAlive b := by
  rintro ⟨blk', hb', hal⟩
  rcases h with ⟨e, -⟩ | ⟨-, blk, -, hb, -⟩
  · exact hx e
  · rw [hb] at hb'; cases hb'; simp at hal

end

theorem mallocMem_choiceOf (M : Mem) (h : Nat) (c : ExtCall) (n p i : Nat) :
    (mallocMem M h c n p).choiceOf i = M.choiceOf i := rfl

theorem mallocMem_next (M : Mem) (h : Nat) (c : ExtCall) (n p : Nat) :
    (mallocMem M h c n p).next = M.next + 1 := rfl

theorem mallocMem_ambNext (M : Mem) (h : Nat) (c : ExtCall) (n p : Nat) :
    M.ambNext ≤ (mallocMem M h c n p).ambNext := by
  simp [mallocMem, Mem.bumpAmb, Mem.popView, Mem.pushView, Mem.recordExt, envAlloc_ambNext]

/-- `Shape` of a byte write. -/
theorem shape_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    Shape m (VerifiedCC.Logic.setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · rename_i blk hb; exact Shape.update hb rfl rfl
  · exact Shape.refl m

theorem shape_addCons (m : Mem) (cs : List PlaceCon) : Shape m (addCons m cs) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem heapLive_eqB {m m' : Mem} {b : BlockId} {n p : Nat} (he : m'.blocks b = m.blocks b) (h : HeapLive m b n p) :
    HeapLive m' b n p := by
  unfold HeapLive at h ⊢; rw [he]; exact h

theorem wrapInt_ulong {n : Int} (h0 : 0 ≤ n) (h1 : n < 2 ^ 64) : wrapInt false 8 n = n := by
  simp only [wrapInt, Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ (8 * 8) : Nat) : Int) = 2 ^ 64 := rfl
  rw [e, Int.emod_eq_of_lt h0 h1, Int.toNat_of_nonneg h0]

theorem ofInt_toNat {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) : (BitVec.ofInt 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
  rw [e, Int.emod_eq_of_lt h0 h1]

/-- **A memory differing from `m₀` in some blocks below its `next`, each
keeping its shape, and new constraints `cs`** is a call's effect on
`m₀` writing those blocks (`KeepsOn`), when `m₀` has no block at or
above its `next` (`Mem.Fresh`). -/
theorem keepsOn_blocks {m₀ : Mem} {B : BlockId → Option Block} {bs : List BlockId} {cs : List PlaceCon}
    (hf : Mem.Fresh m₀) (hlt : ∀ b ∈ bs, b < m₀.next) (hold : ∀ b, b ∉ bs → B b = m₀.blocks b)
    (hsh : ∀ b ∈ bs, BlkShape (m₀.blocks b) (B b)) :
    KeepsOn m₀ { m₀ with blocks := B, constraints := cs ++ m₀.constraints } bs cs := by
  have hnone : ∀ b, m₀.next ≤ b → B b = none := fun b hb => by
    have hn : b ∉ bs := fun hm => absurd hb (Nat.not_le.mpr (hlt b hm))
    rw [hold b hn]; exact hf b hb
  exact {
    next_le := Nat.le_refl _
    old := fun b _ hn => hold b hn
    shape := fun b hm _ => hsh b hm
    dead := fun b blk hb h => by simp only [hnone b hb] at h; cases h
    priv := fun b blk hb h => by simp only [hnone b hb] at h; cases h
    fresh := hnone
    clock_le := Nat.le_refl _
    ambNext_le := Nat.le_refl _
    choice := fun _ _ h => h
    rep := fun _ _ h => h
    choiceKept := fun _ _ h => h
    cons := rfl
    rest := by cases m₀; rfl }

/-- **`m'` is `m` but for its blocks.** -/
def SameBut (m m' : Mem) : Prop := m' = { m with blocks := m'.blocks }

theorem SameBut.refl (m : Mem) : SameBut m m := rfl

theorem SameBut.trans {m₁ m₂ m₃ : Mem} (h₁ : SameBut m₁ m₂) (h₂ : SameBut m₂ m₃) : SameBut m₁ m₃ := by
  unfold SameBut at *; rw [h₂, h₁]

theorem SameBut.setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    SameBut m (VerifiedCC.Logic.setMem m b off bs) := setMem_eq

theorem SameBut.update (m : Mem) (b : BlockId) (blk : Block) : SameBut m (m.update b blk) := rfl

/-- **The entry memory after the writes of a call and its constraints**
(`keepsOn_blocks`), for a memory `X` that is `m₀` but for blocks. -/
theorem keepsOn_sameBut {m₀ X : Mem} {bs : List BlockId} (cs : List PlaceCon) (hf : Mem.Fresh m₀)
    (hs : SameBut m₀ X) (hlt : ∀ b ∈ bs, b < m₀.next) (hold : ∀ b, b ∉ bs → X.blocks b = m₀.blocks b)
    (hsh : ∀ b ∈ bs, BlkShape (m₀.blocks b) (X.blocks b)) : KeepsOn m₀ (addCons X cs) bs cs := by
  have e : addCons X cs = { m₀ with blocks := X.blocks, constraints := cs ++ m₀.constraints } := by
    unfold addCons; rw [hs]
  rw [e]; exact keepsOn_blocks hf hlt hold hsh

/-! ### The events -/

/-- **The events `DYNALLOC` appends**: blocks of `mallocEvs` and
`freeEvs`, in order. -/
inductive AllocEvs : List Event → Prop
  | nil : AllocEvs []
  | malloc {n p : BitVec 64} {sp : Nat} {evs : List Event} : AllocEvs evs → AllocEvs (mallocEvs n p sp ++ evs)
  | free {x : BitVec 64} {sp : Nat} {evs : List Event} : AllocEvs evs → AllocEvs (freeEvs x sp ++ evs)

theorem AllocEvs.append {e₁ e₂ : List Event} (h₁ : AllocEvs e₁) (h₂ : AllocEvs e₂) : AllocEvs (e₁ ++ e₂) := by
  induction h₁ with
  | nil => exact h₂
  | malloc _ ih => rw [List.append_assoc]; exact .malloc ih
  | free _ ih => rw [List.append_assoc]; exact .free ih

theorem AllocEvs.mallocEvs (n p : BitVec 64) (sp : Nat) : AllocEvs (VCG.mallocEvs n p sp) := by
  simpa using AllocEvs.malloc (n := n) (p := p) (sp := sp) .nil

theorem AllocEvs.freeEvs (x : BitVec 64) (sp : Nat) : AllocEvs (VCG.freeEvs x sp) := by
  simpa using AllocEvs.free (x := x) (sp := sp) .nil

/-- **`free` of another address keeps an allocation's liveness.** -/
theorem mallocLive_freeEvs_ne (log : List Event) (x : BitVec 64) (sp : Nat) {y : Nat} (hy : x.toNat ≠ y) :
    Libc.mallocLive (log ++ VCG.freeEvs x sp) y = Libc.mallocLive log y := by
  refine mallocLive_append (by intro r ops t' h; cases h) ?_
  unfold VCG.freeEvs; split <;> simp [Libc.heapOps, Libc.evOps, Libc.atBase, hy]

/-- **`malloc` keeps every live allocation live.** -/
theorem mallocLive_mallocEvs_of {log : List Event} {y : Nat} (h : Libc.mallocLive log y = true) (n p : BitVec 64)
    (sp : Nat) : Libc.mallocLive (log ++ VCG.mallocEvs n p sp) y = true := by
  by_cases hn : n = 0
  · rw [mallocLive_append (by intro r ops t' h; cases h) (by simp [VCG.mallocEvs, hn, Libc.heapOps])]; exact h
  · by_cases hp : p.toNat = y
    · subst hp; simp only [VCG.mallocEvs, hn, ite_false]; exact mallocLive_malloc _ _ _ _ _ _
    · rw [mallocLive_append (by intro r ops t' h; cases h)
        (by simp [VCG.mallocEvs, Libc.heapOps, Libc.atBase, hp])]; exact h

/-! ### The statement -/

/-- **`DYNALLOC1`/`DYNALLOC2`** (module documentation):
`if (c) { if (g) free(…); name_sz = eA; if (al) err }`, `al` the
allocator test `(name = (T *)malloc(eM)) == NULL` (`allocNullE`). -/
abbrev dynallocS (c g fF : Ast.Expr) (esF : Array Ast.Expr) (ftyF : FunType) (genF : Bool) (tyF : QualType)
    (catF : ValueCat) (lF : SrcPos) (szname : String) (tZ : QualType) (lZ : SrcPos) (eA : Ast.Expr) (tyA : QualType)
    (catA : ValueCat) (locA : SrcPos) (al : Ast.Expr) (err : Stmt) : Stmt :=
  .ite c (.block #[] #[.ite g (.expr (callGE fF esF ftyF genF tyF catF lF)) .null,
    .expr (.mk (.assign (.mk (.var (.global szname none)) tZ .lvalue lZ) eA) tyA catA locA),
    .ite al err .null]) .null

/-- **The candidate memories after `if (name_sz) free(name)`**: `M`
itself (`z = 0`, the `free` skipped), or a return of `free(name)` in
unit `u` (function type `ftyF`, arguments `esF`) of `name`'s pointer
`q`, to the start of the live heap block `bq` at the address `x`. They
describe the effects only; whether the outer test lets the inner `if`
run is not part of them. -/
def DynFreeSite (u : Nat) (ftyF : FunType) (esF : Array Ast.Expr) (M : Mem) (bp : BlockId) (z : Int) (M₁ : Mem) :
    Prop :=
  (z = 0 ∧ M₁ = M) ∨ (z ≠ 0 ∧ ∃ q bq nq x hh, ptrCellAt M bp 0 8 = some q ∧ HeapPtr M q bq ∧
    HeapLive M bq nq x.toNat ∧ x ≠ 0 ∧ FreeRet M hh ⟨u, ftyF, argTys esF, [.ptr q]⟩ x bq M₁)

/-- `name_sz` (block `bsz`) set to `v`. -/
abbrev dynSzMem (M : Mem) (bsz : BlockId) (v : Int) : Mem :=
  VerifiedCC.Logic.setMem M bsz 0 ((bytesOfInt 8 v).map AByte.int)

/-- **The candidate memories `malloc` is called in**: after the free
site, and after the size store `name_sz = eA` (block `bsz` set to `v`).
A candidate exists for any `z` and `v`; `malloc` is called in one only
on the growing branch (`z < v`). -/
def DynMallocSite (u : Nat) (ftyF : FunType) (esF : Array Ast.Expr) (M : Mem) (bp bsz : BlockId) (z v : Int)
    (M₂ : Mem) : Prop :=
  ∃ M₁, DynFreeSite u ftyF esF M bp z M₁ ∧ M₂ = dynSzMem M₁ bsz v

/-- The blocks the statement frees: the old block `bq`, when the size
grows from a nonzero one. -/
abbrev dynFreed (z v : Int) (bq : BlockId) : List BlockId := if z ≠ 0 ∧ z < v then [bq] else []

/-- **What `DYNALLOC` leaves** (module documentation), from the entry
memory `m₀`, the memory `M` and the trace `log` at the statement, the
pointer static `bp`, the size static `bsz`, elements of `w` bytes, the
size `v`, the old size `z` and the old block `bq` (freed when
`z ≠ 0 ∧ z < v`, `dynFreed`, and then dead in `m₁` and `M'`), to the
entry memory `m₁`, the memory `M'` and the trace `lg` after; every
allocation live in `log` other than the freed block's stays live in
`lg`. -/
structure DynPost (m₀ M : Mem) (log : List Event) (bp bsz : BlockId) (w : Nat) (v z : Int) (bq : BlockId)
    (m₁ M' : Mem) (lg : List Event) : Prop where
  next₁ : m₁.next = m₀.next
  old₁ : ∀ b, b ≠ bp → b ≠ bsz → b ∉ dynFreed z v bq → m₁.blocks b = m₀.blocks b
  keeps₁ : Mem.Fresh m₀ → ∃ cs, KeepsOn m₀ m₁ ([bp, bsz] ++ dynFreed z v bq) cs
  next_le : M.next ≤ M'.next
  old : ∀ b, b < M.next → b ≠ bp → b ≠ bsz → b ∉ dynFreed z v bq → M'.blocks b = M.blocks b
  shp : BlkShape (M.blocks bp) (M'.blocks bp)
  shs : BlkShape (M.blocks bsz) (M'.blocks bsz)
  choice : ∀ k, k < M.ambNext → M'.choiceOf k = M.choiceOf k
  evs : ∃ evs, lg = log ++ evs ∧ AllocEvs evs
  same : ¬ z < v → M' = M ∧ m₁ = m₀ ∧ lg = log
  grown : z < v → cellVal M' bsz 8 false 8 = some v ∧
    ∃ q b p, ptrCellAt M' bp 0 8 = some q ∧ HeapPtr M' q b ∧ M.next ≤ b ∧
      HeapLive M' b (v * w).toNat p ∧ p % 16 = 0 ∧ Libc.mallocLive lg p = true
  dead : ∀ b ∈ dynFreed z v bq, ¬ M'.isAlive b ∧ ¬ m₁.isAlive b
  live : ∀ y, Libc.mallocLive log y = true →
    (∀ b ∈ dynFreed z v bq, ∀ blk, M.blocks b = some blk → blk.addr ≠ some y) → Libc.mallocLive lg y = true

/-- **The protected blocks are as they were**: below the entry memory's
`next` and none of the statics or the freed blocks (`dynFreed`; none
when the statement frees nothing). -/
theorem DynPost.keptK {m₀ M : Mem} {log : List Event} {bp bsz : BlockId} {w : Nat} {v z : Int} {bq : BlockId}
    {m₁ M' : Mem} {lg : List Event} (h : DynPost m₀ M log bp bsz w v z bq m₁ M' lg) {K : BlockId → Prop}
    (hK : ∀ b, K b → b < m₀.next) (hle : m₀.next ≤ M.next) (hKp : ¬ K bp) (hKz : ¬ K bsz)
    (hKq : ∀ b ∈ dynFreed z v bq, ¬ K b) : ∀ b, K b → M'.blocks b = M.blocks b := fun b hb =>
  h.old b (Nat.lt_of_lt_of_le (hK b hb) hle) (fun e => hKp (e ▸ hb)) (fun e => hKz (e ▸ hb))
    (fun hm => hKq b hm hb)

/-! ### The value premises -/

section
variable {L : Linked} {A : Act} {M : Mem}

/-- **`(size_t)(sz) > name_sz`**, or any unsigned 64-bit `>` of two
integer operands: `1` if the old size `z` is below the new `v`, where
`v` and `z` are the operands' values after the frontend's conversions
(the usual arithmetic conversions, C17 6.3.1.8, 6.5.8p3), not the
source operands' mathematical values. -/
theorem pv_dynCond {e r : Ast.Expr} {v z : Int} {fe : Bool} {t : QualType} {c : ValueCat} {l : SrcPos}
    (he : pureVal ⟨L, A⟩ M e = some v) (hr : pureVal ⟨L, A⟩ M r = some z) (hte : intTy e.ty = true)
    (htr : intTy r.ty = true) :
    pureVal ⟨L, A⟩ M (.mk (.cmp .gt (.unsigned 64) e r fe) t c l) = some (if z < v then 1 else 0) := by
  simp only [pureVal, he, hr]
  simp [cmpNum, cmpIsInt, hte, htr]

/-- **`malloc`'s argument of type `unsigned long`** converts to its
value's 64 bits. -/
theorem abi_ulong (hT : L.target = Target.x86_64_linux) {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem}
    {e : Ast.Expr} (he : e.ty.ty = .int .ulong) {x : Int} {abis : List AbiVal}
    (h : ToAbiList L.target cs es m ((argTys #[e]).zip [.int x]) m' abis) :
    abis = [.mk 64 (BitVec.ofInt 64 x)] := by
  rcases h with _ | ⟨ha, hr⟩
  rcases hr with _ | ⟨_, _⟩
  simp only [he] at ha
  rcases ha with ⟨hs⟩
  rw [hT] at hs
  simp [scalarSize] at hs
  subst hs; rfl

end

/-! ### Locals at the call sites -/

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **A local integer read after the free site**: `free` leaves the
frame's slots alone (they are unshared, the freed block is shared). -/
theorem FrB.readVal_freeSite (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {y : Int} (hv : s.v = .int y) {t : QualType}
    (hlo : LayOK L A t (.int n sg al)) {u : Nat} {ftyF : FunType} {esF : Array Ast.Expr} {bp : BlockId} {z : Int}
    {M₁ : Mem} (hs : DynFreeSite u ftyF esF M bp z M₁) : VerifiedCC.Logic.readVal ⟨L, A⟩ M₁ (.local x) t = some y := by
  have h₀ := hF.readVal hl hlay hv hlo
  rcases hs with ⟨-, rfl⟩ | ⟨-, q, bq, nq, xa, hh, -, -, hlv, -, hret⟩
  · exact h₀
  obtain ⟨hm, rfl⟩ := lookL_mem hl
  have hOK := hF.base.slots s hm
  have hne : s.b ≠ bq := by
    rintro e
    obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s hm
    obtain ⟨-, hsh⟩ := hF.base.chain.live hck h1 h2
    obtain ⟨blk, hb, -, -, -, -, -, -, hs', -⟩ := hlv
    rw [← e] at hb; rw [hsh blk hb] at hs'; cases hs'
  rw [readVal_eq hlo.1 hOK.vol hOK.loc hlo.2] at h₀ ⊢
  rw [cellVal_eqB (FreeRet.blocks_ne hret hne)]; exact h₀

/-- **A local integer read where `malloc` is called**: also past the
store to the size static, a block below the entry memory's `next`. -/
theorem FrB.readVal_mallocSite (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {y : Int} (hv : s.v = .int y) {t : QualType}
    (hlo : LayOK L A t (.int n sg al)) {u : Nat} {ftyF : FunType} {esF : Array Ast.Expr} {bp bsz : BlockId}
    (hbz : bsz < m₀.next) {z v : Int} {M₂ : Mem} (hs : DynMallocSite u ftyF esF M bp bsz z v M₂) :
    VerifiedCC.Logic.readVal ⟨L, A⟩ M₂ (.local x) t = some y := by
  obtain ⟨M₁, hs₁, rfl⟩ := hs
  have h₁ := hF.readVal_freeSite hl hlay hv hlo hs₁
  obtain ⟨hm, rfl⟩ := lookL_mem hl
  have hOK := hF.base.slots s hm
  have hne : s.b ≠ bsz := Nat.ne_of_gt (Nat.lt_of_lt_of_le hbz (hF.slot_ge hm))
  rw [readVal_eq hlo.1 hOK.vol hOK.loc hlo.2] at h₁ ⊢
  rw [cellVal_eqB (setMem_blocks_ne hne)]; exact h₁

end

/-! ### The rule -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {A : Act} {S : List Scope} {k : Cont} {stk : List Frame}
  {name szname : String} {bp bsz : BlockId} {tP tZ : QualType}
  {fM : Ast.Expr} {esM : Array Ast.Expr} {ftyM : FunType} {genM : Bool} {tyM : QualType} {catM : ValueCat}
  {lM : SrcPos} {cst fe' : Bool} {rp : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos}
  {tA' : QualType} {catA' : ValueCat} {lA' : SrcPos} {N : Ast.Expr} {fe : Bool} {tyN : QualType} {catN : ValueCat}
  {locN : SrcPos} {lP : SrcPos} {tv : QualType} {bgm : BlockId} {vsM : List Val}
  {eA : Ast.Expr} {lZ : SrcPos} {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {err : Stmt}

/-- **The tail of the statement**: `name_sz = eA;` and the allocating
`if`, from a frame whose memory `M₁` has the statics as cells below its
entry memory's `next`. `I` is kept by `malloc`'s call and return at
`log₁` (`hIc`, `hIr`, `reach_vcg_iteAllocNullStatic`'s). The
continuation gets `malloc`'s return. -/
theorem dyn_tail {m₀₁ M₁ : Mem} {log₁ : List Event} (hIK : IKeep I K) (hF : FrB true L m₀₁ A S M₁)
    (hrp : L.resolve A.unit name = some bp) (hrz : L.resolve A.unit szname = some bsz)
    (hdp : declVol ⟨L, A⟩ (.global name none) = false) (hdz : declVol ⟨L, A⟩ (.global szname none) = false)
    (hpt : ptrTy tP = true) (hap : accessOf L.target (L.enums A.unit) tP = some (.ptr, 8))
    (hzt : intTy tZ = true) (haz : accessOf L.target (L.enums A.unit) tZ = some (.int 8 false, 8))
    (hbp : bp < m₀₁.next) (hbz : bsz < m₀₁.next) (hpz : bp ≠ bsz) (hcp : CellAt M₁ bp 8 8) (hcz : CellAt M₁ bsz 8 8)
    (hshp : ∀ blk, M₁.blocks bp = some blk → blk.shared = false)
    (hshz : ∀ blk, M₁.blocks bsz = some blk → blk.shared = false)
    (hKp : ¬ K bp) (hKz : ¬ K bsz) (hK : ∀ b, K b → b < m₀₁.next)
    (hKl : ∀ b blk, K b → M₁.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    {v : Int} {w : Nat} (hnz : BitVec.ofInt 64 (v * w) ≠ 0) (hA : pureVal ⟨L, A⟩ M₁ eA = some v)
    (hrt : ftyM.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr tyM.ty = true) (htC : ∃ t, tC.ty = .pointer t) (hnl : NullE N)
    (hfM : ∀ M', FnG ⟨L, A⟩ M' bgm fM (.src fM)) (hvM : argVals ⟨L, A⟩ (dynSzMem M₁ bsz v) esM.toList = some vsM)
    (habM : ∀ m m' abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) m ((argTys esM).zip vsM) m' abis →
      abis = [.mk 64 (BitVec.ofInt 64 (v * w))])
    (hEm : E.contract "malloc" = Libc.malloc) (hmx : ExtOK L E A "malloc" ftyM bgm esM vsM (dynSzMem M₁ bsz v))
    (hIc : ∀ s sp, I (s, log₁) → I (s, log₁ ++ [.extCall "malloc" [.mk 64 (BitVec.ofInt 64 (v * w))] sp]))
    (hIr : ∀ s sp hh p, MallocAddr (BitVec.ofInt 64 (v * w)) p →
      (BitVec.ofInt 64 (v * w) ≠ 0 →
        MallocPlaced (E.area (log₁ ++ [.extCall "malloc" [.mk 64 (BitVec.ofInt 64 (v * w))] sp]))
          (callMem L A (dynSzMem M₁ bsz v) "malloc" hh ftyM esM vsM) (BitVec.ofInt 64 (v * w)).toNat p.toNat) →
      I (s, log₁) → I (s, log₁ ++ mallocEvs (BitVec.ofInt 64 (v * w)) p sp))
    (hWm : ∀ c', MallocW c' → W c')
    (hI : I (.stmt .null (.seq [.expr (.mk (.assign (.mk (.var (.global szname none)) tZ .lvalue lZ) eA) tyA catA locA),
      .ite (allocNullE (.mk (.var (.global name none)) tP .lvalue lP) fM esM ftyM genM tyM catM lM cst fe' rp
        tC catC lC tA' catA' lA' N fe tyN catN locN) err .null] (.endBlock [] k)) A stk M₁, log₁))
    (hk : ∀ sp hh p q Mr cs,
      MallocRet (dynSzMem M₁ bsz v) hh ⟨A.unit, ftyM, argTys esM, vsM⟩ (BitVec.ofInt 64 (v * w)) p (.ptr q) Mr →
      HeapPtr Mr q M₁.next → HeapBlk Mr M₁.next (BitVec.ofInt 64 (v * w)).toNat p.toNat →
      FrB true L (addCons (storePtrMem (dynSzMem m₀₁ bsz v) bp 0 q) cs) A S (addCons (storePtrMem Mr bp 0 q) cs) →
      ptrCellAt (addCons (storePtrMem Mr bp 0 q) cs) bp 0 8 = some q →
      I (.stmt .null k A stk (addCons (storePtrMem Mr bp 0 q) cs), log₁ ++ mallocEvs (BitVec.ofInt 64 (v * w)) p sp) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (addCons (storePtrMem Mr bp 0 q) cs), log₁ ++ mallocEvs (BitVec.ofInt 64 (v * w)) p sp)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.seq [.expr (.mk (.assign (.mk (.var (.global szname none)) tZ .lvalue lZ) eA) tyA catA locA),
        .ite (allocNullE (.mk (.var (.global name none)) tP .lvalue lP) fM esM ftyM genM tyM catM lM cst fe' rp
          tC catC lC tA' catA' lA' N fe tyN catN locN) err .null] (.endBlock [] k)) A stk M₁, log₁) := by
  refine reach_nullSeq hIK hI fun hI => ?_
  refine reach_vcg_assignStatic hIK hF hrz hdz hzt haz (slotAt_of_cellAt hcz) hbz hshz hKz hA hI fun hF₂ hI => ?_
  refine reach_nullSeq hIK hI fun hI => ?_
  have hok₂ := hF₂.base.ok
  refine reach_vcg_iteAllocNullStatic (tv := tv) (n := BitVec.ofInt 64 (v * w)) hF₂ hrp hdp hpt hap
    (slotAt_setMem (slotAt_of_cellAt hcp)) (by simpa using hbp)
    (by rw [setMem_blocks_ne hpz]; exact hshp) hKp (by simpa using hK)
    (fun b blk hb hbb => by
      obtain ⟨blk₀, h₀, e1, e2, -⟩ := setMem_blk hbb
      rw [e1, e2]; exact hKl b blk₀ hb h₀)
    hEm hmx hrt hvd hvg htC (fun abis h => habM _ _ _ h) hnz
    (hok₂.ambFresh.choice _ (Nat.le_refl _)) hok₂.noEmptyExposed hIK hI
    hIc hIr hWm (hfM _) hvM hnl ?_
  intro sp hh p q Mr M' cs hret _ hhp hhb hM' hF' hpc _ hI
  subst hM'
  refine reach_nullSeqEnd hIK hI fun hI => ?_
  refine reach_vcg_endNil hIK hI fun hI => ?_
  exact hk sp hh p q Mr cs hret (by simpa using hhp) (by simpa using hhb) hF' hpc hI

/-- **`DynPost` of a growing run**, from the memory `M₁` (`M` but for
the freed blocks `dynFreed`) and the entry memory `m₀₁` (`m₀` but for
them, each keeping its shape) after the free site, and the trace
`log₁` grown from `log` by `pre`, to `malloc`'s return. -/
theorem dynPost_grow {m₀ M m₀₁ M₁ Mr : Mem} {log log₁ pre : List Event} {bq : BlockId} {w : Nat} {v z : Int}
    {hh sp : Nat} {c : ExtCall} {p : BitVec 64} {q : Ptr} {cs : List PlaceCon}
    (hlt : z < v) (hv0 : 0 < v) (hw0 : 0 < w) (hvw : v * w < 2 ^ 64) (hle : m₀.next ≤ M.next)
    (hs₀ : SameBut m₀ m₀₁) (ho₀ : ∀ b, b ∉ dynFreed z v bq → m₀₁.blocks b = m₀.blocks b)
    (hsh₀ : ∀ b ∈ dynFreed z v bq, BlkShape (m₀.blocks b) (m₀₁.blocks b))
    (hfl : ∀ b ∈ dynFreed z v bq, b < m₀.next ∧ b ≠ bp ∧ b ≠ bsz)
    (hbp : bp < m₀.next) (hbz : bsz < m₀.next) (hpz : bp ≠ bsz)
    (hn₁ : M₁.next = M.next) (ho₁ : ∀ b, b ∉ dynFreed z v bq → M₁.blocks b = M.blocks b)
    (hc₁ : ∀ k, M₁.choiceOf k = M.choiceOf k) (hlog : log₁ = log ++ pre) (hpre : AllocEvs pre)
    (hd₀ : ∀ b ∈ dynFreed z v bq, ¬ m₀₁.isAlive b) (hd₁ : ∀ b ∈ dynFreed z v bq, ¬ M₁.isAlive b)
    (hlv : ∀ y, Libc.mallocLive log y = true →
      (∀ b ∈ dynFreed z v bq, ∀ blk, M.blocks b = some blk → blk.addr ≠ some y) → Libc.mallocLive log₁ y = true)
    (hcz : CellAt M bsz 8 8)
    (hret : MallocRet (dynSzMem M₁ bsz v) hh c (BitVec.ofInt 64 (v * w)) p (.ptr q) Mr)
    (hhp : HeapPtr Mr q M₁.next) (hhb : HeapBlk Mr M₁.next (BitVec.ofInt 64 (v * w)).toNat p.toNat)
    (hpc : ptrCellAt (addCons (storePtrMem Mr bp 0 q) cs) bp 0 8 = some q) :
    DynPost m₀ M log bp bsz w v z bq (addCons (storePtrMem (dynSzMem m₀₁ bsz v) bp 0 q) cs)
      (addCons (storePtrMem Mr bp 0 q) cs) (log₁ ++ mallocEvs (BitVec.ofInt 64 (v * w)) p sp) := by
  have hvw0 : 0 < v * w := Int.mul_pos hv0 (by exact_mod_cast hw0)
  have hv64 : v < 2 ^ 64 := by
    have hw1 : (1 : Int) ≤ w := by exact_mod_cast hw0
    have := Int.mul_le_mul_of_nonneg_left hw1 (Int.le_of_lt hv0)
    omega
  have hnz : BitVec.ofInt 64 (v * w) ≠ 0 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [ofInt_toNat (Int.le_of_lt hvw0) hvw] at this
    simp at this; omega
  rcases hret with ⟨h00, -⟩ | ⟨-, -, hp16, -, -, hold, hMr⟩
  · exact absurd h00 hnz
  have hbpf : bp ∉ dynFreed z v bq := fun h => (hfl _ h).2.1 rfl
  have hbzf : bsz ∉ dynFreed z v bq := fun h => (hfl _ h).2.2 rfl
  have hn₀ : m₀₁.next = m₀.next := by unfold SameBut at hs₀; rw [hs₀]
  have hMrn : Mr.next = M₁.next + 1 := by rw [hMr, mallocMem_next, setMem_next]
  have hbpM : bp < M.next := Nat.lt_of_lt_of_le hbp hle
  have hbzM : bsz < M.next := Nat.lt_of_lt_of_le hbz hle
  -- the memory after, at a block below `M.next` other than `bp`
  have hMb : ∀ b, b < M.next → b ≠ bp → (addCons (storePtrMem Mr bp 0 q) cs).blocks b = (dynSzMem M₁ bsz v).blocks b := by
    intro b hb hbp'
    rw [addCons_blocks, setMem_blocks_ne hbp']
    exact hold b (by rw [setMem_next, hn₁]; exact Nat.ne_of_lt hb)
  have hMrp : Mr.blocks bp = M.blocks bp := by
    rw [hold bp (by rw [setMem_next, hn₁]; exact Nat.ne_of_lt hbpM), setMem_blocks_ne hpz, ho₁ bp hbpf]
  refine {
    next₁ := by simp only [addCons_next, setMem_next]; exact hn₀
    old₁ := fun b h1 h2 h3 => by
      rw [addCons_blocks, setMem_blocks_ne h1, setMem_blocks_ne h2]; exact ho₀ b h3
    keeps₁ := fun hf => ⟨cs, keepsOn_sameBut cs hf ((hs₀.trans (SameBut.setMem _ _ _ _)).trans (SameBut.setMem _ _ _ _))
      (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)⟩
    next_le := by
      rw [addCons_next, setMem_next, hMrn, hn₁]; exact Nat.le_succ _
    old := fun b hb h1 h2 h3 => by rw [hMb b hb h1, setMem_blocks_ne h2]; exact ho₁ b h3
    shp := by
      rw [addCons_blocks, ← hMrp]; exact blkShape_setMem _ _ _ _
    shs := by
      rw [hMb bsz hbzM (Ne.symm hpz), ← ho₁ bsz hbzf]; exact blkShape_setMem _ _ _ _
    choice := fun k _ => by
      show (storePtrMem Mr bp 0 q).choiceOf k = M.choiceOf k
      rw [setMem_choiceOf, hMr, mallocMem_choiceOf, setMem_choiceOf, hc₁]
    evs := ⟨pre ++ mallocEvs (BitVec.ofInt 64 (v * w)) p sp, by rw [hlog, List.append_assoc],
      hpre.append (AllocEvs.mallocEvs _ _ _)⟩
    same := fun h => absurd hlt h
    grown := fun _ => ⟨?_, q, M₁.next, p.toNat, hpc, ?_, by rw [hn₁]; exact Nat.le_refl _, ?_, hp16, ?_⟩
    dead := fun b hm => by
      obtain ⟨hb, h1, h2⟩ := hfl b hm
      simp only [Mem.isAlive]
      rw [hMb b (Nat.lt_of_lt_of_le hb hle) h1, setMem_blocks_ne h2, addCons_blocks, setMem_blocks_ne h1,
        setMem_blocks_ne h2]
      exact ⟨hd₁ b hm, hd₀ b hm⟩
    live := fun y hy hne => mallocLive_mallocEvs_of (hlv y hy hne) _ _ _ }
  · -- keeps₁: the written blocks are below `next`
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl) | hb
    · exact hbp
    · exact hbz
    · exact (hfl b hb).1
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    rw [setMem_blocks_ne hb.1.1, setMem_blocks_ne hb.1.2]; exact ho₀ b hb.2
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl) | hb
    · rw [← ho₀ _ hbpf, ← setMem_blocks_ne (b := bsz) (off := 0) (bs := (bytesOfInt 8 v).map AByte.int) hpz]
      exact blkShape_setMem _ _ _ _
    · rw [setMem_blocks_ne (Ne.symm hpz), ← ho₀ _ hbzf]; exact blkShape_setMem _ _ _ _
    · obtain ⟨-, h1, h2⟩ := hfl b hb
      rw [setMem_blocks_ne h1, setMem_blocks_ne h2]; exact hsh₀ b hb
  · -- grown: the size
    rw [cellVal_eqB (hMb bsz hbzM (Ne.symm hpz))]
    show cellVal (storeMem M₁ bsz 8 v) bsz 8 false 8 = some v
    rw [cellVal_storeMem' (cellAt_eqB (ho₁ bsz hbzf) hcz), wrapInt_ulong (Int.le_of_lt hv0) hv64]
  · exact (hhp.shape (shape_setMem _ _ _ _)).shape (shape_addCons _ _)
  · have e : (addCons (storePtrMem Mr bp 0 q) cs).blocks M₁.next = Mr.blocks M₁.next := by
      rw [addCons_blocks, setMem_blocks_ne (by rw [hn₁]; exact Ne.symm (Nat.ne_of_lt hbpM))]
    have := heapLive_eqB e hhb.1
    rwa [ofInt_toNat (Int.le_of_lt hvw0) hvw] at this
  · simp only [mallocEvs, hnz, ite_false]
    exact mallocLive_malloc _ _ _ _ _ _

theorem sameBut_freeEntry (m₀ M : Mem) (b : BlockId) : SameBut m₀ (freeEntry m₀ M b) := by
  unfold freeEntry; split
  · exact SameBut.update _ _ _
  · exact SameBut.refl _

theorem freeEntry_dead {m₀ M : Mem} {b : BlockId} {blk : Block} (hb : M.blocks b = some blk) :
    ¬ (freeEntry m₀ M b).isAlive b := by
  rintro ⟨blk', hb', hal⟩
  simp only [freeEntry, hb, Mem.update, ite_true, Option.some.injEq] at hb'
  subst hb'; simp [freedBlk] at hal

/-- **`DYNALLOC1`/`DYNALLOC2` on `Reach`** (module documentation): from
the heap mode's frame at the statement, of memory `M` and trace `log`,
`name_sz` (block `bsz`) holding `z` as the guard `g` reads it, and, if
`z ≠ 0` and `z < v`, `name` (block `bp`) pointing to the start of the
live heap block `bq` at the address `x`, live in the trace (`hfree`).
The calls' premises are `reach_vcg_freeStmt`'s at `M` and `log`
(`hfree`, its `hIc`/`hIr` among them) and
`reach_vcg_iteAllocNullStatic`'s at every memory `malloc` may be called
in (`DynMallocSite`). `I` is asked to be kept only by the calls' own
events: `free`'s call and its return at `log` (`hfree`), `malloc`'s call
and its return of an address `MallocAddr` allows, placed as
`MallocPlaced` says, at every trace (`hIcm`, `hIrm`), since `malloc` is
called at `log` or after `free`'s events. No premise lets any other
event, a lone return among them, into the trace. Every execution whose
calls return (`Reach.wait`) reaches the statement's end, at the frame
over some `m₁`, in `DynPost`. -/
theorem reach_vcg_dynalloc {m₀ M : Mem} {log : List Event} (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hrp : L.resolve A.unit name = some bp) (hrz : L.resolve A.unit szname = some bsz)
    (hdp : declVol ⟨L, A⟩ (.global name none) = false) (hdz : declVol ⟨L, A⟩ (.global szname none) = false)
    (hpt : ptrTy tP = true) (hap : accessOf L.target (L.enums A.unit) tP = some (.ptr, 8))
    (hzt : intTy tZ = true) (haz : accessOf L.target (L.enums A.unit) tZ = some (.int 8 false, 8))
    (hbp : bp < m₀.next) (hbz : bsz < m₀.next) (hpz : bp ≠ bsz) (hcp : CellAt M bp 8 8) (hcz : CellAt M bsz 8 8)
    (hshp : ∀ blk, M.blocks bp = some blk → blk.shared = false)
    (hshz : ∀ blk, M.blocks bsz = some blk → blk.shared = false)
    (hKp : ¬ K bp) (hKz : ¬ K bsz) (hK : ∀ b, K b → b < m₀.next)
    (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    {z v : Int} {w : Nat} (hv0 : 0 < v) (hw0 : 0 < w) (hvw : v * w < 2 ^ 64)
    {c g : Ast.Expr} (hc : pureVal ⟨L, A⟩ M c = some (if z < v then 1 else 0)) (hg : pureVal ⟨L, A⟩ M g = some z)
    {fF : Ast.Expr} {esF : Array Ast.Expr} {ftyF : FunType} {genF : Bool} {tyF : QualType} {catF : ValueCat}
    {lF : SrcPos} {bgf : BlockId}
    (hA : ∀ M₁, DynFreeSite A.unit ftyF esF M bp z M₁ → pureVal ⟨L, A⟩ M₁ eA = some v)
    (hftF : ftyF.ret.ty.nonAtomic = .void) (hfF : ∀ M', FnG ⟨L, A⟩ M' bgf fF (.src fF))
    (hrt : ftyM.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr tyM.ty = true) (htC : ∃ t, tC.ty = .pointer t) (hnl : NullE N)
    (hfM : ∀ M', FnG ⟨L, A⟩ M' bgm fM (.src fM))
    (hvM : ∀ M₂, DynMallocSite A.unit ftyF esF M bp bsz z v M₂ → argVals ⟨L, A⟩ M₂ esM.toList = some vsM)
    (habM : ∀ m m' abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) m ((argTys esM).zip vsM) m' abis →
      abis = [.mk 64 (BitVec.ofInt 64 (v * w))])
    {bq : BlockId} (hEf : E.contract "free" = Libc.free) (hEm : E.contract "malloc" = Libc.malloc)
    (hfree : z ≠ 0 → z < v → ∃ q nq x, ptrCellAt M bp 0 8 = some q ∧ HeapPtr M q bq ∧
      HeapLive M bq nq x.toNat ∧ Libc.mallocLive log x.toNat = true ∧ x ≠ 0 ∧ bq < m₀.next ∧ ¬ K bq ∧
      HeapNonEmpty M ∧ argVals ⟨L, A⟩ M esF.toList = some [.ptr q] ∧
      ExtOK L E A "free" ftyF bgf esF [.ptr q] M ∧
      (∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys esF).zip [.ptr q]) M abis →
        abis = [.mk 64 x]) ∧
      (∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp])) ∧
      (∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp)))
    (hmx : ∀ M₂, DynMallocSite A.unit ftyF esF M bp bsz z v M₂ → ExtOK L E A "malloc" ftyM bgm esM vsM M₂)
    (hIcm : ∀ s lg sp, I (s, lg) → I (s, lg ++ [.extCall "malloc" [.mk 64 (BitVec.ofInt 64 (v * w))] sp]))
    (hIrm : ∀ M₂, DynMallocSite A.unit ftyF esF M bp bsz z v M₂ → ∀ s lg sp hh p,
      MallocAddr (BitVec.ofInt 64 (v * w)) p →
      MallocPlaced (E.area (lg ++ [.extCall "malloc" [.mk 64 (BitVec.ofInt 64 (v * w))] sp]))
        (callMem L A M₂ "malloc" hh ftyM esM vsM) (BitVec.ofInt 64 (v * w)).toNat p.toNat →
      I (s, lg) → I (s, lg ++ mallocEvs (BitVec.ofInt 64 (v * w)) p sp))
    (hWf : ∀ c', FreeW c' → W c') (hWm : ∀ c', MallocW c' → W c')
    (hI : I (.stmt (dynallocS c g fF esF ftyF genF tyF catF lF szname tZ lZ eA tyA catA locA
      (allocNullE (.mk (.var (.global name none)) tP .lvalue lP) fM esM ftyM genM tyM catM lM cst fe' rp
        tC catC lC tA' catA' lA' N fe tyN catN locN) err) k A stk M, log))
    (hk : ∀ m₁ M' lg, FrB true L m₁ A S M' → (∀ b, K b → b < m₁.next) →
      DynPost m₀ M log bp bsz w v z bq m₁ M' lg →
      I (.stmt .null k A stk M', lg) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) I W Q (.stmt (dynallocS c g fF esF ftyF genF tyF catF lF szname tZ lZ eA tyA catA locA
      (allocNullE (.mk (.var (.global name none)) tP .lvalue lP) fM esM ftyM genM tyM catM lM cst fe' rp
        tC catC lC tA' catA' lA' N fe tyN catN locN) err) k A stk M, log) := by
  have hle := hF.base.chain.next_le
  have hvw0 : 0 < v * w := Int.mul_pos hv0 (by exact_mod_cast hw0)
  have hnz : BitVec.ofInt 64 (v * w) ≠ 0 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [ofInt_toNat (Int.le_of_lt hvw0) hvw] at this
    simp at this; omega
  refine reach_ite hIK hc hI (fun hc' hI => ?_) (fun hc' hI => ?_)
  · have hlt : z < v := by by_cases e : z < v <;> simp_all
    refine reach_block_nil hIK hI fun hI => ?_
    refine reach_nullSeq hIK hI fun hI => ?_
    refine reach_ite hIK hg hI (fun hz0 hI => ?_) (fun hz0 hI => ?_)
    · obtain ⟨q, nq, x, hpc, hq, hlv, hml, hx0, hbq, hKq, hne, hvF, hkf, habf, hIcf, hIrf⟩ := hfree hz0 hlt
      have hsq : ∀ b, (∀ blk, M.blocks b = some blk → blk.shared = false) → b ≠ bq := by
        rintro b hsh rfl
        obtain ⟨blk, hb, -, -, -, -, -, -, hs, -⟩ := hlv
        rw [hsh blk hb] at hs; cases hs
      have hfl : dynFreed z v bq = [bq] := by simp [dynFreed, hz0, hlt]
      refine reach_vcg_freeStmt hF hEf hkf hftF rfl habf hq hlv hml hx0 hbq hne hIK hI hIcf hIrf hWf (hfF M) hvF
        fun sp hh M₁ hret _ hF₁ hI => ?_
      have hsite : DynFreeSite A.unit ftyF esF M bp z M₁ := .inr ⟨hz0, q, bq, nq, x, hh, hpc, hq, hlv, hx0, hret⟩
      have hbp' := FreeRet.blocks_ne hret (hsq bp hshp)
      have hbz' := FreeRet.blocks_ne hret (hsq bsz hshz)
      refine dyn_tail hIK hF₁ hrp hrz hdp hdz hpt hap hzt haz (by simpa using hbp) (by simpa using hbz) hpz
        (cellAt_eqB hbp' hcp) (cellAt_eqB hbz' hcz) (by rw [hbp']; exact hshp) (by rw [hbz']; exact hshz) hKp hKz
        (by simpa using hK)
        (fun b blk hb hbb => hKl b blk hb (by rwa [FreeRet.blocks_ne hret (fun e => hKq (e ▸ hb))] at hbb))
        hnz (hA M₁ hsite) hrt hvd hvg htC hnl hfM (hvM _ ⟨M₁, hsite, rfl⟩) habM hEm (hmx _ ⟨M₁, hsite, rfl⟩)
        (fun _ _ h => hIcm _ _ _ h)
        (fun _ _ _ _ hp hpl h => hIrm _ ⟨M₁, hsite, rfl⟩ _ _ _ _ _ hp (hpl hnz) h) hWm
        hI ?_
      intro sp' hh' p q' Mr cs hret' hhp hhb hF' hpc' hI'
      refine hk _ _ _ hF' (by simpa using hK) ?_ hI'
      obtain ⟨blk, hb, -, -, -, ho, ha, he, hs, -⟩ := hlv
      have hb₀ : m₀.blocks bq = some blk := by rw [← hF.base.chain.blocks_lt hbq]; exact hb
      refine dynPost_grow hlt hv0 hw0 hvw hle (sameBut_freeEntry m₀ M bq) (fun b hn => ?_) (fun b hm => ?_)
        (fun b hm => ?_) hbp hbz hpz (FreeRet.next hret) (fun b hn => ?_) (FreeRet.choiceOf hret) rfl
        (AllocEvs.freeEvs _ _) (fun b hm => ?_) (fun b hm => ?_) (fun y hy hne => ?_) hcz hret' hhp hhb hpc'
      · rw [hfl] at hn
        exact freeEntry_blocks_ne (fun e => hn (by simp [e]))
      · rw [hfl] at hm
        simp only [List.mem_singleton] at hm; subst hm
        rw [hb₀]; unfold freeEntry; rw [hb]
        simp only [Mem.update, ite_true]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨⟨ho, hs, he⟩, rfl⟩⟩
      · rw [hfl] at hm
        simp only [List.mem_singleton] at hm; subst hm
        exact ⟨hbq, Ne.symm (hsq bp hshp), Ne.symm (hsq bsz hshz)⟩
      · rw [hfl] at hn
        exact FreeRet.blocks_ne hret (fun e => hn (by simp [e]))
      · rw [hfl] at hm
        simp only [List.mem_singleton] at hm; subst hm
        exact freeEntry_dead hb
      · rw [hfl] at hm
        simp only [List.mem_singleton] at hm; subst hm
        exact FreeRet.dead hret hx0
      · rw [mallocLive_freeEvs_ne _ _ _ fun e => hne bq (by rw [hfl]; simp) blk hb (by rw [ha, e])]
        exact hy
    · have hz0' : z = 0 := by simpa using hz0
      have hsite : DynFreeSite A.unit ftyF esF M bp z M := .inl ⟨hz0', rfl⟩
      have hfl : dynFreed z v bq = [] := by simp [dynFreed, hz0']
      refine dyn_tail hIK hF hrp hrz hdp hdz hpt hap hzt haz hbp hbz hpz hcp hcz hshp hshz hKp hKz hK hKl
        hnz (hA M hsite) hrt hvd hvg htC hnl hfM (hvM _ ⟨M, hsite, rfl⟩) habM hEm (hmx _ ⟨M, hsite, rfl⟩)
        (fun _ _ h => hIcm _ _ _ h)
        (fun _ _ _ _ hp hpl h => hIrm _ ⟨M, hsite, rfl⟩ _ _ _ _ _ hp (hpl hnz) h) hWm
        hI ?_
      intro sp' hh' p q' Mr cs hret' hhp hhb hF' hpc' hI'
      refine hk _ _ _ hF' (by simpa using hK) ?_ hI'
      refine dynPost_grow (pre := []) hlt hv0 hw0 hvw hle (SameBut.refl m₀) (fun _ _ => rfl) (fun b hm => ?_)
        (fun b hm => ?_) hbp hbz hpz rfl (fun _ _ => rfl) (fun _ => rfl) (by simp) .nil
        (fun b hm => by rw [hfl] at hm; cases hm) (fun b hm => by rw [hfl] at hm; cases hm) (fun y hy _ => by simpa using hy)
        hcz hret' hhp hhb hpc'
      · rw [hfl] at hm; cases hm
      · rw [hfl] at hm; cases hm
  · have hlt : ¬ z < v := by by_cases e : z < v <;> simp_all
    have hfl : dynFreed z v bq = [] := by simp [dynFreed, hlt]
    refine hk m₀ M log hF hK {
      next₁ := rfl
      old₁ := fun _ _ _ _ => rfl
      keeps₁ := fun hf => ⟨[], keepsOn_sameBut [] hf (SameBut.refl m₀) (fun b hb => ?_) (fun _ _ => rfl)
        (fun b _ => blkShape_refl _)⟩
      next_le := Nat.le_refl _
      old := fun _ _ _ _ _ => rfl
      shp := blkShape_refl _
      shs := blkShape_refl _
      choice := fun _ _ => rfl
      evs := ⟨[], by simp, .nil⟩
      same := fun _ => ⟨rfl, rfl, rfl⟩
      grown := fun h => absurd h hlt
      dead := fun b hm => by rw [hfl] at hm; cases hm
      live := fun y hy _ => hy } hI
    rw [hfl] at hb
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hbp
    · exact hbz

end

/-! ### `name = NULL;` -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x = e;` for an object or `void` pointer static `x`** of the unit
(`reach_vcg_assignStatic` for a pointer accessed with the `.ptr` chunk;
not a function pointer, `.fnPtr`), its block `b` below the frame's entry
memory's `next`,
its cell a writable slot of 8 bytes aligned to `al`, unshared and not
protected, `e` a pure pointer expression of pointer `q`: the frame holds
after the store with its entry memory written too (`FrB.setMem_lt`), at
the written memory. -/
theorem reach_vcg_assignStaticPtr (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sym : String} {b : BlockId}
    (hres : L.resolve A.unit sym = some b) (hd : declVol ⟨L, A⟩ (.global sym none) = false) {t : QualType}
    {lx : SrcPos} (ht : ptrTy t = true) {al : Nat} (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, al))
    (hs : SlotAt M b 0 8 al) (hb : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    (hKb : ¬ K b) {rhs : Ast.Expr} {q : Ptr} (hv : ptrVal ⟨L, A⟩ M rhs = some q) {ty : QualType} {cat : ValueCat}
    {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue lx) rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b 0 (ptrFrags q)) A S (VerifiedCC.Logic.setMem M b 0 (ptrFrags q)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b 0 (ptrFrags q)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b 0 (ptrFrags q)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue lx) rhs) ty cat loc)) k A stk M, log) :=
  have ha := asgL_ptr (X := ⟨L, A⟩) (lhs := .mk (.var (.global sym none)) t .lvalue lx) (locVal_var hres) (volFree_global hd) ht
    hacc hs hv
  reach_assignLStmt hIK ha hKb hI (h (hF.setMem_lt hb hsh 0 _ (ha.ambJoin hF.base.ok)))

/-- `NULL` converted to a pointer type: the null pointer. -/
theorem ptrVal_null {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (hd : ptrDst ty.ty = true) (he : ptrVal X m e = some (.addr 0)) :
    ptrVal X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc) = some (.addr 0) := by
  simp [ptrVal, he, hd]

/-- `0` converted to a pointer type: the null pointer. -/
theorem ptrVal_null0 {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (hd : ptrDst ty.ty = true) (hn : ptrVal X m e = none) (he : pureVal X m e = some 0) :
    ptrVal X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc) = some (.addr 0) := by
  simp [ptrVal, hn, hd, he]

end

/-! ### `DYNFREE` -/

/-- **`DYNFREE(name, name_sz)`** (nauty.h:1306),
`{ if (name) FREES(name); name = NULL; name_sz = 0; }`: the guard the
frontend's read of `name` (an lvalue conversion of the static), the
other leaves' syntax left free: the call, `NULL` (`eN`) and `0` (`e0`). -/
abbrev dynfreeS (lR : SrcPos) (cst fe : Bool) (rp : List ConvKind) (tg : QualType) (catg : ValueCat) (locg : SrcPos)
    (fF : Ast.Expr) (esF : Array Ast.Expr) (ftyF : FunType) (genF : Bool) (tyF : QualType)
    (catF : ValueCat) (lF : SrcPos) (name : String) (tP : QualType) (lP : SrcPos) (eN : Ast.Expr) (tyN : QualType)
    (catN : ValueCat) (locN : SrcPos) (szname : String) (tZ : QualType) (lZ : SrcPos) (e0 : Ast.Expr) (ty0 : QualType)
    (cat0 : ValueCat) (loc0 : SrcPos) : Stmt :=
  .block #[] #[.ite (.mk (.conv .lvalue (.mk (.var (.global name none)) tP .lvalue lR) cst fe rp) tg catg locg)
      (.expr (callGE fF esF ftyF genF tyF catF lF)) .null,
    .expr (.mk (.assign (.mk (.var (.global name none)) tP .lvalue lP) eN) tyN catN locN),
    .expr (.mk (.assign (.mk (.var (.global szname none)) tZ .lvalue lZ) e0) ty0 cat0 loc0)]

/-- `name` (block `bp`) set to the null pointer, then `name_sz` (block
`bsz`) to 0. -/
abbrev dynNullMem (M : Mem) (bp bsz : BlockId) : Mem :=
  VerifiedCC.Logic.setMem (storePtrMem M bp 0 (.addr 0)) bsz 0 ((bytesOfInt 8 0).map AByte.int)

/-- **What `DYNFREE` leaves**, from the entry memory `m₀`, the memory
`M` and the trace `log` at the statement, `fr` the freed blocks (none,
or the block `name` pointed to): the blocks of the entry memory `m₁` and
of the memory `M'` change only at the statics and the freed blocks (the
memory's `ambNext`, clock and call record may change), which are dead in
both, `next` is kept, every choice is kept, the trace is kept when
nothing is freed and grows by one `free` of the freed block's nonzero
address otherwise, `name` holds the null pointer and `name_sz` holds 0. -/
structure DynFreePost (m₀ M : Mem) (log : List Event) (bp bsz : BlockId) (fr : List BlockId) (m₁ M' : Mem)
    (lg : List Event) : Prop where
  next₁ : m₁.next = m₀.next
  old₁ : ∀ b, b ≠ bp → b ≠ bsz → b ∉ fr → m₁.blocks b = m₀.blocks b
  keeps₁ : Mem.Fresh m₀ → ∃ cs, KeepsOn m₀ m₁ ([bp, bsz] ++ fr) cs
  next_le : M.next ≤ M'.next
  old : ∀ b, b < M.next → b ≠ bp → b ≠ bsz → b ∉ fr → M'.blocks b = M.blocks b
  shp : BlkShape (M.blocks bp) (M'.blocks bp)
  shs : BlkShape (M.blocks bsz) (M'.blocks bsz)
  choice : ∀ k, k < M.ambNext → M'.choiceOf k = M.choiceOf k
  evs : ∃ evs, lg = log ++ evs ∧ AllocEvs evs
  null : ptrCellAt M' bp 0 8 = some (.addr 0)
  sz : cellVal M' bsz 8 false 8 = some 0
  next_eq : M'.next = M.next
  same : ∀ b, b ≠ bp → b ≠ bsz → b ∉ fr → M'.blocks b = M.blocks b
  dead : ∀ b ∈ fr, ¬ M'.isAlive b ∧ ¬ m₁.isAlive b
  trace : (fr = [] → lg = log) ∧
    ∀ b ∈ fr, ∃ x sp nq, lg = log ++ freeEvs x sp ∧ x ≠ 0 ∧ HeapLive M b nq x.toNat

/-- **The protected blocks are as they were** (`DynPost.keptK`), from
`DynFreePost.same`: no bound on the protected blocks is needed. -/
theorem DynFreePost.keptK {m₀ M : Mem} {log : List Event} {bp bsz : BlockId} {fr : List BlockId} {m₁ M' : Mem}
    {lg : List Event} (h : DynFreePost m₀ M log bp bsz fr m₁ M' lg) {K : BlockId → Prop} (hKp : ¬ K bp)
    (hKz : ¬ K bsz) (hKf : ∀ b ∈ fr, ¬ K b) : ∀ b, K b → M'.blocks b = M.blocks b := fun b hb =>
  h.same b (fun e => hKp (e ▸ hb)) (fun e => hKz (e ▸ hb)) (fun hm => hKf b hm hb)

/-- **`DynFreePost`**, from the memory `M₁` (`M` but for the freed
blocks `fr`) and the entry memory `m₀₁` (`m₀` but for them, each keeping
its shape) after the free site, the trace `log₁` grown from `log` by
`pre`. -/
theorem dynFreePost_of {m₀ M m₀₁ M₁ : Mem} {log log₁ pre : List Event} {bp bsz : BlockId} {fr : List BlockId}
    (hs₀ : SameBut m₀ m₀₁) (ho₀ : ∀ b, b ∉ fr → m₀₁.blocks b = m₀.blocks b)
    (hsh₀ : ∀ b ∈ fr, BlkShape (m₀.blocks b) (m₀₁.blocks b)) (hfl : ∀ b ∈ fr, b < m₀.next ∧ b ≠ bp ∧ b ≠ bsz)
    (hbp : bp < m₀.next) (hbz : bsz < m₀.next) (hpz : bp ≠ bsz)
    (hn₁ : M₁.next = M.next) (ho₁ : ∀ b, b ∉ fr → M₁.blocks b = M.blocks b)
    (hc₁ : ∀ k, M₁.choiceOf k = M.choiceOf k) (hlog : log₁ = log ++ pre) (hpre : AllocEvs pre)
    (hd₀ : ∀ b ∈ fr, ¬ m₀₁.isAlive b) (hd₁ : ∀ b ∈ fr, ¬ M₁.isAlive b)
    (htr : (fr = [] → pre = []) ∧ ∀ b ∈ fr, ∃ x sp nq, pre = freeEvs x sp ∧ x ≠ 0 ∧ HeapLive M b nq x.toNat)
    (hcp : CellAt M bp 8 8) (hcz : CellAt M bsz 8 8) :
    DynFreePost m₀ M log bp bsz fr (dynNullMem m₀₁ bp bsz) (dynNullMem M₁ bp bsz) log₁ := by
  have hbpf : bp ∉ fr := fun h => (hfl _ h).2.1 rfl
  have hbzf : bsz ∉ fr := fun h => (hfl _ h).2.2 rfl
  have hn₀ : m₀₁.next = m₀.next := by unfold SameBut at hs₀; rw [hs₀]
  have hcp₁ : CellAt M₁ bp 8 8 := cellAt_eqB (ho₁ bp hbpf) hcp
  have hcz₁ : CellAt (storePtrMem M₁ bp 0 (.addr 0)) bsz 8 8 :=
    cellAt_eqB (setMem_blocks_ne (Ne.symm hpz)) (cellAt_eqB (ho₁ bsz hbzf) hcz)
  refine {
    next₁ := by simp only [setMem_next]; exact hn₀
    old₁ := fun b h1 h2 h3 => by
      rw [setMem_blocks_ne h2, setMem_blocks_ne h1]; exact ho₀ b h3
    keeps₁ := fun hf => ⟨[], keepsOn_sameBut (X := dynNullMem m₀₁ bp bsz) [] hf ((hs₀.trans (SameBut.setMem _ _ _ _)).trans (SameBut.setMem _ _ _ _))
      (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)⟩
    next_le := by simp only [setMem_next, hn₁]; exact Nat.le_refl _
    old := fun b _ h1 h2 h3 => by rw [setMem_blocks_ne h2, setMem_blocks_ne h1]; exact ho₁ b h3
    shp := by
      rw [setMem_blocks_ne hpz, ← ho₁ bp hbpf]; exact blkShape_setMem _ _ _ _
    shs := by
      have e : (storePtrMem M₁ bp 0 (.addr 0)).blocks bsz = M.blocks bsz := by
        rw [setMem_blocks_ne (Ne.symm hpz)]; exact ho₁ bsz hbzf
      rw [← e]; exact blkShape_setMem _ _ _ _
    choice := fun k _ => by rw [setMem_choiceOf, setMem_choiceOf, hc₁]
    evs := ⟨pre, hlog, hpre⟩
    null := by
      rw [ptrCellAt_setMem_ne hpz]
      exact ptrCellAt_storePtrMem (slotAt_of_cellAt hcp₁).readAt _
    sz := by
      show cellVal (storeMem (storePtrMem M₁ bp 0 (.addr 0)) bsz 8 0) bsz 8 false 8 = some 0
      rw [cellVal_storeMem' hcz₁, wrapInt_ulong (Int.le_refl 0) (by decide)]
    next_eq := by simp only [setMem_next, hn₁]
    same := fun b h1 h2 h3 => by rw [setMem_blocks_ne h2, setMem_blocks_ne h1]; exact ho₁ b h3
    dead := fun b hm => by
      obtain ⟨-, h1, h2⟩ := hfl b hm
      simp only [Mem.isAlive]
      rw [setMem_blocks_ne h2, setMem_blocks_ne h1, setMem_blocks_ne h2, setMem_blocks_ne h1]
      exact ⟨hd₁ b hm, hd₀ b hm⟩
    trace := ⟨fun h => by rw [hlog, htr.1 h, List.append_nil], fun b hm => by
      obtain ⟨x, sp, nq, e, hx, hl⟩ := htr.2 b hm
      exact ⟨x, sp, nq, by rw [hlog, e], hx, hl⟩⟩ }
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl) | hb
    · exact hbp
    · exact hbz
    · exact (hfl b hb).1
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    rw [setMem_blocks_ne hb.1.2, setMem_blocks_ne hb.1.1]; exact ho₀ b hb.2
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (h | h) | hb
    · rw [h, setMem_blocks_ne hpz, ← ho₀ _ hbpf]; exact blkShape_setMem _ _ _ _
    · rw [h]
      have e : (storePtrMem m₀₁ bp 0 (.addr 0)).blocks bsz = m₀.blocks bsz := by
        rw [setMem_blocks_ne (Ne.symm hpz)]; exact ho₀ bsz hbzf
      rw [← e]; exact blkShape_setMem _ _ _ _
    · obtain ⟨-, h1, h2⟩ := hfl b hb
      rw [setMem_blocks_ne h2, setMem_blocks_ne h1]; exact hsh₀ b hb

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {A : Act} {S : List Scope} {k : Cont} {stk : List Frame}
  {name szname : String} {bp bsz : BlockId} {tP tZ : QualType} {lP lZ : SrcPos}
  {eN e0 : Ast.Expr} {tyN ty0 : QualType} {catN cat0 : ValueCat} {locN loc0 : SrcPos}
  {lR locg : SrcPos} {cst fe : Bool} {rp : List ConvKind} {tg : QualType} {catg : ValueCat}

/-- **The tail of `DYNFREE`**: `name = NULL; name_sz = 0;` and the
block's end, from a frame whose memory `M₁` has the statics as cells
below its entry memory's `next`. -/
theorem dynfree_tail {m₀₁ M₁ : Mem} {log₁ : List Event} (hIK : IKeep I K) (hF : FrB true L m₀₁ A S M₁)
    (hrp : L.resolve A.unit name = some bp) (hrz : L.resolve A.unit szname = some bsz)
    (hdp : declVol ⟨L, A⟩ (.global name none) = false) (hdz : declVol ⟨L, A⟩ (.global szname none) = false)
    (hpt : ptrTy tP = true) (hap : accessOf L.target (L.enums A.unit) tP = some (.ptr, 8))
    (hzt : intTy tZ = true) (haz : accessOf L.target (L.enums A.unit) tZ = some (.int 8 false, 8))
    (hbp : bp < m₀₁.next) (hbz : bsz < m₀₁.next) (hpz : bp ≠ bsz) (hcp : CellAt M₁ bp 8 8) (hcz : CellAt M₁ bsz 8 8)
    (hshp : ∀ blk, M₁.blocks bp = some blk → blk.shared = false)
    (hshz : ∀ blk, M₁.blocks bsz = some blk → blk.shared = false) (hKp : ¬ K bp) (hKz : ¬ K bsz)
    (hN : ∀ M', ptrVal ⟨L, A⟩ M' eN = some (.addr 0)) (h0 : ∀ M', pureVal ⟨L, A⟩ M' e0 = some 0)
    (hI : I (.stmt .null (.seq [.expr (.mk (.assign (.mk (.var (.global name none)) tP .lvalue lP) eN) tyN catN locN),
      .expr (.mk (.assign (.mk (.var (.global szname none)) tZ .lvalue lZ) e0) ty0 cat0 loc0)] (.endBlock [] k))
      A stk M₁, log₁))
    (hk : FrB true L (dynNullMem m₀₁ bp bsz) A S (dynNullMem M₁ bp bsz) →
      I (.stmt .null k A stk (dynNullMem M₁ bp bsz), log₁) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (dynNullMem M₁ bp bsz), log₁)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.seq [.expr (.mk (.assign (.mk (.var (.global name none)) tP .lvalue lP) eN) tyN catN locN),
        .expr (.mk (.assign (.mk (.var (.global szname none)) tZ .lvalue lZ) e0) ty0 cat0 loc0)] (.endBlock [] k))
        A stk M₁, log₁) := by
  refine reach_nullSeq hIK hI fun hI => ?_
  refine reach_vcg_assignStaticPtr hIK hF hrp hdp hpt hap (slotAt_of_cellAt hcp) hbp hshp hKp (hN _) hI
    fun hF₂ hI => ?_
  refine reach_nullSeq hIK hI fun hI => ?_
  refine reach_vcg_assignStatic hIK hF₂ hrz hdz hzt haz (slotAt_setMem (slotAt_of_cellAt hcz)) (by simpa using hbz)
    (by rw [setMem_blocks_ne (Ne.symm hpz)]; exact hshz) hKz (h0 _) hI fun hF₃ hI => ?_
  refine reach_nullSeqEnd hIK hI fun hI => ?_
  exact reach_vcg_endNil hIK hI fun hI => hk hF₃ hI

/-- **`DYNFREE(name, name_sz)` on `Reach`** (`dynfreeS`): from the heap
mode's frame at the statement, of memory `M` and trace `log`, `name`
(block `bp`) holding the null pointer, or the integer 0 (the startup's
zero bytes: its read draws an identifier, `reach_vcg_iteZeroPtr`), both
with nothing freed (`fr = []`), or the start `q` of the live heap block
`bq` at the address `x`, live in the trace, with `free`'s premises
(`reach_vcg_freeStmt`'s, its `hIc`/`hIr` among them, at `M` and
`log`) (`fr = [bq]`). Every execution whose call returns (`Reach.wait`)
reaches the statement's end, at the frame over some `m₁`, in
`DynFreePost`. -/
theorem reach_vcg_dynfree {m₀ M : Mem} {log : List Event} (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    (hrp : L.resolve A.unit name = some bp) (hrz : L.resolve A.unit szname = some bsz)
    (hdp : declVol ⟨L, A⟩ (.global name none) = false) (hdz : declVol ⟨L, A⟩ (.global szname none) = false)
    (hpt : ptrTy tP = true) (hap : accessOf L.target (L.enums A.unit) tP = some (.ptr, 8))
    (hzt : intTy tZ = true) (haz : accessOf L.target (L.enums A.unit) tZ = some (.int 8 false, 8))
    (hbp : bp < m₀.next) (hbz : bsz < m₀.next) (hpz : bp ≠ bsz) (hcp : CellAt M bp 8 8) (hcz : CellAt M bsz 8 8)
    (hshp : ∀ blk, M.blocks bp = some blk → blk.shared = false)
    (hshz : ∀ blk, M.blocks bsz = some blk → blk.shared = false)
    (hKp : ¬ K bp) (hKz : ¬ K bsz) (hK : ∀ b, K b → b < m₀.next)
    (hN : ∀ M', ptrVal ⟨L, A⟩ M' eN = some (.addr 0)) (h0 : ∀ M', pureVal ⟨L, A⟩ M' e0 = some 0)
    {fF : Ast.Expr} {esF : Array Ast.Expr} {ftyF : FunType} {genF : Bool} {tyF : QualType} {catF : ValueCat}
    {lF : SrcPos} {bgf : BlockId} (hftF : ftyF.ret.ty.nonAtomic = .void) (hfF : FnG ⟨L, A⟩ M bgf fF (.src fF))
    (hEf : E.contract "free" = Libc.free) {fr : List BlockId}
    (hq : (ptrCellAt M bp 0 8 = some (.addr 0) ∧ fr = []) ∨ (cellValAt M bp 0 8 false 8 = some 0 ∧ fr = []) ∨
      ∃ q bq nq x, fr = [bq] ∧ ptrCellAt M bp 0 8 = some q ∧ HeapPtr M q bq ∧ HeapLive M bq nq x.toNat ∧
      Libc.mallocLive log x.toNat = true ∧ x ≠ 0 ∧ bq < m₀.next ∧ ¬ K bq ∧ HeapNonEmpty M ∧
      argVals ⟨L, A⟩ M esF.toList = some [.ptr q] ∧ ExtOK L E A "free" ftyF bgf esF [.ptr q] M ∧
      (∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys esF).zip [.ptr q]) M abis →
        abis = [.mk 64 x]) ∧
      (∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp])) ∧
      (∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp)))
    (hWf : ∀ c', FreeW c' → W c')
    (hI : I (.stmt (dynfreeS lR cst fe rp tg catg locg fF esF ftyF genF tyF catF lF name tP lP eN tyN catN locN szname
      tZ lZ e0 ty0 cat0 loc0) k A stk M, log))
    (hk : ∀ m₁ M' lg, FrB true L m₁ A S M' → (∀ b, K b → b < m₁.next) →
      DynFreePost m₀ M log bp bsz fr m₁ M' lg →
      I (.stmt .null k A stk M', lg) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', lg)) :
    Reach (openLTS L E) I W Q
      (.stmt (dynfreeS lR cst fe rp tg catg locg fF esF ftyF genF tyF catF lF name tP lP eN tyN catN locN szname
        tZ lZ e0 ty0 cat0 loc0) k A stk M, log) := by
  refine reach_block_nil hIK hI fun hI => ?_
  refine reach_nullSeq hIK hI fun hI => ?_
  rcases hq with ⟨hpc, rfl⟩ | ⟨hz, rfl⟩ | ⟨q, bq, nq, x, rfl, hpc, hq, hlv, hml, hx0, hbq, hKq, hne, hvF, hkf, habf, hIcf, hIrf⟩
  · refine reach_vcg_itePtr hIK hF (ptrv_static hrp hpt hdp hap hpc) (truth_null M) hI fun hF hI => ?_
    refine dynfree_tail hIK hF hrp hrz hdp hdz hpt hap hzt haz hbp hbz hpz hcp hcz hshp hshz hKp hKz hN h0 hI
      fun hF' hI' => ?_
    refine hk _ _ _ hF' (by simpa using hK) ?_ hI'
    exact dynFreePost_of (pre := []) (SameBut.refl m₀) (fun _ _ => rfl) (fun b hm => by cases hm)
      (fun b hm => by cases hm) hbp hbz hpz rfl (fun _ _ => rfl) (fun _ => rfl) (by simp) .nil
      (fun b hm => by cases hm) (fun b hm => by cases hm) ⟨fun _ => rfl, fun b hm => by cases hm⟩ hcp hcz
  · obtain ⟨q₀, ht, hv⟩ := ptrTy_ty hpt
    refine reach_vcg_iteZeroPtr hIK hF ht hv hdp hap (by simp [refBlock, hrp]) hz hI fun hF hI => ?_
    refine dynfree_tail hIK hF hrp hrz hdp hdz hpt hap hzt haz hbp hbz hpz hcp hcz hshp hshz hKp hKz hN h0 hI
      fun hF' hI' => ?_
    refine hk _ _ _ hF' (by simpa using hK) ?_ hI'
    exact dynFreePost_of (M₁ := M.bumpAmb) (pre := []) (SameBut.refl m₀) (fun _ _ => rfl) (fun b hm => by cases hm)
      (fun b hm => by cases hm) hbp hbz hpz rfl (fun _ _ => rfl) (fun _ => rfl) (by simp) .nil
      (fun b hm => by cases hm) (fun b hm => by cases hm) ⟨fun _ => rfl, fun b hm => by cases hm⟩ hcp hcz
  · obtain ⟨blk, hb, hal, -⟩ := id hlv
    refine reach_vcg_itePtr hIK hF (ptrv_static hrp hpt hdp hap hpc) (truth_heapPtr hq ⟨blk, hb, hal⟩) hI fun hF hI => ?_
    have hsq : ∀ b, (∀ blk, M.blocks b = some blk → blk.shared = false) → b ≠ bq := by
      rintro b hsh rfl
      obtain ⟨blk, hb, -, -, -, -, -, -, hs, -⟩ := hlv
      rw [hsh blk hb] at hs; cases hs
    refine reach_vcg_freeStmt hF hEf hkf hftF rfl habf hq hlv hml hx0 hbq hne hIK hI hIcf hIrf hWf hfF hvF
      fun sp hh M₁ hret _ hF₁ hI => ?_
    have hbp' := FreeRet.blocks_ne hret (hsq bp hshp)
    have hbz' := FreeRet.blocks_ne hret (hsq bsz hshz)
    refine dynfree_tail hIK hF₁ hrp hrz hdp hdz hpt hap hzt haz (by simpa using hbp) (by simpa using hbz) hpz
      (cellAt_eqB hbp' hcp) (cellAt_eqB hbz' hcz) (by rw [hbp']; exact hshp) (by rw [hbz']; exact hshz) hKp hKz
      hN h0 hI fun hF' hI' => ?_
    refine hk _ _ _ hF' (by simpa using hK) ?_ hI'
    obtain ⟨blk, hb, -, -, -, ho, -, he, hs, -⟩ := id hlv
    have hb₀ : m₀.blocks bq = some blk := by rw [← hF.base.chain.blocks_lt hbq]; exact hb
    refine dynFreePost_of (sameBut_freeEntry m₀ M bq) (fun b hn => ?_) (fun b hm => ?_) (fun b hm => ?_) hbp hbz hpz
      (FreeRet.next hret) (fun b hn => ?_) (FreeRet.choiceOf hret) rfl (AllocEvs.freeEvs _ _)
      (fun b hm => ?_) (fun b hm => ?_) ⟨fun h => (by cases h), fun b hm => ?_⟩ hcp hcz
    · exact freeEntry_blocks_ne (fun e => hn (by simp [e]))
    · simp only [List.mem_singleton] at hm; subst hm
      rw [hb₀]; unfold freeEntry; rw [hb]
      simp only [Mem.update, ite_true]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨⟨ho, hs, he⟩, rfl⟩⟩
    · simp only [List.mem_singleton] at hm; subst hm
      exact ⟨hbq, Ne.symm (hsq bp hshp), Ne.symm (hsq bsz hshz)⟩
    · exact FreeRet.blocks_ne hret (fun e => hn (by simp [e]))
    · simp only [List.mem_singleton] at hm; subst hm
      exact freeEntry_dead hb
    · simp only [List.mem_singleton] at hm; subst hm
      exact FreeRet.dead hret hx0
    · simp only [List.mem_singleton] at hm; subst hm
      exact ⟨x, sp, nq, rfl, hx0, hlv⟩

end

end VerifiedCC.Logic.VCG
