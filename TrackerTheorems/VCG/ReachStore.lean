/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachMember

/-!
# Stores into any block the frame does not track

`reach_vcg_assignLt` stores into a block below the frame's entry
memory's `next` that is not shared. The rules here store into any block
that is no slot of the frame but an object slot's (`FrB.setMemAt`): a
static or a caller's object, shared or not, the environment's heap
(`malloc`'s blocks, `HeapBlock`), an object slot (`Lay.obj`), each write
keeping the memory sound (`StoreOK`: the block is not shared, or the
bytes written are integers, or pointer fragments naming shared blocks
with an address). The frame is carried with its entry memory written
too, and the continuation runs at the written memory itself, so a proof
reads the stored value back from it.

* `StoreOK.encode_int`, `StoreOK.encode_ptr`: an assignment's bytes.
* `reach_vcg_assignAt`, `reach_vcg_assignAggAt` (any such block),
  `reach_vcg_assignHeap`, `reach_vcg_assignAggHeap` (the environment's
  heap), `reach_vcg_assignObj`, `reach_vcg_assignAggObj` (an object slot);
  `reach_vcg_assignSlotL`, through a general lvalue into an integer or
  pointer slot's block, the slot taking the value written.
* `reach_vcg_initNoneObj`: `T x;` with no initialiser, `x` an object
  slot holding a composite.

The heap rules take a store into a heap block named by a literal block
pointer (`.blk b off`). A store through a cell holding an ambiguous
`malloc` result (`.amb`), for an integer, is `reach_vcg_assignHHeapInt`'s
(`HeapAssign.lean`): the view-lift twin, whose location is literal in
the view (`hview`). The store records a new choice only when its real
location is a raw ambiguity with no choice recorded; a pointer step by
a positive offset (`q[1]`) records it earlier, and an already-committed
ambiguity needs none.

None is `@[c_stmt]`: `StoreOK`, the block's kind and `¬ K b` are the
caller's facts.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **An integer's bytes may be stored anywhere.** -/
theorem StoreOK.encode_int {M : Mem} {b : BlockId} {c : Chunk} {v : Int} {bs : List AByte}
    (h : Mem.encode c (.int v) = some bs) : StoreOK M b bs := by
  cases c <;> simp only [Mem.encode, Option.some.injEq] at h <;> (try subst h) <;> (try exact StoreOK.ints)
  all_goals cases h

/-- **A pointer's bytes may be stored anywhere** when the blocks it names
are shared and have an address. -/
theorem StoreOK.encode_ptr {M : Mem} {b : BlockId} {c : Chunk} {p : Ptr} {bs : List AByte}
    (h : Mem.encode c (.ptr p) = some bs)
    (hp : ∀ b₀, PtrBlock p b₀ → ∃ blk₀, M.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true) :
    StoreOK M b bs := by
  refine .inr fun x hx q k e b₀ hq => ?_
  cases c <;> simp only [Mem.encode, Option.some.injEq] at h <;> (try cases h)
  all_goals
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    cases e
    exact hp b₀ hq

/-- **A block pointer's bytes join any memory**: they hold no
ambiguity (`AmbJoin`). -/
theorem AmbJoin.encode_blk {M : Mem} {c : Chunk} {b : BlockId} {o : Nat} {sb : PtrSub} {bs : List AByte}
    (h : Mem.encode c (.ptr (.blk b o sb)) = some bs) : AmbJoin M (BytesAmb bs) :=
  AmbJoin.none fun _ _ _ ⟨_, _, hm⟩ => by
    cases c <;> simp only [Mem.encode, Option.some.injEq] at h <;> (try cases h)
    all_goals
      obtain ⟨i, -, e⟩ := List.mem_map.mp hm
      cases e

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`lhs = rhs;` into a block no slot of the frame but an object
slot's**, the write keeping the memory sound and the block not protected:
the frame holds after it, made on both sides, at the written memory. -/
theorem reach_vcg_assignAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off : Nat}
    {c : Chunk} {al : Nat} {w : Val} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs b off c al w bs)
    (hst : StoreOK M b bs) (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_assignLStmt hIK ha hKb hI (h (hF.setMemAt hst hs off (ha.ambJoin hF.base.ok)) (by simpa using hK))

/-- **A structure assignment `lhs = src;` into a block no slot of the
frame but an object slot's** (`reach_vcg_assignAt`). -/
theorem reach_vcg_assignAggAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs src : Ast.Expr}
    {b off b' off' n al : Nat} {bs : List AByte} (ha : AsgAgg ⟨L, A⟩ M lhs src b off b' off' n al bs)
    (hst : StoreOK M b bs) (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al) {cst fe : Bool}
    {rp : List ConvKind} {ty ty' : QualType} {rc cat : ValueCat} {rl loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log) :=
  reach_assignAggStmt hIK ha hKb hI
    (h (hF.setMemAt hst hs off (hF.base.ok.ambJoin_read ha.read ha.bytes)) (by simpa using hK))

/-- No slot's block is a block of the environment's heap. -/
theorem FrB.heap_ne (hF : FrB heap L m₀ A S M) {b : BlockId} (hh : HeapBlock M b) :
    ∀ s ∈ flat S, s.b ≠ b := fun s hs e => by
  obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s hs
  obtain ⟨-, hsh⟩ := hF.base.chain.live hck h1 h2
  obtain ⟨blk, hb, -, hs', -⟩ := hh
  rw [← e] at hb
  rw [hsh blk hb] at hs'; cases hs'

/-- A block of the environment's heap is below the memory's `next`. -/
theorem FrB.heap_lt (hF : FrB heap L m₀ A S M) {b : BlockId} (hh : HeapBlock M b) : b < M.next := by
  obtain ⟨blk, hb, -⟩ := hh
  refine Nat.lt_of_not_le fun hle => ?_
  rw [hF.base.ok.fresh b hle] at hb; cases hb

/-- A block of the environment's heap is in no open scope's range (a
scope's blocks are private). -/
theorem FrB.heap_notScope (hF : FrB heap L m₀ A S M) {b : BlockId} (hh : HeapBlock M b) {c n : Nat}
    (hc : (c, n) ∈ bounds S) : b ∉ List.range' c n := fun hm => by
  rw [List.mem_range'_1] at hm
  obtain ⟨-, hsh⟩ := hF.base.chain.live hc hm.1 hm.2
  obtain ⟨blk, hb, -, hs, -⟩ := hh
  rw [hsh blk hb] at hs; cases hs

/-- No slot's block is a block of the environment's heap, in the form
`reach_vcg_assignAt` takes. -/
theorem FrB.heap_notSlot (hF : FrB heap L m₀ A S M) {b : BlockId} (hh : HeapBlock M b) :
    ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al := fun s hs e => absurd e (hF.heap_ne hh s hs)

/-- An object slot's block is that slot's alone. -/
theorem FrB.obj_slot (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n al : Nat}
    (hlay : s.lay = .obj n al) : ∀ t ∈ flat S, t.b = s.b → ∃ n al, t.lay = .obj n al := fun t ht e => by
  have := slot_eq_of_b hF.base.nodup ht (lookL_mem hl).1 e
  subst this; exact ⟨n, al, hlay⟩

/-- An object slot's block is not shared. -/
theorem FrB.obj_storeOK (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    (bs : List AByte) : StoreOK M s.b bs := by
  obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s (lookL_mem hl).1
  exact .inl (hF.base.chain.live hck h1 h2).2

/-- **`lhs = rhs;` into a block of the environment's heap**
(`reach_vcg_assignAt`). -/
theorem reach_vcg_assignHeap (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off : Nat}
    {c : Chunk} {al : Nat} {w : Val} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs b off c al w bs)
    (hh : HeapBlock M b) (hst : StoreOK M b bs)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignAt hIK hF ha hst (hF.heap_notSlot hh) hKb hK hI h

/-- **A structure assignment into a block of the environment's heap**. -/
theorem reach_vcg_assignAggHeap (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs src : Ast.Expr}
    {b off b' off' n al : Nat} {bs : List AByte} (ha : AsgAgg ⟨L, A⟩ M lhs src b off b' off' n al bs)
    (hh : HeapBlock M b) (hst : StoreOK M b bs) {cst fe : Bool}
    {rp : List ConvKind} {ty ty' : QualType} {rc cat : ValueCat} {rl loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off bs), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log) :=
  reach_vcg_assignAggAt hIK hF ha hst (hF.heap_notSlot hh) hKb hK hI h

/-- **`lhs = rhs;` into an object slot's block** (a member of a local
structure, an element of a local array): the block is the unit's own,
not shared and not protected (`Fr.notK`). -/
theorem reach_vcg_assignObj (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n al' : Nat} (hlay : s.lay = .obj n al') {lhs rhs : Ast.Expr} {off : Nat}
    {c : Chunk} {al : Nat} {w : Val} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs s.b off c al w bs)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ s.b off bs) A S (VerifiedCC.Logic.setMem M s.b off bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ s.b off bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignAt hIK hF ha (hF.obj_storeOK hl bs) (hF.obj_slot hl hlay) (hF.notK hK hl) hK hI h

/-- **A structure assignment into an object slot's block**. -/
theorem reach_vcg_assignAggObj (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n₀ al₀ : Nat} (hlay : s.lay = .obj n₀ al₀) {lhs src : Ast.Expr}
    {off b' off' n al : Nat} {bs : List AByte} (ha : AsgAgg ⟨L, A⟩ M lhs src s.b off b' off' n al bs)
    {cst fe : Bool} {rp : List ConvKind} {ty ty' : QualType} {rc cat : ValueCat} {rl loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ s.b off bs) A S (VerifiedCC.Logic.setMem M s.b off bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ s.b off bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b off bs), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log) :=
  reach_vcg_assignAggAt hIK hF ha (hF.obj_storeOK hl bs) (hF.obj_slot hl hlay) (hF.notK hK hl) hK hI h

/-- **`lhs = rhs;` through a general lvalue into a slot's block**
(`*q = v` with `q = &x`, naugraph.c:414): the slot takes the value `v`
the written block holds (`FrB.setMem`); the slot is not protected
(`Fr.notK`). -/
theorem reach_vcg_assignSlotL (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {lhs rhs : Ast.Expr} {off : Nat} {c : Chunk} {al : Nat} {w : Val} {bs : List AByte}
    (ha : AsgL ⟨L, A⟩ M lhs rhs s.b off c al w bs) {v : SV}
    (hv : SVOK (VerifiedCC.Logic.setMem M s.b off bs) s.b s.lay v)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L m₀ A (upd S x v) (VerifiedCC.Logic.setMem M s.b off bs) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  have hx : s.x = x := (lookL_mem hl).2
  have hl' : look S s.x = some s := hx ▸ hl
  exact reach_assignLStmt hIK ha (hF.notK hK hl) hI (h (hx ▸ hF.setMem hl' off bs hv (ha.ambJoin hF.base.ok)))

/-- **A declaration with no initialiser of an object holding a
composite** (`struct S s;`, an array of structures): every execution goes
on from the object's `n` bytes all zero (`initAgg`, then `initNil`) or all
indeterminate (`initIndet`), the block not protected. -/
theorem reach_initNoneComp (hIK : IKeep I K) {x : String} {a : Act} {m : Mem} {b : BlockId} {lv : LocalVar}
    {n al : Nat} (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) (hc : CellAt m b n al)
    (hK : ¬ K b) (hI : I (.stmt (.init x #[]) k a stk m, log))
    (h : ∀ z : AByte, z = .int 0 ∨ z = .undef →
      I (.stmt .null k a stk (VerifiedCC.Logic.setMem m b 0 (List.replicate n z)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (VerifiedCC.Logic.setMem m b 0 (List.replicate n z)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[]) k a stk m, log) := by
  obtain ⟨blk, hblk, hok⟩ := hc
  have hal : blk.alive = true := hok.2.1
  have hsz : n ≤ blk.size := hok.2.2.2.1
  have hset : ∀ z : AByte, m.update b (Mem.setBytes blk 0 (List.replicate n z)) =
      VerifiedCC.Logic.setMem m b 0 (List.replicate n z) := fun z => by
    unfold VerifiedCC.Logic.setMem; rw [hblk]
  refine reach_silent hI ⟨_, .initIndet hb hlv hn hblk hal hsz⟩ (fun l st hs => by cases hs <;> rfl) ?_
  intro st hs
  cases hs with
  | initS hb' hlv' hc' =>
    rw [hlv] at hlv'; cases hlv'
    simp [hcomp, wholeInit] at hc'
  | initAgg hb' hlv' hc' hw hn' hblk' hal' hsz' =>
    rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; rw [hn] at hn'; cases hn'
    rw [hblk] at hblk'; cases hblk'
    rw [hset]
    have hk := Kept.setMem (K := K) (m := m) hK 0 (List.replicate n (.int 0))
    refine Only.reachSame hIK ⟨.initNil, by intro l st hs; cases hs <;> simp_all⟩ rfl rfl
      (hIK.of_kept rfl hI rfl hk (HeapSame.setMem _ _ _ _).ok) (h _ (.inl rfl))
  | initIndet hb' hlv' hn' hblk' hal' hsz' =>
    rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; rw [hn] at hn'; cases hn'
    rw [hblk] at hblk'; cases hblk'
    rw [hset]
    exact h _ (.inr rfl) (hIK.of_kept rfl hI rfl (Kept.setMem hK _ _) (HeapSame.setMem _ _ _ _).ok)

/-- **`T x;` for an object slot `x` holding a composite**
(`struct S s;`): the continuation runs at the memory of either of the
object's initialisations (its bytes all zero or all indeterminate), the
frame holding there with the slot of no value known (`reach_vcg_initNone`,
for `holdsComp = true`). -/
theorem reach_vcg_initNoneObj (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n al : Nat} (hlay : s.lay = .obj n al) {lv : LocalVar} (hlv : A.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = true)
    (hn : objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.init x #[]) k A stk M, log))
    (h : ∀ z : AByte, z = .int 0 ∨ z = .undef →
      FrB heap L m₀ A (upd S x .undef) (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[]) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hOK := hF.base.slots s (by simpa [flat] using hs)
  have hcell : CellAt M s.b n al := by have := hOK.val; rw [hlay] at this; exact this.objCell
  refine reach_initNoneComp hIK hOK.loc hlv hcomp hn hcell hnk hI fun z hz hI' => h z hz ?_ hI'
  have hv : SVOK (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)) s.b s.lay .undef := by
    rw [hlay]; exact cellAt_setMem hcell
  exact hF.setMem hl 0 _ hv (AmbJoin.noFrag fun x hx p k e => by
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx; rcases hz with rfl | rfl <;> cases e)

end

end VerifiedCC.Logic.VCG
