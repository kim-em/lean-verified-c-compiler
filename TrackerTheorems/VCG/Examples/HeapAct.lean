/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapWrap
import TrackerTheorems.VCG.Examples.RdAsgCmp
import TrackerTheorems.VCG.AllocStatic

/-!
# A concrete activation with local slots over the environment's heap

For `VCG/HeapWrap.lean` and `reach_vcg_iteRdAsgCmp` (`VCG/RdAsgCmp.lean`)
in the heap mode's frame (`FrB true`). `wM` is a concrete memory: the
caller's row `g` (block 0, words 6 and 5) and `workset` (block 1, a block
of the environment's heap, words 7 and 3), sound (`wM_ok`). A function
with parameters `set1`, `set2` (`set *`), `x` (`unsigned long`) and `p`
(`unsigned long *`) is entered on it (`FrB.entry`): its slots are blocks
2 to 5, `set1` at `workset`'s second word, `set2` at `g`'s, `x` 0, `p`
one past `workset`.

* **Two frames.** `reuse_frame`: the entry memory `wM`, `workset` below
  its `next` (a `DYNALLOC1` that keeps its block). `grow_frame`: the
  entry memory `gM` (`g` only), `workset` allocated after it, at its
  `next` (a growing `DYNALLOC1`; the link `keepsH_grow` is synthetic, as
  `HeapWrap.lean`'s, not `envAlloc`'s). `act_reuse` and `act_grow` give
  each with `workset` a heap block and its side of `next`.
* **naugraph.c:269, reconstructed** (`refineAt`): the test's condition
  (`RdAsgCmpEx.cond`) with `x` an `unsigned long` parameter (the frozen
  tree spells its type `setword`), by `reach_vcg_iteRdAsgCmp` on either
  frame. The condition's evaluation and frame premises are discharged
  from the activation; the invariant (`hIK`, `hI`), the protected blocks'
  bound (`hK`) and the continuation are the caller's. `3 & 5 = 1`, the
  `then` branch, both pointers moved to byte 16, `x` 1, and `workset`'s
  word still 3 after the test (`KeptOut`).
* **Stores patterned on `workperm[nnt++] = i;` and `EMPTYSET0`'s
  `*--es_ = 0;`** (`asgIncAt`, `asgPIncAt`): `reach_vcg_asgIncHeap` and
  `reach_vcg_asgPIncHeap` on either frame, an unsigned 8-byte slot (`x`,
  `p`) and element (nauty's `nnt` and `workperm` are `int`), the operator
  and right operand left to `S`. The slot, the element's heap block and
  the store's bytes' `StoreOK` (`storeOK_int`) are discharged from the
  activation; `IAS.OK` and `PAS.OK`'s evaluation premises, the element
  block's not being protected (`hKo`) and the invariant are the
  caller's.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapAct

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The memory before the activation -/

/-- The caller's array `g`'s row (block 0): two `unsigned long` words,
6 and 5, private to the program. -/
def gblk : Block where
  size := 16
  align := 8
  contents := fun i => if i = 0 then .int 6 else if i = 8 then .int 5 else .int 0
  alive := true
  addr := none
  exposed := false
  born := 0
  died := none
  shared := false
  kind := .object true
  owner := .unit
  ty := .unknown
  regLike := false

/-- `workset` (block 1), a block of the environment's heap: two words, 7
and 3. -/
def wblk : Block where
  size := 16
  align := 16
  contents := fun i => if i = 0 then .int 7 else if i = 8 then .int 3 else .int 0
  alive := true
  addr := some 4096
  exposed := true
  born := 1
  died := none
  shared := true
  kind := .object true
  owner := .envHeap
  ty := .unknown
  regLike := false

/-- The caller's memory with `g` only. -/
def gM : Mem := { Mem.empty with blocks := fun b => if b = 0 then some gblk else none, next := 1, clock := 1 }

/-- `gM` with `workset` allocated. -/
def wBlocks (b : BlockId) : Option Block := if b = 0 then some gblk else if b = 1 then some wblk else none

def wM : Mem := { Mem.empty with blocks := wBlocks, next := 2, clock := 2 }

theorem wM_blocks {b : BlockId} {blk : Block} (h : wM.blocks b = some blk) :
    (b = 0 ∧ blk = gblk) ∨ (b = 1 ∧ blk = wblk) := by
  simp only [wM, wBlocks] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · cases h

theorem wM_fresh : Mem.Fresh wM := fun b hb => by
  have h0 : b ≠ 0 := fun e => by simp [wM, e] at hb
  have h1 : b ≠ 1 := fun e => by simp [wM, e] at hb
  simp [wM, wBlocks, h0, h1]

theorem wM_noAmb (b₁ b₂ j : Nat) : ¬ wM.AmbAt b₁ b₂ j := by
  rintro (⟨b, blk, i, s, k, h, -, -, -, hc⟩ | ⟨c, hc, -⟩ | ⟨f, h, cs, hf, -⟩)
  · rcases wM_blocks h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp only [gblk, wblk] at hc <;> split at hc <;>
      first | cases hc | (split at hc <;> cases hc)
  · cases hc
  · cases hf

/-- The placement `wM_ok`'s witness takes: `g` (no address recorded) at
8192, `workset` at its recorded address 4096. -/
def wPl (b : BlockId) : Nat := if b = 0 then 8192 else 4096

theorem wM_ok : MemOK wM := by
  constructor
  · refine ⟨wM_fresh, fun b blk h _ => ?_, wPl, ?_, ?_, ?_⟩
    · rcases wM_blocks h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    · intro b blk h
      rcases wM_blocks h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha⟩
      · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
    · intro b b' blk blk' hne h h' _ _
      rcases wM_blocks h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases wM_blocks h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · right; decide
      · left; decide
      · exact absurd rfl hne
    · intro c hc; cases hc
  · intro b blk d h hd; rcases wM_blocks h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hd
  · intro c hc; cases hc
  · intro b blk h hx; rcases wM_blocks h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · cases hx
    · rfl
  · intro b blk i p h hs hi hw
    rcases wM_blocks h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · cases hs
    · exfalso
      have hc : ∃ v, wblk.contents (i + 0) = .int v := by
        simp only [wblk]; split
        · exact ⟨_, rfl⟩
        · split <;> exact ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := hc
      simp only [Mem.getBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, hv] at hw
      simp [Mem.wholePtr] at hw
  · intro b blk i p k h _ _ _ hc
    rcases wM_blocks h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp only [gblk, wblk] at hc <;> split at hc <;>
      first | cases hc | (split at hc <;> cases hc)
  · exact ⟨fun k _ j hj => hj, fun b₁ b₂ j h => (wM_noAmb _ _ _ h).elim,
      fun b₁ b₂ j _ _ _ h => (wM_noAmb _ _ _ h).elim⟩
  · intro b₁ b₂ j h; exact (wM_noAmb _ _ _ h).elim

/-! ### The activation -/

/-- `unsigned long`. -/
abbrev tUL : QualType := RdAsgCmpEx.tUL
/-- `set *`. -/
abbrev tSP : QualType := .mk (.pointer RdAsgCmpEx.tSet) {} none
/-- `unsigned long *`. -/
abbrev tUP : QualType := .mk (.pointer tUL) {} none

/-- A parameter `x` of type `t`, aligned to 8. -/
abbrev par (x : String) (t : QualType) : Param := { var := { name := x, type := t, align := 8, loc := default }, incoming := t }

/-- `set1`, `set2` (`set *`), `x` (`unsigned long`), `p` (`unsigned long *`). -/
abbrev ps : List Param := [par "set1" tSP, par "set2" tSP, par "x" tUL, par "p" tUP]

/-- The arguments: `set1` at `workset`'s second word, `set2` at `g`'s,
`x` 0, `p` one past `workset`. -/
abbrev vs : List Val := [.ptr (.blk 1 8 .whole), .ptr (.blk 0 8 .whole), .int 0, .ptr (.blk 1 16 .whole)]

abbrev ls : List Lay := [.ptr, .ptr, .int 8 false 8, .ptr]

abbrev names : List String := ["set1", "set2", "x", "p"]

/-- The function's body: the four parameters, no other object. -/
abbrev body : FunctionBody := { params := ps.toArray, locals := #[], body := .null }

/-- The activation, its parameters bound from block 2 on. -/
abbrev act (d : FunctionDecl) : Act := bindFrom (Act.start 0 d body) names 2

/-- The parameters' slots: blocks 2 to 5. -/
abbrev slots : List Slot := entrySlots ps vs ls 2

/-- The frame's one scope. -/
abbrev sc : List Scope := [⟨2, 4, slots⟩]

/-- The memory after the entry. -/
abbrev aM (L : Linked) : Mem := pushArgs (L.declTy 0) wM ps vs

section
variable {L : Linked} {d : FunctionDecl}

theorem params_ok (hT : L.target = .x86_64_linux) : ParamsOK L (act d) ps vs ls := by
  have hp : ∀ x, PtrParam L.target (par x tSP) := fun x => hT ▸ PtrParam.x86 rfl rfl rfl
  have hq : ∀ x, PtrParam L.target (par x tUP) := fun x => hT ▸ PtrParam.x86 rfl rfl rfl
  have hi : IntParam L.target (par "x" tUL) 8 false := hT ▸ IntParam.x86 rfl rfl rfl (by simp [x86Ints])
  exact ParamsOK.consPtr (hp _) rfl <| ParamsOK.consPtr (hp _) rfl <|
    ParamsOK.consInt hi (by c_side) rfl <| ParamsOK.consPtr (hq _) rfl ParamsOK.nil'

/-- **The reuse case**: the heap mode's frame with `wM` as the entry
memory, `workset` (block 1) below its `next`. -/
theorem reuse_frame (hT : L.target = .x86_64_linux) : FrB true L wM (act d) sc (aM L) :=
  FrB.entry (u := 0) (A₀ := Act.start 0 d body) (ps := ps) (vs := vs) (ls := ls) wM_ok (params_ok hT) (by decide)

end

/-- The growth case's link: `wM` keeps `gM`, `workset` new, a block of
the environment's heap (a synthetic witness, not built by `envAlloc`). -/
theorem keepsH_grow : KeepsH gM wM where
  next_le := by decide
  old := fun b hb => by
    have : b = 0 := by simpa [gM] using hb
    subst this; rfl
  dead := fun b blk hb h => by
    have h1 : 1 ≤ b := hb
    rcases wM_blocks h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · bomega
    · exact .inl ⟨rfl, rfl, rfl⟩
  priv := fun b blk hb h => by
    have h1 : 1 ≤ b := hb
    rcases wM_blocks h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · bomega
    · exact .inl ⟨rfl, rfl, rfl⟩
  fresh := wM_fresh
  clock_le := by decide
  ambNext_le := Nat.le_refl _
  rest := rfl

section
variable {L : Linked} {d : FunctionDecl}

/-- **The growth case**: the heap mode's frame with `gM` as the entry
memory, `workset` (block 1) allocated after it, at its `next`. -/
theorem grow_frame (hT : L.target = .x86_64_linux) : FrB true L gM (act d) sc (aM L) := by
  have hF := reuse_frame (d := d) hT
  have hf : ArgsFit L.target ps vs := (params_ok (d := d) hT).argsFit
  have hc : ChainB true gM [(wM.next, 4)] (aM L) :=
    .push (KeepsB.true_iff.mpr keepsH_grow) (pushArgs_pushed hf wM)
      (fun b h1 h2 => (hF.base.chain.live (c := 2) (k := 4) (by simp [bounds]) h1 h2).1)
      (.top (KeepsB.refl hF.base.ok.fresh))
  exact hF.ofChain hc hF.base.ok fun _ _ => rfl

end

/-! ### The activation's facts -/

section
variable {L : Linked} {d : FunctionDecl}

theorem argsFit (hT : L.target = .x86_64_linux) : ArgsFit L.target ps vs := by
  rw [hT]
  exact .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
    (.int (sg := false) (n := 8) (IntParam.x86 rfl rfl rfl (by simp [x86Ints])) (by c_side) (.ptr (PtrParam.x86 rfl rfl rfl) .nil)))

theorem aM_blocks (hT : L.target = .x86_64_linux) {b : BlockId} (hb : b < 2) : (aM L).blocks b = wM.blocks b :=
  pushArgs_blocks_lt (argsFit hT) hb

theorem aM_next (hT : L.target = .x86_64_linux) : (aM L).next = 6 := pushArgs_next (argsFit hT) wM

theorem aM_heap (hT : L.target = .x86_64_linux) : HeapBlock (aM L) 1 := by
  have e : (aM L).blocks 1 = some wblk := aM_blocks hT (by decide)
  exact ⟨wblk, e, rfl, rfl, rfl⟩

theorem look_set1 : look sc "set1" = some ⟨"set1", 2, .ptr, .ptr (.blk 1 8 .whole)⟩ := rfl
theorem look_set2 : look sc "set2" = some ⟨"set2", 3, .ptr, .ptr (.blk 0 8 .whole)⟩ := rfl
theorem look_x : look sc "x" = some ⟨"x", 4, .int 8 false 8, .int 0⟩ := rfl
theorem look_p : look sc "p" = some ⟨"p", 5, .ptr, .ptr (.blk 1 16 .whole)⟩ := rfl

theorem cell_w1 (hT : L.target = .x86_64_linux) : cellValAt (aM L) 1 8 8 false 8 = some 3 := by
  simp only [cellValAt, aM_blocks hT (show 1 < 2 by decide)]; decide

theorem cell_g1 (hT : L.target = .x86_64_linux) : cellValAt (aM L) 0 8 8 false 8 = some 5 := by
  simp only [cellValAt, aM_blocks hT (show 0 < 2 by decide)]; decide

theorem add_w1 (hT : L.target = .x86_64_linux) :
    addPtr (aM L) (.blk 1 8 .whole) (incBy true 8) = some (.blk 1 16 .whole) := by
  simp only [addPtr, aM_blocks hT (show 1 < 2 by decide)]; decide

theorem add_g1 (hT : L.target = .x86_64_linux) :
    addPtr (aM L) (.blk 0 8 .whole) (incBy true 8) = some (.blk 0 16 .whole) := by
  simp only [addPtr, aM_blocks hT (show 0 < 2 by decide)]; decide

/-- **The reuse case is not vacuous**: the frame, `workset` a heap block
below the entry memory's `next`. -/
theorem act_reuse (hT : L.target = .x86_64_linux) :
    FrB true L wM (act d) sc (aM L) ∧ HeapBlock (aM L) 1 ∧ 1 < wM.next :=
  ⟨reuse_frame hT, aM_heap hT, by decide⟩

/-- **The growth case is not vacuous**: the frame, `workset` a heap
block at the entry memory's `next`. -/
theorem act_grow (hT : L.target = .x86_64_linux) :
    FrB true L gM (act d) sc (aM L) ∧ HeapBlock (aM L) 1 ∧ gM.next ≤ 1 :=
  ⟨grow_frame hT, aM_heap hT, by decide⟩

end

/-! ### naugraph.c:269's condition, reconstructed, with `workset` allocated in this call or reused -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {d : FunctionDecl} {k : Cont} {stk : List Frame} {m₀ : Mem}

open RdAsgCmpEx in
/-- **naugraph.c:269's condition on either frame of the activation**
(reconstructed: `x` an `unsigned long` parameter, where the frozen tree
spells `setword`): `set1` at `workset`'s second word (3), `set2` at
`g`'s (5), `x` 0. `3 & 5 = 1` is stored in `x`, so the `then` branch,
both pointers moved to byte 16, and `workset`'s word reads 3 after the
test (`KeptOut`: no store wrote it). The invariant, the protected
blocks' bound and the continuation are the caller's. -/
theorem refineAt (hm₀ : m₀ = gM ∨ m₀ = wM) (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {l : Pos}
    (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond tSP tUL l) tS eS) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L m₀ (act d) (upd (upd (upd sc "set1" (.ptr (.blk 1 16 .whole))) "set2"
        (.ptr (.blk 0 16 .whole))) "x" (.int 1)) M' →
      cellValAt M' 1 8 8 false 8 = some 3 → I (.stmt tS k (act d) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt tS k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond tSP tUL l) tS eS) k (act d) stk (aM L), log) := by
  have hF : FrB true L m₀ (act d) sc (aM L) := by
    rcases hm₀ with rfl | rfl
    · exact grow_frame hT
    · exact reuse_frame hT
  have hlo : LayOK L (act d) tSP .ptr := ⟨rfl, by rw [hT]; rfl⟩
  have hlox : LayOK L (act d) tUL (.int 8 false 8) := ⟨rfl, by rw [hT]; rfl⟩
  have hacc : accessOf L.target (L.enums (act d).unit) tSet = some (.int 8 false, 8) := by rw [hT]; rfl
  have hok : ∀ {x : String} {s : Slot} {b o : Nat} {c : Int} {lr : RPos}, look sc x = some s → b ≠ s.b →
      (rd x tSP lr s b o c).OK L (act d) := by
    intro x s b o c lr hl hb
    exact {
      var := hF.prdVar hl hlo rfl lr.v
      tgt := rfl
      ne := hb
      vol := rfl
      tvol := rfl
      tint := ⟨_, rfl⟩
      acc := hacc }
  let J : RAC := {
    S₁ := rd "set1" tSP l.r₁ ⟨"set1", 2, .ptr, .ptr (.blk 1 8 .whole)⟩ 1 8 3,
    S₂ := rd "set2" tSP l.r₂ ⟨"set2", 3, .ptr, .ptr (.blk 0 8 .whole)⟩ 0 8 5
    ob := .bitAnd, kb := .unsigned 64, feB := false, tyB := tUL
    catB := .rvalue, locB := l.b, lhs := .mk (.var (.local "x")) tUL .lvalue l.x, tyA := tUL, catA := .rvalue
    locA := l.a, o := .ne, kc := .unsigned 64, R := zero l.z l.k, ty := tI, cat := .rvalue, loc := l.e
    bx := 4, nx := 8, sx := false, alx := 8, v := 1, y := 0
    fe' := false }
  have e : (if cmpRes .ne 1 0 ≠ 0 then tS else eS) = tS := by simp [cmpRes, cmpNum]
  have la0 : ∀ {bx : BlockId}, LoadsAvoid ⟨L, act d⟩ (aM L) bx (zero l.z l.k) :=
    loadsAvoid_of (allSub_conv (la_other fun _ _ _ _ _ _ _ h => by cases h)
      (allSub_const (la_other fun _ _ _ _ _ _ _ h => by cases h)))
  refine reach_vcg_iteRdAsgCmp (S := J) hIK hF look_set1 look_set2 look_x (by decide) (by decide) (by decide)
    rfl rfl rfl hlox rfl rfl rfl rfl rfl (hok look_set1 (by decide)) (hok look_set2 (by decide)) rfl rfl rfl rfl
    rfl rfl (cell_w1 hT) (cell_g1 hT) (add_w1 hT) (add_g1 hT) (show (1 : BlockId) ≠ 3 by decide)
    (show (0 : BlockId) ≠ 2 by decide) (show (1 : BlockId) ≠ 4 by decide) (show (0 : BlockId) ≠ 4 by decide)
    ⟨false, 64, rfl, show intArith .bitAnd false 64 3 5 = some 1 by decide⟩ (show wrapInt false 8 1 = 1 by decide)
    rfl (by c_val)
    (fun _ _ _ => allSub_conv (by simp [ValsAgree, pureVal, ptrVal, locVal]) (allSub_const va_const))
    la0 la0 la0 hK hI fun M' hF' hko hI' => ?_
  simp only [J, RAC.z, e] at hI' hF' ⊢
  refine h M' hF' ?_ hI'
  have hb : M'.blocks 1 = (aM L).blocks 1 := hko.blocks 1 (by rw [aM_next hT]; decide) (by decide)
  rw [← cell_w1 hT]; simp only [cellValAt, hb]

end

/-! ### Stores patterned on `workperm[nnt++] = i;` and `*--es_ = 0;`, on the activation -/

/-- An integer assignment's bytes hold no fragment, so they meet
`StoreOK` for any destination block (`StoreOK.ints`); the write itself
still needs its access premises. -/
theorem storeOK_int {X : Ctx} {m M : Mem} {lhs rhs : Ast.Expr} {c : Chunk} {w : Val} {bs : List AByte} {n : Nat}
    {sg : Bool} (hc : c = .int n sg) (hv : AsgVal X m lhs rhs c w) (he : Mem.encode c w = some bs) (b : BlockId) :
    StoreOK M b bs := by
  rcases hv with ⟨n', sg', v, hc', hw, -, -⟩ | ⟨q, hc', -, -, -⟩
  · rw [hc', hw] at he; simp only [Mem.encode, Option.some.injEq] at he; rw [← he]; exact StoreOK.ints
  · rw [hc] at hc'; rcases hc' with h | h <;> cases h

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {d : FunctionDecl} {k : Cont} {stk : List Frame} {m₀ : Mem}

/-- **An indexed store patterned on `workperm[nnt++] = i;`, on either
frame of the activation**: the incremented variable is the slot `x`
(block 4, unsigned, 8 bytes, where nauty's `nnt` is an `int`), the
element in `workset` (block 1), an 8-byte integer word (`S.c`); the
operator and right operand are `S`'s, and `IAS.OK`'s evaluation premises
and `hKo` are given. The continuation gets the frame after both stores,
at the written memory. -/
theorem asgIncAt (hm₀ : m₀ = gM ∨ m₀ = wM) (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : IAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 4) (hbo : S.bo = 1) (hn : S.n = 8) (hsg : S.s = false)
    (hal : S.al = 8) (hc : S.c = .int 8 false) (hKo : ¬ K 1) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ 1 S.off S.bs) (act d)
        (upd sc "x" (.int (wrapInt false 8 (S.wI L.target)))) M' →
      M' = VerifiedCC.Logic.setMem (S.mS L.target (aM L)) 1 S.off S.bs →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  have hF : FrB true L m₀ (act d) sc (aM L) := by
    rcases hm₀ with rfl | rfl
    · exact grow_frame hT
    · exact reuse_frame hT
  have hlay : (⟨"x", 4, .int 8 false 8, .int 0⟩ : Slot).lay = .int S.n S.s S.al := by rw [hn, hsg, hal]
  have hh := hbo ▸ aM_heap hT
  refine reach_vcg_asgIncHeap hIK hF hS.asgH (E := []) (.inr rfl) look_x hlay hbx (.inl hh)
    (.inl ⟨hh, storeOK_int hc hS.val hS.enc _⟩) (hbo ▸ hKo) hK hI fun m₀' M₁ hM₁ _ hm₀' hF' _ _ hI' => ?_
  have e : m₀' = m₀ := by rw [hm₀', hM₁, show ((aM L).commit (.blk S.bo S.o0 .whole) true).ambChoice = m₀.ambChoice from hF.choice.1]
  rw [e, hM₁] at hF'; rw [hM₁] at hI' ⊢
  rw [hsg, hn, hbo] at hF'
  rw [hbo] at hI' ⊢
  exact h _ hF' rfl hI'

/-- **A store through a pointer step patterned on `EMPTYSET0`'s
`*--es_ = 0;`, on either frame of the activation**: the pointer is the
slot `p` (block 5), one past `workset`; the element is in `workset`, an
8-byte integer word; the step and the right operand are `S`'s, and
`PAS.OK`'s evaluation premises and `hKo` are given. The continuation
gets the frame after both stores, `p` holding the moved pointer, at the
written memory. -/
theorem asgPIncAt (hm₀ : m₀ = gM ∨ m₀ = wM) (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : PAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 5) (hbo : S.bo = 1) (hc : S.c = .int 8 false) (hKo : ¬ K 1)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ 1 S.off S.bs) (act d) (upd sc "p" (.ptr S.q')) M' →
      M' = VerifiedCC.Logic.setMem (S.mS (aM L)) 1 S.off S.bs →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  have hF : FrB true L m₀ (act d) sc (aM L) := by
    rcases hm₀ with rfl | rfl
    · exact grow_frame hT
    · exact reuse_frame hT
  refine reach_vcg_asgPIncHeap hIK hF hS look_p rfl hbx (hbo ▸ aM_heap hT) (storeOK_int hc hS.val hS.enc _)
    (hbo ▸ hKo) hK hI fun hF' _ hI' => ?_
  rw [hbo] at hF' hI' ⊢
  exact h _ hF' rfl hI'

end

end VerifiedCC.Logic.VCG.Examples.HeapAct
