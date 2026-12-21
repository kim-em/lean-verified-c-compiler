/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.IncAsg

/-!
# Assignment of a structure

(Sketch; the definitions are normative.) `lhs = src` for two lvalues
`lhs` and `src` that `locVal` locates, of one complete structure or union
type (C17 6.5.16.1p1: compatible types; here the same `CType`) without
volatile parts (`VolIn`) and without padding bytes (`PadAt`), so that
the stored bytes are the source's exactly (6.2.6.1p6 lets padding bytes
take unspecified values, `PadStore`; with none, `PadStore` forces them).
The frontend elaborates the right operand as the lvalue conversion of
`src` (6.3.2.1p2, `Red.loadAgg`: the object's `n` bytes, read whole), and
the assignment stores them (6.5.16.1p2, `Red.assignAgg`). The two
operands are unsequenced (6.5.16p3), so the evaluation passes through
every interleaving of their steps (`AGS`). The objects overlap exactly
or not at all (6.5.16.1p3: an inexact overlap is undefined,
`AggSrcOverlap`). A structure's store is never deferred (`Red.defer`
excludes structure and union types), so the bytes are written at the
node's step.

The nodes are among those `Step.exprAggUB` makes undefined when they
have no step (`AggNodeIn`), so the redexes are not `Inert`: `InertA`
replaces `Inert.notAgg` by the existence of a step after any further
revealing of addresses (`InertA.aggStep`), and `step_inertA` is
`step_inert` for it.

* `exec_assignAgg`, `exec_assignAggStmt`: the evaluation and the
  statement `lhs = src;`;
* `bytesAt_setMem_self`, `bytesAt_setMem_disjoint`, `bytesAt_setMem_ne`:
  what the bytes of the destination and of disjoint objects are after the
  copy;
* `readAt_revealMore`, `readAt_setMem`, `commit_blk`: revealing
  addresses or writing bytes keeps a readable object readable (as
  `slotAt_revealMore`, `slotAt_setMem` do a slot), and committing a block
  pointer changes nothing;
* `noVolIn_ints`, `laidOut_ints`, `noPad_ints`: the layout premises for a
  structure of non-volatile integer members, by evaluation.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### Redexes whose structure nodes have steps -/

/-- As `Inert`, but a node on structure or union values (`AggNodeIn`)
is allowed when, with its operands evaluated, it has a step in every
memory with more addresses revealed (`Mem.RevealMore`), so that
`Step.exprAggUB` does not apply. -/
structure InertA (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop where
  notBuiltin : r.isBuiltin = false
  notCall : ∀ fn args fty gen ty kids, r ≠ .op (.call fn args fty gen) ty kids
  notVol : ∀ m₀ ev r' m', ¬ VolStep L r m₀ ev r' m'
  notVolRedex : ¬ VolRedex L.target r
  notAtomic : ∀ Y m₀ acc r' m', ¬ AtomicStep Y r m₀ acc r' m'
  notAtomicVol : ∀ a' m₀ ev r' m', ¬ AtomicVolStep L a' r m₀ ev r' m'
  notAtomicRedex : ¬ AtomicRedex L.target r
  notAtomicUBSome : ∀ Y m₀, ¬ AtomicUBSome Y r m₀
  aggStep : ∀ n ty kids, r = .op n ty kids → (∀ k ∈ kids, k.done.isSome) →
    AggNodeIn L.target (L.comps a.unit) n ty kids → ∀ m₁, Mem.RevealMore m m₁ →
    ∃ r' m', Red ⟨L, a⟩ r m₁ r' m'
  notStmtExpr : ∀ xs body v ty cat loc, r ≠ .src (.mk (.stmtExpr xs body v) ty cat loc)
  notVolRMW : ∀ T P m₀ evs r' m', ¬ VolRMW T P r m₀ evs r' m'
  notVolRMWRedex : ¬ VolRMWRedex L.target r
  notUB : ¬ RedUB ⟨L, a⟩ r m
  slice : RedInSlice L.target r → ∃ r' m', Red ⟨L, a⟩ r m r' m'

theorem Inert.toA {L : Linked} {a : Act} {m : Mem} {r : RExpr} (h : Inert L a m r) : InertA L a m r where
  notBuiltin := h.notBuiltin
  notCall := h.notCall
  notVol := h.notVol
  notVolRedex := h.notVolRedex
  notAtomic := h.notAtomic
  notAtomicVol := h.notAtomicVol
  notAtomicRedex := h.notAtomicRedex
  notAtomicUBSome := h.notAtomicUBSome
  aggStep := fun n ty kids he _ hagg => absurd hagg (h.notAgg n ty kids he)
  notStmtExpr := h.notStmtExpr
  notVolRMW := h.notVolRMW
  notVolRMWRedex := h.notVolRMWRedex
  notUB := h.notUB
  slice := h.slice

/-- **The steps of an expression whose every redex is `InertA`**:
ordinary `Red` steps. -/
theorem step_inertA {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem}
    (hp : ∀ r₀ x r', Plug r r₀ x r' → InertA L a m r₀) (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → InertA L a m r₀)
    (hnc : ¬ ExprConflict r) (hd : r.done = none) (hc : NotAsm c)
    {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r₀ x r' m', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ s = .expr r' c k a stk m' := by
  cases hs
  all_goals first
    | (simp [RExpr.done] at hd; done)
    | (exact absurd rfl (hc _ _ _ _ _))
    | skip
  case exprStep =>
    rename_i r₀ x r' m' _ hplr hr
    have hp' : Plug r r₀ x r' := by
      unfold PlugRed at hplr
      split at hplr
      · rename_i hb
        simp [(hpr _ _ _ hplr).notBuiltin] at hb
      · exact hplr
    exact ⟨rfl, r₀, x, r', m', hp', hr, rfl⟩
  all_goals exfalso
  case alloca => exact absurd (hpr _ _ _ ‹PlugRet _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case allocaUB => exact absurd (hp _ _ _ ‹Plug _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case exprUB =>
    exact ‹¬ ∃ _ _, _› ((hp _ _ _ ‹Plug _ _ _ _›).slice ‹RedInSlice _ _›)
  case exprUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).notUB ‹RedUB _ _ _›
  case exprConflictUB => exact hnc ‹ExprConflict _›
  case call =>
    cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _› <;>
      exact (hp _ _ _ ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›).notCall _ _ _ _ _ _ rfl
  case trap => exact absurd (hp _ _ _ ‹Plug _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case vol => exact (hp _ _ _ ‹Plug _ _ _ _›).notVol _ _ _ _ ‹VolStep _ _ _ _ _ _›
  case volUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notVolRedex ‹VolRedex _ _›
  case atomic => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).notAtomic _ _ _ _ _ ‹AtomicStep _ _ _ _ _ _›
  case atomicVol => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).notAtomicVol _ _ _ _ _ ‹AtomicVolStep _ _ _ _ _ _ _›
  case atomicUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notAtomicRedex ‹AtomicRedex _ _›
  case atomicVolUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notAtomicRedex ‹AtomicRedex _ _›
  case atomicUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).notAtomicUBSome _ _ ‹AtomicUBSome _ _ _›
  case callUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notCall _ _ _ _ _ _ rfl
  case callPreUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notCall _ _ _ _ _ _ rfl
  case exprAggUB =>
    exact ‹¬ ∃ _ _, _› ((hp _ _ _ ‹Plug _ _ _ _›).aggStep _ _ _ rfl ‹∀ k ∈ _, _› ‹AggNodeIn _ _ _ _ _› _
      ‹Mem.RevealMore _ _›)
  case stmtExprS => exact (hp _ _ _ ‹Plug _ _ _ _›).notStmtExpr _ _ _ _ _ _ rfl
  case stmtExprUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notStmtExpr _ _ _ _ _ _ rfl
  case volRMW => exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).notVolRMW _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _›
  case volRMWReadConflictUB =>
    exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).notVolRMW _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _›
  case volRMWUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notVolRMWRedex ‹VolRMWRedex _ _›

/-! ### Memory facts -/

/-- Committing a block pointer changes nothing (`Mem.commit` acts on an
ambiguous pointer only), so `Mem.LoadAgg` and `Mem.StoreAgg` through
`.blk b off` leave the memory's choices as they are. -/
@[simp] theorem commit_blk (m : Mem) (b off : Nat) (second : Bool) : m.commit (.blk b off) second = m := rfl

/-- The `n` bytes at offset `off` of block `b`, if the block exists. -/
def bytesAt (m : Mem) (b : BlockId) (off n : Nat) : Option (List AByte) :=
  (m.blocks b).map (Mem.getBytes · off n)

theorem readAt_revealMore {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} {off n al : Nat}
    (hs : ReadAt m b off n al) : ReadAt m' b off n al := by
  obtain ⟨blk, hb, hok⟩ := hs
  have := shapeOf_revealMore h b
  rcases shapeOf_eq this with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, e2, e3, e4, e5, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    exact ⟨blk₁, h₁, by simpa [ReadOK, Block.isObject, e1, e2, e3, e4, e5] using hok⟩

/-- A readable object stays readable after a byte write (to any block):
a write changes contents only. -/
theorem readAt_setMem {m : Mem} {b b' : BlockId} {off off' n al : Nat} {bs : List AByte}
    (h : ReadAt m b' off' n al) : ReadAt (setMem m b off bs) b' off' n al := by
  obtain ⟨blk, hb, hok⟩ := h
  by_cases e : b' = b
  · subst e
    exact ⟨_, setMem_blocks_self hb, by simpa [ReadOK, Block.isObject, Mem.setBytes] using hok⟩
  · exact ⟨blk, by rw [setMem_blocks_ne e, hb], hok⟩

theorem getBytes_length (blk : Block) (off n : Nat) : (Mem.getBytes blk off n).length = n := by
  simp [Mem.getBytes]

theorem bytesAt_length {m : Mem} {b : BlockId} {off n : Nat} {bs : List AByte} (h : bytesAt m b off n = some bs) :
    bs.length = n := by
  simp only [bytesAt, Option.map_eq_some_iff] at h
  obtain ⟨blk, -, rfl⟩ := h
  exact getBytes_length blk off n

/-- **The destination holds the bytes copied.** -/
theorem bytesAt_setMem_self {m : Mem} {b : BlockId} {off : Nat} {bs : List AByte} (h : (m.blocks b).isSome) :
    bytesAt (setMem m b off bs) b off bs.length = some bs := by
  obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp h
  simp [bytesAt, setMem_blocks_self hb, getBytes_setBytes_at]

/-- **The bytes of the destination's block outside it are unchanged.** -/
theorem bytesAt_setMem_disjoint {m : Mem} {b : BlockId} {off off' n : Nat} {bs : List AByte}
    (hd : off' + n ≤ off ∨ off + bs.length ≤ off') :
    bytesAt (setMem m b off bs) b off' n = bytesAt m b off' n := by
  cases hb : m.blocks b with
  | none => simp [bytesAt, setMem_none hb, hb]
  | some blk => simp [bytesAt, setMem_blocks_self hb, hb, getBytes_setBytes_disjoint blk hd]

/-- **Other blocks are unchanged.** -/
theorem bytesAt_setMem_ne {m : Mem} {b b' : BlockId} {off off' n : Nat} {bs : List AByte} (hne : b' ≠ b) :
    bytesAt (setMem m b off bs) b' off' n = bytesAt m b' off' n := by
  simp [bytesAt, setMem_blocks_ne hne]

/-- A structure or union value without padding bytes is stored as it is
(`PadStore` forces every byte). -/
theorem padStore_eq {T : Target} {cs : Array Composite} {t : CType} {n : Nat} {bs bs' : List AByte}
    (hn : bs.length = n) (hp : ∀ i < n, ¬ PadAt T cs t i) (h : PadStore T cs t bs bs') : bs' = bs := by
  obtain ⟨-, hl, hb⟩ := h
  apply List.ext_getElem hl
  intro i h1 h2
  rcases hb i bs[i] bs'[i] (by simp [h2]) (by simp [h1]) with ⟨he, -⟩ | ⟨hpad, -⟩
  · exact he
  · exact absurd hpad (hp i (hn ▸ h2))

theorem padStore_self {T : Target} {cs : Array Composite} {t : CType} {n : Nat} {bs : List AByte}
    (hl : LaidOut T cs t) (hn : bs.length = n) (hp : ∀ i < n, ¬ PadAt T cs t i) : PadStore T cs t bs bs := by
  refine ⟨hl, rfl, ?_⟩
  intro i b b' h1 h2
  rw [h1] at h2; cases h2
  have hi : i < n := hn ▸ (List.getElem?_eq_some_iff.mp h1).1
  exact .inl ⟨rfl, fun h => absurd h (hp i hi)⟩

/-- A whole access touches no volatile object when its lvalue names none
declared `volatile` and its block has no volatile bytes. -/
theorem not_volTouchAgg {X : Ctx} {e : Option Ast.Expr} {blk : Block} {off n : Nat}
    (he : ∀ t v p loc, e.bind (namedObj X) = some (t, v, p, loc) → v = false) (hb : blk.volatile = []) :
    ¬ VolTouchAgg X e blk off n := by
  unfold VolTouchAgg
  split
  · rename_i t v p loc hn
    have hv := he t v p loc hn
    split
    · split
      · simp [hv]
      · simp [VolHit, hb]
    · simp [VolHit, hb]
  · simp [VolHit, hb]

theorem accessOf_composite {T : Target} {t : QualType} {c : CompositeId} (h : t.ty = .composite c) :
    accessOf T t = none := by
  simp [accessOf, chunkOf, h]

/-! ### The premises -/

/-- **The assignment `lhs = src` of a structure or union** copies the
`n` bytes `bs` of the object at offset `off'` of block `b'` to the slot
at offset `off` of block `b`, aligned to `al`. -/
structure AsgAgg (X : Ctx) (m : Mem) (lhs src : Ast.Expr) (b off b' off' n al : Nat) (bs : List AByte) : Prop where
  loc : locVal X m lhs = some (.blk b off)
  srcLoc : locVal X m src = some (.blk b' off')
  vol : volFree X lhs = true
  srcVol : volFree X src = true
  nonvol : lhs.ty.quals.volatile = false
  srcNonvol : src.ty.quals.volatile = false
  sameTy : src.ty.ty = lhs.ty.ty
  comp : ∃ c, lhs.ty.ty = .composite c
  noVolIn : ¬ VolIn (X.L.comps X.act.unit) lhs.ty
  size : objSize X.L.target (X.L.comps X.act.unit) lhs.ty.ty = some n
  align : objAlign X.L.target (X.L.comps X.act.unit) lhs.ty.ty = some al
  laid : LaidOut X.L.target (X.L.comps X.act.unit) lhs.ty.ty
  noPad : ∀ i < n, ¬ PadAt X.L.target (X.L.comps X.act.unit) lhs.ty.ty i
  read : ReadAt m b' off' n al
  bytes : bytesAt m b' off' n = some bs
  slot : SlotAt m b off n al
  overlap : (b = b' ∧ off = off') ∨ b ≠ b' ∨ off + n ≤ off' ∨ off' + n ≤ off

section
variable {X : Ctx} {m : Mem} {lhs src : Ast.Expr} {b off b' off' n al : Nat} {bs : List AByte}

theorem AsgAgg.srcComp (h : AsgAgg X m lhs src b off b' off' n al bs) : ∃ c, src.ty.ty = .composite c := by
  obtain ⟨c, hc⟩ := h.comp; exact ⟨c, h.sameTy.trans hc⟩

theorem AsgAgg.srcNoVolIn (h : AsgAgg X m lhs src b off b' off' n al bs) :
    ¬ VolIn (X.L.comps X.act.unit) src.ty := by
  intro hv
  cases hv with
  | here hq => simp [h.srcNonvol] at hq
  | elem hq => obtain ⟨c, hc⟩ := h.srcComp; rw [hc] at hq; cases hq
  | member hq hm hv hb => exact h.noVolIn (.member (h.sameTy ▸ hq) hm hv hb)

theorem AsgAgg.len (h : AsgAgg X m lhs src b off b' off' n al bs) : bs.length = n := bytesAt_length h.bytes

theorem AsgAgg.pos (h : AsgAgg X m lhs src b off b' off' n al bs) : 0 < n := by
  obtain ⟨_, _, hok⟩ := h.read; exact hok.1

theorem AsgAgg.src_done (h : AsgAgg X m lhs src b off b' off' n al bs) {k : RExpr} (hk : PE X m src k)
    (hd : k.done.isSome) : ∃ fp, Reads fp ∧ k = .loc (.blk b' off') fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.srcLoc])
  rw [h.srcLoc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem AsgAgg.lhs_done (h : AsgAgg X m lhs src b off b' off' n al bs) {k : RExpr} (hk : PE X m lhs k)
    (hd : k.done.isSome) : ∃ fp, Reads fp ∧ k = .loc (.blk b off) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

/-- The footprint of the source's read (`Red.loadAgg`). -/
def aggReadFp (fp : Footprint) (b off n : Nat) : Footprint := fp ++ aggBits b off n ++ aggTouches false b off n

theorem reads_aggReadFp {fp : Footprint} (hf : Reads fp) (b off n : Nat) : Reads (aggReadFp fp b off n) := by
  intro t ht
  simp only [aggReadFp, List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · exact hf t ht
  · simp only [aggBits, List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl
  · simp only [aggTouches, List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl

/-- The copy is no inexact overlap (C17 6.5.16.1p3). -/
theorem AsgAgg.not_overlap (h : AsgAgg X m lhs src b off b' off' n al bs) {fp : Footprint} :
    ¬ AggSrcOverlap (aggReadFp fp b' off' n) b off n := by
  rintro ⟨o, he, hne, h1, h2⟩
  have hdrop : (aggReadFp fp b' off' n).drop ((aggReadFp fp b' off' n).length - n) = aggTouches false b' off' n := by
    have : (aggTouches false b' off' n).length = n := by simp [aggTouches]
    simp only [aggReadFp, List.length_append]
    rw [List.drop_append_of_le_length (by simp [this])]
    rw [show fp.length + (aggBits b' off' n).length + (aggTouches false b' off' n).length - n =
      (fp ++ aggBits b' off' n).length by simp [this]]
    simp
  rw [hdrop] at he
  have h0 := congrArg (·[0]?) he
  simp [aggTouches, h.pos] at h0
  obtain ⟨rfl, rfl⟩ := h0
  rcases h.overlap with ⟨-, rfl⟩ | hb | hd | hd
  · exact hne rfl
  · exact hb rfl
  · omega
  · omega

end

/-! ### The source's read -/

section
variable {X : Ctx} {m : Mem} {lhs src : Ast.Expr} {b off b' off' n al : Nat} {bs : List AByte}
  {cst fe : Bool} {rp : List ConvKind} {ty : QualType}

/-- **The steps of the source's read**: its bytes, the memory unchanged. -/
theorem AsgAgg.red_conv (h : AsgAgg X m lhs src b off b' off' n al bs) {ks : RExpr} (hk : PE X m src ks)
    {r' : RExpr} {m' : Mem} (hred : Red X (.op (.conv .lvalue src cst fe rp) ty [ks]) m r' m') :
    ∃ fp, Reads fp ∧ r' = .val (.agg bs) (aggReadFp fp b' off' n) ∧ m' = m := by
  obtain ⟨c, hc⟩ := h.srcComp
  cases hred with
  | load _ hacc => rw [accessOf_composite hc] at hacc; cases hacc
  | conv => obtain ⟨_, _, hkk⟩ := h.src_done hk (by simp [RExpr.done]); cases hkk
  | loadAgg _ _ _ hsz hal hld =>
    obtain ⟨_, hf, hkk⟩ := h.src_done hk (by simp [RExpr.done])
    cases hkk
    rw [h.sameTy, h.size] at hsz; cases hsz
    cases hld with
    | mk hr hb =>
      obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hr)
      have hbs := h.bytes
      simp only [bytesAt, hb, Option.map_some, Option.some.injEq] at hbs
      subst hbs
      exact ⟨_, hf, rfl, rfl⟩
  | defer hsl => simp [storeLhs] at hsl
  | pendLift _ hki => have := getElem_singleton_pend hki; subst this; exact hk.not_pend.elim
  | _ => first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hk; done)
    | (obtain ⟨_, _, hkk⟩ := h.src_done hk (by simp [RExpr.done]); cases hkk; done)
    | skip

/-- The source's read has a step in any memory where the source is
readable. -/
theorem AsgAgg.red_conv_exists (h : AsgAgg X m lhs src b off b' off' n al bs) {fp : Footprint} (hf : Reads fp)
    {m₁ : Mem} (hr : ReadAt m₁ b' off' n al) :
    ∃ r' m', Red X (.op (.conv .lvalue src cst fe rp) ty [.loc (.blk b' off') fp]) m₁ r' m' := by
  obtain ⟨c, hc⟩ := h.srcComp
  obtain ⟨blk, hb, hok⟩ := hr
  exact ⟨_, _, .loadAgg h.srcNonvol h.srcNoVolIn hc (by rw [h.sameTy]; exact h.size)
    (by rw [h.sameTy]; exact h.align) (.mk (resolve_at hb hok) hb) (fun t _ => not_writeClash_reads hf t)⟩

theorem not_slice_conv_comp {T : Target} {src : Ast.Expr} {c : CompositeId} (hc : src.ty.ty = .composite c)
    {kids : List RExpr} : ¬ RedInSlice T (.op (.conv .lvalue src cst fe rp) ty kids) := by
  simp [RedInSlice, NodeInSlice, accessOf_composite hc]

theorem not_nullptr_conv_comp {src : Ast.Expr} {c : CompositeId} (hc : src.ty.ty = .composite c)
    {kids : List RExpr} : ¬ NullptrRedex (.op (.conv .lvalue src cst fe rp) ty kids) := by
  match kids with
  | [] | [.src _] | [.val _ _] | [.op _ _ _] | [.seqd _ _ _ _] | [.pend _ _] | [.hole _] | _ :: _ :: _ =>
    simp [NullptrRedex]
  | [.loc _ _] => simp [NullptrRedex, hc]

/-- **The source's read is not undefined.** -/
theorem AsgAgg.not_redUB_conv (h : AsgAgg X m lhs src b off b' off' n al bs) {ks : RExpr} (hk : PE X m src ks) :
    ¬ RedUB X (.op (.conv .lvalue src cst fe rp) ty [ks]) m := by
  obtain ⟨c, hc⟩ := h.srcComp
  intro hu
  cases hu with
  | placed _ hs _ => exact not_slice_conv_comp hc hs
  | picked _ _ _ hs _ => exact not_slice_conv_comp hc hs
  | volObj _ _ _ _ _ _ _ hs =>
    rcases hs with hs | hs
    · exact not_slice_conv_comp hc hs
    · exact not_nullptr_conv_comp hc hs
  | nullptrAccess hn => exact not_nullptr_conv_comp hc hn
  | volAgg hacc _ _ _ _ _ hres _ hb _ hvt =>
    obtain ⟨_, -, hkk⟩ := h.src_done hk (by cases ks <;> simp_all [accessed, RExpr.done])
    cases hkk
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    obtain ⟨blk', hb', hok⟩ := h.read
    rw [hb] at hb'; cases hb'
    exact not_volTouchAgg (by simpa using namedObj_volFree h.srcVol) hok.2.2.2.2.2.2.2 hvt
  | volCplxLoad hv => simp [h.srcNonvol] at hv
  | bitField _ hbf _ => cases hbf; cases hk
  | volBitField _ _ _ _ _ hbf => cases hbf; cases hk
  | volVa hva => simp [vaAccessed] at hva
  | _ => first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hk; done)
    | (obtain ⟨_, _, hkk⟩ := h.src_done hk (by simp [RExpr.done]); cases hkk; done)
    | skip

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs src : Ast.Expr} {b off b' off' n al : Nat} {bs : List AByte}
  {cst fe : Bool} {rp : List ConvKind} {ty : QualType}

theorem AsgAgg.inertA_conv (h : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs) {ks : RExpr}
    (hk : PE ⟨L, a⟩ m src ks) : InertA L a m (.op (.conv .lvalue src cst fe rp) ty [ks]) := by
  obtain ⟨c, hc⟩ := h.srcComp
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | load hvol => simp [h.srcNonvol] at hvol
    notVolRedex := by cases ks <;> simp [VolRedex, h.srcNonvol]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    aggStep := by
      intro _ _ _ he hall _ m₁ hrm
      cases he
      obtain ⟨fp, hf, rfl⟩ := h.src_done hk (hall _ (by simp))
      exact h.red_conv_exists hf (readAt_revealMore hrm h.read)
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by cases ks <;> simp [VolRMWRedex]
    notUB := h.not_redUB_conv hk
    slice := fun hs => absurd hs (not_slice_conv_comp hc) }

end

/-! ### The right operand and the assignment's node -/

/-- The forms of the right operand, the lvalue conversion of `src`: the
source, the read with `src` partly designated (`PE`), and the bytes read. -/
inductive AggR (X : Ctx) (m : Mem) (src : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (ty : QualType) (rc : ValueCat) (rl : SrcPos)
    (b' off' n : Nat) (bs : List AByte) : RExpr → Prop
  | src : AggR X m src cst fe rp ty rc rl b' off' n bs (.src (.mk (.conv .lvalue src cst fe rp) ty rc rl))
  | node {ks} : PE X m src ks → AggR X m src cst fe rp ty rc rl b' off' n bs (.op (.conv .lvalue src cst fe rp) ty [ks])
  | val {fp} : Reads fp → AggR X m src cst fe rp ty rc rl b' off' n bs (.val (.agg bs) (aggReadFp fp b' off' n))

section
variable {X : Ctx} {m : Mem} {lhs src rhs : Ast.Expr} {b off b' off' n al : Nat} {bs : List AByte}
  {cst fe : Bool} {rp : List ConvKind} {ty ty' : QualType} {rc : ValueCat} {rl : SrcPos}

theorem AggR.reads {kr : RExpr} (h : AggR X m src cst fe rp ty rc rl b' off' n bs kr) : Reads kr.touched := by
  cases h with
  | src => exact reads_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.reads
  | val hf => exact reads_aggReadFp hf _ _ _

theorem AggR.not_exprConflict {kr : RExpr} (h : AggR X m src cst fe rp ty rc rl b' off' n bs kr) :
    ¬ ExprConflict kr := by
  cases h with
  | src => exact not_exprConflict_src
  | node hk => exact not_exprConflict_one hk.not_exprConflict
  | val => exact not_exprConflict_val

theorem AggR.not_pend {kr : RExpr} (h : AggR X m src cst fe rp ty rc rl b' off' n bs kr) {st : PendStore} {r : RExpr}
    (he : kr = .pend st r) : False := by
  cases h <;> cases he

theorem AggR.done {kr : RExpr} (h : AggR X m src cst fe rp ty rc rl b' off' n bs kr) (hd : kr.done.isSome) :
    ∃ fp, Reads fp ∧ kr = .val (.agg bs) (aggReadFp fp b' off' n) := by
  cases h with
  | val hf => exact ⟨_, hf, rfl⟩
  | _ => simp [RExpr.done] at hd

theorem getElem_pair_pendA {kl kr r : RExpr} {i : Nat} {st : PendStore} (hl : PE X m lhs kl)
    (hr : AggR X m src cst fe rp ty rc rl b' off' n bs kr) (h : [kl, kr][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact hl.not_pend
  | 1, h => simp at h; exact hr.not_pend h

/-- **The steps of the assignment's node**: the store, made at once. -/
theorem AsgAgg.red_node (h : AsgAgg X m lhs src b off b' off' n al bs) {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : AggR X m src cst fe rp ty rc rl b' off' n bs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty' [kl, kr]) m r' m') :
    ∃ fp, r' = .val (.agg bs) fp ∧ m' = setMem m b off bs := by
  obtain ⟨c, hc⟩ := h.comp
  cases hred with
  | assign _ hacc => rw [accessOf_composite hc] at hacc; cases hacc
  | assignAgg _ _ _ hsz _ _ hps hst =>
    obtain ⟨_, -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨_, -, hkr⟩ := hr.done (by simp [RExpr.done])
    cases hkr
    rw [h.size] at hsz; cases hsz
    have := padStore_eq h.len h.noPad hps
    subst this
    cases hst with
    | mk hres hb _ _ =>
      obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      exact ⟨_, rfl, by simp [setMem, hb]⟩
  | defer hsl hnc => simp only [storeLhs, Option.some.injEq] at hsl; subst hsl; exact absurd hc (hnc c)
  | pendLift _ hki => exact (getElem_pair_pendA hl hr hki).elim
  | _ => first
    | (simp_all [Ast.Expr.ty]; done)
    | (simp [compoundLhs] at *; done)
    | (cases hl; done)
    | (obtain ⟨_, _, hkk⟩ := h.lhs_done hl (by simp [RExpr.done]); cases hkk; done)
    | (obtain ⟨_, _, hkk⟩ := hr.done (by simp [RExpr.done]); cases hkk; done)
    | skip

/-- The node with its operands evaluated has a step, in any memory where
the destination is a slot. -/
theorem AsgAgg.red_node_exists (h : AsgAgg X m lhs src b off b' off' n al bs) {f₁ fp : Footprint}
    (hf₁ : Reads f₁) (hf : Reads fp) {m₁ : Mem} (hs : SlotAt m₁ b off n al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty' [.loc (.blk b off) f₁, .val (.agg bs) (aggReadFp fp b' off' n)])
      m₁ r' m' := by
  obtain ⟨c, hc⟩ := h.comp
  obtain ⟨blk, hb, hok, hw⟩ := hs
  have hf₂ := reads_aggReadFp hf b' off' n
  exact ⟨_, _, .assignAgg h.nonvol h.noVolIn hc h.size h.align (noConflict_reads (by simp [hf₁, hf₂]))
    (padStore_self h.laid h.len h.noPad) (.mk (resolve_at hb hok) hb hw h.len)
    (fun t _ => not_writeClash_reads (reads_append hf₁ hf₂) t) h.not_overlap⟩

theorem not_slice_assign_comp {T : Target} {lhs rhs : Ast.Expr} {c : CompositeId} (hc : lhs.ty.ty = .composite c)
    {kids : List RExpr} : ¬ RedInSlice T (.op (.assign lhs rhs) ty' kids) := by
  simp [RedInSlice, NodeInSlice, accessOf_composite hc]

theorem not_nullptr_assign_comp {lhs rhs : Ast.Expr} {c : CompositeId} (hc : lhs.ty.ty = .composite c)
    {kids : List RExpr} : ¬ NullptrRedex (.op (.assign lhs rhs) ty' kids) := by
  unfold NullptrRedex
  split <;> simp_all

/-- **The assignment's node is not undefined.** -/
theorem AsgAgg.not_redUB_node (h : AsgAgg X m lhs src b off b' off' n al bs) {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : AggR X m src cst fe rp ty rc rl b' off' n bs kr) :
    ¬ RedUB X (.op (.assign lhs rhs) ty' [kl, kr]) m := by
  obtain ⟨c, hc⟩ := h.comp
  intro hu
  cases hu with
  | placed _ hs _ => exact not_slice_assign_comp hc hs
  | picked _ _ _ hs _ => exact not_slice_assign_comp hc hs
  | volObj _ _ _ _ _ _ _ hs =>
    rcases hs with hs | hs
    · exact not_slice_assign_comp hc hs
    · exact not_nullptr_assign_comp hc hs
  | nullptrAccess hn => exact not_nullptr_assign_comp hc hn
  | volCplxStore hv => simp [h.nonvol] at hv
  | bitField _ hbf _ => cases hbf; cases hl
  | volBitField _ _ _ _ _ hbf => cases hbf; cases hl
  | volAgg hacc _ _ _ _ _ hres _ hb _ hvt =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨_, -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouchAgg (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb) hvt
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva
  | _ => first
    | (simp_all [compoundLhs]; done)
    | skip

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs src rhs : Ast.Expr} {b off b' off' n al : Nat} {bs : List AByte}
  {cst fe : Bool} {rp : List ConvKind} {ty ty' : QualType} {rc : ValueCat} {rl : SrcPos}

theorem AsgAgg.inertA_node (h : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs) {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : AggR ⟨L, a⟩ m src cst fe rp ty rc rl b' off' n bs kr) :
    InertA L a m (.op (.assign lhs rhs) ty' [kl, kr]) := by
  obtain ⟨c, hc⟩ := h.comp
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [h.nonvol] at hvol
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex, h.nonvol]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    aggStep := by
      intro _ _ _ he hall _ m₁ hrm
      cases he
      obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl (hall _ (by simp))
      obtain ⟨fp, hf, rfl⟩ := hr.done (hall _ (by simp))
      exact h.red_node_exists hf₁ hf (slotAt_revealMore hrm h.slot)
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB_node hl hr
    slice := fun hs => absurd hs (not_slice_assign_comp hc) }

end

/-! ### The evaluation -/

/-- The forms of the evaluation of `lhs = src` (the right operand the
lvalue conversion of `src`): the source, the node with its operands
partly evaluated in any interleaving (`PE`, `AggR`), and its value, the
bytes copied, with the memory holding them at the destination. -/
inductive AGS (X : Ctx) (m : Mem) (lhs src : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (ty : QualType) (rc : ValueCat)
    (rl : SrcPos) (ty' : QualType) (cat : ValueCat) (loc : SrcPos) (b off b' off' n : Nat) (bs : List AByte) :
    RExpr → Mem → Prop
  | src : AGS X m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs
      (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) m
  | node {kl kr} : PE X m lhs kl → AggR X m src cst fe rp ty rc rl b' off' n bs kr →
      AGS X m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs
        (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' [kl, kr]) m
  | done {fp} : AGS X m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs (.val (.agg bs) fp) (setMem m b off bs)

/-- The work left in the evaluation. -/
def agsW (lhs src : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + ew src + 4
  | r => W r

section
variable {L : Linked} {a : Act} {m : Mem} {lhs src : Ast.Expr} {b off b' off' n al : Nat} {bs : List AByte}
  {cst fe : Bool} {rp : List ConvKind} {ty ty' : QualType} {rc cat : ValueCat} {rl loc : SrcPos}

theorem not_exprConflict_AGSnode {kl kr : RExpr} (hl : PE ⟨L, a⟩ m lhs kl)
    (hr : AggR ⟨L, a⟩ m src cst fe rp ty rc rl b' off' n bs kr) {rhs : Ast.Expr} :
    ¬ ExprConflict (.op (.assign lhs rhs) ty' [kl, kr]) :=
  not_exprConflict_two hl.not_exprConflict hr.not_exprConflict
    (not_kidsConflict_pair (conflict_reads hl.reads hr.reads) (conflict_reads hr.reads hl.reads))

theorem AggR.inertA_plug (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs) {kr : RExpr}
    (hr : AggR ⟨L, a⟩ m src cst fe rp ty rc rl b' off' n bs kr) {r₀ x r' : RExpr} (hp : Plug kr r₀ x r') :
    InertA L a m r₀ := by
  cases hr with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact (inert_src (by intros; simp)).toA
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact ha.inertA_conv hk
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert.toA
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val.toA

theorem AggR.inertA_plugRet (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs) {kr : RExpr}
    (hr : AggR ⟨L, a⟩ m src cst fe rp ty rc rl b' off' n bs kr) {r₀ x r' : RExpr} (hp : PlugRet kr r₀ x r') :
    InertA L a m r₀ := by
  cases hr with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact (inert_src (by intros; simp)).toA
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact ha.inertA_conv hk
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert.toA
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val.toA

/-- **The steps of the evaluation.** -/
theorem step_AGS {E : EnvSpec} {log : List Event} (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs)
    {r : RExpr} {m' : Mem} (h : AGS ⟨L, a⟩ m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs r m')
    (hd : r.done = none) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r ec k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec k a stk m'' ∧
      AGS ⟨L, a⟩ m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs r' m'' ∧ agsW lhs src r' < agsW lhs src r := by
  cases h with
  | src =>
    have hin : InertA L a m (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) :=
      (inert_src (by intros; simp)).toA
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inertA
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src (good_of_locVal ha.loc)) .src, by simp [agsW, W, Wl, ew]; omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' [kl, kr]) r₀ x r' →
        InertA L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inertA_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert.toA
      · exact hr.inertA_plug ha hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' [kl, kr]) r₀ x r' →
        InertA L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inertA_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert.toA
      · exact hr.inertA_plugRet ha hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inertA hpos hposr (not_exprConflict_AGSnode hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · obtain ⟨fp, rfl, rfl⟩ := ha.red_node hl hr hred
      exact ⟨.done, by simp [agsW, W]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx) hr, by simp [agsW, W, Wl]; omega⟩
    · cases hr with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src hp'
        cases hred with
        | unfold hk =>
          simp [kidsOf] at hk; subst hk
          exact ⟨.node hl (.node (.src (good_of_locVal ha.srcLoc))), by simp [agsW, W, Wl, ew]⟩
        | vmUnfold hk => simp [vmKids] at hk
      | node hk =>
        rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨ks', hp'', rfl⟩
        · obtain ⟨fp, hf, rfl, rfl⟩ := ha.red_conv hk hred
          exact ⟨.node hl (.val hf), by simp [agsW, W, Wl]⟩
        · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hk
          obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
          have := plug_W hp'' hw
          exact ⟨.node hl (.node (back hx)), by simp [agsW, W, Wl]; omega⟩
      | val => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_AGS_exists {E : EnvSpec} {log : List Event} (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs)
    {r : RExpr} {m' : Mem} (h : AGS ⟨L, a⟩ m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs r m')
    (hd : r.done = none) {ec : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr r ec k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr hl hr =>
    have hnc := not_exprConflict_AGSnode (ty' := ty') (rhs := .mk (.conv .lvalue src cst fe rp) ty rc rl) hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      obtain ⟨f₁, hf₁, rfl⟩ := ha.lhs_done hl (by simp [hdl])
      cases hr with
      | src => exact step_of_red hnc rfl (.kid (i := 1) rfl .here) (.unfold rfl)
      | @node ks hk =>
        cases hdk : ks.done with
        | none =>
          obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hk hdk
          exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl (.kid (i := 0) rfl hp)) hred
        | some _ =>
          obtain ⟨fp, hf, rfl⟩ := ha.src_done hk (by simp [hdk])
          obtain ⟨r', m'', hred⟩ := ha.red_conv_exists (cst := cst) (fe := fe) (rp := rp) (ty := ty) hf ha.read
          exact step_of_red hnc rfl (.kid (i := 1) rfl .here) hred
      | val hf =>
        obtain ⟨r', m'', hred⟩ := ha.red_node_exists (rhs := .mk (.conv .lvalue src cst fe rp) ty rc rl) (ty' := ty')
          hf₁ hf ha.slot
        exact step_of_red hnc rfl .here hred
  | done => simp [RExpr.done] at hd

/-- **A structure assignment `lhs = src` evaluates silently to the bytes
`bs` copied**, in the memory with them written at the destination
(`setMem m b off bs`, C17 6.5.16.1p2). -/
theorem exec_assignAgg {E : EnvSpec} {log : List Event} (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs)
    {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.agg bs) fp) ec k a stk (setMem m b off bs))
      (.expr (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) ec k a stk m) := by
  suffices key : ∀ r m', AGS ⟨L, a⟩ m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs r m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.agg bs) fp) ec k a stk (setMem m b off bs))
        (.expr r ec k a stk m') from key _ _ .src
  intro r
  induction hw : agsW lhs src r using Nat.strongRecOn generalizing r with
  | ind w ih =>
    intro m' h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_AGS_exists ha h hd) (fun l st hs => (step_AGS ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, r', m'', rfl, h', hw'⟩ := step_AGS ha h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl m'' h'

variable {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **A structure assignment statement** `lhs = src;` (`t = heap[i];`,
`heap[c] = t;`). -/
theorem exec_assignAggStmt {k : Cont} {stk : List Frame} (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs)
    (h : Exec L E log Q (.stmt .null k a stk (setMem m b off bs))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_assignAgg ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

end

/-! ### Structures of integer members

The layout premises of `AsgAgg` for a structure or union whose members
are non-volatile integers other than bit-fields (`struct rec { unsigned
key; unsigned serial; }`), checked by evaluation: no volatile part
(`noVolIn_ints`), a known padding layout (`laidOut_ints`), and no
padding byte when every byte is some member's (`noPad_ints`). -/

/-- A member that is a non-volatile integer, not a bit-field. -/
def intMember (mb : Member) : Bool :=
  mb.bitField.isNone && !mb.type.quals.volatile && match mb.type.ty with
    | .int _ => true
    | _ => false

theorem intMember_ty {mb : Member} (h : intMember mb = true) :
    mb.bitField = none ∧ mb.type.quals.volatile = false ∧ ∃ k, mb.type.ty = .int k := by
  simp only [intMember, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · exact ⟨_, ‹_›⟩
  · cases h3

theorem noVolIn_int {cs : Array Composite} {q : QualType} {k : IntKind} (hv : q.quals.volatile = false)
    (ht : q.ty = .int k) : ¬ VolIn cs q := by
  intro h
  cases h with
  | here h => simp_all
  | elem h => rw [ht] at h; cases h
  | member h => rw [ht] at h; cases h

/-- **A structure of integer members has no volatile part.** -/
theorem noVolIn_ints {cs : Array Composite} {c : CompositeId} {d : Composite} (hd : cs[c]? = some d)
    (hm : d.members.toList.all intMember = true) {q : QualType} (hq : q.quals.volatile = false)
    (ht : q.ty = .composite c) : ¬ VolIn cs q := by
  intro h
  cases h with
  | here h => simp_all
  | elem h => rw [ht] at h; cases h
  | member h hmo hv _ =>
    rw [ht] at h; cases h
    simp only [memberOf, hd] at hmo
    have hmem := Array.mem_of_getElem? hmo
    obtain ⟨-, h2, k, h3⟩ := intMember_ty (List.all_eq_true.mp hm _ (Array.mem_toList_iff.mpr hmem))
    exact noVolIn_int h2 h3 hv

/-- **A structure of integer members is laid out.** -/
theorem laidOut_ints {T : Target} {cs : Array Composite} {c : CompositeId} {d : Composite} (hd : cs[c]? = some d)
    (hm : d.members.toList.all intMember = true) : LaidOut T cs (.composite c) := by
  have hm' : ∀ mb ∈ d.members, ∃ k, mb.type.ty = .int k := fun mb hmb =>
    (intMember_ty (List.all_eq_true.mp hm _ (Array.mem_toList_iff.mpr hmb))).2.2
  refine .comp hd (fun mb hmb _ _ => ?_) fun mb hmb _ => ?_
  · obtain ⟨k, hk⟩ := hm' mb hmb; simp [hk, layoutSize, scalarSize]
  · obtain ⟨k, hk⟩ := hm' mb hmb; exact .leaf (by simp [hk]) (by simp [hk])

theorem not_padAt_int {T : Target} {cs : Array Composite} {k : IntKind} {o : Nat} : ¬ PadAt T cs (.int k) o := by
  intro h; cases h

/-- Byte `o` of the structure `d` is a byte of an integer member. -/
def intCovered (T : Target) (cs : Array Composite) (d : Composite) (o : Nat) : Bool :=
  d.members.toList.any fun mb => intMember mb && match layoutSize T cs mb.type.ty with
    | some s => decide (mb.offset ≤ o) && decide (o < mb.offset + s)
    | none => false

/-- **A structure every byte of which is an integer member's has no
padding byte** (C17 6.2.6.1p6: padding is a byte no member covers). -/
theorem noPad_ints {T : Target} {cs : Array Composite} {c : CompositeId} {d : Composite} (hd : cs[c]? = some d)
    (hc : (List.range d.size).all (intCovered T cs d) = true) (o : Nat) : ¬ PadAt T cs (.composite c) o := by
  intro h
  cases h with
  | comp hd' hlt _ hp =>
    rw [hd] at hd'; cases hd'
    have hco := List.all_eq_true.mp hc o (List.mem_range.mpr hlt)
    simp only [intCovered, List.any_eq_true] at hco
    obtain ⟨mb, hmb, hco⟩ := hco
    simp only [Bool.and_eq_true] at hco
    obtain ⟨him, hcov⟩ := hco
    obtain ⟨hbf, -, k, hk⟩ := intMember_ty him
    split at hcov
    · rename_i s hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
      have hcv : memberCovers T cs mb o := by
        simp only [memberCovers, hbf]
        exact ⟨hcov.1, fun s' hs' => by rw [hs] at hs'; cases hs'; exact hcov.2⟩
      have := hp _ (Array.mem_toList_iff.mp hmb) hcv
      rw [hk] at this
      exact not_padAt_int this
    · cases hcov

end VerifiedCC.Logic
