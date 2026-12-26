/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteOwned

/-!
# Slot promotion's invariant: a promoted instance's block kept (M3-c-2b)

docs/design/OPT.md, section 3.3 (M3). `Promote.Inv`'s `flow_sound`
(`Proof/Opt/PromoteInv.lean`) says what a candidate's instance holds
(`CandOK`: a live object, and the encoding of a value). Those facts are
of the block alone: its contents, liveness, size and kind (`Keep`). A
step keeps them for every block it does not write or free:

* a memory operation through a pointer that does not refer to the block
  (`Mem.PtrBlock`), or that only reveals, exposes or shares blocks
  (`Bridge.Grow`), or allocates new ones;
* an instruction whose temporaries, context and slot operands do not
  refer to the block (`instr_keep`, `vinstr_keep`: premises on the
  operands only);
* the environment's operations, of a private block (`Priv.MemOK`: no
  object's in-range bytes refer to it, it is neither exposed nor
  shared, and function blocks are small, `FunSmall`) below the old
  `next`, the units' (`.unit`), with no loader mark (`EnvP`,
  `envOps_keep`). For a candidate's instance, `SlotInst` gives the
  block, its owner and the absent loader mark; privacy and the bound
  come from the state's invariant.
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Proof.Opt.Priv (MemOK ValRef ByteRef CtxOK)

/-- **Block `b` is kept**: its contents, liveness, size and kind. -/
def Keep (b : BlockId) (m m' : Mem) : Prop :=
  ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.contents = blk.contents ∧
    blk'.alive = blk.alive ∧ blk'.size = blk.size ∧ blk'.kind = blk.kind

namespace Keep

variable {b : BlockId}

theorem refl (b : BlockId) (m : Mem) : Keep b m m := fun blk h => ⟨blk, h, rfl, rfl, rfl, rfl⟩

theorem trans {m m₁ m₂ : Mem} (h₁ : Keep b m m₁) (h₂ : Keep b m₁ m₂) : Keep b m m₂ := fun blk h => by
  obtain ⟨blk₁, h1, c1, a1, s1, k1⟩ := h₁ blk h
  obtain ⟨blk₂, h2, c2, a2, s2, k2⟩ := h₂ blk₁ h1
  exact ⟨blk₂, h2, c2.trans c1, a2.trans a1, s2.trans s1, k2.trans k1⟩

theorem ofEq {m m' : Mem} (hb : m'.blocks = m.blocks) : Keep b m m' := fun blk h => ⟨blk, by rw [hb]; exact h, rfl, rfl, rfl, rfl⟩

theorem ofGrow {m m' : Mem} (h : Bridge.Grow m m') : Keep b m m' := fun blk hb => by
  obtain ⟨addr, e, s, h', -⟩ := h.same b blk hb
  exact ⟨_, h', rfl, rfl, rfl, rfl⟩

theorem update_ne {m : Mem} {b' : BlockId} (blk' : C.Block) (hne : b' ≠ b) : Keep b m (m.update b' blk') :=
  fun blk h => ⟨blk, by simp [Mem.update, Ne.symm hne, h], rfl, rfl, rfl, rfl⟩

/-- An update keeping the block's contents, liveness, size and kind. -/
theorem update_same {m : Mem} {blk₀ blk' : C.Block} (hb : m.blocks b = some blk₀) (hc : blk'.contents = blk₀.contents)
    (ha : blk'.alive = blk₀.alive) (hs : blk'.size = blk₀.size) (hk : blk'.kind = blk₀.kind) :
    Keep b m (m.update b blk') := fun blk h => by
  rw [hb] at h; cases h
  exact ⟨blk', by simp [Mem.update], hc, ha, hs, hk⟩

theorem setAt_ne {m : Mem} {b' : BlockId} (off : Nat) (bs : List AByte) (hne : b' ≠ b) :
    Keep b m (m.setAt b' off bs) := by
  unfold Mem.setAt
  split
  · exact update_ne _ hne
  · exact refl _ _

theorem setLive (m : Mem) (b' : BlockId) (off : Nat) (x : Bool) : Keep b m (m.setLive b' off x) := ofEq rfl

theorem commit (m : Mem) (p : Ptr) (s : Bool) : Keep b m (m.commit p s) :=
  ofEq (Bridge.LiveOwner.OwnK.commit_blocks m p s)

theorem commitAdd (m : Mem) (p : Ptr) (k : Int) : Keep b m (m.commitAdd p k) := by
  unfold Mem.commitAdd
  split
  · exact refl _ _
  · exact commit _ _ _

theorem alloc {m : Mem} (hb : b < m.next) (n al : Nat) (ty : DeclTy) (k : BlockKind) (o : Owner) (rl : Bool) :
    Keep b m (m.alloc n al ty k o rl).1 :=
  fun blk h => ⟨blk, by simp [Mem.alloc, Mem.update, Nat.ne_of_lt hb, h], rfl, rfl, rfl, rfl⟩

theorem free_ne {m : Mem} {b' : BlockId} (blk' : C.Block) (hne : b' ≠ b) : Keep b m (m.free b' blk') :=
  fun blk h => ⟨blk, by simp [Mem.free, Mem.update, Ne.symm hne, h], rfl, rfl, rfl, rfl⟩

theorem freeAll : ∀ {m : Mem} {bs : List BlockId}, b ∉ bs → Keep b m (m.freeAll bs)
  | _, [], _ => refl _ _
  | m, b' :: bs, h => by
    simp only [Mem.freeAll]
    have hne : b' ≠ b := fun e => h (e ▸ List.mem_cons_self)
    have h' : b ∉ bs := fun hm => h (List.mem_cons_of_mem _ hm)
    split
    · exact (free_ne _ hne).trans (freeAll h')
    · exact freeAll h'

theorem zeroPick {m m' : Mem} {ok p b'} (h : Mem.ZeroPick m ok p b' m') : Keep b m m' := by
  rcases h.memEq with rfl | ⟨q, c, rfl⟩
  · exact refl _ _
  · exact commit _ q c

theorem sameObj {m : Mem} {p q : Ptr} {m' : Mem} {b' : BlockId} {o₁ o₂ : Nat} (h : Mem.SameObj m p q m' b' o₁ o₂) :
    Keep b m m' := by
  cases h <;> first | exact refl _ _ | exact commit _ _ _ | exact (commit _ _ _).trans (commit _ _ _) | exact ofEq rfl

theorem decode {m : Mem} {c : Chunk} {bs : List AByte} {m' : Mem} {v : Val} (h : Mem.Decode m c bs m' v) :
    Keep b m m' := by
  cases h with
  | ptrWhole => exact refl _ _
  | ptrInts _ hr _ _ => exact (ofGrow (Bridge.revealFrags_grow hr)).trans (ofEq rfl)
  | int he _ => exact ofGrow (Bridge.exposeFrags_grow he)
  | bool he _ _ => exact ofGrow (Bridge.exposeFrags_grow he)
  | flt he _ => exact ofGrow (Bridge.exposeFrags_grow he)
  | cplx he _ => exact ofGrow (Bridge.exposeFrags_grow he)
  | indet _ _ he _ => exact ofGrow (Bridge.exposeFrags_grow he)
  | ptrIndet _ hr _ => exact ofGrow (Bridge.revealFrags_grow hr)
  | fnWhole => exact refl _ _
  | fnInts _ hr _ _ => exact ofGrow (Bridge.revealFrags_grow hr)
  | fnIndet _ hr _ => exact ofGrow (Bridge.revealFrags_grow hr)

/-- A load writes no byte. -/
theorem load {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b' : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m c al p b' off m' v) : Keep b m m' := by
  cases h with
  | mk _ _ hd => exact (commit m p true).trans (decode hd)

end Keep

/-! ### The block an access resolves to -/

theorem resolve_ptrBlock {m : Mem} {p : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (h : Mem.Resolve m p n al b off) :
    Mem.PtrBlock p b := by
  cases h with
  | blk => exact .inl ⟨_, _, rfl⟩
  | amb => exact .inr ⟨_, _, _, _, rfl, .inr rfl⟩

theorem resolve_ne {m : Mem} {q : Ptr} {n al : Nat} {b b' : BlockId} {off : Nat}
    (h : Mem.Resolve m (m.norm q) n al b' off) (hq : ¬ Mem.PtrBlock q b) : b' ≠ b := by
  rintro rfl
  exact hq (Priv.ptrBlock_norm (resolve_ptrBlock h))

theorem load_ne {m : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b b' : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m c al q b' off m' v) (hq : ¬ Mem.PtrBlock q b) : b' ≠ b := by
  cases h with
  | mk hR _ _ => exact resolve_ne hR hq

namespace Keep

variable {b : BlockId}

theorem store {m : Mem} {c : Chunk} {al : Nat} {q : Ptr} {v : Val} {b' : BlockId} {off : Nat} {m' : Mem}
    (h : Mem.Store m c al q v b' off m') (hq : ¬ Mem.PtrBlock q b) : Keep b m m' := by
  cases h with
  | mk hR _ _ _ => exact (commit m q true).trans (update_ne _ (resolve_ne hR hq))

theorem initialise {m : Mem} {c : Chunk} {al : Nat} {q : Ptr} {v : Val} {b' : BlockId} {off : Nat} {m' : Mem}
    (h : Mem.Initialise m c al q v b' off m') (hq : ¬ Mem.PtrBlock q b) : Keep b m m' := by
  cases h with
  | mk hR _ _ => exact (commit m q true).trans (update_ne _ (resolve_ne hR hq))

theorem loadV {m : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b' : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.LoadV m c al q b' off m' v) (hq : ¬ Mem.PtrBlock q b) : Keep b m m' := by
  rcases Mem.loadV_frame h with h | ⟨m₀, v₀, blk, bs, hl, -, rfl, -⟩ | ⟨_, _, _, _, _, hl₁, -, -, hlw⟩
  · exact load h
  · exact (load hl).trans (update_ne _ (load_ne hl hq))
  · exact (update_ne (Mem.setBytes _ _ _) (load_ne hl₁ hq)).trans (load hlw)

theorem loadAt {ch : LoadKind} {m : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b' : BlockId} {off : Nat} {m' : Mem}
    {v : Val} (h : LoadAt ch m c al q b' off m' v) (hq : ¬ Mem.PtrBlock q b) : Keep b m m' := by
  cases ch
  case plain => exact load h
  case fnPtr =>
    rcases h.fnPtr_cases with h | h
    · exact loadV h hq
    · exact load h
  all_goals exact loadV h hq

theorem vaPtrField {m : Mem} {bs : List AByte} {m' : Mem} {q : Ptr} (h : C.VaPtrField m bs m' q) : Keep b m m' := by
  cases h with
  | dec hd => exact decode hd
  | none _ => exact refl _ _

theorem vaListGet {m : Mem} {p : Ptr} {b' : BlockId} {off : Nat} {m' : Mem} {gp : Nat} {ovf reg : Ptr}
    (h : C.VaListGet m p b' off m' gp ovf reg) : Keep b m m' := by
  cases h with
  | mk _ _ hd h₁ h₂ => exact (commit m p true).trans ((decode hd).trans ((vaPtrField h₁).trans (vaPtrField h₂)))

theorem vaListGetFp {m : Mem} {p : Ptr} {b' : BlockId} {off : Nat} {m' : Mem} {fo : Nat} {ovf reg : Ptr}
    (h : C.VaListGetFp m p b' off m' fo ovf reg) : Keep b m m' := by
  cases h with
  | mk _ _ hd h₁ h₂ => exact (commit m p true).trans ((decode hd).trans ((vaPtrField h₁).trans (vaPtrField h₂)))

/-- A bit-field read writes no byte. -/
theorem bfRead {m : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b' : BlockId} {o : Nat} {m' : Mem} {v : Val}
    (h : Mem.BFRead m bf b' o m' v) : Keep b m m' := by
  cases h with
  | mk _ he => exact ofGrow (Bridge.exposeFrags_grow he)

/-- A bit-field write writes only its own block. -/
theorem bfWrite {m : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b' : BlockId} {o : Nat} {x : Int} {m' : Mem}
    (h : Mem.BFWrite m bf b' o x m') (hne : b' ≠ b) : Keep b m m' := by
  cases h with
  | mk _ he _ _ => exact (ofGrow (Bridge.exposeFrags_grow he)).trans (update_ne _ hne)

theorem vaOvfNext {m m' : Mem} {b' : BlockId} {o : Nat} {np : Ptr} (h : C.VaOvfNext m b' o m' np) : Keep b m m' := by
  cases h with
  | inBlock => exact refl _ _
  | past _ _ hr => exact ofGrow (Bridge.reveal_grow hr)

end Keep

theorem vaListGet_ne {m : Mem} {q : Ptr} {b b' : BlockId} {off : Nat} {m' : Mem} {gp : Nat} {ovf reg : Ptr}
    (h : C.VaListGet m q b' off m' gp ovf reg) (hq : ¬ Mem.PtrBlock q b) : b' ≠ b := by
  cases h with
  | mk hR _ _ _ _ => exact resolve_ne hR hq

theorem vaListGetFp_ne {m : Mem} {q : Ptr} {b b' : BlockId} {off : Nat} {m' : Mem} {fo : Nat} {ovf reg : Ptr}
    (h : C.VaListGetFp m q b' off m' fo ovf reg) (hq : ¬ Mem.PtrBlock q b) : b' ≠ b := by
  cases h with
  | mk hR _ _ _ _ => exact resolve_ne hR hq

/-- **An instruction keeps a block it cannot name**: one no temporary,
symbol, `va` area or slot operand of the instruction refers to. -/
theorem instr_keep {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : IR.Instr} {m m' : Mem} {b : BlockId}
    (hI : InstrStep X ρ i m ρ' m') (hρ : ∀ x, ¬ ValRef b (ρ x)) (hX : CtxOK X b)
    (hsl : ∀ s ∈ Compile.Opt.instrSlots i, ∀ bb, X.slot s = some bb → bb ≠ b) : Keep b m m' := by
  have pv : ∀ (e : Expr .ptr) {q : Ptr}, (∀ s ∈ Compile.Opt.slotsOf e, s ∈ Compile.Opt.instrSlots i) →
      e.eval X ρ = some (.ptr q) → ¬ Mem.PtrBlock q b := fun e q hs he =>
    Priv.eval_unref hρ hX.sym e (fun s bb ht hb => hsl s (hs s (Priv.topSlot_mem ht)) bb hb) he
  cases hI with
  | set => exact Keep.refl _ _
  | load hp hL _ => exact Keep.loadAt hL (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)
  | store hp _ hS _ => exact Keep.store hS (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)
  | init hp _ hS _ _ => exact Keep.initialise hS (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)
  | ptrAdd => exact Keep.commitAdd _ _ _
  | ptrEq => exact Keep.ofEq rfl
  | ptrRel _ _ _ hO => exact Keep.sameObj hO
  | ptrDiff _ _ hO => exact Keep.sameObj hO
  | ptrAddDyn => exact Keep.commitAdd _ _ _
  | ptrDiffDyn _ _ _ hO => exact Keep.sameObj hO
  | aload hp hL _ => exact Keep.loadAt hL (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)
  | astore hp _ hS _ => exact Keep.store hS (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)
  | armw hp _ hL _ hS _ =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.loadAt hL hq).trans (Keep.store hS hq)
  | afence | asfence => exact Keep.refl _ _
  | vaStart _ hp hR _ _ _ =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.commit _ _ _).trans ((Keep.setAt_ne _ _ (resolve_ne hR hq)).trans (Keep.setLive _ _ _ _))
  | vaEnd => exact (Keep.commit _ _ _).trans (Keep.setLive _ _ _ _)
  | vaCopy hd _ _ _ hR _ _ _ _ =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hd
    exact (Keep.commit _ _ _).trans ((Keep.commit _ _ _).trans
      ((Keep.setAt_ne _ _ (resolve_ne hR hq)).trans (Keep.setLive _ _ _ _)))
  | vaArgReg _ hp hg _ _ hL =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.vaListGet hg).trans ((Keep.commitAdd _ _ _).trans ((Keep.load hL).trans
      (Keep.setAt_ne _ _ (vaListGet_ne hg hq))))
  | vaArgOvf _ hp hg _ _ hL _ _ _ _ hn =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.vaListGet hg).trans ((Keep.commit _ _ _).trans ((Keep.load hL).trans ((Keep.vaOvfNext hn).trans
      (Keep.setAt_ne _ _ (vaListGet_ne hg hq)))))
  | vaArgSse _ hp hg _ _ hL =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.vaListGetFp hg).trans ((Keep.commitAdd _ _ _).trans ((Keep.load hL).trans
      (Keep.setAt_ne _ _ (vaListGetFp_ne hg hq))))
  | vaArgSseOvf _ hp hg _ _ hL _ _ _ _ hn =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.vaListGetFp hg).trans ((Keep.commit _ _ _).trans ((Keep.load hL).trans ((Keep.vaOvfNext hn).trans
      (Keep.setAt_ne _ _ (vaListGetFp_ne hg hq)))))
  | ptrToInt _ _ hP _ => exact Keep.ofGrow (Bridge.ptrToInt_grow hP)
  | intToPtr => exact Keep.ofEq rfl
  | ptrTruth => exact Keep.refl _ _
  | @copy _ _ _ pd ps bd _ _ _ _ _ _ _ _ _ hd _ hR =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hd
    exact (Keep.commit _ _ _).trans ((Keep.commit _ _ _).trans (Keep.update_ne _ (resolve_ne hR hq)))
  | copyZero _ _ hZd hZs => exact (Keep.zeroPick hZd).trans (Keep.zeroPick hZs)
  | farith => exact Keep.refl _ _
  | fconv => exact Keep.refl _ _
  | bfload _ _ _ _ _ hB => exact (Keep.commit _ _ _).trans (Keep.bfRead hB)
  | bfstore _ hp _ _ hR _ _ _ hB =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.commit _ _ _).trans (Keep.bfWrite hB (resolve_ne hR hq))
  | bfinit _ hp _ _ hR _ _ hB =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact (Keep.commit _ _ _).trans (Keep.bfWrite hB (resolve_ne hR hq))

/-- **A volatile access keeps a block it cannot name**, as `instr_keep`. -/
theorem vinstr_keep {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : IR.Instr} {m m' : Mem} {ev : Event} {b : BlockId}
    (hI : VolInstrStep X ρ i m ev ρ' m') (hρ : ∀ x, ¬ ValRef b (ρ x)) (hX : CtxOK X b)
    (hsl : ∀ s ∈ Compile.Opt.instrSlots i, ∀ bb, X.slot s = some bb → bb ≠ b) : Keep b m m' := by
  have pv : ∀ (e : Expr .ptr) {q : Ptr}, (∀ s ∈ Compile.Opt.slotsOf e, s ∈ Compile.Opt.instrSlots i) →
      e.eval X ρ = some (.ptr q) → ¬ Mem.PtrBlock q b := fun e q hs he =>
    Priv.eval_unref hρ hX.sym e (fun s bb ht hb => hsl s (hs s (Priv.topSlot_mem ht)) bb hb) he
  cases hI with
  | load _ hp hL hR hV =>
    exact (Keep.loadAt hL (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)).trans
      (Keep.ofGrow ((Bridge.reveal_grow hR).trans (Bridge.volVal_grow hV)))
  | store hp _ hS hR hV =>
    exact (Keep.store hS (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)).trans
      (Keep.ofGrow ((Bridge.reveal_grow hR).trans (Bridge.volVal_grow hV)))

/-- **An atomic access that hits a volatile bit keeps a block it cannot
name**, as `vinstr_keep`. -/
theorem avinstr_keep {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : IR.Instr} {m m' : Mem} {ev : Event} {b : BlockId}
    (hI : AtomVolInstrStep X ρ i m ev ρ' m') (hρ : ∀ x, ¬ ValRef b (ρ x)) (hX : CtxOK X b)
    (hsl : ∀ s ∈ Compile.Opt.instrSlots i, ∀ bb, X.slot s = some bb → bb ≠ b) : Keep b m m' := by
  have pv : ∀ (e : Expr .ptr) {q : Ptr}, (∀ s ∈ Compile.Opt.slotsOf e, s ∈ Compile.Opt.instrSlots i) →
      e.eval X ρ = some (.ptr q) → ¬ Mem.PtrBlock q b := fun e q hs he =>
    Priv.eval_unref hρ hX.sym e (fun s bb ht hb => hsl s (hs s (Priv.topSlot_mem ht)) bb hb) he
  cases hI with
  | load hp hL _ hR hV =>
    exact (Keep.loadAt hL (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)).trans
      (Keep.ofGrow ((Bridge.reveal_grow hR).trans (Bridge.volVal_grow hV)))
  | store hp _ hS _ hR hV =>
    exact (Keep.store hS (pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp)).trans
      (Keep.ofGrow ((Bridge.reveal_grow hR).trans (Bridge.volVal_grow hV)))
  | rmw hp _ hL _ hS _ hR hV₁ hV₂ =>
    have hq := pv _ (fun s hs => by simp [Compile.Opt.instrSlots, hs]) hp
    exact ((Keep.loadAt hL hq).trans (Keep.store hS hq)).trans
      (Keep.ofGrow (((Bridge.reveal_grow hR).trans (Bridge.volVal_grow hV₁)).trans (Bridge.volVal_grow hV₂)))

/-! ### Allocation, the ABI, the environment -/

namespace Keep

variable {b : BlockId}

theorem allocSlots {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs)
    (hb : b < m.next) : Keep b m m' := by
  induction h with
  | nil => exact refl _ _
  | cons _ _ _ ih => exact (alloc hb _ _ _ _ _ _).trans (ih (Nat.lt_succ_of_lt hb))

theorem bindParams {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) (hb : b < m.next) : Keep b m m' := by
  induction h with
  | @cons σ m s t ps v vs d m₂ σ' m' bs _ _ hI _ ih =>
    have h1 := alloc hb d.size d.align (f.tables.declTy u d.type) (.object true) .unit false (b := b)
    have h2 := initialise hI (Priv.not_ptrBlock_blk (Nat.ne_of_gt hb))
    exact (h1.trans h2).trans (ih (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hb)
      (Bridge.LiveOwner.OwnK.initialise hI).next))
  | nil => exact refl _ _

theorem vaInstall {m : Mem} {R O : BlockId} (hR : R ≠ b) (hO : O ≠ b) : ∀ (l : List VaSlot), Keep b m (m.vaInstall R O l)
  | [] => refl _ _
  | x :: l => by
    simp only [Mem.vaInstall]
    refine Keep.trans ?_ (vaInstall (m := { (m.setAt _ _ _) with vaSlots := _ }) hR hO l)
    refine (setAt_ne _ _ ?_).trans (ofEq rfl)
    split <;> assumption

theorem vaEntry {T : LeanCFrontend.Target} {u : Nat} {va : Option (Nat × Nat × Nat)}
    {tys : List LeanCFrontend.Ast.CType} {vs : List Val} {m : Mem} {bs : List BlockId} {vf : Option VaFrame}
    {bs' : List BlockId} {m' : Mem} (h : VaEntry T u va tys vs m bs vf bs' m') (hb : b < m.next) : Keep b m m' := by
  cases h with
  | plain => exact refl _ _
  | @va gp fp o tys vs m bs lay osz =>
    have h1 := alloc hb vaRegSaveSize 16 .untyped (.object true) .unit false (b := b)
    have h2 := alloc (m := (m.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1) (Nat.lt_succ_of_lt hb)
      (max osz 1) 16 .untyped (.object true) .unit false
    exact (h1.trans h2).trans (vaInstall (Nat.ne_of_gt hb) (Nat.ne_of_gt (Nat.lt_succ_of_lt hb)) lay)

theorem toAbiList {m : Mem} {tvs : List (Sty × Val)} {m' : Mem} {as : List AbiVal} (h : ToAbiList m tvs m' as) :
    Keep b m m' := by
  induction h with
  | nil => exact refl _ _
  | cons ht _ ih => exact (ofGrow (Bridge.CallStep.toAbi_grow ht)).trans ih

theorem toAbiRet {m : Mem} {t : Option Sty} {v : Val} {m' : Mem} {x : Option AbiVal} (h : ToAbiRet m t v m' x) :
    Keep b m m' := by
  cases h with
  | val ht => exact ofGrow (Bridge.CallStep.toAbi_grow ht)
  | _ => exact refl _ _

theorem retPrep {rb : Option Nat} {m : Mem} {t : Option Sty} {v : Val} {m' : Mem} {x : Option AbiVal}
    (h : RetPrep rb t m v m' x) : Keep b m m' := by
  obtain ⟨m₀, he, ht⟩ := h
  refine (?_ : Keep b m m₀).trans (toAbiRet ht)
  cases he with
  | expose _ _ _ _ _ hf => exact ofGrow (Bridge.exposeFrags_grow hf)
  | _ => exact refl _ _

theorem ofAbi {m : Mem} {t : AbiTy} {a : AbiVal} {m' : Mem} {v : Val} (h : OfAbi m t a m' v) : Keep b m m' := by
  cases h <;> first | exact refl _ _ | exact ofEq rfl

theorem ofAbiList {m : Mem} {ts : List AbiTy} {as : List AbiVal} {m' : Mem} {vs : List Val}
    (h : OfAbiList m ts as m' vs) : Keep b m m' := by
  induction h with
  | nil => exact refl _ _
  | cons ho _ ih => exact (ofAbi ho).trans ih

theorem ofAbiRet {m : Mem} {t : Option AbiTy} {a : Option AbiVal} {m' : Mem} {v : Val} (h : OfAbiRet m t a m' v) :
    Keep b m m' := by
  cases h with
  | void => exact refl _ _
  | val ho => exact ofAbi ho

end Keep

/-- The facts of a candidate's instance the environment's operations
need: private, allocated, the units' own, no loader data. -/
def EnvP (b : BlockId) (m : Mem) : Prop :=
  MemOK m b ∧ b < m.next ∧ ∃ blk, m.blocks b = some blk ∧ blk.owner = .unit ∧ blk.loaderData = none

theorem EnvP.ownK {b : BlockId} {m m₁ : Mem} (h : EnvP b m) (hk : Bridge.LiveOwner.OwnK m m₁) (hm : MemOK m₁ b) :
    EnvP b m₁ := by
  obtain ⟨-, hlt, blk, hb, ho, hl⟩ := h
  obtain ⟨blk', hb', ha⟩ := hk.kept b blk hlt hb
  simp only [C.Block.attrs, Prod.mk.injEq] at ha
  exact ⟨hm, Nat.lt_of_lt_of_le hlt hk.next, blk', hb', ha.2.2.2.2.1.trans ho, ha.2.2.2.2.2.trans hl⟩

theorem EnvP.ne {b b' : BlockId} {m : Mem} (h : EnvP b m) {blk : C.Block} (hb : m.blocks b' = some blk)
    (hP : blk.owner ≠ .unit ∨ blk.loaderData ≠ none ∨ blk.shared = true) : b' ≠ b := by
  rintro rfl
  obtain ⟨hm, -, blk₀, hb₀, ho, hl⟩ := h
  rw [hb₀] at hb; cases hb
  rcases hP with hP | hP | hP
  · exact hP ho
  · exact hP hl
  · rw [(hm.flags _ hb₀).2] at hP; cases hP

/-- **The environment's operations keep a candidate's instance** (`EnvP`):
they write only shared blocks and loader data, and free only the
environment's own. -/
theorem envOps_keep {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} {b : BlockId} (hE : Mem.EnvOps A m ops m')
    (h : EnvP b m) : Keep b m m' := by
  revert h
  induction hE with
  | nil => exact fun _ => Keep.refl _ _
  | read hr _ ih =>
    intro h
    refine (Keep.ofGrow (by
      obtain ⟨_, _, _, _, _, he, _, hc⟩ := hr
      exact (Bridge.exposeFrags_grow he).trans (Bridge.exposeClosure_grow hc))).trans
      (ih (h.ownK (Bridge.LiveOwner.OwnK.readOK hr) (Priv.readOK_ok hr h.1)))
  | write hs _ _ ih =>
    intro h
    obtain ⟨hb', -, -, hsh, -⟩ := hs
    have hne := h.ne hb' (.inr (.inr hsh))
    exact (Keep.update_ne _ hne).trans (ih (h.ownK (Bridge.LiveOwner.OwnK.update hb' rfl)
      (Priv.memOK_setBytes h.1 hb' _ (by simp [Priv.not_byteRef_int]))))
  | @alloc m m₁ a n ops blk _ _ hb' _ _ hrest ih =>
    intro h
    have hlt := h.2.1
    have h1 := Keep.alloc hlt n 1 .unknown (.object true) .envHeap false (b := b)
    have hne : m.next ≠ b := Nat.ne_of_gt hlt
    have hm1 := Priv.alloc_ok h.1 n 1 .unknown true .envHeap false
    refine (h1.trans (Keep.update_ne _ hne)).trans (ih (h.ownK ((Bridge.LiveOwner.OwnK.alloc _ _ _ _ _ _).trans
      (Bridge.LiveOwner.OwnK.update hb' rfl)) ?_))
    exact Priv.memOK_update hm1 hm1 hb' rfl rfl (fun e => absurd e hne) fun ho i hi => hm1.bytes _ blk i hb' ho hi
  | free hb' _ ho _ _ ih =>
    intro h
    have hne := h.ne hb' (.inl (by rw [ho]; exact fun e => by cases e))
    exact (Keep.free_ne _ hne).trans (ih (h.ownK (Bridge.LiveOwner.OwnK.free hb') (Priv.free_ok h.1 hb')))
  | output _ ih => exact ih
  | input _ ih => exact ih
  | loaderWrite _ hb' hl _ _ _ _ ih =>
    intro h
    have hne := h.ne hb' (.inr (.inl (by rw [hl]; exact fun e => by cases e)))
    exact (Keep.update_ne _ hne).trans (ih (h.ownK (Bridge.LiveOwner.OwnK.update hb' rfl)
      (Priv.memOK_setBytes h.1 hb' _ (by simp [Priv.not_byteRef_int]))))
  | @handoff m _ _ _ _ _ ih =>
    exact fun h => (Keep.ofEq rfl).trans (ih (h.ownK (Bridge.LiveOwner.OwnK.ofEq (m := m)
      (m' := { m with handedOff := true }) rfl rfl) ⟨h.1.1, h.1.2, h.1.3⟩))

end VerifiedCC.Proof.Opt.Promote
