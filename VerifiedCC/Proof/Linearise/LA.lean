/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Goto

/-!
# Live slot instances of linearised code are live objects

`LA`: in every state a `Cfg` program reaches, the live lists of the
activations (`Bridge.liveOf`) hold each block once, each below the
memory's next block identifier and a live object of the units' (a
property of the block semantics alone, `la_step`). The simulation of a
`dynExit` (whose `Lc` step needs its instances to be live objects,
`Lc.Step.dynExit`) and of every `free` and return (which free blocks of
the live list) uses it.

The memory relation `KeepA` (more block identifiers in use, and every
live object of the units' below the old `next` still one) holds across
every step but the frees, which keep the live objects they do not free.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem VerifiedCC.IR.Cfg
open VerifiedCC.Bridge
open VerifiedCC.Bridge.LiveOwner (OwnK)

/-- Block `b` of `m` is a live object of the units'. -/
def ULive (m : Mem) (b : BlockId) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.owner = .unit

theorem ULive.isLiveObject {m : Mem} {b : BlockId} (h : ULive m b) : m.isLiveObject b :=
  let ⟨blk, h1, h2, h3, _⟩ := h; ⟨blk, h1, h2, h3⟩

/-- `m'` uses at least the block identifiers of `m`, and keeps every live
object of the units' below `m`'s `next` live. -/
structure KeepA (m m' : Mem) : Prop where
  next : m.next ≤ m'.next
  live : ∀ b, b < m.next → ULive m b → ULive m' b

namespace KeepA

theorem refl (m : Mem) : KeepA m m := ⟨Nat.le_refl _, fun _ _ h => h⟩

theorem trans {m m₁ m₂ : Mem} (h₁ : KeepA m m₁) (h₂ : KeepA m₁ m₂) : KeepA m m₂ :=
  ⟨Nat.le_trans h₁.next h₂.next, fun b hb h => h₂.live b (Nat.lt_of_lt_of_le hb h₁.next) (h₁.live b hb h)⟩

theorem ofGrow {m m' : Mem} (h : Grow m m') : KeepA m m' :=
  ⟨by rw [h.next]; exact Nat.le_refl _, fun b _ ⟨blk, h1, h2, h3, h4⟩ => by
    obtain ⟨_, _, _, h', -⟩ := h.same b blk h1
    exact ⟨_, h', h2, h3, h4⟩⟩

theorem ofEq {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) : KeepA m m' :=
  ⟨by rw [hn]; exact Nat.le_refl _, fun b _ ⟨blk, h1, h2⟩ => ⟨blk, by rw [hb]; exact h1, h2⟩⟩

theorem update {m : Mem} {b : BlockId} {blk blk' : C.Block} (hb : m.blocks b = some blk)
    (ha : blk'.alive = blk.alive) (hk : blk'.kind = blk.kind) (ho : blk'.owner = blk.owner) :
    KeepA m (m.update b blk') :=
  ⟨Nat.le_refl _, fun b' _ ⟨blk'', h1, h2, h3, h4⟩ => by
    by_cases e : b' = b
    · subst e; rw [hb] at h1; cases h1
      refine ⟨blk', by simp [Mem.update], by rw [ha]; exact h2, ?_, by rw [ho]; exact h4⟩
      simp only [Block.isObject, hk] at h3 ⊢; exact h3
    · exact ⟨blk'', by simp [Mem.update, e, h1], h2, h3, h4⟩⟩

theorem alloc (m : Mem) (n al : Nat) (ty : DeclTy) (k : BlockKind) (o : Owner) {rl : Bool} :
    KeepA m (m.alloc n al ty k o rl).1 :=
  ⟨by simp [Mem.alloc, Mem.update], fun b hlt ⟨blk, h1, h2⟩ =>
    ⟨blk, by simp [Mem.alloc, Mem.update, Nat.ne_of_lt hlt, h1], h2⟩⟩

theorem setAt (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : KeepA m (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · rename_i blk hb; exact update hb rfl rfl rfl
  · exact refl m

theorem vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np) : KeepA m m' := by
  cases h with
  | inBlock => exact refl _
  | past _ _ hr => exact ofGrow (reveal_grow hr)

theorem vaInstall (m : Mem) (R O : BlockId) (l : List VaSlot) : KeepA m (m.vaInstall R O l) := by
  induction l generalizing m with
  | nil => exact refl m
  | cons x l ih =>
    simp only [Mem.vaInstall]
    refine KeepA.trans ?_ (ih _)
    exact (setAt m _ _ x.bytes).trans (ofEq rfl rfl)

/-- Freeing a block that is not the units' keeps every live object of
theirs. -/
theorem freeOther {m : Mem} {b : BlockId} {blk : C.Block} (hb : m.blocks b = some blk) (ho : blk.owner ≠ .unit) :
    KeepA m (m.free b blk) :=
  ⟨by simp [Mem.free, Mem.update], fun b' _ ⟨blk'', h1, h2⟩ => by
    by_cases e : b' = b
    · subst e; rw [hb] at h1; cases h1; exact absurd h2.2.2 ho
    · exact ⟨blk'', by simp [Mem.free, Mem.update, e, h1], h2⟩⟩

theorem commit (m : Mem) (p : Ptr) (s : Bool) : KeepA m (m.commit p s) :=
  ofEq (OwnK.commit_blocks m p s) (by unfold Mem.commit; split <;> (try split) <;> rfl)

theorem zeroPick {m m' : Mem} {ok p b} (h : Mem.ZeroPick m ok p b m') : KeepA m m' := by
  rcases h.memEq with rfl | ⟨q, c, rfl⟩
  · exact refl _
  · exact commit _ q c

theorem commitAdd (m : Mem) (p : Ptr) (k : Int) : KeepA m (m.commitAdd p k) := by
  unfold Mem.commitAdd
  split
  · exact refl _
  · exact commit _ _ _

theorem store {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat} {m' : Mem}
    (h : Mem.Store m c al p v b off m') : KeepA m m' := by
  cases h with
  | mk _ hb _ _ =>
    refine (commit m p true).trans ?_
    exact update (by rw [OwnK.commit_blocks]; exact hb) (by rfl) (by rfl) (by rfl)

theorem decode {m : Mem} {c : Chunk} {bs : List AByte} {m' : Mem} {v : Val} (h : Mem.Decode m c bs m' v) :
    KeepA m m' := by
  cases h with
  | ptrWhole => exact refl _
  | ptrInts _ hr _ _ => exact (ofGrow (revealFrags_grow hr)).trans (ofEq rfl rfl)
  | int he _ => exact ofGrow (exposeFrags_grow he)
  | bool he _ _ => exact ofGrow (exposeFrags_grow he)
  | flt he _ => exact ofGrow (exposeFrags_grow he)
  | cplx he _ => exact ofGrow (exposeFrags_grow he)
  | indet _ _ he _ => exact ofGrow (exposeFrags_grow he)
  | ptrIndet _ hr _ => exact ofGrow (revealFrags_grow hr)
  | fnWhole => exact refl _
  | fnInts _ hr _ _ => exact ofGrow (revealFrags_grow hr)
  | fnIndet _ hr _ => exact ofGrow (revealFrags_grow hr)

theorem initialise {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat} {m' : Mem}
    (h : Mem.Initialise m c al p v b off m') : KeepA m m' := by
  cases h with
  | mk _ hb _ =>
    refine (commit m p true).trans ?_
    exact update (by rw [OwnK.commit_blocks]; exact hb) (by rfl) (by rfl) (by rfl)

theorem load {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m c al p b off m' v) : KeepA m m' := by
  cases h with
  | mk _ _ hd => exact (commit m p true).trans (decode hd)

theorem vaPtrField {m : Mem} {bs : List AByte} {m' : Mem} {q : Ptr} (h : C.VaPtrField m bs m' q) : KeepA m m' := by
  cases h with
  | dec hd => exact decode hd
  | none _ => exact refl _

theorem vaListGet {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {gp : Nat} {ovf reg : Ptr}
    (h : C.VaListGet m p b off m' gp ovf reg) : KeepA m m' := by
  cases h with
  | mk _ _ hd h₁ h₂ => exact (commit m p true).trans ((decode hd).trans ((vaPtrField h₁).trans (vaPtrField h₂)))

theorem vaListGetFp {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {fo : Nat} {ovf reg : Ptr}
    (h : C.VaListGetFp m p b off m' fo ovf reg) : KeepA m m' := by
  cases h with
  | mk _ _ hd h₁ h₂ => exact (commit m p true).trans ((decode hd).trans ((vaPtrField h₁).trans (vaPtrField h₂)))

theorem loadV {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem}
    {v : Val} (h : Mem.LoadV m c al p b off m' v) : KeepA m m' := by
  rcases Mem.loadV_frame h with h | ⟨m₀, v₀, blk, bs, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact load h
  · exact (load hl).trans (update hb₀ (by rfl) (by rfl) (by rfl))
  · exact (update hbw (by rfl) (by rfl) (by rfl)).trans (load hlw)

theorem loadAt {ch : LoadKind} {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem}
    {v : Val} (h : LoadAt ch m c al p b off m' v) : KeepA m m' := by
  cases ch
  case plain => exact load h
  case fnPtr =>
    rcases h.fnPtr_cases with h | h
    · exact loadV h
    · exact load h
  all_goals exact loadV h

theorem sameObj {m : Mem} {p q : Ptr} {m' : Mem} {b : BlockId} {o₁ o₂ : Nat} (h : Mem.SameObj m p q m' b o₁ o₂) :
    KeepA m m' := by
  cases h <;> first | exact refl _ | exact commit _ _ _ | exact (commit _ _ _).trans (commit _ _ _) | exact ofEq rfl rfl

/-- A bit-field read (`Mem.BFRead`) only exposes blocks. -/
theorem bfRead {m : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b : BlockId} {o : Nat} {m' : Mem} {v : Val}
    (h : Mem.BFRead m bf b o m' v) : KeepA m m' := by
  cases h with
  | mk _ he => exact ofGrow (exposeFrags_grow he)

/-- A bit-field write (`Mem.BFWrite`): exposures, then new bytes. -/
theorem bfWrite {m : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b : BlockId} {o : Nat} {x : Int} {m' : Mem}
    (h : Mem.BFWrite m bf b o x m') : KeepA m m' := by
  cases h with
  | mk _ he hb₁ _ => exact (ofGrow (exposeFrags_grow he)).trans (update hb₁ (by rfl) (by rfl) (by rfl))

theorem instr {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ρ' : Cfg.Temps} {m' : Mem}
    (h : InstrStep X ρ i m ρ' m') : KeepA m m' := by
  cases h with
  | set => exact refl _
  | load _ hL => exact loadAt hL
  | store _ _ hS => exact store hS
  | init _ _ hS _ => exact initialise hS
  | ptrAdd => exact commitAdd _ _ _
  | ptrEq => exact ofEq rfl rfl
  | ptrRel _ _ _ hO => exact sameObj hO
  | ptrDiff _ _ hO => exact sameObj hO
  | ptrAddDyn => exact commitAdd _ _ _
  | ptrDiffDyn _ _ _ hO => exact sameObj hO
  | aload _ hL => exact loadAt hL
  | astore _ _ hS => exact store hS
  | armw _ _ hL _ hS => exact (loadAt hL).trans (store hS)
  | afence | asfence => exact refl _
  | vaStart => exact (commit _ _ _).trans ((setAt _ _ _ _).trans (ofEq rfl rfl))
  | vaEnd => exact (commit _ _ _).trans (ofEq rfl rfl)
  | vaCopy => exact (commit _ _ _).trans ((commit _ _ _).trans ((setAt _ _ _ _).trans (ofEq rfl rfl)))
  | vaArgReg _ _ hg _ _ hL => exact (vaListGet hg).trans ((commitAdd _ _ _).trans ((load hL).trans (setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ hL _ _ _ _ hn => exact (vaListGet hg).trans ((commit _ _ _).trans ((load hL).trans ((vaOvfNext hn).trans (setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hL => exact (vaListGetFp hg).trans ((commitAdd _ _ _).trans ((load hL).trans (setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hL _ _ _ _ hn => exact (vaListGetFp hg).trans ((commit _ _ _).trans ((load hL).trans ((vaOvfNext hn).trans (setAt _ _ _ _))))
  | ptrToInt _ _ hP _ => exact ofGrow (ptrToInt_grow hP)
  | intToPtr => exact ofEq rfl rfl
  | ptrTruth => exact refl _
  | @copy _ _ _ pd ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbd =>
    refine ((commit m pd true).trans (commit _ ps true)).trans ?_
    exact update (by rw [OwnK.commit_blocks, OwnK.commit_blocks]; exact hbd) (by rfl) (by rfl) (by rfl)
  | copyZero _ _ hZd hZs => exact (zeroPick hZd).trans (zeroPick hZs)
  | farith => exact refl _
  | fconv => exact refl _
  | bfload _ _ _ _ _ hB => exact (commit _ _ _).trans (bfRead hB)
  | bfstore _ _ _ _ _ _ _ _ hB => exact (commit _ _ _).trans (bfWrite hB)
  | bfinit _ _ _ _ _ _ _ hB => exact (commit _ _ _).trans (bfWrite hB)

theorem vinstr {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event} {ρ' : Cfg.Temps} {m' : Mem}
    (h : VolInstrStep X ρ i m ev ρ' m') : KeepA m m' := by
  cases h with
  | load _ _ hL hR hV => exact (loadAt hL).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))
  | store _ _ hS hR hV => exact (store hS).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))

theorem avinstr {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event} {ρ' : Cfg.Temps} {m' : Mem}
    (h : AtomVolInstrStep X ρ i m ev ρ' m') : KeepA m m' := by
  cases h with
  | load _ hL _ hR hV => exact (loadAt hL).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))
  | store _ _ hS _ hR hV => exact (store hS).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))
  | rmw _ _ hL _ hS _ hR hV₁ hV₂ =>
    exact ((loadAt hL).trans (store hS)).trans
      (ofGrow ((reveal_grow hR).trans ((volVal_grow hV₁).trans (volVal_grow hV₂))))

theorem readOK {m : Mem} {a : Nat} {v : BitVec 8} {m' : Mem} (h : Mem.ReadOK m a v m') : KeepA m m' := by
  obtain ⟨_, _, _, _, _, he, _, hc⟩ := h
  exact ofGrow ((exposeFrags_grow he).trans (exposeClosure_grow hc))

theorem envOps {A : Nat → Prop} {m : Mem} {ops : List EnvOp} {m' : Mem} (h : Mem.EnvOps A m ops m') :
    KeepA m m' := by
  induction h with
  | nil => exact refl _
  | read hr _ ih => exact (readOK hr).trans ih
  | write hs _ _ ih => exact (update hs.1 (by rfl) (by rfl) (by rfl)).trans ih
  | alloc _ _ hb _ _ _ ih =>
    refine KeepA.trans ?_ ih
    exact (alloc _ _ _ _ _ _).trans (update hb (by rfl) (by rfl) (by rfl))
  | free hb _ ho _ _ ih => exact (freeOther hb (by rw [ho]; decide)).trans ih
  | loaderWrite _ hb _ _ _ _ _ ih => exact (update hb (by rfl) (by rfl) (by rfl)).trans ih
  | @handoff m _ _ _ _ _ ih => exact (ofEq (m := m) (m' := { m with handedOff := true }) rfl rfl).trans ih
  | output _ ih => exact ih
  | input _ ih => exact ih

theorem toAbiList {m : Mem} {tvs : List (Sty × Val)} {m' : Mem} {as : List AbiVal} (h : ToAbiList m tvs m' as) :
    KeepA m m' := by
  induction h with
  | nil => exact refl _
  | cons ht _ ih => exact (ofGrow (CallStep.toAbi_grow ht)).trans ih

theorem toAbiRet {m : Mem} {t : Option Sty} {v : Val} {m' : Mem} {x : Option AbiVal} (h : ToAbiRet m t v m' x) :
    KeepA m m' := by
  cases h with
  | void => exact refl _
  | val ht => exact ofGrow (CallStep.toAbi_grow ht)
  | missing => exact refl _
  | missingFlt => exact refl _

theorem retPrep {rb : Option Nat} {m : Mem} {t : Option Sty} {v : Val} {m' : Mem} {x : Option AbiVal}
    (h : RetPrep rb t m v m' x) : KeepA m m' := by
  obtain ⟨m₀, he, ht⟩ := h
  refine (?_ : KeepA m m₀).trans (toAbiRet ht)
  cases he with
  | expose _ _ _ _ _ hf => exact ofGrow (exposeFrags_grow hf)
  | _ => exact refl _

theorem ofAbi {m : Mem} {t : AbiTy} {a : AbiVal} {m' : Mem} {v : Val} (h : OfAbi m t a m' v) : KeepA m m' := by
  cases h with
  | int => exact refl _
  | ptr => exact ofEq rfl rfl
  | fnPtr => exact refl _
  | f32 => exact refl _
  | f64 => exact refl _

theorem ofAbiList {m : Mem} {ts : List AbiTy} {as : List AbiVal} {m' : Mem} {vs : List Val}
    (h : OfAbiList m ts as m' vs) : KeepA m m' := by
  induction h with
  | nil => exact refl _
  | cons ho _ ih => exact (ofAbi ho).trans ih

theorem ofAbiRet {m : Mem} {t : Option AbiTy} {a : Option AbiVal} {m' : Mem} {v : Val} (h : OfAbiRet m t a m' v) :
    KeepA m m' := by
  cases h with
  | void => exact refl _
  | val ho => exact ofAbi ho

end KeepA

/-- Freeing `bs` keeps every live object not among them. -/
theorem uLive_freeAll : ∀ {m : Mem} {bs : List BlockId} {b : BlockId}, b ∉ bs → ULive m b → ULive (m.freeAll bs) b
  | _, [], _, _, h => h
  | m, c :: bs, b, hb, h => by
    have hc : b ≠ c := fun e => hb (e ▸ List.mem_cons_self ..)
    have hb' : b ∉ bs := fun h' => hb (List.mem_cons_of_mem _ h')
    simp only [Mem.freeAll]
    split
    · rename_i blk hblk
      refine uLive_freeAll hb' ?_
      obtain ⟨blk', h1, h2⟩ := h
      exact ⟨blk', by simp [Mem.free, Mem.update, hc, h1], h2⟩
    · exact uLive_freeAll hb' h

theorem next_freeAll (m : Mem) (bs : List BlockId) : (m.freeAll bs).next = m.next :=
  Nat.le_antisymm (by
    induction bs generalizing m with
    | nil => exact Nat.le_refl _
    | cons c bs ih =>
      simp only [Mem.freeAll]
      split
      · exact Nat.le_trans (ih _) (by simp [Mem.free, Mem.update])
      · exact ih _) (OwnK.freeAll m bs).next

/-! ### New blocks -/

/-- The blocks `bs` are new in `m'` (at or above `m`'s `next`), live
objects of the units', and distinct. -/
def Fresh (m m' : Mem) (bs : List BlockId) : Prop :=
  bs.Nodup ∧ ∀ b ∈ bs, m.next ≤ b ∧ b < m'.next ∧ ULive m' b

theorem fresh_alloc (m : Mem) (n al : Nat) (ty : DeclTy) (w : Bool) {rl : Bool} :
    Fresh m (m.alloc n al ty (.object w) .unit rl).1 [(m.alloc n al ty (.object w) .unit rl).2] := by
  refine ⟨by simp, fun b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  refine ⟨by simp [Mem.alloc], by simp [Mem.alloc], ?_⟩
  simp [ULive, Mem.alloc, Mem.update, Block.isObject]

/-- Fresh blocks, then more fresh blocks. -/
theorem Fresh.cons {m m₁ m' : Mem} {b : BlockId} {bs : List BlockId} (h₁ : Fresh m m₁ [b]) (h₂ : Fresh m₁ m' bs)
    (hk : KeepA m₁ m') : Fresh m m' (b :: bs) := by
  obtain ⟨-, h1⟩ := h₁
  obtain ⟨hb1, hb2, hb3⟩ := h1 b (List.mem_singleton_self _)
  refine ⟨List.nodup_cons.2 ⟨fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb2 (h₂.2 b h).1), h₂.1⟩, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨hb1, Nat.lt_of_lt_of_le hb2 hk.next, hk.live _ hb2 hb3⟩
  · obtain ⟨h1', h2', h3'⟩ := h₂.2 c hc
    exact ⟨Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt hb1 hb2)) h1', h2', h3'⟩

theorem allocSlots_fresh {f : Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs) :
    KeepA m m' ∧ Fresh m m' bs := by
  induction h with
  | nil => exact ⟨KeepA.refl _, List.nodup_nil, fun _ h => by cases h⟩
  | @cons σ m s ss d σ' m' bs _ _ _ ih =>
    obtain ⟨hk, hf⟩ := ih
    exact ⟨(KeepA.alloc _ _ _ _ _ _).trans hk, (fresh_alloc m _ _ _ _).cons hf hk⟩

/-- Fresh blocks stay fresh past a change that keeps the live objects. -/
theorem Fresh.keep {m m₁ m' : Mem} {bs : List BlockId} (h : Fresh m m₁ bs) (hk : KeepA m₁ m') : Fresh m m' bs :=
  ⟨h.1, fun b hb => ⟨(h.2 b hb).1, Nat.lt_of_lt_of_le (h.2 b hb).2.1 hk.next, hk.live b (h.2 b hb).2.1 (h.2 b hb).2.2⟩⟩

/-- Fresh blocks, then more fresh blocks after them. -/
theorem Fresh.append {m m₁ m' : Mem} {bs cs : List BlockId} (h₁ : Fresh m m₁ bs) (hn : m.next ≤ m₁.next)
    (h₂ : Fresh m₁ m' cs) (hk : KeepA m₁ m') : Fresh m m' (bs ++ cs) := by
  refine ⟨List.nodup_append.2 ⟨h₁.1, h₂.1, fun x hx y hy e => ?_⟩, fun b hb => ?_⟩
  · subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h₁.2 x hx).2.1 (h₂.2 x hy).1)
  · rcases List.mem_append.1 hb with hb | hb
    · exact (h₁.keep hk).2 b hb
    · obtain ⟨h1, h2, h3⟩ := h₂.2 b hb
      exact ⟨Nat.le_trans hn h1, h2, h3⟩

theorem bindParams_fresh {f : Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) : KeepA m m' ∧ Fresh m m' bs := by
  induction h with
  | nil => exact ⟨KeepA.refl _, List.nodup_nil, fun _ h => by cases h⟩
  | @cons σ m s t ps v vs d m₂ σ' m' bs _ _ hS _ ih =>
    obtain ⟨hk, hf⟩ := ih
    have hk' := (KeepA.initialise hS).trans hk
    have hfa := fresh_alloc (rl := false) m d.size d.align (f.tables.declTy u d.type) true
    have hf₁ : Fresh m _ [_] := ⟨hfa.1, fun b hb => by
      obtain ⟨h1, h2, h3⟩ := hfa.2 b hb
      exact ⟨h1, Nat.lt_of_lt_of_le h2 (KeepA.initialise hS).next, (KeepA.initialise hS).live _ h2 h3⟩⟩
    exact ⟨(KeepA.alloc _ _ _ _ _ _).trans hk', hf₁.cons hf hk⟩

/-! ### The invariant -/

/-- A variadic entry (`IR.VaEntry`) keeps the live objects and adds its
two areas, fresh, after the parameters' blocks. -/
theorem vaEntry_fresh {T : LeanCFrontend.Target} {u : Nat} {va : Option (Nat × Nat × Nat)}
    {tys : List LeanCFrontend.Ast.CType} {vs : List Val} {m₀ m : Mem} {bs : List BlockId} {vf : Option VaFrame}
    {bs' : List BlockId} {m' : Mem} (h : VaEntry T u va tys vs m bs vf bs' m') (hn : m₀.next ≤ m.next)
    (hf : Fresh m₀ m bs) : KeepA m m' ∧ Fresh m₀ m' bs' := by
  cases h with
  | plain => exact ⟨KeepA.refl _, hf⟩
  | @va gp fp o tys vs m bs lay osz =>
    have h₁ := KeepA.alloc m vaRegSaveSize 16 .untyped (.object true) .unit (rl := false)
    have h₂ := KeepA.alloc (m.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1 (max osz 1) 16 .untyped
      (.object true) .unit (rl := false)
    have h₃ := KeepA.vaInstall (vaAlloc m osz).1 (vaAlloc m osz).2.1 (vaAlloc m osz).2.2 lay
    have hR := fresh_alloc (rl := false) m vaRegSaveSize 16 .untyped true
    have hO := fresh_alloc (rl := false) (m.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1
      (max osz 1) 16 .untyped true
    have hRO : Fresh m (vaAlloc m osz).1 [(vaAlloc m osz).2.1, (vaAlloc m osz).2.2] := hR.cons hO h₂
    exact ⟨(h₁.trans h₂).trans h₃, hf.append hn (hRO.keep h₃) ((h₁.trans h₂).trans h₃)⟩

/-- The blocks an activation holds: its live slot instances, then its
result objects (`Cfg.Act.tmps`). -/
def actAll (a : Cfg.Act) : List BlockId := a.live ++ a.tmps

/-- The blocks the suspended activations hold. -/
def stkAll (stk : List Cfg.Frame) : List BlockId := stk.flatMap fun fr => actAll (frameAct fr)

/-- The blocks the activations of a state hold (`liveOf` with the result
objects). -/
def allOf : Cfg.State → List BlockId
  | .run _ _ a stk _ => actAll a ++ stkAll stk
  | .wait stk _ => stkAll stk
  | _ => []

theorem stkAll_cons (fr : Cfg.Frame) (stk : List Cfg.Frame) :
    stkAll (fr :: stk) = actAll (frameAct fr) ++ stkAll stk := by
  simp [stkAll]

theorem stkAll_recordEv (stk : List Cfg.Frame) (ev : Event) : stkAll (Cfg.recordEv stk ev) = stkAll stk := by
  match stk with
  | [] => rfl
  | .internal .. :: stk => simp [Cfg.recordEv, stkAll_cons, frameAct, stkAll_recordEv stk ev]
  | .pending .. :: _ => simp [Cfg.recordEv, stkAll_cons, frameAct]

theorem setDst_tmps (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).tmps = a.tmps := by
  cases dst <;> rfl

/-- **The invariant**: the live lists and the result objects of the
activations hold each block once, below `next`, and each a live object
of the units'. -/
def LA (s : Cfg.State) : Prop :=
  (allOf s).Nodup ∧ ∀ b ∈ allOf s, b < (memOf s).next ∧ ULive (memOf s) b

theorem LA.mono {L : List BlockId} {m m' : Mem} (h : L.Nodup ∧ ∀ b ∈ L, b < m.next ∧ ULive m b) (hk : KeepA m m') :
    L.Nodup ∧ ∀ b ∈ L, b < m'.next ∧ ULive m' b :=
  ⟨h.1, fun b hb => ⟨Nat.lt_of_lt_of_le (h.2 b hb).1 hk.next, hk.live b (h.2 b hb).1 (h.2 b hb).2⟩⟩

/-- The invariant's shape is kept by a permutation of the list. -/
theorem LA.perm {L L' : List BlockId} {m : Mem} (h : L.Nodup ∧ ∀ b ∈ L, b < m.next ∧ ULive m b)
    (hp : L.Perm L') : L'.Nodup ∧ ∀ b ∈ L', b < m.next ∧ ULive m b :=
  ⟨hp.nodup_iff.1 h.1, fun b hb => h.2 b (hp.mem_iff.2 hb)⟩

/-- Fresh blocks in front of a live list. -/
theorem LA.fresh {L bs : List BlockId} {m m' : Mem} (h : L.Nodup ∧ ∀ b ∈ L, b < m.next ∧ ULive m b)
    (hk : KeepA m m') (hf : Fresh m m' bs) :
    (bs ++ L).Nodup ∧ ∀ b ∈ bs ++ L, b < m'.next ∧ ULive m' b := by
  have h' := LA.mono h hk
  refine ⟨List.nodup_append.2 ⟨hf.1, h.1, fun x hx y hy e => ?_⟩, fun b hb => ?_⟩
  · subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h.2 x hy).1 (hf.2 x hx).1)
  · rcases List.mem_append.1 hb with hb | hb
    · exact ⟨(hf.2 b hb).2.1, (hf.2 b hb).2.2⟩
    · exact h'.2 b hb

/-- Freeing blocks `bs` of a live list that keeps the others. -/
theorem LA.free {L L' bs : List BlockId} {m : Mem} (h : L.Nodup ∧ ∀ b ∈ L, b < m.next ∧ ULive m b)
    (hs : L'.Sublist L) (hd : ∀ b ∈ L', b ∉ bs) :
    L'.Nodup ∧ ∀ b ∈ L', b < (m.freeAll bs).next ∧ ULive (m.freeAll bs) b :=
  ⟨h.1.sublist hs, fun b hb => ⟨by rw [next_freeAll]; exact (h.2 b (hs.subset hb)).1,
    uLive_freeAll (hd b hb) (h.2 b (hs.subset hb)).2⟩⟩

theorem eraseEach_sublist : ∀ (l bs : List BlockId), (eraseEach l bs).Sublist l
  | _, [] => List.Sublist.refl _
  | l, b :: bs => (eraseEach_sublist (l.erase b) bs).trans (List.erase_sublist ..)

theorem mem_eraseEach_not {l bs : List BlockId} (hn : l.Nodup) {b : BlockId} (hb : b ∈ eraseEach l bs) : b ∉ bs := by
  rw [eraseEach_nodup _ hn] at hb
  simpa using (List.mem_filter.1 hb).2

theorem instances_sub (a : Cfg.Act) (ss : List SlotId) : ∀ b ∈ a.instances ss, b ∈ a.live :=
  fun _ hb => by simpa using (List.mem_filter.1 hb).2

theorem retFrees_sub (a : Cfg.Act) (first : List SlotId) : ∀ b ∈ a.retFrees first, b ∈ a.live := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact instances_sub a first b hb
  · exact LiveOwner.mem_eraseEach hb

theorem liveOf_disj {L₁ L₂ : List BlockId} (h : (L₁ ++ L₂).Nodup) : ∀ b ∈ L₂, b ∉ L₁ :=
  fun b hb hb' => (List.nodup_append.1 h).2.2 b hb' b hb rfl

theorem retAll_sub (a : Cfg.Act) (first : List SlotId) : ∀ b ∈ a.retAll first, b ∈ a.live ++ a.tmps := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact List.mem_append_left _ (retFrees_sub a first b hb)
  · exact List.mem_append_right _ hb

theorem la_step {gs : List Cfg.Unit} {E : EnvSpec} {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Step instrSem gs E log s l s') (h : LA s) : LA s' := by
  have hnil : LA .wrong := ⟨List.nodup_nil, fun _ h => by cases h⟩
  have hperm : ∀ {L L' : List BlockId}, (∀ x, L.count x = L'.count x) → L.Perm L' :=
    fun hc => List.perm_iff_count.2 hc
  cases hs with
  | op _ _ hx =>
    simp only [LA, allOf, actAll, memOf] at h ⊢; exact LA.mono h (KeepA.instr hx)
  | opUB => exact hnil
  | vaArgPlacedUB => exact hnil
  | vol _ _ hx =>
    simp only [LA, allOf, actAll, memOf, stkAll_recordEv] at h ⊢; exact LA.mono h (KeepA.vinstr hx)
  | atomVol _ _ hx =>
    simp only [LA, allOf, actAll, memOf, stkAll_recordEv] at h ⊢; exact LA.mono h (KeepA.avinstr hx)
  | volUB => exact hnil
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ hbp hva _ =>
      obtain ⟨hk, hf⟩ := bindParams_fresh hbp
      obtain ⟨hk', hf'⟩ := vaEntry_fresh hva hk.next hf
      simp only [LA, allOf, actAll, memOf, stkAll_cons, frameAct, Cfg.Act.start, List.append_nil] at h ⊢
      exact LA.fresh h (hk.trans hk') hf'
    | placeRefused => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
    | _ =>
      rename_i hta _ hec hrs
      simp only [LA, allOf, actAll, memOf, stkAll_cons, frameAct] at h ⊢
      exact LA.mono h ((((KeepA.toAbiList hta).trans (KeepA.ofGrow (exposeClosure_grow hec))).trans
        (KeepA.ofGrow (revealShared_grow hrs))).trans (KeepA.ofEq rfl rfl))
  | callUB => exact hnil
  | @callMem dst f sig n al args body term a stk m l s hc =>
    cases hc with
    | @internal p vs b blk u sym fn m₀ bt σ m' bs eb _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      have hk₀ : KeepA m m₀ := by
        have := KeepA.alloc m n al .untyped (.object true) .unit (rl := false); rwa [hal] at this
      have hf₀ : Fresh m m₀ [bt] := by
        have := fresh_alloc (rl := false) m n al .untyped true; rwa [hal] at this
      obtain ⟨hk, hf⟩ := bindParams_fresh hbp
      simp only [LA, allOf, actAll, memOf, stkAll_cons, frameAct, Cfg.Act.start, Cfg.Act.withRes,
        List.append_nil] at h ⊢
      refine LA.perm (LA.fresh (LA.fresh h hk₀ hf₀) hk hf) (hperm fun x => ?_)
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
    | @external p vs b blk sym m₁ abis m₂ m₃ m₃' bt m₄ a₀ blkT w _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      have hK : KeepA m m₃ := ((KeepA.toAbiList hta).trans (KeepA.ofGrow (exposeClosure_grow hec))).trans
        (KeepA.ofGrow (revealShared_grow hrs))
      have hk₀ : KeepA m₃ m₃' := by
        have := KeepA.alloc m₃ n al .untyped (.object true) .unit (rl := false); rwa [hal] at this
      have hf₀ : Fresh m₃ m₃' [bt] := by
        have := fresh_alloc (rl := false) m₃ n al .untyped true; rwa [hal] at this
      have hK₂ : KeepA m₃' (m₄.update bt { blkT with shared := true }).pushView :=
        (KeepA.ofGrow (reveal_grow hrv)).trans ((KeepA.update (blk' := { blkT with shared := true }) hbt rfl rfl rfl).trans
          (KeepA.ofGrow (Grow.pushView _)))
      simp only [LA, allOf, actAll, memOf, stkAll_cons, frameAct, Cfg.Act.withRes] at h ⊢
      refine LA.perm (LA.fresh (LA.mono h hK) (hk₀.trans hK₂) (hf₀.keep hK₂)) (hperm fun x => ?_)
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
    | placeRefused => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
    | placeMemRefused => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | callMemUB => exact hnil
  | @endFull body term a stk m =>
    simp only [LA, allOf, actAll, memOf, List.append_nil] at h ⊢
    have hN : (a.live ++ (a.tmps ++ stkAll stk)).Nodup := by simpa only [List.append_assoc] using h.1
    have h' : (a.live ++ (a.tmps ++ stkAll stk)).Nodup ∧ ∀ b ∈ a.live ++ (a.tmps ++ stkAll stk),
        b < m.next ∧ ULive m b := ⟨hN, fun b hb => h.2 b (by simpa only [List.append_assoc] using hb)⟩
    refine LA.free h' (L' := a.live ++ stkAll stk) ((List.sublist_append_right a.tmps _).append_left a.live)
      fun b hb hb' => ?_
    rcases List.mem_append.1 hb with hb | hb
    · exact liveOf_disj hN b (List.mem_append_left _ hb') hb
    · exact liveOf_disj (List.nodup_append.1 hN).2.1 b hb hb'
  | alloc hal =>
    obtain ⟨hk, hf⟩ := allocSlots_fresh hal
    simp only [LA, allOf, actAll, memOf, List.append_assoc] at h ⊢
    exact LA.fresh h hk hf
  | allocUB => exact hnil
  | @dynAlloc s n dims body term a stk m sz d ds t _ _ _ _ _ =>
    simp only [LA, allOf, actAll, memOf, List.append_assoc] at h ⊢
    exact LA.fresh (bs := [_]) h (KeepA.alloc _ _ _ _ _ _) (fresh_alloc m _ _ _ _)
  | dynAllocUB => exact hnil
  | @alloca x n body term a stk m sz _ _ =>
    simp only [LA, allOf, actAll, memOf, List.append_assoc] at h ⊢
    have h' := LA.fresh h (KeepA.alloc _ _ _ _ _ _) (fresh_alloc (rl := false) m (C.vlaBytes sz) DynDecl.align .untyped true)
    refine LA.perm h' (hperm fun x => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil, IR.allocDyn]; omega
  | allocaUB => exact hnil
  | @free ss body term a stk m =>
    simp only [LA, allOf, actAll, memOf, List.append_assoc] at h ⊢
    have hn : a.live.Nodup := (List.nodup_append.1 h.1).1
    refine LA.free h (List.Sublist.append (eraseEach_sublist _ _) (List.Sublist.refl _)) fun b hb => ?_
    rcases List.mem_append.1 hb with hb | hb
    · exact mem_eraseEach_not hn hb
    · exact fun hb' => liveOf_disj h.1 b hb (instances_sub a ss b hb')
  | jump ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact h
  | branch _ _ ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact h
  | branchUB => exact hnil
  | edgeUB => exact hnil
  | branchEdgeUB => exact hnil
  | @retInternal r first a dst body term a' stk m v _ _ =>
    simp only [LA, allOf, actAll, memOf, stkAll_cons, frameAct, LiveOwner.setDst_live, setDst_tmps] at h ⊢
    exact LA.free h (L' := a'.live ++ a'.tmps ++ stkAll stk) (List.sublist_append_right _ _)
      fun b hb hb' => liveOf_disj h.1 b hb (retAll_sub a first b hb')
  | retIndetUB => exact hnil
  | @retOut r first a stk m v m₁ x m₃ m₄ sn _ _ hta hec hrs _ =>
    simp only [LA, allOf, actAll, memOf, stkAll_recordEv] at h ⊢
    have h₀ := LA.mono h (KeepA.retPrep hta)
    have h₁ := LA.free h₀ (L' := stkAll stk) (List.sublist_append_right _ _)
      fun b hb hb' => liveOf_disj h₀.1 b hb (retAll_sub a first b hb')
    exact LA.mono h₁ ((KeepA.ofGrow (exposeClosure_grow hec)).trans
      ((KeepA.ofGrow (revealShared_grow hrs)).trans (KeepA.ofGrow (Grow.recordRet _))))
  | retOutRefused => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | retOutUB => exact hnil
  | retUB => exact hnil
  | trap => exact hnil
  | extRet hops hor =>
    simp only [LA, allOf, actAll, memOf, LiveOwner.setDst_live, setDst_tmps, stkAll_cons, frameAct] at h ⊢
    exact LA.mono h (((KeepA.envOps hops).trans (KeepA.ofAbiRet hor)).trans (KeepA.ofEq rfl rfl))
  | callIn _ _ hops hoa hbp _ =>
    have hk₁ := (KeepA.envOps hops).trans (KeepA.ofAbiList hoa)
    obtain ⟨hk, hf⟩ := bindParams_fresh hbp
    simp only [LA, allOf, actAll, memOf, stkAll_recordEv, Cfg.Act.start, List.append_nil] at h ⊢
    exact LA.fresh (LA.mono h hk₁) hk hf
  | callInUB => exact hnil
  | exit => exact hnil
  | abort => exact hnil
  | envIdle => exact h
  | envStep hops =>
    simp only [LA, allOf, actAll, memOf, stkAll_cons, frameAct] at h ⊢
    exact LA.mono h (KeepA.envOps hops)
  | envBad _ => exact hnil

theorem la_star {gs : List Cfg.Unit} {E : EnvSpec} {c c' : Cfg.State × List Event} {tr : List Event}
    (hs : Star (Cfg.lts gs E) c tr c') (h : LA c.1) : LA c'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (la_step h₁.1 h)

end VerifiedCC.Compile.Linearise
