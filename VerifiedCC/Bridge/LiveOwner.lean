/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepWait
import VerifiedCC.Bridge.CallLemmas

/-!
# Live slot instances are the units' (`LiveNotEnv`)

In every state the block semantics reaches, every live slot instance
(`liveOf`) is a block the units own, so it is never one the environment
allocated (`WaitStep.LiveNotEnv`, which the environment's simulation,
`waitSim`, takes). This is a property of the block semantics alone: slot
instances are made by `Mem.alloc` with the units as owner, and no
operation of the block semantics changes the owner of an existing block.

The invariant (`LO`): every live instance is below the memory's next
block identifier, and is a block owned by the units. Being below `next`
matters: the environment's allocations take `next` (`Mem.alloc`), so
they never replace a live instance. The memory relation `OwnK` (more
block identifiers in use, and every block below the old `next` still
there with its owner and its other allocation attributes, `Block.attrs`)
holds across every step to a running or waiting state.
-/

namespace VerifiedCC.Bridge.LiveOwner

open C IR IR.Cfg Sem
open VerifiedCC.Bridge

variable {gs : List Cfg.Unit} {E : EnvSpec} {m₀ : Mem}

/-- The attributes of a block fixed at its allocation that `SlotInst` and
the ownership argument use: its size, alignment, declared type, kind,
owner and loader mark. -/
def _root_.VerifiedCC.C.Block.attrs (blk : C.Block) : Nat × Nat × DeclTy × BlockKind × Owner × Option String :=
  (blk.size, blk.align, blk.ty, blk.kind, blk.owner, blk.loaderData)

theorem attrs_owner {blk blk' : C.Block} (h : blk'.attrs = blk.attrs) : blk'.owner = blk.owner := by
  simp only [C.Block.attrs, Prod.mk.injEq] at h; exact h.2.2.2.2.1

/-- `m'` keeps the blocks of `m` below its `next`, with their owners and
other allocation attributes (`Block.attrs`), and uses at least as many
block identifiers. -/
structure OwnK (m m' : Mem) : Prop where
  next : m.next ≤ m'.next
  kept : ∀ b blk, b < m.next → m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.attrs = blk.attrs

namespace OwnK

theorem refl (m : Mem) : OwnK m m := ⟨Nat.le_refl _, fun _ blk _ h => ⟨blk, h, rfl⟩⟩

theorem trans {m m₁ m₂ : Mem} (h₁ : OwnK m m₁) (h₂ : OwnK m₁ m₂) : OwnK m m₂ :=
  ⟨Nat.le_trans h₁.next h₂.next, fun b blk hb h => by
    obtain ⟨blk₁, h1, ho1⟩ := h₁.kept b blk hb h
    obtain ⟨blk₂, h2, ho2⟩ := h₂.kept b blk₁ (Nat.lt_of_lt_of_le hb h₁.next) h1
    exact ⟨blk₂, h2, ho2.trans ho1⟩⟩

theorem ofGrow {m m' : Mem} (h : Grow m m') : OwnK m m' :=
  ⟨by rw [h.next]; exact Nat.le_refl _, fun b blk _ hb => by
    obtain ⟨_, _, _, h', -⟩ := h.same b blk hb
    exact ⟨_, h', rfl⟩⟩

theorem ofEq {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) : OwnK m m' :=
  ⟨by rw [hn]; exact Nat.le_refl _, fun _ blk _ h => ⟨blk, by rw [hb]; exact h, rfl⟩⟩

theorem update {m : Mem} {b : BlockId} {blk blk' : C.Block} (hb : m.blocks b = some blk)
    (ho : blk'.attrs = blk.attrs) : OwnK m (m.update b blk') :=
  ⟨Nat.le_refl _, fun b' blk'' _ h => by
    by_cases e : b' = b
    · subst e; rw [hb] at h; cases h; exact ⟨blk', by simp [Mem.update], ho⟩
    · exact ⟨blk'', by simp [Mem.update, e, h], rfl⟩⟩

theorem alloc (m : Mem) (n al : Nat) (ty : DeclTy) (k : BlockKind) (o : Owner) {rl : Bool} :
    OwnK m (m.alloc n al ty k o rl).1 :=
  ⟨by simp [Mem.alloc, Mem.update], fun b blk hlt h =>
    ⟨blk, by simp [Mem.alloc, Mem.update, Nat.ne_of_lt hlt, h], rfl⟩⟩

theorem alloc_eq {m m' : Mem} {n al : Nat} {ty : DeclTy} {k : BlockKind} {o : Owner} {rl : Bool} {b : BlockId}
    (h : m.alloc n al ty k o rl = (m', b)) : OwnK m m' := by
  have := alloc m n al ty k o (rl := rl); rw [h] at this; exact this

theorem setAt (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : OwnK m (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · rename_i blk hb; exact update hb rfl
  · exact refl m

theorem vaInstall (m : Mem) (R O : BlockId) (l : List VaSlot) : OwnK m (m.vaInstall R O l) := by
  induction l generalizing m with
  | nil => exact refl m
  | cons x l ih =>
    simp only [Mem.vaInstall]
    refine OwnK.trans ?_ (ih _)
    exact (setAt m _ _ x.bytes).trans (ofEq rfl rfl)

theorem free {m : Mem} {b : BlockId} {blk : C.Block} (hb : m.blocks b = some blk) : OwnK m (m.free b blk) :=
  ⟨by simp [Mem.free, Mem.update], fun b' blk'' _ h => by
    by_cases e : b' = b
    · subst e; rw [hb] at h; cases h
      exact ⟨{ blk with alive := false, died := some m.clock }, by simp [Mem.free, Mem.update], rfl⟩
    · exact ⟨blk'', by simp [Mem.free, Mem.update, e, h], rfl⟩⟩

theorem freeAll : ∀ (m : Mem) (bs : List BlockId), OwnK m (m.freeAll bs)
  | m, [] => refl m
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rename_i blk hb; exact (free hb).trans (freeAll _ bs)
    · exact freeAll m bs

theorem commit (m : Mem) (p : Ptr) (s : Bool) : OwnK m (m.commit p s) := by
  unfold Mem.commit
  split
  · split
    · exact ofEq rfl rfl
    · exact refl _
  · exact refl _

theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks := by
  unfold Mem.commit
  split
  · split
    · rfl
    · rfl
  · rfl

/-- `va_arg`'s moved overflow cursor (`C.VaOvfNext`): nothing, or a
reveal. -/
theorem vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : C.VaOvfNext m b o m' np) : OwnK m m' := by
  cases h with
  | inBlock => exact refl _
  | past _ _ hr => exact ofGrow (reveal_grow hr)

theorem zeroPick {m m' : Mem} {ok p b} (h : Mem.ZeroPick m ok p b m') : OwnK m m' := by
  rcases h.memEq with rfl | ⟨q, c, rfl⟩
  · exact refl _
  · exact commit _ q c

theorem commitAdd (m : Mem) (p : Ptr) (k : Int) : OwnK m (m.commitAdd p k) := by
  unfold Mem.commitAdd
  split
  · exact refl _
  · exact commit _ _ _

theorem store {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat} {m' : Mem}
    (h : Mem.Store m c al p v b off m') : OwnK m m' := by
  cases h with
  | mk _ hb _ _ =>
    refine (commit m p true).trans ?_
    exact update (by rw [commit_blocks]; exact hb) (by rfl)

theorem decode {m : Mem} {c : Chunk} {bs : List AByte} {m' : Mem} {v : Val} (h : Mem.Decode m c bs m' v) :
    OwnK m m' := by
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
    (h : Mem.Initialise m c al p v b off m') : OwnK m m' := by
  cases h with
  | mk _ hb _ =>
    refine (commit m p true).trans ?_
    exact update (by rw [commit_blocks]; exact hb) (by rfl)

theorem load {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m c al p b off m' v) : OwnK m m' := by
  cases h with
  | mk _ _ hd => exact (commit m p true).trans (decode hd)

/-- A pointer member of a `va_list`, read (`C.VaPtrField`). -/
theorem vaPtrField {m : Mem} {bs : List AByte} {m' : Mem} {q : Ptr} (h : C.VaPtrField m bs m' q) : OwnK m m' := by
  cases h with
  | dec hd => exact decode hd
  | none _ => exact refl _

/-- A `va_list` read (`C.VaListGet`). -/
theorem vaListGet {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {gp : Nat} {ovf reg : Ptr}
    (h : C.VaListGet m p b off m' gp ovf reg) : OwnK m m' := by
  cases h with
  | mk _ _ hd h₁ h₂ => exact (commit m p true).trans ((decode hd).trans ((vaPtrField h₁).trans (vaPtrField h₂)))

/-- A `va_list` read at `fp_offset` (`C.VaListGetFp`). -/
theorem vaListGetFp {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {fo : Nat} {ovf reg : Ptr}
    (h : C.VaListGetFp m p b off m' fo ovf reg) : OwnK m m' := by
  cases h with
  | mk _ _ hd h₁ h₂ => exact (commit m p true).trans ((decode hd).trans ((vaPtrField h₁).trans (vaPtrField h₂)))

/-- A read that may pick (`Mem.LoadV`): a load, or a pick, which
rewrites bytes of the block, then a load. -/
theorem loadV {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.LoadV m c al p b off m' v) : OwnK m m' := by
  rcases Mem.loadV_frame h with h | ⟨m₀, v₀, blk, bs, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact load h
  · exact (load hl).trans (update hb₀ rfl)
  · exact (update (blk' := Mem.setBytes _ _ _) hbw rfl).trans (load hlw)

/-- A flagged load (`LoadAt`): a load, or a read that may pick
(`loadV`). -/
theorem loadAt {ch : LoadKind} {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : LoadAt ch m c al p b off m' v) : OwnK m m' := by
  cases ch
  case plain => exact load h
  case fnPtr =>
    rcases h.fnPtr_cases with h | h
    · exact loadV h
    · exact load h
  all_goals exact loadV h

theorem sameObj {m : Mem} {p q : Ptr} {m' : Mem} {b : BlockId} {o₁ o₂ : Nat} (h : Mem.SameObj m p q m' b o₁ o₂) :
    OwnK m m' := by
  cases h <;> first | exact refl _ | exact commit _ _ _ | exact (commit _ _ _).trans (commit _ _ _) | exact ofEq rfl rfl

/-- A bit-field read (`Mem.BFRead`) only exposes blocks. -/
theorem bfRead {m : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b : BlockId} {o : Nat} {m' : Mem} {v : Val}
    (h : Mem.BFRead m bf b o m' v) : OwnK m m' := by
  cases h with
  | mk _ he => exact ofGrow (exposeFrags_grow he)

/-- A bit-field write (`Mem.BFWrite`): exposures, then new bytes. -/
theorem bfWrite {m : Mem} {bf : LeanCFrontend.Ast.BitFieldLayout} {b : BlockId} {o : Nat} {x : Int} {m' : Mem}
    (h : Mem.BFWrite m bf b o x m') : OwnK m m' := by
  cases h with
  | mk _ he hb₁ _ => exact (ofGrow (exposeFrags_grow he)).trans (update hb₁ (by rfl))

theorem instr {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ρ' : Cfg.Temps} {m' : Mem}
    (h : InstrStep X ρ i m ρ' m') : OwnK m m' := by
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
  | vaArgOvf _ _ hg _ _ hL _ _ _ _ hn =>
    exact (vaListGet hg).trans ((commit _ _ _).trans ((load hL).trans ((vaOvfNext hn).trans (setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hL => exact (vaListGetFp hg).trans ((commitAdd _ _ _).trans ((load hL).trans (setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hL _ _ _ _ hn =>
    exact (vaListGetFp hg).trans ((commit _ _ _).trans ((load hL).trans ((vaOvfNext hn).trans (setAt _ _ _ _))))
  | ptrToInt _ _ hP _ => exact ofGrow (ptrToInt_grow hP)
  | intToPtr => exact ofEq rfl rfl
  | ptrTruth => exact refl _
  | @copy _ _ _ pd ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbd =>
    refine ((commit m pd true).trans (commit _ ps true)).trans ?_
    exact update (by rw [commit_blocks, commit_blocks]; exact hbd) (by rfl)
  | copyZero _ _ hZd hZs => exact (zeroPick hZd).trans (zeroPick hZs)
  | farith => exact refl _
  | fconv => exact refl _
  | bfload _ _ _ _ _ hB => exact (commit _ _ _).trans (bfRead hB)
  | bfstore _ _ _ _ _ _ _ _ hB => exact (commit _ _ _).trans (bfWrite hB)
  | bfinit _ _ _ _ _ _ _ hB => exact (commit _ _ _).trans (bfWrite hB)

theorem vinstr {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event} {ρ' : Cfg.Temps} {m' : Mem}
    (h : VolInstrStep X ρ i m ev ρ' m') : OwnK m m' := by
  cases h with
  | load _ _ hL hR hV => exact (loadAt hL).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))
  | store _ _ hS hR hV => exact (store hS).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))

theorem avinstr {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event} {ρ' : Cfg.Temps} {m' : Mem}
    (h : AtomVolInstrStep X ρ i m ev ρ' m') : OwnK m m' := by
  cases h with
  | load _ hL _ hR hV => exact (loadAt hL).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))
  | store _ _ hS _ hR hV => exact (store hS).trans (ofGrow ((reveal_grow hR).trans (volVal_grow hV)))
  | rmw _ _ hL _ hS _ hR hV₁ hV₂ =>
    exact ((loadAt hL).trans (store hS)).trans
      (ofGrow ((reveal_grow hR).trans ((volVal_grow hV₁).trans (volVal_grow hV₂))))

theorem readOK {m : Mem} {a : Nat} {v : BitVec 8} {m' : Mem} (h : Mem.ReadOK m a v m') : OwnK m m' := by
  obtain ⟨_, _, _, _, _, he, _, hc⟩ := h
  exact ofGrow ((exposeFrags_grow he).trans (exposeClosure_grow hc))

theorem envOps {A : Nat → Prop} {m : Mem} {ops : List EnvOp} {m' : Mem} (h : Mem.EnvOps A m ops m') : OwnK m m' := by
  induction h with
  | nil => exact refl _
  | read hr _ ih => exact (readOK hr).trans ih
  | write hs _ _ ih => exact (update hs.1 (by rfl)).trans ih
  | alloc _ _ hb _ _ _ ih =>
    refine OwnK.trans ?_ ih
    exact (alloc _ _ _ _ _ _).trans (update hb (by rfl))
  | free hb _ _ _ _ ih => exact (free hb).trans ih
  | output _ ih => exact ih
  | input _ ih => exact ih
  | loaderWrite _ hb _ _ _ _ _ ih => exact (update hb (by rfl)).trans ih
  | @handoff m _ _ _ _ _ ih => exact (ofEq (m := m) (m' := { m with handedOff := true }) rfl rfl).trans ih

theorem toAbiList {m : Mem} {tvs : List (Sty × Val)} {m' : Mem} {as : List AbiVal} (h : ToAbiList m tvs m' as) :
    OwnK m m' := by
  induction h with
  | nil => exact refl _
  | cons ht _ ih => exact (ofGrow (CallStep.toAbi_grow ht)).trans ih

theorem toAbiRet {m : Mem} {t : Option Sty} {v : Val} {m' : Mem} {x : Option AbiVal} (h : ToAbiRet m t v m' x) :
    OwnK m m' := by
  cases h with
  | void => exact refl _
  | val ht => exact ofGrow (CallStep.toAbi_grow ht)
  | missing => exact refl _
  | missingFlt => exact refl _

/-- The preparation of a return to the environment (`RetPrep`: the
exposure of a result returned in memory, then the conversion). -/
theorem retPrep {rb : Option Nat} {m : Mem} {t : Option Sty} {v : Val} {m' : Mem} {x : Option AbiVal}
    (h : RetPrep rb t m v m' x) : OwnK m m' := by
  obtain ⟨m₀, he, ht⟩ := h
  refine (?_ : OwnK m m₀).trans (toAbiRet ht)
  cases he with
  | expose _ _ _ _ _ hf => exact ofGrow (exposeFrags_grow hf)
  | _ => exact refl _

theorem ofAbi {m : Mem} {t : AbiTy} {a : AbiVal} {m' : Mem} {v : Val} (h : OfAbi m t a m' v) : OwnK m m' := by
  cases h with
  | int => exact refl _
  | ptr => exact ofEq rfl rfl
  | fnPtr => exact refl _
  | f32 => exact refl _
  | f64 => exact refl _

theorem ofAbiList {m : Mem} {ts : List AbiTy} {as : List AbiVal} {m' : Mem} {vs : List Val}
    (h : OfAbiList m ts as m' vs) : OwnK m m' := by
  induction h with
  | nil => exact refl _
  | cons ho _ ih => exact (ofAbi ho).trans ih

theorem ofAbiRet {m : Mem} {t : Option AbiTy} {a : Option AbiVal} {m' : Mem} {v : Val} (h : OfAbiRet m t a m' v) :
    OwnK m m' := by
  cases h with
  | void => exact refl _
  | val ho => exact ofAbi ho

end OwnK

/-- Every block of `L` is below `next` and owned by the units. -/
def Good (m : Mem) (L : List BlockId) : Prop :=
  ∀ b ∈ L, b < m.next ∧ ∃ blk, m.blocks b = some blk ∧ blk.owner = .unit

theorem good_nil (m : Mem) : Good m [] := fun _ h => by cases h

theorem Good.mono {m m' : Mem} {L : List BlockId} (hk : OwnK m m') (h : Good m L) : Good m' L := by
  intro b hb
  obtain ⟨hlt, blk, h1, h2⟩ := h b hb
  obtain ⟨blk', h1', h2'⟩ := hk.kept b blk hlt h1
  exact ⟨Nat.lt_of_lt_of_le hlt hk.next, blk', h1', (attrs_owner h2').trans h2⟩

theorem Good.append {m : Mem} {L₁ L₂ : List BlockId} (h₁ : Good m L₁) (h₂ : Good m L₂) : Good m (L₁ ++ L₂) := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact h₁ b hb
  · exact h₂ b hb

theorem Good.sub {m : Mem} {L L' : List BlockId} (hs : ∀ x ∈ L', x ∈ L) (h : Good m L) : Good m L' :=
  fun b hb => h b (hs b hb)

theorem good_alloc (m : Mem) (n al : Nat) (ty : DeclTy) (k : BlockKind) {rl : Bool} :
    Good (m.alloc n al ty k .unit rl).1 [(m.alloc n al ty k .unit rl).2] := by
  intro b hb
  simp only [List.mem_singleton] at hb
  subst hb
  refine ⟨by simp [Mem.alloc], ?_⟩
  simp [Mem.alloc, Mem.update]

theorem allocSlots {f : Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs) :
    OwnK m m' ∧ Good m' bs := by
  induction h with
  | nil => exact ⟨OwnK.refl _, good_nil _⟩
  | @cons σ m s ss d σ' m' bs _ _ _ ih =>
    obtain ⟨hk, hg⟩ := ih
    refine ⟨(OwnK.alloc _ _ _ _ _ _).trans hk, ?_⟩
    exact Good.append (L₁ := [_]) ((good_alloc m d.size d.align _ (.object true)).mono hk) hg

theorem bindParams {f : Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)} {vs : List Val}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.BindParams f u σ m ps vs σ' m' bs) :
    OwnK m m' ∧ Good m' bs := by
  induction h with
  | nil => exact ⟨OwnK.refl _, good_nil _⟩
  | @cons σ m s t ps v vs d m₂ σ' m' bs _ _ hS _ ih =>
    obtain ⟨hk, hg⟩ := ih
    have hk' := (OwnK.initialise hS).trans hk
    refine ⟨(OwnK.alloc _ _ _ _ _ _).trans hk', ?_⟩
    exact Good.append (L₁ := [_]) ((good_alloc m d.size d.align _ (.object true)).mono hk') hg

/-- A variadic entry (`IR.VaEntry`) keeps the blocks and allocates its
two areas for the units. -/
theorem vaEntry {T : LeanCFrontend.Target} {u : Nat} {va : Option (Nat × Nat × Nat)} {tys : List LeanCFrontend.Ast.CType} {vs : List Val} {m : Mem}
    {bs : List BlockId} {vf : Option VaFrame} {bs' : List BlockId} {m' : Mem}
    (h : VaEntry T u va tys vs m bs vf bs' m') (hg : Good m bs) : OwnK m m' ∧ Good m' bs' := by
  cases h with
  | plain => exact ⟨OwnK.refl _, hg⟩
  | @va gp fp o tys vs m bs lay osz =>
    have h₁ := OwnK.alloc m vaRegSaveSize 16 .untyped (.object true) .unit (rl := false)
    have h₂ := OwnK.alloc (m.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1 (max osz 1) 16 .untyped
      (.object true) .unit (rl := false)
    have h₃ := OwnK.vaInstall (vaAlloc m osz).1 (vaAlloc m osz).2.1 (vaAlloc m osz).2.2 ‹_›
    have hk : OwnK m (vaAlloc m osz).1 := h₁.trans h₂
    refine ⟨hk.trans h₃, Good.append ((hg.mono hk).mono h₃) (Good.append (L₁ := [_]) ?_ ?_)⟩
    · exact ((good_alloc m vaRegSaveSize 16 .untyped (.object true)).mono h₂).mono h₃
    · exact (good_alloc _ (max osz 1) 16 .untyped (.object true)).mono h₃

theorem stkLive_cons (fr : Cfg.Frame) (stk : List Cfg.Frame) :
    stkLive (fr :: stk) = (frameAct fr).live ++ stkLive stk := by
  simp [stkLive]

theorem stkLive_recordEv (stk : List Cfg.Frame) (ev : Event) : stkLive (Cfg.recordEv stk ev) = stkLive stk := by
  match stk with
  | [] => rfl
  | .internal .. :: stk => simp [Cfg.recordEv, stkLive_cons, frameAct, stkLive_recordEv stk ev]
  | .pending .. :: _ => simp [Cfg.recordEv, stkLive_cons, frameAct]

theorem mem_eraseEach : ∀ {l bs : List BlockId} {x : BlockId}, x ∈ eraseEach l bs → x ∈ l
  | _, [], _, h => h
  | _, _ :: _, _, h => List.mem_of_mem_erase (mem_eraseEach h)

theorem setDst_live (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).live = a.live := by
  cases dst <;> rfl

/-- The invariant: the live instances are the units' blocks, below
`next`. -/
def LO (s : Cfg.State) : Prop := Good (memOf s) (liveOf s)

theorem lo_step {log : List Event} {s s' : Cfg.State} {l : Option Event} (hs : Step instrSem gs E log s l s')
    (h : LO s) : LO s' := by
  cases hs with
  | op _ _ hx => exact Good.mono (OwnK.instr hx) h
  | opUB => exact good_nil _
  | vaArgPlacedUB => exact good_nil _
  | vol _ _ hx =>
    have h' := Good.mono (OwnK.vinstr hx) h
    show Good _ (_ ++ stkLive (Cfg.recordEv _ _))
    rw [stkLive_recordEv]
    exact h'
  | atomVol _ _ hx =>
    have h' := Good.mono (OwnK.avinstr hx) h
    show Good _ (_ ++ stkLive (Cfg.recordEv _ _))
    rw [stkLive_recordEv]
    exact h'
  | volUB => exact good_nil _
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ hbp hva _ =>
      obtain ⟨hk, hg⟩ := bindParams hbp
      obtain ⟨hk', hg'⟩ := vaEntry hva hg
      show Good _ (_ ++ stkLive (_ :: _))
      rw [stkLive_cons]
      exact hg'.append ((h.mono hk).mono hk')
    | placeRefused => exact good_nil _
    | _ =>
      rename_i hta _ hec hrs
      show Good _ (stkLive (_ :: _))
      rw [stkLive_cons]
      exact h.mono (((OwnK.toAbiList hta).trans (OwnK.ofGrow ((exposeClosure_grow hec).trans (revealShared_grow hrs)))).trans (OwnK.ofGrow (Grow.pushView _)))
  | callUB => exact good_nil _
  | callMem hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      have hk₀ := OwnK.alloc_eq hal
      obtain ⟨hk, hg⟩ := bindParams hbp
      show Good _ (_ ++ stkLive (_ :: _))
      rw [stkLive_cons]
      exact hg.append ((h.mono hk₀).mono hk)
    | @external _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      have hk₀ := OwnK.alloc_eq hal
      show Good _ (stkLive (_ :: _))
      rw [stkLive_cons]
      exact h.mono ((((((OwnK.toAbiList hta).trans (OwnK.ofGrow ((exposeClosure_grow hec).trans
        (revealShared_grow hrs)))).trans hk₀).trans (OwnK.ofGrow (reveal_grow hrv))).trans
        (OwnK.update (blk' := { blkT with shared := true }) hbt rfl)).trans (OwnK.ofGrow (Grow.pushView _)))
    | placeRefused => exact good_nil _
    | placeMemRefused => exact good_nil _
  | callMemUB => exact good_nil _
  | endFull => exact Good.mono (OwnK.freeAll _ _) h
  | alloc hal =>
    obtain ⟨hk, hg⟩ := allocSlots hal
    show Good _ ((_ ++ _) ++ _)
    rw [List.append_assoc]
    exact hg.append (h.mono hk)
  | allocUB => exact good_nil _
  | @dynAlloc s n dims body term a stk m sz d ds t _ _ _ _ _ =>
    show Good _ ([_] ++ (a.live ++ stkLive stk))
    exact (good_alloc m (C.vlaBytes sz) DynDecl.align _ (.object true)).append
      (h.mono (OwnK.alloc _ _ _ _ _ _))
  | dynAllocUB => exact good_nil _
  | @alloca x n body term a stk m sz _ _ =>
    refine Good.sub ?_ ((good_alloc m (C.vlaBytes sz) DynDecl.align .untyped (.object true)).append
      (h.mono (OwnK.alloc _ _ _ _ _ _)))
    intro y hy
    simp only [liveOf, IR.allocDyn, List.mem_append, List.mem_singleton] at hy ⊢
    rcases hy with (hy | hy) | hy
    · exact .inr (.inl hy)
    · exact .inl hy
    · exact .inr (.inr hy)
  | allocaUB => exact good_nil _
  | free =>
    refine Good.sub ?_ (h.mono (OwnK.freeAll _ _))
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (mem_eraseEach hx)
    · exact List.mem_append_right _ hx
  | jump ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact h
  | branch _ _ ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact h
  | branchUB => exact good_nil _
  | edgeUB => exact good_nil _
  | branchEdgeUB => exact good_nil _
  | @retInternal r first a dst body term a' stk m v _ _ =>
    refine Good.sub ?_ (h.mono (OwnK.freeAll _ _))
    intro x hx
    show x ∈ a.live ++ stkLive (_ :: _)
    rw [stkLive_cons]
    simp only [liveOf, setDst_live] at hx
    exact List.mem_append_right _ hx
  | retIndetUB => exact good_nil _
  | retOut _ _ hta hec hrs =>
    refine Good.sub ?_ (h.mono (((OwnK.retPrep hta).trans (OwnK.freeAll _ _)).trans
      ((OwnK.ofGrow ((exposeClosure_grow hec).trans (revealShared_grow hrs))).trans (OwnK.ofGrow (Grow.recordRet _)))))
    intro x hx
    simp only [liveOf, stkLive_recordEv] at hx
    exact List.mem_append_right _ hx
  | retOutUB => exact good_nil _
  | retOutRefused => exact good_nil _
  | retUB => exact good_nil _
  | trap => exact good_nil _
  | extRet hops hor =>
    refine Good.sub ?_ (h.mono (((OwnK.envOps hops).trans (OwnK.ofAbiRet hor)).trans (OwnK.ofGrow (Grow.popView _))))
    intro x hx
    simp only [liveOf, setDst_live] at hx
    show x ∈ stkLive (_ :: _)
    rw [stkLive_cons]
    exact hx
  | callIn _ _ hops hoa hbp _ =>
    have hk₁ := (OwnK.envOps hops).trans (OwnK.ofAbiList hoa)
    obtain ⟨hk, hg⟩ := bindParams hbp
    show Good _ (_ ++ stkLive (Cfg.recordEv _ _))
    rw [stkLive_recordEv]
    exact hg.append (h.mono (hk₁.trans hk))
  | callInUB => exact good_nil _
  | exit => exact good_nil _
  | abort => exact good_nil _
  | envIdle => exact h
  | envStep hops =>
    refine Good.sub ?_ (h.mono (OwnK.envOps hops))
    intro x hx
    simpa [liveOf, stkLive_cons, frameAct] using hx
  | envBad _ => exact good_nil _

theorem lo_star {c c' : Cfg.State × List Event} {tr : List Event} (hs : Star (Cfg.lts gs E) c tr c')
    (h : LO c.1) : LO c'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (lo_step h₁.1 h)

/-- **Live slot instances are never the environment's allocations**, in
every reachable state. -/
theorem liveNotEnv : WaitStep.LiveNotEnv gs E m₀ := by
  intro tr s log hs b hb blk hblk
  have h := lo_star hs (show LO (.wait [] m₀) from fun _ hb => by simp [liveOf, stkLive] at hb)
  obtain ⟨_, blk', h1, h2⟩ := h b hb
  rw [hblk] at h1
  cases h1
  rw [h2]
  intro he
  cases he

end VerifiedCC.Bridge.LiveOwner
