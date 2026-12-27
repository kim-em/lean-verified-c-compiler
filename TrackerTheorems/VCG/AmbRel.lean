/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapIte

/-!
# A real memory against its view

The real memory `M` of a run and a memory `V` of its view, for the
ambiguity classes `K` the view has committed to their upper blocks
(`MRel K M V`). `V` is `M` but for:
* pointer fragments: where `M` has a fragment of an ambiguity
  `.amb b₁ b₂ i s` of a class of `K`, `V` may have the same fragment of
  the literal `.blk b₂ 0 s` (`ByteRel`, `PRel`);
* the choices of the classes of `K`, true in `V` and not false in `M`;
* placement constraints, the same up to such locations (`LocRel`).

`locOf` reads a location `.amb b₁ b₂ i` as `b₂`'s placement, whatever
the choice, as it reads `.blk b₂ 0`: a constraint observed on the real
side holds exactly when its view twin does, and no constraint stands in
the way of committing a class of `K` to its upper block.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The classes the view has committed (`cls`), and a ghost: the
candidates each ambiguity identifier was issued with (`pair`). The ghost
grows as a run issues identifiers (`KG.Ext`). -/
structure KG where
  cls : List Nat
  pair : Nat → BlockId × BlockId

/-- `j` is in the class of one of the identifiers `K.cls`. -/
def InK (M : Mem) (K : KG) (j : Nat) : Prop := ∃ i ∈ K.cls, M.ambRep j = M.ambRep i

/-- The candidates of an ambiguity as an integer-to-pointer conversion
(`IntToPtr.two`) makes them: distinct blocks, both revealed, the lower
ending where the upper starts, and the lower exposed (`Mem.Cand`) and of
some bytes. The size is not the conversion's: `Cand` admits an empty
lower candidate, and the proof has it from no live block being empty
(`NoEmptyLive`) when the ambiguity is issued (`pairOK_intToPtr`). The
same as `Mem.AdjPair`, the pairs `MemOK.ambAdj` holds of. -/
def AdjP (M : Mem) (b₁ b₂ : BlockId) : Prop :=
  b₁ ≠ b₂ ∧ ∃ blk₁ blk₂ x, M.blocks b₁ = some blk₁ ∧ M.blocks b₂ = some blk₂ ∧ blk₁.addr = some x ∧
    blk₂.addr = some (x + blk₁.size) ∧ blk₁.exposed = true ∧ 0 < blk₁.size

/-- An ambiguity `p` has an identifier already issued, with the
candidates the ghost records for it, adjacent (`AdjP`). -/
def PairOK (K : KG) (M : Mem) (p : Ptr) : Prop :=
  ∀ b₁ b₂ i s, p = .amb b₁ b₂ i s → i < M.ambNext ∧ K.pair i = (b₁, b₂) ∧ AdjP M b₁ b₂

/-- **Fresh ambiguity identifiers** (`MemOK.ambFresh`): an identifier
not yet issued is alone in its class, and every ambiguity stored in
memory has an identifier already issued. -/
def AmbFresh (M : Mem) : Prop :=
  (∀ k, M.ambNext ≤ k → ∀ j, j ≠ k → M.ambRep j ≠ M.ambRep k) ∧
  ∀ b blk o p k', M.blocks b = some blk → blk.contents o = .frag p k' →
    ∀ b₁ b₂ i s, p = .amb b₁ b₂ i s → i < M.ambNext

/-- The two candidates of an ambiguity, as an integer-to-pointer
conversion (`IntToPtr.two`) or a `malloc` makes it: distinct blocks,
both revealed and exposed, the lower ending where the upper starts; the
upper one a live allocation of the environment's heap (`Owner.envHeap`),
which the fragment never frees, the lower one not empty (`malloc`'s
`NoEmptyExposed`). -/
def Adj (M : Mem) (b₁ b₂ : BlockId) : Prop :=
  b₁ ≠ b₂ ∧ ∃ blk₁ blk₂ a₁, M.blocks b₁ = some blk₁ ∧ M.blocks b₂ = some blk₂ ∧ blk₁.addr = some a₁ ∧
    blk₁.exposed = true ∧ blk₂.addr = some (a₁ + blk₁.size) ∧
    (blk₂.exposed = true ∧ blk₂.alive = true ∧ blk₂.owner = .envHeap ∧ 0 < blk₁.size)

/-- `p` is no ambiguity of a class of `K`. -/
def NotK (K : KG) (M : Mem) (p : Ptr) : Prop := ∀ b₁ b₂ i s, p = .amb b₁ b₂ i s → ¬ InK M K i

/-- A real pointer against the view's: the same, not an ambiguity of a
class of `K`; or an ambiguity of a class of `K` (`Adj`) where the view
has its upper block's start. -/
def PRel (K : KG) (M : Mem) (p pv : Ptr) : Prop :=
  (p = pv ∧ NotK K M p ∧ PairOK K M p) ∨
    ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ PairOK K M p ∧ InK M K i ∧ Adj M b₁ b₂ ∧ (pv = .blk b₂ 0 s ∨ pv = p)

/-- A real byte against the view's: the same, not a fragment, or the
same fragment of related pointers. -/
def ByteRel (K : KG) (M : Mem) (o ov : AByte) : Prop :=
  (o = ov ∧ ∀ p k, o ≠ .frag p k) ∨ ∃ p pv k, o = .frag p k ∧ ov = .frag pv k ∧ PRel K M p pv

/-- The bytes read as a pointer from a real block and from the view's:
both a pointer copied whole, related, or neither (`wholePtr`). -/
def WholeRel (K : KG) (M : Mem) (bs bsv : List AByte) : Prop :=
  (wholePtr bs = none ∧ wholePtr bsv = none) ∨
    ∃ p pv, wholePtr bs = some p ∧ wholePtr bsv = some pv ∧ PRel K M p pv

/-- Byte `j` of `blk` is one a read can reach: of a live object, in range
(`Resolve`). -/
def Readable (blk : Block) (j : Nat) : Prop := blk.alive = true ∧ blk.isObject = true ∧ j < blk.size

/-- The eight bytes from `off` are readable. -/
def ReadableW (blk : Block) (off : Nat) : Prop := ∀ i, i < 8 → Readable blk (off + i)

/-- Byte `j` of a real block against the view's contents `cs`: related, or
unreadable and the same. -/
def ByteRelAt (K : KG) (M : Mem) (blk : Block) (cs : Nat → AByte) (j : Nat) : Prop :=
  ByteRel K M (blk.contents j) (cs j) ∨ (¬ Readable blk j ∧ blk.contents j = cs j)

/-- A real block against the view's: the same but for related bytes where
a read can reach them, read alike as whole pointers there. -/
def BlkRel (K : KG) (M : Mem) (blk blkv : Block) : Prop :=
  ∃ cs, blkv = { blk with contents := cs } ∧ (∀ j, ByteRelAt K M blk cs j) ∧
    ∀ off, ReadableW blk off → WholeRel K M (getBytes blk off 8) (getBytes { blk with contents := cs } off 8)

theorem ByteRelAt.imp {K K' : KG} {M : Mem} {M' : Mem} {blk : Block} {cs : Nat → AByte} {j : Nat}
    (f : ByteRel K M (blk.contents j) (cs j) → ByteRel K' M' (blk.contents j) (cs j)) (h : ByteRelAt K M blk cs j) :
    ByteRelAt K' M' blk cs j :=
  h.imp_left f

/-- A readable byte is related. -/
theorem ByteRelAt.rel {K : KG} {M : Mem} {blk : Block} {cs : Nat → AByte} {j : Nat} (h : ByteRelAt K M blk cs j) (hr : Readable blk j) :
    ByteRel K M (blk.contents j) (cs j) :=
  h.resolve_right fun h' => h'.1 hr

theorem Readable.contents {blk : Block} {cs : Nat → AByte} {j : Nat} :
    Readable { blk with contents := cs } j ↔ Readable blk j := Iff.rfl

/-- A real location against the view's. -/
def LocRel (l lv : Loc) : Prop := l = lv ∨ ∃ b₁ b₂ i, l = .amb b₁ b₂ i ∧ lv = .blk b₂ 0

/-- A real placement constraint against the view's. -/
def ConRel (c cv : PlaceCon) : Prop := LocRel c.p cv.p ∧ LocRel c.q cv.q ∧ c.eq = cv.eq

/-- Real constraints against the view's, one by one. -/
inductive ConsRel : List PlaceCon → List PlaceCon → Prop
  | nil : ConsRel [] []
  | cons {c cv cs csv} : ConRel c cv → ConsRel cs csv → ConsRel (c :: cs) (cv :: csv)

/-- **An ambiguity memory holds outside its bytes** (`Mem.AmbAt`'s other
clauses): a location of a recorded comparison other than one with null
found unequal (`PlaceCon.AmbNull`), or an argument of a recorded external
call. -/
def AmbOff (M : Mem) (b₁ b₂ : BlockId) (i : Nat) : Prop :=
  (∃ c ∈ M.constraints, ¬ c.AmbNull ∧ (c.p = .amb b₁ b₂ i ∨ c.q = .amb b₁ b₂ i)) ∨
  (∃ f h cs, M.extCalls f = some (h, cs) ∧ ∃ c ∈ cs, ∃ v ∈ c.vals, v.HasAmb b₁ b₂ i)

/-- **A real memory against its view** (module documentation). -/
structure MRel (K : KG) (M V : Mem) : Prop where
  blocks : ∀ x, (M.blocks x = none ∧ V.blocks x = none) ∨
    ∃ blk blkv, M.blocks x = some blk ∧ V.blocks x = some blkv ∧ BlkRel K M blk blkv
  choiceK : ∀ j, InK M K j → V.choiceOf j = some true ∧ M.choiceOf j ≠ some false
  choice : ∀ j, ¬ InK M K j → V.choiceOf j = M.choiceOf j
  cons : ConsRel M.constraints V.constraints
  /-- No identifier a later conversion may take is of a class of `K`. -/
  fresh : ∀ j, M.ambNext ≤ j → ¬ InK M K j
  rest : { V with blocks := M.blocks, ambChoice := M.ambChoice, ambRep := M.ambRep, constraints := M.constraints } = M
  /-- No block at or above `next` (`Mem.Fresh`): an allocation takes a new identifier. -/
  bounded : ∀ x, M.next ≤ x → M.blocks x = none
  /-- Off the classes of `K`, the view's classes are the real ones (a
  link of a class into `K` merges it on the real side only). -/
  repOff : ∀ j k, ¬ InK M K j → (M.ambRep j = M.ambRep k ↔ V.ambRep j = V.ambRep k)
  /-- The identifiers of a class were issued with the same candidates. -/
  classPair : ∀ i j, i < M.ambNext → j < M.ambNext → M.ambRep i = M.ambRep j → K.pair i = K.pair j
  /-- An identifier not yet issued is alone in its class. -/
  repFresh : ∀ k, M.ambNext ≤ k → ∀ j, j ≠ k → M.ambRep j ≠ M.ambRep k
  /-- An ambiguity the real memory holds outside its bytes (`AmbOff`) is
  related as a pointer would be (`PRel`): issued, of the ghost's
  candidates, and adjacent (`Adj` too if of a class of `K`). -/
  held : ∀ b₁ b₂ i s, AmbOff M b₁ b₂ i → ∃ pv, PRel K M (.amb b₁ b₂ i s) pv
  /-- Both candidate identifiers of an ambiguity of a recorded comparison
  are below `next` (`ConsBelow`). -/
  consBelow : ∀ c ∈ M.constraints, ∀ b₁ b₂ i, (c.p = .amb b₁ b₂ i ∨ c.q = .amb b₁ b₂ i) →
    b₁ < M.next ∧ b₂ < M.next

section
variable {K : KG} {M V : Mem}

theorem PRel.loc {p pv : Ptr} (h : PRel K M p pv) : LocRel p.loc pv.loc := by
  rcases h with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, -, -, -, rfl | rfl⟩
  · exact .inl rfl
  · exact .inr ⟨b₁, b₂, i, rfl, rfl⟩
  · exact .inl rfl

/-- `InK` reads only the classes. -/
theorem InK.congr {M' : Mem} (he : M'.ambRep = M.ambRep) {j : Nat} : InK M' K j ↔ InK M K j := by
  simp only [InK, he]

/-- `M'` keeps the classes of `M` and what `Adj` reads of its blocks:
sizes, addresses once revealed, exposure, and the live heap blocks
live, with their owner. -/
structure MemKeep (M M' : Mem) : Prop where
  rep : M'.ambRep = M.ambRep
  ambNext : M.ambNext ≤ M'.ambNext
  blk : ∀ x blk, M.blocks x = some blk → ∃ blk', M'.blocks x = some blk' ∧ blk'.size = blk.size ∧
    (blk.addr ≠ none → blk'.addr = blk.addr) ∧ (blk.exposed = true → blk'.exposed = true) ∧
    (blk.alive = true → blk.owner = .envHeap → blk'.alive = true ∧ blk'.owner = .envHeap)

theorem MemKeep.refl (M : Mem) : MemKeep M M := ⟨rfl, Nat.le_refl _, fun _ blk h => ⟨blk, h, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩

theorem MemKeep.trans {M₁ M₂ M₃ : Mem} (h₁ : MemKeep M₁ M₂) (h₂ : MemKeep M₂ M₃) : MemKeep M₁ M₃ := by
  refine ⟨h₂.rep.trans h₁.rep, Nat.le_trans h₁.ambNext h₂.ambNext, fun x blk hb => ?_⟩
  obtain ⟨blk', hb', hs, ha, he, hl⟩ := h₁.blk x blk hb
  obtain ⟨blk'', hb'', hs', ha', he', hl'⟩ := h₂.blk x blk' hb'
  refine ⟨blk'', hb'', hs'.trans hs, fun h => ?_, fun h => he' (he h), fun a o => hl' (hl a o).1 (hl a o).2⟩
  rw [ha' (by rw [ha h]; exact h), ha h]

/-- A change of a block that keeps its size, its address once revealed
and its exposure. -/
theorem MemKeep.update {M : Mem} {x : BlockId} {blk blk' : Block} (hx : M.blocks x = some blk)
    (hs : blk'.size = blk.size) (ha : blk.addr ≠ none → blk'.addr = blk.addr)
    (he : blk.exposed = true → blk'.exposed = true)
    (hl : blk.alive = true → blk.owner = .envHeap → blk'.alive = true ∧ blk'.owner = .envHeap) :
    MemKeep M (M.update x blk') := by
  refine ⟨rfl, Nat.le_refl _, fun y b hb => ?_⟩
  by_cases e : y = x
  · subst e; rw [hx] at hb; cases hb
    exact ⟨blk', by simp [Mem.update], hs, ha, he, hl⟩
  · exact ⟨b, by simp [Mem.update, e, hb], rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩

theorem Adj.mono {M' : Mem} (hk : MemKeep M M') {b₁ b₂ : BlockId} (h : Adj M b₁ b₂) : Adj M' b₁ b₂ := by
  obtain ⟨hne, blk₁, blk₂, a₁, h₁, h₂, ha₁, he₁, ha₂, he₂, hl₂, ho₂, hz⟩ := h
  obtain ⟨blk₁', h₁', hs₁, ha₁', he₁', -⟩ := hk.blk _ _ h₁
  obtain ⟨blk₂', h₂', -, ha₂', he₂', hl₂'⟩ := hk.blk _ _ h₂
  refine ⟨hne, blk₁', blk₂', a₁, h₁', h₂', ?_, he₁' he₁, ?_, he₂' he₂, (hl₂' hl₂ ho₂).1, (hl₂' hl₂ ho₂).2, hs₁ ▸ hz⟩
  · rw [ha₁' (by simp [ha₁]), ha₁]
  · rw [ha₂' (by simp [ha₂]), ha₂, hs₁]

theorem NotK.mono {M' : Mem} (hk : MemKeep M M') {p : Ptr} (h : NotK K M p) : NotK K M' p :=
  fun b₁ b₂ i s hp hi => h b₁ b₂ i s hp ((InK.congr hk.rep).mp hi)

theorem AdjP.mono {M' : Mem} (hk : MemKeep M M') {b₁ b₂ : BlockId} (h : AdjP M b₁ b₂) : AdjP M' b₁ b₂ := by
  obtain ⟨hne, blk₁, blk₂, x, h₁, h₂, ha₁, ha₂, he₁, hz⟩ := h
  obtain ⟨blk₁', h₁', hs₁, ha₁', he₁', -⟩ := hk.blk _ _ h₁
  obtain ⟨blk₂', h₂', -, ha₂', -⟩ := hk.blk _ _ h₂
  refine ⟨hne, blk₁', blk₂', x, h₁', h₂', ?_, ?_, he₁' he₁, hs₁ ▸ hz⟩
  · rw [ha₁' (by simp [ha₁]), ha₁]
  · rw [ha₂' (by simp [ha₂]), ha₂, hs₁]

theorem PairOK.mono {M' : Mem} (hk : MemKeep M M') {p : Ptr} (h : PairOK K M p) : PairOK K M' p :=
  fun b₁ b₂ i s hp => ⟨Nat.lt_of_lt_of_le (h b₁ b₂ i s hp).1 hk.ambNext, (h b₁ b₂ i s hp).2.1,
    (h b₁ b₂ i s hp).2.2.mono hk⟩

theorem PRel.mono {M' : Mem} (hk : MemKeep M M') {p pv : Ptr} (h : PRel K M p pv) : PRel K M' p pv := by
  rcases h with ⟨h, hn, hp⟩ | ⟨b₁, b₂, i, s, h₁, hp, hi, ha, h₂⟩
  · exact .inl ⟨h, hn.mono hk, hp.mono hk⟩
  · exact .inr ⟨b₁, b₂, i, s, h₁, hp.mono hk, (InK.congr hk.rep).mpr hi, ha.mono hk, h₂⟩

/-- **The fields of `MRel` on what memory holds outside its bytes**
(`held`, `consBelow`), for a memory kept (`MemKeep`) with the same
constraints and external calls, and `next` no lower. -/
theorem MRel.offKeep {V M' : Mem} (h : MRel K M V) (hk : MemKeep M M') (hc : M'.constraints = M.constraints)
    (he : M'.extCalls = M.extCalls) (hn : M.next ≤ M'.next) :
    (∀ b₁ b₂ i s, AmbOff M' b₁ b₂ i → ∃ pv, PRel K M' (.amb b₁ b₂ i s) pv) ∧
    (∀ c ∈ M'.constraints, ∀ b₁ b₂ i, (c.p = .amb b₁ b₂ i ∨ c.q = .amb b₁ b₂ i) → b₁ < M'.next ∧ b₂ < M'.next) := by
  refine ⟨fun b₁ b₂ i s ha => ?_, fun c hc' b₁ b₂ i hi => ?_⟩
  · have ha' : AmbOff M b₁ b₂ i := by unfold AmbOff at ha ⊢; rwa [hc, he] at ha
    obtain ⟨pv, hp⟩ := h.held b₁ b₂ i s ha'
    exact ⟨pv, hp.mono hk⟩
  · rw [hc] at hc'
    have := h.consBelow c hc' b₁ b₂ i hi
    exact ⟨Nat.lt_of_lt_of_le this.1 hn, Nat.lt_of_lt_of_le this.2 hn⟩

/-- `K'` extends `K` at `M`: the same committed classes, and the ghost
the same for every identifier already issued. -/
def KG.Ext (M : Mem) (K K' : KG) : Prop := K'.cls = K.cls ∧ ∀ i, i < M.ambNext → K'.pair i = K.pair i

theorem KG.Ext.refl (M : Mem) (K : KG) : K.Ext M K := ⟨rfl, fun _ _ => rfl⟩

theorem KG.Ext.trans {M M' : Mem} {K₁ K₂ K₃ : KG} (h₁ : K₁.Ext M K₂) (h₂ : K₂.Ext M' K₃) (hn : M.ambNext ≤ M'.ambNext) :
    K₁.Ext M K₃ :=
  ⟨h₂.1.trans h₁.1, fun i hi => (h₂.2 i (Nat.lt_of_lt_of_le hi hn)).trans (h₁.2 i hi)⟩

theorem KG.Ext.anti {M M' : Mem} {K K' : KG} (h : K.Ext M' K') (hn : M.ambNext ≤ M'.ambNext) : K.Ext M K' :=
  ⟨h.1, fun i hi => h.2 i (Nat.lt_of_lt_of_le hi hn)⟩

theorem InK.kext {K' : KG} (he : K.Ext M K') {j : Nat} : InK M K' j ↔ InK M K j := by
  simp only [InK, he.1]

theorem NotK.kext {K' : KG} (he : K.Ext M K') {p : Ptr} (h : NotK K M p) : NotK K' M p :=
  fun b₁ b₂ i s hp hi => h b₁ b₂ i s hp ((InK.kext he).mp hi)

theorem PairOK.kext {K' : KG} (he : K.Ext M K') {p : Ptr} (h : PairOK K M p) : PairOK K' M p :=
  fun b₁ b₂ i s hp => ⟨(h b₁ b₂ i s hp).1, (he.2 i (h b₁ b₂ i s hp).1).trans (h b₁ b₂ i s hp).2.1,
    (h b₁ b₂ i s hp).2.2⟩

theorem PRel.kext {K' : KG} (he : K.Ext M K') {p pv : Ptr} (h : PRel K M p pv) : PRel K' M p pv := by
  rcases h with ⟨h, hn, hp⟩ | ⟨b₁, b₂, i, s, h₁, hp, hi, ha, h₂⟩
  · exact .inl ⟨h, hn.kext he, hp.kext he⟩
  · exact .inr ⟨b₁, b₂, i, s, h₁, hp.kext he, (InK.kext he).mpr hi, ha, h₂⟩

theorem ByteRel.kext {K' : KG} (he : K.Ext M K') {o ov : AByte} (h : ByteRel K M o ov) : ByteRel K' M o ov := by
  rcases h with h | ⟨p, pv, k, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, k, h₁, h₂, hp.kext he⟩

theorem WholeRel.kext {K' : KG} (he : K.Ext M K') {bs bsv : List AByte} (h : WholeRel K M bs bsv) :
    WholeRel K' M bs bsv := by
  rcases h with h | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, h₁, h₂, hp.kext he⟩

theorem BlkRel.kext {K' : KG} (he : K.Ext M K') {blk blkv : Block} (h : BlkRel K M blk blkv) :
    BlkRel K' M blk blkv := by
  obtain ⟨cs, h₁, h₂, h₃⟩ := h
  exact ⟨cs, h₁, fun j => (h₂ j).imp (·.kext he), fun off ho => (h₃ off ho).kext he⟩

theorem ByteRel.mono {M' : Mem} (hk : MemKeep M M') {o ov : AByte} (h : ByteRel K M o ov) :
    ByteRel K M' o ov := by
  rcases h with h | ⟨p, pv, k, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, k, h₁, h₂, hp.mono hk⟩

theorem WholeRel.mono {M' : Mem} (hk : MemKeep M M') {bs bsv : List AByte} (h : WholeRel K M bs bsv) :
    WholeRel K M' bs bsv := by
  rcases h with h | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, h₁, h₂, hp.mono hk⟩

theorem BlkRel.mono {M' : Mem} (hk : MemKeep M M') {blk blkv : Block} (h : BlkRel K M blk blkv) :
    BlkRel K M' blk blkv := by
  obtain ⟨cs, h₁, h₂, h₃⟩ := h
  exact ⟨cs, h₁, fun j => (h₂ j).imp (·.mono hk), fun off ho => (h₃ off ho).mono hk⟩

/-- The view reads an ambiguity of a class of `K` as its upper block. -/
theorem MRel.normv_K (h : MRel K M V) {b₁ b₂ i : Nat} {s : PtrSub} {pv : Ptr} (hk : InK M K i)
    (hpv : pv = .blk b₂ 0 s ∨ pv = .amb b₁ b₂ i s) : V.norm pv = .blk b₂ 0 s := by
  rcases hpv with rfl | rfl
  · rfl
  · simp only [Mem.norm, (h.choiceK i hk).1]

/-- The class fields of `MRel` (`repOff`, `classPair`, `repFresh`) for
memories with the same classes and issue counter. -/
theorem MRel.reps_keep (h : MRel K M V) {M' V' : Mem} (e₁ : M'.ambRep = M.ambRep) (e₂ : V'.ambRep = V.ambRep)
    (e₃ : M'.ambNext = M.ambNext) :
    (∀ j k, ¬ InK M' K j → (M'.ambRep j = M'.ambRep k ↔ V'.ambRep j = V'.ambRep k)) ∧
    (∀ i j, i < M'.ambNext → j < M'.ambNext → M'.ambRep i = M'.ambRep j → K.pair i = K.pair j) ∧
    (∀ k, M'.ambNext ≤ k → ∀ j, j ≠ k → M'.ambRep j ≠ M'.ambRep k) := by
  refine ⟨fun j k hj => ?_, fun i j hi hj e => ?_, fun k hk j hjk => ?_⟩
  · rw [e₁, e₂]; exact h.repOff j k (fun h' => hj ((InK.congr e₁).mpr h'))
  · rw [e₃] at hi hj; rw [e₁] at e; exact h.classPair i j hi hj e
  · rw [e₃] at hk; rw [e₁]; exact h.repFresh k hk j hjk

/-- An extension of the ghost keeps the memories related. -/
theorem MRel.kext (h : MRel K M V) {K' : KG} (he : K.Ext M K') : MRel K' M V := by
  refine ⟨fun x => ?_, fun j hj => h.choiceK j ((InK.kext he).mp hj), fun j hj => h.choice j (fun h' => hj ((InK.kext he).mpr h')),
    h.cons, fun j hj h' => h.fresh j hj ((InK.kext he).mp h'), h.rest, h.bounded,
    fun j k hj => h.repOff j k (fun h' => hj ((InK.kext he).mpr h')),
    fun i j hi hj e => by rw [he.2 i hi, he.2 j hj]; exact h.classPair i j hi hj e, h.repFresh,
    fun b₁ b₂ i s ha => let ⟨pv, hp⟩ := h.held b₁ b₂ i s ha; ⟨pv, hp.kext he⟩, h.consBelow⟩
  rcases h.blocks x with hn | ⟨b, bv, h₁, h₂, hr⟩
  · exact .inl hn
  · exact .inr ⟨b, bv, h₁, h₂, hr.kext he⟩

/-- The ghost with `n` issued with candidates `pr`. -/
def KG.issue (K : KG) (n : Nat) (pr : BlockId × BlockId) : KG :=
  { K with pair := fun i => if i = n then pr else K.pair i }

theorem KG.issue_ext (K : KG) (pr : BlockId × BlockId) : K.Ext M (K.issue M.ambNext pr) :=
  ⟨rfl, fun i hi => by simp [KG.issue, Nat.ne_of_lt hi]⟩

/-- Off `K`, a real and a view class are the same: equal
representatives on one side exactly when on the other. -/
theorem MRel.rep_off (h : MRel K M V) {j k : Nat} (hj : ¬ InK M K j) :
    M.ambRep j = M.ambRep k ↔ V.ambRep j = V.ambRep k := h.repOff j k hj

theorem MRel.next (h : MRel K M V) : V.next = M.next := by
  have e := congrArg Mem.next h.rest; simpa using e

/-- The memory of an update of an existing block has no block at or
above `next`. -/
theorem MRel.bounded_update (h : MRel K M V) {x : BlockId} {blk blk' : Block} (hx : M.blocks x = some blk) :
    ∀ y, (M.update x blk').next ≤ y → (M.update x blk').blocks y = none := by
  intro y hy
  have hne : y ≠ x := by rintro rfl; rw [h.bounded y hy] at hx; cases hx
  simp only [Mem.update, hne, ↓reduceIte] at hy ⊢; exact h.bounded y hy

theorem MRel.clock (h : MRel K M V) : V.clock = M.clock := by
  have e := congrArg Mem.clock h.rest; simpa using e

theorem MRel.ambNext (h : MRel K M V) : V.ambNext = M.ambNext := by
  have e := congrArg Mem.ambNext h.rest; simpa using e

/-- The choice of a class of `K` in `M`: none, or its upper block. -/
theorem MRel.choiceK' (h : MRel K M V) {j : Nat} (hj : InK M K j) :
    V.choiceOf j = some true ∧ (M.choiceOf j = none ∨ M.choiceOf j = some true) := by
  obtain ⟨hv, hm⟩ := h.choiceK j hj
  refine ⟨hv, ?_⟩
  cases e : M.choiceOf j with
  | none => exact .inl rfl
  | some x => cases x <;> simp_all

end

end VerifiedCC.Logic.VCG
