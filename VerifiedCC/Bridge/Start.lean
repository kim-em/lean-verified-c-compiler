/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Init

/-!
# The memory bridge: the startup memories are related (`Bridge.init`)

`Bridge.init` (COMPILER-ARCH.md 3.3), kept parametric in the data image:
for a layout `FL` well formed for the units, a block startup memory `m₀`
of the shape the C semantics' `C.InitMem` gives the `Cfg` units
(`StartMem`: one live block per symbol of `Cfg.syms gs`, block `b` for
symbol `b`, with the facts about sizes, kinds, owners and revealed
addresses that the C startup rule and linking give), and a loaded flat
memory `f₀` whose data bytes are the startup blocks' bytes at the
symbols' addresses (`DataImage`, the hypothesis lane E's `Emit.data`
discharges) and whose stack is mapped, the memories are related
(`InitRel`), with every symbol's block at its address (`startTa`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C Flat IR.Cfg

/-! ### Symbols and their blocks -/

theorem dedup_nodup_aux {α : Type} [DecidableEq α] :
    ∀ (l acc : List α), acc.Nodup →
      (l.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) acc).Nodup
  | [], _, h => h
  | a :: l, acc, h => by
    simp only [List.foldl_cons]
    apply dedup_nodup_aux l
    split
    · exact h
    · rename_i ha
      exact List.nodup_append.2 ⟨h, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy => by
        simp at hy; subst hy; intro e; subst e; exact ha hx⟩

theorem syms_nodup (gs : List IR.Cfg.Unit) : (IR.Cfg.syms gs).Nodup :=
  dedup_nodup_aux _ [] List.nodup_nil

/-- The symbol of block `b` at startup. -/
def symAt (gs : List IR.Cfg.Unit) (b : BlockId) : Option C.Sym := (IR.Cfg.syms gs)[b]?

theorem genvOf_iff {gs : List IR.Cfg.Unit} {s : C.Sym} {b : BlockId} :
    genvOf gs s = some b ↔ symAt gs b = some s := by
  unfold genvOf symAt
  constructor
  · intro h
    split at h
    · rename_i hs; cases h
      have hl := List.idxOf_lt_length_of_mem hs
      rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
    · cases h
  · intro h
    obtain ⟨hb, e⟩ := List.getElem?_eq_some_iff.1 h
    have hs : s ∈ IR.Cfg.syms gs := e ▸ List.getElem_mem hb
    simp only [hs, ↓reduceIte]
    rw [← e, (syms_nodup gs).idxOf_getElem b hb]

/-- The startup placement: each symbol's block at the symbol's address. -/
def startTa (gs : List IR.Cfg.Unit) (FL : FlatLayout) : TA := fun b => (symAt gs b).bind FL.symAddr

/-! ### The hypotheses -/

/-- What the startup block of symbol `s` is (the facts `C.InitBlock`,
`C.InitMem` and linking give, stated for the `Cfg` units and the layout). -/
structure StartBlock (gs : List IR.Cfg.Unit) (FL : FlatLayout) (s : C.Sym) (blk : C.Block) : Prop where
  alive : blk.alive = true
  born : blk.born = 0
  died : blk.died = none
  /-- Its size is the symbol's size in the layout's list (`FlatLayout.syms`:
  the units' sizes, or for an object only the image sizes, the layout's
  extent, `FlatLayout.ext`). -/
  size : (s, blk.size) ∈ FL.syms gs
  pos : 0 < blk.size
  /-- The symbol's address is aligned for the block. -/
  align : ∀ a, FL.symAddr s = some a → a % blk.align = 0
  /-- A revealed address (the block is shared at startup) is where the
  image puts the symbol. -/
  revealed : ∀ a, blk.addr = some a → FL.symAddr s = some a
  exposed : blk.exposed = true → blk.addr.isSome
  unrevealedUnit : blk.addr = none → blk.owner = .unit
  /-- A block of the units is a defined object with an initialiser, or a
  defined function. -/
  unitOwned : blk.owner = .unit →
    (∃ u g y, gs[u]? = some g ∧ y ∈ g.globals ∧ y.init.isSome ∧ symOfRef u y.name = s) ∨
    (∃ u fn, (u, fn) ∈ funcsOf gs ∧ symOfRef u fn.name = s)
  /-- A block a store may write (`wSel`: of a writable kind, and not
  `const` at every bit) is no initialised read-only object of the units,
  and some object of the units for its symbol is not read-only (so its
  bytes lie in a writable section): one with an initialiser, of
  positive size, or, for an object only the image sizes, of the layout's
  extent (`FlatLayout.ext`). -/
  writable : wSel blk = true →
    (∀ u g y, gs[u]? = some g → y ∈ g.globals → y.init.isSome → symOfRef u y.name = s → y.readOnly = false) ∧
    ∃ u g y, gs[u]? = some g ∧ y ∈ g.globals ∧ symOfRef u y.name = s ∧ y.readOnly = false ∧
      (y.init.isSome = true ∨ 0 < y.size ∨ ∃ n, (s, n) ∈ FL.ext)
  /-- A function block is a function symbol's, and says whether a unit
  defines it. -/
  func : ∀ uo x, blk.kind = .function uo x → blk.owner ≠ .envHeap ∧ isFuncSym gs s = true ∧ FunKindOK gs s uo x
  /-- It is not an allocation of the environment (`C.InitBlock`: the
units' or the environment's static storage). -/
  notHeap : blk.owner ≠ .envHeap
  /-- An object block is an object of the units (C11 6.2.7p2: a symbol the
  units declare as a function is not an object). -/
  object : ∀ w, blk.kind = .object w → ∃ u g y, gs[u]? = some g ∧ y ∈ g.globals ∧ symOfRef u y.name = s
  /-- The layout's volatile bytes in the symbol's extent are bytes of
  its block with a volatile bit (volatile part (c), c-1c-ii-b). -/
  vol : ∀ a i, FL.symAddr s = some a → i < blk.size → FL.volB (a + i) = true → blk.VolBits i 1 (fun _ => 255)

/-- A startup memory of the units: one block per symbol, as `StartBlock`
describes; nothing else; the only comparisons recorded put a symbol's
block at its address in the layout (the image's placement,
`Main.pin`). -/
structure StartMem (gs : List IR.Cfg.Unit) (FL : FlatLayout) (m₀ : Mem) : Prop where
  next : m₀.next = (IR.Cfg.syms gs).length
  clock : m₀.clock = 1
  constraints : ∀ c ∈ m₀.constraints, ∃ b a, c = ⟨.blk b 0, .addr (BitVec.ofNat 64 a), true⟩ ∧
    startTa gs FL b = some a ∧ a < 2 ^ 64
  blocks : ∀ b s, symAt gs b = some s → ∃ blk, m₀.blocks b = some blk ∧ StartBlock gs FL s blk
  noOther : ∀ b, (IR.Cfg.syms gs).length ≤ b → m₀.blocks b = none

/-- **The data image**: the loaded bytes at each symbol's address are the
startup bytes of its object, under the startup placement. -/
def DataImage (gs : List IR.Cfg.Unit) (FL : FlatLayout) (m₀ : Mem) (f₀ : FMem) : Prop :=
  ∀ b s blk a i, symAt gs b = some s → m₀.blocks b = some blk → blk.isObject = true →
    FL.symAddr s = some a → i < blk.size → ∃ w, f₀ (a + i) = some w ∧ ByteRel (startTa gs FL) m₀ (blk.contents i) w

/-! ### The proof -/

section
variable {gs : List IR.Cfg.Unit} {FL : FlatLayout} {m₀ : Mem} {f₀ : FMem}

theorem symAt_of_block (hm : StartMem gs FL m₀) {b : BlockId} {blk : C.Block} (hb : m₀.blocks b = some blk) :
    ∃ s, symAt gs b = some s ∧ StartBlock gs FL s blk := by
  have hlt : b < (IR.Cfg.syms gs).length := by
    apply Classical.byContradiction; intro h
    rw [hm.noOther b (Nat.le_of_not_lt h)] at hb; cases hb
  have hs : symAt gs b = some (IR.Cfg.syms gs)[b] := List.getElem?_eq_getElem hlt
  obtain ⟨blk', hb', hS⟩ := hm.blocks b _ hs
  rw [hb] at hb'; cases hb'
  exact ⟨_, hs, hS⟩

theorem startTa_eq {b : BlockId} {s : C.Sym} (h : symAt gs b = some s) : startTa gs FL b = FL.symAddr s := by
  simp [startTa, h]

theorem symAt_inj {b b' : BlockId} {s : C.Sym} (h : symAt gs b = some s) (h' : symAt gs b' = some s) : b = b' := by
  have e := genvOf_iff.2 h; have e' := genvOf_iff.2 h'
  rw [e] at e'; cases e'; rfl

theorem mem_zipIdx {g : IR.Cfg.Unit} {u : Nat} (h : (g, u) ∈ gs.zipIdx) : gs[u]? = some g :=
  List.mk_mem_zipIdx_iff_getElem?.1 h

theorem global_mem_symsOf {u : Nat} {g : IR.Cfg.Unit} {y : IR.Lc.Global} (hg : gs[u]? = some g) (hy : y ∈ g.globals)
    (hp : y.init.isSome = true ∨ 0 < y.size) :
    (symOfRef u y.name, y.size) ∈ symsOf gs := by
  unfold symsOf
  refine List.mem_flatMap.2 ⟨(g, u), List.mk_mem_zipIdx_iff_getElem?.2 hg, ?_⟩
  exact mem_unitSymSizes_global hy hp

theorem startMem_inv (hwf : FL.WF gs) (hm : StartMem gs FL m₀) (hd : DataImage gs FL m₀ f₀) :
    MemInv (startTa gs FL) m₀ f₀ where
  alloc b := by
    rw [hm.next]
    constructor
    · intro h
      apply Classical.byContradiction; intro hlt
      rw [hm.noOther b (Nat.le_of_not_lt hlt)] at h; cases h
    · intro h
      obtain ⟨blk, hb, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem h)
      simp [hb]
  placed b blk hb := by
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hwf.symAddr s blk.size hS.size
      (by obtain ⟨hb', e⟩ := List.getElem?_eq_some_iff.1 hs; exact e ▸ List.getElem_mem hb'))
    obtain ⟨hpos, hlt, -⟩ := hwf.sym s blk.size a hS.size ha
    exact ⟨a, by rw [startTa_eq hs, ha], hS.align a ha, hpos, hlt⟩
  pos b blk hb := by
    obtain ⟨s, -, hS⟩ := symAt_of_block hm hb
    exact hS.pos
  revealed b blk a hb hadd := by
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    rw [startTa_eq hs]; exact hS.revealed a hadd
  exposed b blk hb he := by
    obtain ⟨s, -, hS⟩ := symAt_of_block hm hb
    exact hS.exposed he
  disjoint b b' blk blk' a a' hne hb hb' hta hta' _ := by
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    obtain ⟨s', hs', hS'⟩ := symAt_of_block hm hb'
    have hss : s ≠ s' := fun e => hne (symAt_inj hs (e ▸ hs'))
    rw [startTa_eq hs] at hta; rw [startTa_eq hs'] at hta'
    have := hwf.disjoint s blk.size s' blk'.size a a' hS.size hS'.size hss hta hta'
    unfold Meets at this; omega
  contents b blk a i hb _ ho hta hi := by
    obtain ⟨s, hs, -⟩ := symAt_of_block hm hb
    rw [startTa_eq hs] at hta
    exact hd b s blk a i hs hb ho hta hi
  born b blk hb := by
    obtain ⟨s, -, hS⟩ := symAt_of_block hm hb
    rw [hS.born, hm.clock]; decide
  died b blk d hb hd' := by
    obtain ⟨s, -, hS⟩ := symAt_of_block hm hb
    rw [hS.died] at hd'; cases hd'
  aliveIff b blk hb := by
    obtain ⟨s, -, hS⟩ := symAt_of_block hm hb
    simp [hS.alive, hS.died]
  cons c hc := by
    obtain ⟨b, a, rfl, hta, hlt⟩ := hm.constraints c hc
    obtain ⟨s, hs⟩ : ∃ s, symAt gs b = some s := by
      cases h : symAt gs b with
      | none => simp [startTa, h] at hta
      | some s => exact ⟨s, rfl⟩
    obtain ⟨blk, hb, -⟩ := hm.blocks b s hs
    exact ⟨a, a, ⟨blk, a, hb, hta, Nat.zero_le _, rfl⟩, by simp [PtrTgt, Nat.mod_eq_of_lt hlt], by simp⟩

/-- **`Bridge.init`**: the startup memories are related. -/
theorem init (hwf : FL.WF gs) (hm : StartMem gs FL m₀) (hd : DataImage gs FL m₀ f₀)
    (hstack : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome) :
    InitRel (genvOf gs) gs FL m₀ f₀ := by
  have hI := startMem_inv hwf hm hd
  refine ⟨startTa gs FL, ⟨hI, ?_, ?_, ?_, hstack, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- sym
    intro s b hb
    have hs := genvOf_iff.1 hb
    obtain ⟨blk, hblk, -⟩ := hm.blocks b s hs
    exact ⟨by simp [hblk], startTa_eq hs⟩
  · -- onlySyms
    intro b hb
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨s, hs, -⟩ := symAt_of_block hm hblk
    exact ⟨s, genvOf_iff.2 hs⟩
  · -- stack
    intro b blk a hb _ hta
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    rw [startTa_eq hs] at hta
    have hout := (hwf.sym s blk.size a hS.size hta).2.2
    omega
  · -- unitOwned
    intro b blk a hb hown hta i hi
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    rw [startTa_eq hs] at hta
    rcases hS.unitOwned hown with ⟨u, g, y, hg, hy, hinit, rfl⟩ | ⟨u, fn, hf, rfl⟩
    · have hsz := hwf.oneSize _ _ _ hS.size (FlatLayout.mem_syms_of (global_mem_symsOf hg hy (.inl hinit)))
      exact .inr (.inl ⟨u, g, y, a, hg, hy, hinit, hta, by omega, by omega⟩)
    · have h1 : (symOfRef u fn.name, 1) ∈ symsOf gs := by
        unfold funcsOf at hf
        obtain ⟨⟨g, u'⟩, hgu, hf'⟩ := List.mem_flatMap.1 hf
        simp only [List.mem_map] at hf'
        obtain ⟨fn', hfn, e⟩ := hf'
        cases e
        unfold symsOf
        refine List.mem_flatMap.2 ⟨(g, u), hgu, ?_⟩
        simp only [unitSymSizes, List.mem_append, List.mem_map]
        exact .inr ⟨fn, hfn, rfl⟩
      have := hwf.oneSize _ _ _ hS.size (FlatLayout.mem_syms_of h1)
      have hi0 : i = 0 := by omega
      subst hi0
      exact .inr (.inr ⟨u, fn, hf, hta⟩)
  · -- unrevealedUnit
    intro b blk hb hadd
    obtain ⟨s, -, hS⟩ := symAt_of_block hm hb
    exact hS.unrevealedUnit hadd
  · -- readOnly
    intro b blk a i hb _ ho hw hta hi
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    rw [startTa_eq hs] at hta
    cases hro : readOnlyB gs FL (a + i) with
    | false => rfl
    | true =>
      exfalso
      unfold readOnlyB at hro
      obtain ⟨⟨g, u⟩, hgu, hro⟩ := List.any_eq_true.1 hro
      obtain ⟨y, hy, hro⟩ := List.any_eq_true.1 hro
      simp only [Bool.and_eq_true] at hro
      obtain ⟨⟨hro, hinit⟩, hrange⟩ := hro
      have hg := mem_zipIdx hgu
      split at hrange
      · rename_i c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
        by_cases e : symOfRef u y.name = s
        · have := (hS.writable hw).1 u g y hg hy hinit e; rw [this] at hro; cases hro
        · have := hwf.disjoint s blk.size _ y.size a c hS.size
            (FlatLayout.mem_syms_of (global_mem_symsOf hg hy (.inr (by omega)))) (Ne.symm e) hta hc
          unfold Meets at this; omega
      · cases hrange
  · -- funcs
    intro b blk uo x hb hk
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    obtain ⟨h1, h2, h3⟩ := hS.func uo x hk
    exact ⟨hS.alive, h1, s, genvOf_iff.2 hs, startTa_eq hs, h2, h3⟩
  · -- symSize
    intro b blk hb
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    exact ⟨s, genvOf_iff.2 hs, hS.size⟩
  · -- notHeap
    intro b blk hb
    obtain ⟨s, -, hS⟩ := symAt_of_block hm hb
    exact hS.notHeap
  · -- writableW
    intro b blk a hb _ _ hw hta i hi
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    rw [startTa_eq hs] at hta
    obtain ⟨u, g, y, hg, hy, e, hro, hpos⟩ := (hS.writable hw).2
    unfold writableB
    refine Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inr ?_)))
    refine List.any_eq_true.2 ⟨(g, u), List.mk_mem_zipIdx_iff_getElem?.2 hg, ?_⟩
    refine List.any_eq_true.2 ⟨y, hy, ?_⟩
    simp only [hro, Bool.not_false, Bool.true_and, FlatLayout.covExt, Bool.or_eq_true]
    rcases hpos with hpos | hpos | ⟨n, hn⟩
    · have hsz := hwf.oneSize _ _ _ hS.size (FlatLayout.mem_syms_of (e ▸ global_mem_symsOf hg hy (.inl hpos)))
      left
      simp only [e, hta, covers, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hsz := hwf.oneSize _ _ _ hS.size (FlatLayout.mem_syms_of (e ▸ global_mem_symsOf hg hy (.inr hpos)))
      left
      simp only [e, hta, covers, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hsz := hwf.oneSize _ _ _ hS.size (List.mem_append_right _ hn)
      right
      refine List.any_eq_true.2 ⟨(s, n), hn, ?_⟩
      simp only [e, hta, covers, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      omega
  · -- vol
    intro b blk a i hb _ _ hta hi hv
    obtain ⟨s, hs, hS⟩ := symAt_of_block hm hb
    rw [startTa_eq hs] at hta
    exact hS.vol a i hta hi hv

/-- The stack is mapped in the loaded image (`InitInv.stackMapped`, in the
form `Select.correct` takes). -/
theorem InitRel.stackMapped {genv : C.Sym → Option BlockId} {m₀ : Mem} {f₀ : FMem}
    (h : InitRel genv gs FL m₀ f₀) : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome := by
  obtain ⟨_, hI⟩ := h
  exact fun x h1 h2 => hI.stackMapped x (by omega) h2

end

end VerifiedCC.Bridge
