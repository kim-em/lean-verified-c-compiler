/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteKeep

/-!
# Slot promotion's invariant: a candidate's facts through a step (M3-c-2b)

docs/design/OPT.md, section 3.3 (M3). `CandOK` (`Proof/Opt/PromoteInv.lean`)
is a candidate's `live` and `det` facts at its bits. This file shows
the analysis's transfer of the bits (`Proof.Opt.step1`, which
`Proof.Opt.proj_stepC` relates to `stepC`) sound for one instruction of
the activation running it:

* a block kept (`Keep`) keeps the facts (`CandOK.keep`), with the
  rewritten temporaries agreeing on the candidate's temporary (`pT`);
* the activation's own store or initialisation of the candidate's slot
  gives its `det` fact for the value stored, when the claims certify it
  determinate (`detE`) and the rewritten temporary holds that value
  rounded (`certV`, the rewrite's added `set`, `rwWrite`);
* its own load keeps the facts: the bytes of a determinate value are
  read back without a pick (`Proof.Opt.loadV_roundTrip`), and a load
  never kills a block;
* every other ordinary instruction keeps the candidate's instance
  (`instr_keep`: no operand names it); an `alloc` of the slot gives a new
  live instance, a `free` of it clears its bits, and the other
  allocations keep it.
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection Sel Cand candTab stepC claimed promT detE Claims)
open VerifiedCC.Proof.Opt (proj SState Determ step1)
open VerifiedCC.Proof.Opt.Priv (MemOK ValRef CtxOK candSlots)

/-- Candidate `c`'s temporary in the raw rewrite of `f` (`rwFunc`,
before SSA construction renames it). -/
def pT (f : Func) (c : Cand) : ATemp := ⟨c.ty, promT (Compile.Ssa.modulus f) c c.ty⟩

/-- **The stored operand's value** at instruction `i`, before rounding,
when `i` is a store or initialisation of `c`'s slot at `c`'s type that
the claims certify determinate (or `none` if the operand does not
evaluate); none otherwise. This is a calculation on the operand only:
it says nothing of whether the write succeeds. When it does, the raw
rewrite's added `set` (`rwWrite`) copies this value, rounded, to `c`'s
temporary (`certT`). -/
def certV (D : Claims) (c : Cand) (X : Cfg.Ctx) (ρ : Cfg.Temps) : Inst → Option Val
  | .op (.store (t := t) (.slot s) e _) => if s = c.slot ∧ c.ty = t ∧ detE D e = true then e.eval X ρ else none
  | .op (.init (t := t) (.slot s) e _) => if s = c.slot ∧ c.ty = t ∧ detE D e = true then e.eval X ρ else none
  | _ => none

/-- The raw rewrite's temporary for `c` after a successful step of `i`
and its added `set`: the certified value rounded, or the one before. -/
def certT (f : Func) (D : Claims) (c : Cand) (X : Cfg.Ctx) (ρ ρt : Cfg.Temps) (i : Inst) : Val :=
  match certV D c X ρ i with
  | some v => Proof.Opt.roundVal c.ty v
  | none => ρt (pT f c)

theorem certV_none_of_count {D : Claims} {c : Cand} {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Inst}
    (h : Compile.Opt.instCount c.slot i = 0) : certV D c X ρ i = none := by
  unfold certV
  split
  · split
    · next h' => obtain ⟨rfl, -⟩ := h'; simp [Compile.Opt.instCount, Compile.Opt.instrCount, Compile.Opt.slotCount] at h
    · rfl
  · split
    · next h' => obtain ⟨rfl, -⟩ := h'; simp [Compile.Opt.instCount, Compile.Opt.instrCount, Compile.Opt.slotCount] at h
    · rfl
  · rfl

/-! ### Facts of a block -/

theorem liveObj_keep {m m' : Mem} {b : BlockId} (hk : Keep b m m') (h : LiveObj m b) : LiveObj m' b := by
  obtain ⟨blk, hb, ha, ho⟩ := h
  obtain ⟨blk', hb', -, a', -, k'⟩ := hk blk hb
  exact ⟨blk', hb', a'.trans ha, by simpa [Block.isObject, k'] using ho⟩

theorem slotHolds_keep {m m' : Mem} {b : BlockId} {t : Sty} {v : Val} (hk : Keep b m m') (h : SlotHolds m b t v) :
    SlotHolds m' b t v := by
  obtain ⟨hd, blk, bs, hb, he, hg⟩ := h
  obtain ⟨blk', hb', c', -⟩ := hk blk hb
  exact ⟨hd, blk', bs, hb', he, by simp only [Mem.getBytes, c'] at hg ⊢; exact hg⟩

/-- **A candidate's facts through a kept block**, in an activation of
the same function with the same instance, the rewritten temporary
unchanged. -/
theorem CandOK.keep {m m' : Mem} {a a' : Cfg.Act} {ρ ρ' : Cfg.Temps} {c : Cand} {p : SState}
    (h : CandOK m a ρ c p) (hf : a'.fn = a.fn) (hs : a'.slots c.slot = a.slots c.slot)
    (hρ : ρ' (pT a.fn c) = ρ (pT a.fn c)) (hk : ∀ b, a.slots c.slot = some b → Keep b m m') :
    CandOK m' a' ρ' c p where
  live hl := by
    obtain ⟨b, hb, ho⟩ := h.live hl
    exact ⟨b, hs.trans hb, liveObj_keep (hk b hb) ho⟩
  det hd := by
    obtain ⟨b, v, hb, ho, hh, hr⟩ := h.det hd
    refine ⟨b, v, hs.trans hb, liveObj_keep (hk b hb) ho, slotHolds_keep (hk b hb) hh, ?_⟩
    rw [hf]; exact hρ.trans hr

/-- Fewer bits, fewer facts. -/
theorem CandOK.imp {m : Mem} {a : Cfg.Act} {ρ : Cfg.Temps} {c : Cand} {p q : SState} (h : CandOK m a ρ c p)
    (hi : p.imp q = true) : CandOK m a ρ c q where
  live hl := h.live (by
    simp only [SState.imp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
    rcases hi.1.1 with e | e
    · rw [hl] at e; cases e
    · exact e)
  det hd := h.det (by
    simp only [SState.imp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
    rcases hi.2 with e | e
    · rw [hd] at e; cases e
    · exact e)

theorem CandOK.zero (m : Mem) (a : Cfg.Act) (ρ : Cfg.Temps) (c : Cand) : CandOK m a ρ c SState.zero where
  live h := by cases h
  det h := by cases h

/-! ### The activation's own accesses -/

theorem getBytes_setBytes {blk : C.Block} {bs : List AByte} : Mem.getBytes (Mem.setBytes blk 0 bs) 0 bs.length = bs := by
  apply List.ext_getElem
  · simp [Mem.getBytes]
  · intro i h1 h2
    simp only [Mem.getBytes, Mem.setBytes, List.getElem_map, List.getElem_range, Nat.zero_add] at h1 ⊢
    simp only [List.length_map, List.length_range] at h1
    simp [h1, List.getD_eq_getElem?_getD]

theorem encode_length {t : Sty} {v : Val} {bs : List AByte} (ht : t.isFlt = false) (hd : Determ v)
    (he : Mem.encode (Cfg.chunkOf t) v = some bs) : bs.length = (Cfg.chunkOf t).size := by
  rcases Proof.Opt.encode_determ ht hd he with ⟨w, s, z, rfl, rfl, rfl⟩ | ⟨p, rfl, rfl, rfl⟩
  · simp [Cfg.chunkOf, bytesOfInt, Chunk.size]
  · simp [Cfg.chunkOf, Chunk.size]

/-- A store or initialisation through `.slot`'s pointer: its block, at
offset 0, the encoding written. -/
theorem write_slot {m m' : Mem} {c : Chunk} {b : BlockId} {v : Val}
    (h : (∃ al b' off, Mem.Store m c al (.blk b 0 .whole) v b' off m') ∨
      (∃ al b' off, Mem.Initialise m c al (.blk b 0 .whole) v b' off m')) :
    ∃ blk bs, m.blocks b = some blk ∧ Mem.encode c v = some bs ∧
      m' = (m.commit (.blk b 0 .whole) true).update b (Mem.setBytes blk 0 bs) := by
  rcases h with ⟨al, b', off, h⟩ | ⟨al, b', off, h⟩
  · cases h with
    | mk hR hb _ he =>
      cases hR
      exact ⟨_, _, hb, he, rfl⟩
  · cases h with
    | mk hR hb he =>
      cases hR
      exact ⟨_, _, hb, he, rfl⟩

theorem write_slot_keep {m m' : Mem} {b b₀ : BlockId} {blk : C.Block} {bs : List AByte}
    (h : m' = (m.commit (.blk b 0 .whole) true).update b (Mem.setBytes blk 0 bs)) (hne : b ≠ b₀) : Keep b₀ m m' := by
  subst h; exact (Keep.commit _ _ _).trans (Keep.update_ne _ hne)

/-- **A load keeps every live object live.** -/
theorem load_live {m m' : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b' : BlockId} {off : Nat} {v : Val}
    (h : Mem.Load m c al q b' off m' v) {b : BlockId} (ho : LiveObj m b) : LiveObj m' b :=
  liveObj_keep (Keep.load h) ho

theorem update_live {m : Mem} {b' : BlockId} {blk : C.Block} (hb : m.blocks b' = some blk) (off : Nat)
    (bs : List AByte) {b : BlockId} (ho : LiveObj m b) : LiveObj (m.update b' (Mem.setBytes blk off bs)) b := by
  by_cases e : b' = b
  · subst e
    obtain ⟨blk₀, hb₀, ha, hob⟩ := ho
    rw [hb] at hb₀; cases hb₀
    exact ⟨Mem.setBytes blk off bs, by simp [Mem.update], ha, hob⟩
  · exact liveObj_keep (Keep.update_ne _ e) ho

theorem loadAt_live {ch : LoadKind} {m m' : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b' : BlockId} {off : Nat}
    {v : Val} (h : LoadAt ch m c al q b' off m' v) {b : BlockId} (ho : LiveObj m b) : LiveObj m' b := by
  have hv : ∀ {c : Chunk}, Mem.LoadV m c al q b' off m' v → LiveObj m' b := fun h => by
    rcases Mem.loadV_frame h with h | ⟨m₀, v₀, blk, bs, hl, hb, rfl, -⟩ | ⟨_, _, blk, bs, _, -, hb, -, hlw⟩
    · exact load_live h ho
    · exact update_live hb _ _ (load_live hl ho)
    · exact load_live hlw (update_live hb _ _ ho)
  cases ch
  case plain => exact load_live h ho
  case fnPtr =>
    rcases h.fnPtr_cases with h | h
    · exact hv h
    · exact load_live h ho
  all_goals exact hv h

/-! ### One instruction of the running activation -/

section
variable {gs : List Cfg.Unit} {D : Claims}

/-- The privacy facts of a candidate's instance `b` in the running
activation `a`: the memory's and the activation's (`Priv.ActOK`), and no
other slot of `a` has it. -/
structure PrivAt (gs : List Cfg.Unit) (m : Mem) (a : Cfg.Act) (c : Cand) (b : BlockId) : Prop where
  mem : MemOK m b
  temps : ∀ x, ¬ ValRef b (a.temps x)
  ctx : CtxOK (a.ctx gs) b
  uniq : ∀ s, a.slots s = some b → s = c.slot

theorem not_mem_of_count {s : SlotId} {i : IR.Instr} (h : Compile.Opt.instCount s (.op i) = 0) :
    s ∉ Compile.Opt.instrSlots i := by
  rw [Proof.Opt.instCount_eq] at h
  exact List.count_eq_zero.mp h

theorem step1_count {s : SlotId} {dE : ∀ {t : Sty}, Expr t → Bool} {p : SState} {i : IR.Instr}
    (h : Compile.Opt.instCount s (.op i) = 0) : step1 s dE p (.op i) = p := by
  unfold step1
  split <;> simp_all [Compile.Opt.instCount, Compile.Opt.instrCount, Compile.Opt.slotCount]

/-- The slot pointer `.slot s` evaluates to its instance, at offset 0. -/
theorem eval_slot {X : Cfg.Ctx} {ρ : Cfg.Temps} {s : SlotId} {q : Ptr} (h : (Expr.slot s).eval X ρ = some (.ptr q)) :
    ∃ b, X.slot s = some b ∧ q = .blk b 0 .whole := by
  simp only [Expr.eval, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, e⟩ := h
  cases e
  exact ⟨b, hb, rfl⟩

theorem load_slot_at {m m' : Mem} {c : Chunk} {al : Nat} {b b' : BlockId} {off : Nat} {v : Val}
    (h : Mem.Load m c al (.blk b 0 .whole) b' off m' v) : b' = b ∧ off = 0 := by
  cases h with
  | mk hR _ _ => cases hR; exact ⟨rfl, rfl⟩

/-- The facts after the activation's own write of `v` (encoded `bs`) to
its candidate's instance. -/
theorem write_candOK {a : Cfg.Act} {m : Mem} {c : Cand} {p : SState} {ρt ρt' : Cfg.Temps} {X : Cfg.Ctx}
    {ρ : Cfg.Temps} {i : Inst} {e : Expr c.ty} {b : BlockId} {blk : C.Block} {bs : List AByte} {v : Val}
    (hnf : c.ty.isFlt = false) (h : CandOK m a ρt c p) (hb : a.slots c.slot = some b) (hblk : m.blocks b = some blk)
    (hen : Mem.encode (Cfg.chunkOf c.ty) v = some bs) (hv : e.eval X ρ = some v)
    (hcv : certV D c X ρ i = if detE D e = true then e.eval X ρ else none)
    (hdet : ∀ v, certV D c X ρ i = some v → Determ v)
    (hρ : ρt' (pT a.fn c) = certT a.fn D c X ρ ρt i) {ρ' : Cfg.Temps} :
    CandOK ((m.commit (.blk b 0 .whole) true).update b (Mem.setBytes blk 0 bs)) { a with temps := ρ' } ρt' c
      ⟨p.live, p.live, p.live && detE D e⟩ := by
  have hblk' : (m.commit (.blk b 0 .whole) true).blocks b = some blk := by
    rw [Priv.commit_blocks]; exact hblk
  have hlive : LiveObj m b → LiveObj ((m.commit (.blk b 0 .whole) true).update b (Mem.setBytes blk 0 bs)) b :=
    fun ho => update_live hblk' _ _ (liveObj_keep (Keep.commit _ _ _) ho)
  refine ⟨fun hl => ?_, fun hd => ?_⟩
  · obtain ⟨b₁, hb₁, ho⟩ := h.live hl
    rw [hb] at hb₁; cases hb₁
    exact ⟨b, hb, hlive ho⟩
  · simp only [Bool.and_eq_true] at hd
    obtain ⟨hl, hde⟩ := hd
    obtain ⟨b₁, hb₁, ho⟩ := h.live hl
    rw [hb] at hb₁; cases hb₁
    have hc : certV D c X ρ i = some v := by simp only [hcv, hde, ite_true, hv]
    have hD := hdet v hc
    refine ⟨b, v, hb, hlive ho, ⟨hD, Mem.setBytes blk 0 bs, bs, by simp [Mem.update], hen, ?_⟩, ?_⟩
    · rw [← encode_length hnf hD hen]; exact getBytes_setBytes
    · show ρt' (pT a.fn c) = _
      rw [hρ]; simp only [certT, hc]

/-- **The transfer of one instruction is sound** for a candidate of the
running activation: from its facts before the instruction, its facts
at the bits `step1` gives, after it, with the rewritten temporary
`certT` gives. -/
theorem candOK_op {a : Cfg.Act} {ins : IR.Instr} {m m' : Mem} {ρ' : Cfg.Temps}
    (hI : InstrStep (a.ctx gs) a.temps ins m ρ' m') {c : Cand} (hnf : c.ty.isFlt = false)
    (hocc : Compile.Opt.instCount c.slot (.op ins) = 0 ∨ ∃ al, Compile.Opt.access c.slot ins = some (c.ty, al))
    (hP : ∀ b, a.slots c.slot = some b → PrivAt gs m a c b)
    (hdet : ∀ v, certV D c (a.ctx gs) a.temps (.op ins) = some v → Determ v)
    {ρt ρt' : Cfg.Temps} (hρ : ρt' (pT a.fn c) = certT a.fn D c (a.ctx gs) a.temps ρt (.op ins))
    {p : SState} (h : CandOK m a ρt c p) :
    CandOK m' { a with temps := ρ' } ρt' c (step1 c.slot (detE D) p (.op ins)) := by
  rcases hocc with h0 | ⟨al, hacc⟩
  · rw [step1_count h0]
    refine h.keep rfl rfl ?_ fun b hb => instr_keep hI (hP b hb).temps (hP b hb).ctx ?_
    · rw [hρ]; simp [certT, certV_none_of_count h0]
    · intro s hs bb hbb e
      subst e
      exact not_mem_of_count h0 ((hP _ hb).uniq s hbb ▸ hs)
  · rcases (Proof.Opt.access_spec hacc).2 with ⟨x, k, rfl, hk⟩ | ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩
    · -- The activation's own load.
      have hc : certV D c (a.ctx gs) a.temps (.op (.load x (.slot c.slot) al k)) = none := rfl
      have hst : step1 c.slot (detE D) p (.op (.load x (.slot c.slot) al k)) = p := rfl
      rw [hst]
      cases hI with
      | load hp hL _ =>
        obtain ⟨b, hb, rfl⟩ := eval_slot hp
        have hb' : a.slots c.slot = some b := hb
        refine ⟨fun hl => ?_, fun hd => ?_⟩
        · obtain ⟨b₁, hb₁, ho⟩ := h.live hl
          exact ⟨b₁, hb₁, loadAt_live hL ho⟩
        · obtain ⟨b₁, v₀, hb₁, ho, ⟨hdv, blk, bs, hblk, he, hg⟩, hr⟩ := h.det hd
          rw [hb'] at hb₁; cases hb₁
          have hq : ∀ b₁ b₂ i s, (Ptr.blk b 0 .whole) ≠ .amb b₁ b₂ i s := fun _ _ _ _ e => by cases e
          have hm : m' = m := by
            rcases hk with rfl | rfl
            · obtain ⟨rfl, rfl⟩ := load_slot_at hL
              exact (Proof.Opt.load_roundTrip hnf hdv he hq hblk hg hL).1
            · obtain ⟨m₀, v₁, hl₀⟩ := Mem.LoadV.toLoad hL
              obtain ⟨rfl, rfl⟩ := load_slot_at hl₀
              exact (Proof.Opt.loadV_roundTrip hnf hdv he hq hblk hg hL).1
          subst hm
          refine ⟨b, v₀, hb', ho, ⟨hdv, blk, bs, hblk, he, hg⟩, ?_⟩
          show ρt' (pT a.fn c) = _
          rw [hρ]; simp only [certT, hc]; exact hr
    · have hst : step1 c.slot (detE D) p (.op (.store (.slot c.slot) e al)) = ⟨p.live, p.live, p.live && detE D e⟩ := by
        simp [step1]
      have hcv : certV D c (a.ctx gs) a.temps (.op (.store (.slot c.slot) e al)) =
          if detE D e = true then e.eval (a.ctx gs) a.temps else none := by simp [certV]
      rw [hst]
      cases hI with
      | store hp hv hS _ =>
        obtain ⟨b, hb, rfl⟩ := eval_slot hp
        obtain ⟨blk, bs, hblk, hen, rfl⟩ := write_slot (.inl ⟨_, _, _, hS⟩)
        exact write_candOK hnf h hb hblk hen hv hcv hdet hρ
    · have hst : step1 c.slot (detE D) p (.op (.init (.slot c.slot) e al)) = ⟨p.live, p.live, p.live && detE D e⟩ := by
        simp [step1]
      have hcv : certV D c (a.ctx gs) a.temps (.op (.init (.slot c.slot) e al)) =
          if detE D e = true then e.eval (a.ctx gs) a.temps else none := by simp [certV]
      rw [hst]
      cases hI with
      | init hp hv hS _ _ =>
        obtain ⟨b, hb, rfl⟩ := eval_slot hp
        obtain ⟨blk, bs, hblk, hen, rfl⟩ := write_slot (.inr ⟨_, _, _, hS⟩)
        exact write_candOK hnf h hb hblk hen hv hcv hdet hρ

/-! ### The other instructions -/

theorem allocSlots_other {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs)
    {s : SlotId} (hs : s ∉ ss) : σ' s = σ s := by
  induction h with
  | nil => rfl
  | @cons σ m s₀ ss d σ' m' bs _ _ _ ih =>
    rw [ih (fun h => hs (List.mem_cons_of_mem _ h))]
    have hne : s ≠ s₀ := fun e => hs (e ▸ List.mem_cons_self)
    simp [setSlot, hne]

theorem alloc_live (m : Mem) (n al : Nat) (ty : DeclTy) (w : Bool) (o : Owner) (rl : Bool) :
    LiveObj (m.alloc n al ty (.object w) o rl).1 (m.alloc n al ty (.object w) o rl).2 :=
  ⟨{ size := n, align := al, contents := fun _ => .undef, alive := true, addr := none,
      exposed := false, born := m.clock, died := none, kind := .object w, owner := o,
      ty := ty, eff := fun _ => none, regLike := rl }, by simp [Mem.alloc, Mem.update], rfl, rfl⟩

theorem allocSlots_new {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs)
    {s : SlotId} (hs : s ∈ ss) : ∃ b, σ' s = some b ∧ LiveObj m' b := by
  induction h with
  | nil => cases hs
  | @cons σ m s₀ ss d σ' m' bs _ _ hrest ih =>
    by_cases hm : s ∈ ss
    · exact ih hm
    · have e : s = s₀ := by
        rcases List.mem_cons.mp hs with e | e
        · exact e
        · exact absurd e hm
      subst e
      refine ⟨_, (allocSlots_other hrest hm).trans (by simp [setSlot]), liveObj_keep
        (Keep.allocSlots hrest (Nat.lt_succ_self _)) ?_⟩
      exact alloc_live m _ _ _ _ _ _

theorem step1_alloc (s : SlotId) (dE : ∀ {t : Sty}, Expr t → Bool) (p : SState) (ss : List SlotId) :
    step1 s dE p (.alloc ss) = if s ∈ ss then ⟨true, false, false⟩ else p := rfl

theorem step1_free (s : SlotId) (dE : ∀ {t : Sty}, Expr t → Bool) (p : SState) (ss : List SlotId) :
    step1 s dE p (.free ss) = if s ∈ ss then .zero else p := rfl

/-- **An `alloc` is sound**: a new instance of each named candidate, live;
the others kept. -/
theorem candOK_alloc {a : Cfg.Act} {ss : List SlotId} {m m' : Mem} {σ : SlotId → Option BlockId} {bs : List BlockId}
    (hA : Cfg.AllocSlots a.fn a.unit a.slots m ss σ m' bs) {c : Cand}
    (hb : ∀ b, a.slots c.slot = some b → b < m.next) {ρt ρt' : Cfg.Temps}
    (hρ : ρt' (pT a.fn c) = ρt (pT a.fn c)) {p : SState} (h : CandOK m a ρt c p) {live : List BlockId} :
    CandOK m' { a with slots := σ, live := live } ρt' c (step1 c.slot (detE D) p (.alloc ss)) := by
  rw [step1_alloc]
  split
  · next hm =>
    obtain ⟨b, hσ, ho⟩ := allocSlots_new hA hm
    exact ⟨fun _ => ⟨b, hσ, ho⟩, fun h => by cases h⟩
  · next hm => exact h.keep rfl (allocSlots_other hA hm) hρ fun b hb' => Keep.allocSlots hA (hb b hb')

theorem mem_instances {a : Cfg.Act} {ss : List SlotId} {b : BlockId} (h : b ∈ a.instances ss) :
    ∃ s ∈ ss, a.slots s = some b ∧ b ∈ a.live := by
  simp only [Act.instances, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at h
  obtain ⟨⟨s, hs, hb⟩, hl⟩ := h
  exact ⟨s, hs, hb, hl⟩

/-- **A `free` is sound**: the named candidates' facts gone, the others'
instances kept (the instances `free` frees are of the named slots). -/
theorem candOK_free {a : Cfg.Act} {ss : List SlotId} {m : Mem} {c : Cand}
    (huniq : ∀ b, a.slots c.slot = some b → ∀ s, a.slots s = some b → s = c.slot) {ρt ρt' : Cfg.Temps}
    (hρ : ρt' (pT a.fn c) = ρt (pT a.fn c)) {p : SState} (h : CandOK m a ρt c p) {live : List BlockId} :
    CandOK (m.freeAll (a.instances ss)) { a with live := live } ρt' c (step1 c.slot (detE D) p (.free ss)) := by
  rw [step1_free]
  split
  · exact CandOK.zero _ _ _ _
  · next hm =>
    refine h.keep rfl rfl hρ fun b hb => Keep.freeAll fun hi => ?_
    obtain ⟨s, hs, hsb, -⟩ := mem_instances hi
    exact hm (huniq b hb s hsb ▸ hs)

/-- **A dynamic allocation or `alloca` is sound**: no candidate is
named, their instances kept. -/
theorem candOK_allocNew {a a' : Cfg.Act} {m : Mem} {c : Cand} {n : Nat} {al : Nat} {ty : DeclTy}
    {k : BlockKind} {rl : Bool} (hf : a'.fn = a.fn) (hs : a'.slots c.slot = a.slots c.slot)
    (hb : ∀ b, a.slots c.slot = some b → b < m.next) {ρt ρt' : Cfg.Temps}
    (hρ : ρt' (pT a.fn c) = ρt (pT a.fn c)) {p : SState} (h : CandOK m a ρt c p) :
    CandOK (m.alloc n al ty k .unit rl).1 a' ρt' c p :=
  h.keep hf hs hρ fun b hb' => Keep.alloc (hb b hb') _ _ _ _ _ _

/-- **A volatile access is sound**: it names no candidate. -/
theorem candOK_vol {a : Cfg.Act} {ins : IR.Instr} {m m' : Mem} {ev : Event} {ρ' : Cfg.Temps}
    (hI : VolInstrStep (a.ctx gs) a.temps ins m ev ρ' m') {c : Cand}
    (h0 : Compile.Opt.instCount c.slot (.op ins) = 0)
    (hP : ∀ b, a.slots c.slot = some b → PrivAt gs m a c b) {ρt ρt' : Cfg.Temps}
    (hρ : ρt' (pT a.fn c) = ρt (pT a.fn c)) {p : SState} (h : CandOK m a ρt c p) :
    CandOK m' { a with temps := ρ' } ρt' c (step1 c.slot (detE D) p (.op ins)) := by
  rw [step1_count h0]
  refine h.keep rfl rfl hρ fun b hb => vinstr_keep hI (hP b hb).temps (hP b hb).ctx ?_
  intro s hs bb hbb e
  subst e
  exact not_mem_of_count h0 ((hP _ hb).uniq s hbb ▸ hs)

theorem candOK_atomVol {a : Cfg.Act} {ins : IR.Instr} {m m' : Mem} {ev : Event} {ρ' : Cfg.Temps}
    (hI : AtomVolInstrStep (a.ctx gs) a.temps ins m ev ρ' m') {c : Cand}
    (h0 : Compile.Opt.instCount c.slot (.op ins) = 0)
    (hP : ∀ b, a.slots c.slot = some b → PrivAt gs m a c b) {ρt ρt' : Cfg.Temps}
    (hρ : ρt' (pT a.fn c) = ρt (pT a.fn c)) {p : SState} (h : CandOK m a ρt c p) :
    CandOK m' { a with temps := ρ' } ρt' c (step1 c.slot (detE D) p (.op ins)) := by
  rw [step1_count h0]
  refine h.keep rfl rfl hρ fun b hb => avinstr_keep hI (hP b hb).temps (hP b hb).ctx ?_
  intro s hs bb hbb e
  subst e
  exact not_mem_of_count h0 ((hP _ hb).uniq s hbb ▸ hs)

end

end VerifiedCC.Proof.Opt.Promote
