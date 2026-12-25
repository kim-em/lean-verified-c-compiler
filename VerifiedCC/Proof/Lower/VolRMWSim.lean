/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Combined
import VerifiedCC.Proof.Lower.VolSim
import VerifiedCC.Proof.Lower.VolAccess

/-!
# The volatile read-modify-writes of the lowered code, against C's

Volatile part (c), c-2a-iii-3-b-1: a volatile compound assignment or
`++`/`--` of an integer object, of the forms `CompTy` and `IncTy` admit
(a compound assignment's computation type an integer one, no `_Bool`;
`LowRAt.vcompound`, `LowRAt.vincDec`), is lowered, after its operands, to
a `vload`, three `set`s and a `vstore`; C makes it in one
step, `C.VolRMW`, with the read's event and the write's (`Step.volRMW`,
which leaves them pending, docs/C-SEMANTICS.md, *Multi-event steps*).
Given a successful lowered read, the redex-level outcome is fixed: the
C redex either has a `C.VolRMW` step, with the read's event first and
the write's second, which the rest of the lowered code then makes, or
the redex-local premises of `Step.volRMWUB` hold (`VolRMWUBAt`), with the
lowered read's event, or with none where the fixed memory admits no C
read (`VolRMWRead`; one cause, a value with no ABI representation). The surrounding expression's rules (`Step.volRMWReadConflictUB`,
the `asm` conflicts, `Plug` and its no-conflict premises) are the
callers' (iii-3-b-2). A compound assignment's right operand may be any
value (`vcompRedex`): only an integer completes `C.VolRMW`; with any
other, C is undefined, after the read's event where a C read can be
made. These are the instruction-level facts, which use no typing beyond
the integer types' (`CompTy`, `IncTy`):

* `vcompound_read`, `vincDec_read`: the lowered read, and C's redex;
* `VCompStage`, `vcompStage_step`, `vcompStage_set`, `vcompStage_last`,
  `vcompStage_read_val`: the `set`s after the read, as `CompStage` has
  them for the ordinary forms;
* `vstore_known`: given C's write (`Mem.Store`) to a block whose address
  the read revealed, the lowered write has a step, and every one has
  exactly C's write's event and memory.

Where C is undefined, the choices the lowered read made are fixed in
advance (`loadV_placed`, `C.RevealPick`), as for a volatile load
(`vload_sim`). That fixes the load's result, not the address the event's
reveal gives the block: a C read from the fixed memory, where there is
one, has the lowered load's result, and the lowered reveal is one it may
make, so it can make the lowered event (`VolRMWReadEvs`). Where a C
read-modify-write reveals the block at another address and its write
succeeds, the same write (block, offset, chunk and value) succeeds in the
memory with the lowered reveal (`store_reveal_swap`): the write's
alignment is the read's, which holds at every placement before the read
(`loadV_placement_back`).

The pointer forms (`LowRAt.vptrCompound`, `LowRAt.vptrIncDec`) are not
here: iii-3 leaves them outside the progress invariant (`NodeInSlice`'s
non-volatile lvalue), as `Typed` keeps refusing a volatile pointer
lvalue's `++`, `--` and compound assignment and `Slice.volObjTy` admits
no pointer object; covering them is a completeness follow-up.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

/-- C's volatile read-modify-write `r` is undefined from `m`
(`C.Step.volRMWUB`'s premises but the context), after the events `evs`:
a volatile read-modify-write (`VolRMWRedex`) with no step once some
choices are fixed (`RevealPick`), whose read, there, makes `evs`
(`VolRMWReadEvs`): one event where some C read can be made in the fixed
memory, none where no C read can (`VolRMWRead`; one cause, a value with
no ABI representation). -/
def VolRMWUBAt (L : C.Linked) (a : C.Act) (r : C.RExpr) (m : C.Mem) (evs : List C.Event) : Prop :=
  C.VolRMWRedex L.target (L.enums a.unit) r ∧ ∃ m₁, C.RevealPick L.target (L.enums a.unit) r m m₁ ∧
    C.VolRMWReadEvs L.target (L.enums a.unit) r m₁ evs ∧
    ¬ ∃ evs' r' m', C.VolRMW L.target (L.enums a.unit) (L.prog a.unit) r m₁ evs' r' m'

/-! ### The block's address and the write's alignment -/

/-- A reveal leaves the block live, at the address revealed. -/
theorem reveal_block {m m' : C.Mem} {b : C.BlockId} {a : Nat} (h : m.Reveal b m' a) :
    ∃ blk, m'.blocks b = some blk ∧ blk.alive ∧ blk.addr = some a := by
  cases h with
  | known hb hal ha => exact ⟨_, hb, hal, ha⟩
  | fresh hb hal _ _ => exact ⟨_, update_self _ _ _, hal, rfl⟩

/-- A resolution's alignment at each placement. -/
theorem resolve_aligned {m : C.Mem} {q : C.Ptr} {n al : Nat} {b : C.BlockId} {off : Nat} (h : m.Resolve q n al b off)
    {pl : C.BlockId → Nat} (hp : m.Placement pl) : (pl b + off) % al = 0 := by
  cases h with
  | blk _ _ _ _ ha => exact ha pl hp
  | amb _ _ _ _ ha => exact ha pl hp

/-- **A write after a reveal at another address**: a write that succeeds
with the block revealed at `a'` succeeds, to the same block and offset
with the same chunk and value, in the memory with the block revealed at
`a` instead, where the write's location is aligned at every placement of
the memory before the reveals. -/
theorem store_reveal_swap {m₁ m₂ m₄ m₆ : C.Mem} {b : C.BlockId} {a a' : Nat} {c : C.Chunk} {al : Nat} {p : C.Ptr}
    {v : C.Val} {off : Nat} (hr : m₁.Reveal b m₂ a) (hr' : m₁.Reveal b m₄ a')
    (hpl : ∀ pl, m₁.Placement pl → (pl b + off) % al = 0) (hst : m₄.Store c al p v b off m₆) :
    ∃ m₆', m₂.Store c al p v b off m₆' := by
  cases hr with
  | known hb _ ha =>
    cases hr' with
    | known => exact ⟨_, hst⟩
    | fresh hb' _ hn => rw [hb] at hb'; cases hb'; rw [ha] at hn; cases hn
  | @fresh B _ hb hal hn hv =>
    cases hr' with
    | known hb' _ ha' => rw [hb] at hb'; cases hb'; rw [hn] at ha'; cases ha'
    | fresh hb' _ _ hv' =>
      rw [hb] at hb'; cases hb'
      obtain ⟨pl₀, hp₀, hpl₀⟩ := hv.2.2.2.2
      have hal₀ : (a + off) % al = 0 := hpl₀ ▸ hpl pl₀ hp₀
      have hA : ∀ s, (m₁.update b { B with addr := some a }).Aligned (.blk b off s) al := fun s pl hp => by
        have e : pl b = a := (hp.1.1 b _ (update_self _ _ _)).2.2.2 a rfl
        show (pl b + off) % al = 0
        rw [e]; exact hal₀
      have hres' : ∀ {q n}, (m₁.update b { B with addr := some a' }).Resolve q n al b off →
          (m₁.update b { B with addr := some a }).Resolve q n al b off := by
        intro q n h
        cases h with
        | blk hx h1 h2 h3 _ => rw [update_self] at hx; cases hx; exact .blk (update_self _ _ _) h1 h2 h3 (hA _)
        | amb hx h1 h2 h3 _ => rw [update_self] at hx; cases hx; exact .amb (update_self _ _ _) h1 h2 h3 (hA _)
      cases hst with
      | @mk blk bs hres hblk hwr he =>
        rw [update_self] at hblk; cases hblk
        rw [norm_setAddr hb] at hres
        refine ⟨_, .mk (blk := { B with addr := some a }) ?_ (update_self _ _ _) hwr he⟩
        rw [norm_setAddr hb]
        exact hres' hres

/-! ### The lowered write -/

section
variable {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' m₁ : C.Mem} {ev : C.Event}

/-- **The lowered volatile write to a block whose address is revealed**:
of an integer, given C's write there (`Mem.Store`), it has a step, and
each of its steps leaves the
temporaries, makes the write's event at the revealed address and ends in
the memory of the write (`Mem.Reveal.known`: the block is placed). -/
theorem vstore_known {w : Bits} {s : Bool} {pa : Expr .ptr} {e : Expr (.int w s)} {al : Nat} {q : C.Ptr} {z : Int}
    {b : C.BlockId} {off base : Nat} {blk : C.Block}
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some (.int z))
    (hst : m.Store (Cfg.chunkOf (.int w s)) al q (.int z) b off m₁)
    (hb : m.blocks b = some blk) (hal : blk.alive) (ha : blk.addr = some base) :
    (∃ ev ρ' m', VolInstrStep G ρ (.vstore pa e al) m ev ρ' m') ∧
      ∀ ev ρ' m', VolInstrStep G ρ (.vstore pa e al) m ev ρ' m' →
        ρ' = ρ ∧ ev = .vol true (base + off) (.mk (Sty.int w s).width (BitVec.ofInt w.n z)) ∧ m' = m₁ := by
  have hk : ∀ {m₂ : C.Mem}, m.Store (Cfg.chunkOf (.int w s)) al q (.int z) b off m₂ →
      ∃ B, m₂.blocks b = some B ∧ B.alive ∧ B.addr = some base := by
    intro m₂ h
    cases h with
    | mk _ hb' _ _ =>
      rw [hb] at hb'; cases hb'
      exact ⟨_, update_self _ _ _, hal, ha⟩
  obtain ⟨B, hB, hBa, hBd⟩ := hk hst
  refine ⟨⟨_, _, _, .store hp he hst (.known hB hBa hBd) .int⟩, fun ev ρ' m' h => ?_⟩
  cases h with
  | @store _ _ _ _ _ q' v' b' off' m₁' base' m₂ _ bits hp' he' hst' hr hvv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    obtain ⟨rfl, rfl, rfl⟩ := store_det hst hst'
    cases hr with
    | known hb' _ ha' =>
      rw [hB] at hb'; cases hb'; rw [hBd] at ha'; cases ha'
      cases hvv with
      | int => exact ⟨rfl, rfl, rfl⟩
      | indet h => exact absurd trivial h
    | fresh hb' _ hn => rw [hB] at hb'; cases hb'; rw [hBd] at hn; cases hn

end

/-! ### The stages after the read -/

section Stages
variable (G : Cfg.Ctx) (ρ : Cfg.Temps) (n₂ : Nat) (a : Expr .ptr) (al : Nat) {wl wc : Bits} {sl sc : Bool}
  (er : Expr (.int wc sc)) (x : C.Val)

/-- The lowered instructions of a volatile compound assignment or
`++`/`--` of an integer object, of the forms `CompTy` and `IncTy` admit,
after its read (`LowRAt.vcompound`, `LowRAt.vincDec`): the three `set`s
of `compSets`, then the `vstore`. -/
def vcompSets : List St :=
  [.instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
    .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
    .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
    .instr (.vstore a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)]

/-- **The stages of a volatile read-modify-write** between the lowered
read (of `x`, from `ρ`) and the lowered write, as `CompStage`. -/
inductive VCompStage : List St → Cfg.Temps → Prop
  | s₁ : VCompStage (vcompSets n₂ a al (wl := wl) (sl := sl) er) (compT₁ ρ n₂ x wl sl)
  | s₂ {xi} : x = .int xi →
      VCompStage (vcompSets n₂ a al (wl := wl) (sl := sl) er).tail
        ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi)))
  | s₃ {xi z} : x = .int xi →
      er.eval G ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))) = some (.int z) →
      VCompStage (vcompSets n₂ a al (wl := wl) (sl := sl) er).tail.tail
        (((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))).set
          ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int z))
  | s₄ {xi z} : x = .int xi →
      er.eval G ((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))) = some (.int z) →
      VCompStage (vcompSets n₂ a al (wl := wl) (sl := sl) er).tail.tail.tail
        ((((compT₁ ρ n₂ x wl sl).set ⟨.int wc sc, ⟨n₂ + 1⟩⟩ (.int (convTo wc sc xi))).set
          ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int z)).set ⟨.int wl sl, ⟨n₂ + 3⟩⟩ (.int (convTo wl sl z)))

end Stages

section StageLemmas
variable {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₂ : Nat} {a : Expr .ptr} {al : Nat} {wl wc : Bits} {sl sc : Bool}
  {er : Expr (.int wc sc)} {x : C.Val} {vr : AExpr} {y : Int} {m₁ : C.Mem}

/-- The temporaries below the read's keep their values in the stages,
so any expression that reads only them (`ReadsBelow n₂`: the address,
the right operand) keeps its value. -/
theorem vcompStage_agree {ρ' : Cfg.Temps} {cs : List St}
    (h : VCompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') : AgreeBelow n₂ ρ ρ' := by
  have h₀ : AgreeBelow n₂ ρ (compT₁ ρ n₂ x wl sl) := agree_set (Nat.le_refl _) _
  cases h with
  | s₁ => exact h₀
  | s₂ => exact h₀.trans (agree_set (by omega) _)
  | s₃ => exact (h₀.trans (agree_set (by omega) _)).trans (agree_set (by omega) _)
  | s₄ => exact ((h₀.trans (agree_set (by omega) _)).trans (agree_set (by omega) _)).trans (agree_set (by omega) _)

/-- **A `set` of the stages continues them**, in the same memory. -/
theorem vcompStage_step {op : ArithOp} {ρ' ρ'' : Cfg.Temps} {cs cs' : List St} {i : Instr} {m'' : C.Mem}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y))
    (h : VCompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') (hc : cs = .instr i :: cs') (hne : cs' ≠ [])
    (hs : InstrStep G ρ' i m₁ ρ'' m'') : m'' = m₁ ∧ VCompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs' ρ'' := by
  cases h with
  | s₁ =>
    simp only [vcompSets, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he =>
      refine ⟨rfl, ?_⟩
      simp only [Expr.eval, compT₁, Cfg.Temps.set] at he
      cases x with
      | int xi => simp [IR.asInt] at he; subst he; exact .s₂ rfl
      | _ => simp [IR.asInt] at he
  | s₂ hx =>
    simp only [vcompSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he =>
      refine ⟨rfl, ?_⟩
      have he' := he
      rw [compEr_eval har hvr hy] at he'
      cases hz : C.intArith op sc wc.n _ y with
      | none => rw [hz] at he'; cases he'
      | some z =>
        rw [hz] at he'; cases he'
        exact .s₃ hx he
  | s₃ hx hz =>
    simp only [vcompSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he =>
      refine ⟨rfl, ?_⟩
      simp [Expr.eval, Cfg.Temps.set, IR.asInt] at he
      subst he
      exact .s₄ hx hz
  | s₄ =>
    simp only [vcompSets, List.tail, List.cons.injEq] at hc
    exact absurd hc.2.symm hne

/-- **Each `set` of the stages has a step** where the read gave an
integer whose arithmetic is defined. -/
theorem vcompStage_set {op : ArithOp} {ρ' : Cfg.Temps} {cs cs' : List St} {i : Instr} {xi z : Int}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y)) (hx : x = .int xi) (hi : C.intArith op sc wc.n (convTo wc sc xi) y = some z)
    (h : VCompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') (hc : cs = .instr i :: cs') (hne : cs' ≠ []) :
    ∃ ρ'', InstrStep G ρ' i m₁ ρ'' m₁ := by
  subst hx
  cases h with
  | s₁ =>
    simp only [vcompSets, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, .set (v := .int (convTo wc sc xi)) (by simp [Expr.eval, compT₁, Cfg.Temps.set, IR.asInt])⟩
  | s₂ hx' =>
    cases hx'
    simp only [vcompSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, .set (v := .int z) (by rw [compEr_eval har hvr hy, hi]; rfl)⟩
  | @s₃ xi' z' _ _ =>
    simp only [vcompSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, .set (v := .int (convTo wl sl z')) (by simp [Expr.eval, Cfg.Temps.set, IR.asInt])⟩
  | s₄ =>
    simp only [vcompSets, List.tail, List.cons.injEq] at hc
    exact absurd hc.2.symm hne

/-- At the last stage, the operands of the pending `vstore`: its address
and the value it writes. Its step needs C's write (`vstore_known`). -/
theorem vcompStage_last {op : ArithOp} {ρ' : Cfg.Temps} {cs : List St} {i : Instr} {xi z : Int}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) (hvr : ReadsBelow n₂ vr.2)
    (hy : vr.2.eval G ρ = some (.int y)) (hx : x = .int xi) (hi : C.intArith op sc wc.n (convTo wc sc xi) y = some z)
    {p : C.Ptr} (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₂ a)
    (h : VCompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') (hc : cs = [.instr i]) :
    i = .vstore a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al ∧ a.eval G ρ' = some (.ptr p) ∧
      (Expr.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))).eval G ρ' = some (.int (convTo wl sl z)) := by
  have hag := vcompStage_agree h
  cases h with
  | s₁ | s₂ | s₃ => simp [vcompSets] at hc
  | @s₄ xi' z' hx' hz =>
    simp only [vcompSets, List.tail, List.cons.injEq, and_true] at hc
    cases hc
    rw [hx] at hx'; cases hx'
    rw [compEr_eval har hvr hy, hi] at hz; cases hz
    exact ⟨rfl, by rw [← eval_agree hag _ hra]; exact ha, by simp [Expr.eval, Cfg.Temps.set]⟩

end StageLemmas


/-- The lowered code of a volatile compound assignment after its
operands' (`LowRAt.vcompound`): the read, then the stages. -/
theorem vcompound_code (n₂ : Nat) (a : Expr .ptr) (al : Nat) {wl wc : Bits} {sl sc : Bool} (er : Expr (.int wc sc))
    (k : LoadKind) :
    [.instr (.vload (⟨n₂⟩ : Temp (.int wl sl)) a al k),
      .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
      .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
      .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
      .instr (.vstore a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)] =
      .instr (.vload (⟨n₂⟩ : Temp (.int wl sl)) a al k) :: vcompSets n₂ a al (wl := wl) (sl := sl) er := rfl

/-- The lowered code of a volatile `++`/`--` after its designator's
(`LowRAt.vincDec`): the read, then the stages, with the arithmetic `± 1`
(`incEr`). -/
theorem vincDec_code (n₁ : Nat) (a : Expr .ptr) (al : Nat) {wl wc : Bits} {sl sc : Bool} (inc : Bool) (k : LoadKind) :
    [.instr (.vload (⟨n₁⟩ : Temp (.int wl sl)) a al k),
      .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
      .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
        (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
      .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
      .instr (.vstore a (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)] =
      .instr (.vload (⟨n₁⟩ : Temp (.int wl sl)) a al k) :: vcompSets n₁ a al (wl := wl) (sl := sl) (incEr inc n₁ wc sc) := rfl

/-- At the last stage, the read's value is still in its temporary (the
value of a postfix `++`/`--`). -/
theorem vcompStage_read_val {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {n₂ : Nat} {a : Expr .ptr} {al : Nat} {wl wc : Bits}
    {sl sc : Bool} {er : Expr (.int wc sc)} {x : C.Val} {cs : List St} {i : Instr}
    (h : VCompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') (hc : cs = [.instr i]) :
    (Expr.temp (⟨n₂⟩ : Temp (.int wl sl))).eval G ρ' = some x := by
  cases h with
  | s₁ | s₂ | s₃ => simp [vcompSets] at hc
  | s₄ =>
    simp only [compT₁]
    rw [eval_temp_set_ne (by omega), eval_temp_set_ne (by omega), eval_temp_set_ne (by omega), eval_temp_set]

/-! ### The lowered read and C's step -/

section Read
variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {n₂ : Nat} {pa : Expr .ptr} {al : Nat}
  {wl wc : Bits} {sl sc : Bool} {fl : Bool} {m m' : C.Mem} {ev : C.Event} {p : C.Ptr}
  {l : Ast.Expr} {k : ArithKind} {ct ty : QualType} {fe : Bool} {kl kc : IntKind}

/-- The read's access, at the lowered type's chunk. -/
abbrev rdT (m : C.Mem) (b : C.BlockId) (off : Nat) (l : Ast.Expr) (c : C.Chunk) : C.Touch :=
  ⟨false, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩

/-- The write's access. -/
abbrev wrT (m : C.Mem) (b : C.BlockId) (off : Nat) (l : Ast.Expr) (c : C.Chunk) : C.Touch :=
  ⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩

/-- The lowered read of a volatile integer object, unfolded: C's load
(`LoadV`) and the reveal of its block, the memory after the reveal the
lowered memory after the read; then either the value read is an integer
and the lowered event is exactly its, or it has no event value
(`¬VolDef`), the lowered event's bits then arbitrary (`VolVal.indet`). -/
theorem vread_inv (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf (.int wl sl), al))
    (ha : pa.eval G ρ = some (.ptr p))
    (h : VolInstrStep G ρ (.vload (⟨n₂⟩ : Temp (.int wl sl)) pa al (readKind L.target (L.enums A.unit) l.ty)) m ev ρ' m') :
    ∃ b off m₁ x base, ρ' = compT₁ ρ n₂ x wl sl ∧ m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x ∧
      m₁.Reveal b m' base ∧
      ((∃ xi, x = .int xi ∧ ev = .vol false (base + off) (.mk (Sty.int wl sl).width (BitVec.ofInt wl.n xi))) ∨
        ¬ VolDef m' (.int wl sl) x) := by
  cases h with
  | @load _ _ _ _ _ _ q b off m₁ x base m₂ _ bits _ hp hl hr hvv =>
    rw [ha] at hp; cases hp
    have hlv := loadAt_readKind hacc hl
    cases hvv with
    | int => exact ⟨b, off, m₁, _, base, rfl, hlv, hr, .inl ⟨_, rfl, rfl⟩⟩
    | indet hnd => exact ⟨b, off, m₁, x, base, rfl, hlv, hr, .inr hnd⟩

end Read


/-! ### Redex outcomes after a successful lowered read -/

section Decide
variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {n₂ : Nat} {pa : Expr .ptr} {al : Nat}
  {wl wc : Bits} {sl sc : Bool} {fl : Bool} {m m' : C.Mem} {ev : C.Event} {p : C.Ptr}
  {l : Ast.Expr} {k : ArithKind} {ct ty : QualType} {fe : Bool} {kl kc : IntKind}

/-- The redex of a volatile compound assignment, its right operand's
value any `C.Val`. Only an integer completes `C.VolRMW`; with any other,
C has no step of the read-modify-write (`Step.volRMWUB`), with the read's
event where a C read can be made, while the lowered `vload` reads without
evaluating the operand's temporary. -/
abbrev vcompRedex (o : ArithOp) (k : ArithKind) (l r : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (fe : Bool)
    (ty : QualType) (p : C.Ptr) (f₁ : C.Footprint) (yv : C.Val) (f₂ : C.Footprint) : C.RExpr :=
  .op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val yv f₂]

theorem volOk_int_readKind {T : Target} {es : Array EnumInfo} {q : QualType} {wl : Bits} {sl : Bool} {al : Nat}
    (hacc : C.accessOf T es q = some (Cfg.chunkOf (.int wl sl), al)) :
    volOk (.int wl sl) (readKind T es q) = true := by
  unfold readKind; rw [hacc]; simp only [Cfg.chunkOf]; split <;> simp_all [volOk]

/-- **The lowered read of a volatile compound assignment, against C's
redex** (`vcompRedex`, any right operand value `yv`): with the read's
result `x`, either C's redex has a `C.VolRMW` step (`yv` an integer),
its events the lowered read's and then that of a write of the value the
lowered `set`s compute, which the lowered `vstore` makes (`vstore_known`,
to the block the read revealed); or the redex-local premises of
`Step.volRMWUB` hold (`VolRMWUBAt`), with the lowered read's event, or
with none where the fixed memory admits no C read (`VolRMWRead`). The
context's conflict rules are the callers'. -/
theorem vcompound_read {o : ArithOp} {r : Ast.Expr} {tc fc : ConvKind} {yv : C.Val} {f₁ f₂ : C.Footprint}
    (hty : CompTy L.target (L.enums A.unit) k l ct tc fc wl wc sl sc kl kc)
    (hs : styOf? (L.enums A.unit) L.target l.ty.ty fl = some (.int wl sl))
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf (.int wl sl), al))
    (hv : l.ty.quals.volatile = true) (hw : C.MInv m) (hpos : ObjPos m)
    (ha : pa.eval G ρ = some (.ptr p))
    (h : VolInstrStep G ρ (.vload (⟨n₂⟩ : Temp (.int wl sl)) pa al (readKind L.target (L.enums A.unit) l.ty)) m ev ρ' m') :
    ∃ x b off base, ρ' = compT₁ ρ n₂ x wl sl ∧ (∃ blk, m'.blocks b = some blk ∧ blk.alive ∧ blk.addr = some base) ∧
      ((∃ y xi z m₆, yv = .int y ∧ x = .int xi ∧ C.intArith o sc wc.n (convTo wc sc xi) y = some z ∧
          m'.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₆ ∧
          C.VolRMW L.target (L.enums A.unit) (L.prog A.unit) (vcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m
            [ev, .vol true (base + off) (.mk (Sty.int wl sl).width (BitVec.ofInt wl.n (convTo wl sl z)))]
            (.val (.int (convTo wl sl z)) (f₁ ++ f₂ ++ [rdT m b off l (Cfg.chunkOf (.int wl sl)),
              wrT m b off l (Cfg.chunkOf (.int wl sl))])) m₆) ∨
        VolRMWUBAt L A (vcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m [ev] ∨
        VolRMWUBAt L A (vcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m []) := by
  have hk := volOk_int_readKind hacc
  obtain ⟨b, off, m₁, x, base, rfl, hl, hr, hev⟩ := vread_inv hacc ha h
  refine ⟨x, b, off, base, rfl, reveal_block hr, ?_⟩
  have hlP : C.intKindIn (L.prog A.unit).enums l.ty.ty = some kl := by rw [prog_enums₀]; exact hty.hlk
  have hcP : C.intKindIn (L.prog A.unit).enums ct.ty = some kc := by rw [hty.hct]; rfl
  have hkar := kindR_arith hty.kind
  by_cases hA : ∃ y xi z m₆, yv = .int y ∧ x = .int xi ∧ C.intArith o sc wc.n (convTo wc sc xi) y = some z ∧
      m'.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₆ ∧
      C.CompoundNoConflict f₁ (rdT m b off l (Cfg.chunkOf (.int wl sl))) f₂ ∧
      ¬ C.WriteClash (f₁ ++ f₂) (wrT m b off l (Cfg.chunkOf (.int wl sl)))
  · obtain ⟨y, xi, z, m₆, rfl, rfl, hi, hst, hnc, hwc⟩ := hA
    rcases hev with ⟨xi', hx, rfl⟩ | hnd
    · cases hx
      refine .inl ⟨y, xi, z, m₆, rfl, rfl, hi, hst, ?_⟩
      have hva₁ := volAbi_of_volVal hs hk (VolVal.int (m := m') (n := xi)) trivial
      have hva₂ := volAbi_of_volVal hs hk (VolVal.int (m := m₆) (n := convTo wl sl z)) trivial
      rw [convTo_convInt hty.sc' hty.nbc] at hi
      rw [convTo_convInt hty.sl' hty.nbl] at hst hva₂ ⊢
      exact .compound hv hacc hnc hl hr hva₁ (.int hty.htc hlP hcP) hkar hi (.int hty.hfc hcP hlP) hst hwc hva₂
    · exact absurd trivial hnd
  · obtain ⟨mP, hfix, hdet⟩ := loadV_placed hw hpos hl
    have hrp : C.RevealPick L.target (L.enums A.unit) (vcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m mP := by
      rcases hfix with hmore | ⟨m₀, xs, hmore, hpc, hsz, hres, hpick⟩
      · exact .reveal hmore
      · exact .pick hmore ⟨l.ty, p, _, al, rfl, hacc, hpc, hsz, hsz ▸ hres⟩ hpick
    have hred : C.VolRMWRedex L.target (L.enums A.unit) (vcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) :=
      ⟨hv, by rw [hacc]; rfl, by rw [hkar]; rfl, ⟨_, hty.hlk⟩, ⟨_, hty.hct⟩⟩
    have hpl : ∀ pl, m₁.Placement pl → (pl b + off) % al = 0 := fun pl hp =>
      resolve_aligned (resolve_of_loadV hl) (loadV_placement_back hl hp)
    have hno : ¬ ∃ evs' r' m'', C.VolRMW L.target (L.enums A.unit) (L.prog A.unit)
        (vcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) mP evs' r' m'' := by
      rintro ⟨evs', r', m'', hrmw⟩
      cases hrmw with
      | compound _ hacc' hnc hl' hr' hva₁ hc₁ hk' hi hc₂ hst hwc _ =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        obtain ⟨hd, _, _, hvv⟩ := volVal_of_volAbi hs hk hva₁
        cases hvv with
        | indet h => exact h hd
        | int =>
          obtain ⟨xi, hx, rfl, ha'⟩ := conv_intKind_inv hty.htc hlP hcP hc₁
          cases hx; cases ha'
          rw [hkar] at hk'; cases hk'
          obtain ⟨zi, hz, rfl, rfl⟩ := conv_intKind_inv hty.hfc hcP hlP hc₂
          cases hz
          obtain ⟨m₆, hst'⟩ := store_reveal_swap hr hr' hpl hst
          rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
            ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc hnc
          exact hA ⟨_, _, _, m₆, rfl, rfl, by rw [convTo_convInt hty.sc' hty.nbc]; exact hi,
            by rw [convTo_convInt hty.sl' hty.nbl]; exact hst', hnc, hwc⟩
    by_cases hR : ∃ ev', C.VolRMWRead L.target (L.enums A.unit) (vcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) mP ev'
    · obtain ⟨ev', hrd⟩ := hR
      cases hrd with
      | mk hrt hacc' hl' hr' hva =>
        simp only [C.rmwTarget, Option.some.injEq, Prod.mk.injEq] at hrt
        obtain ⟨rfl, rfl⟩ := hrt
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        have hd := (reveal_volDef hr _ _).2 ((reveal_volDef hr' _ _).1 (volVal_of_volAbi hs hk hva).1)
        rcases hev with ⟨xi, rfl, rfl⟩ | hnd
        · exact .inr (.inl ⟨hred, mP, hrp, .inl ⟨_, .mk rfl hacc hl' hr
            (volAbi_of_volVal hs hk (VolVal.int (m := m') (n := xi)) trivial), rfl⟩, hno⟩)
        · exact absurd hd hnd
    · exact .inr (.inr ⟨hred, mP, hrp, .inr ⟨hR, rfl⟩, hno⟩)

/-- **The lowered read of a volatile `++`/`--`, against C's redex**, as
`vcompound_read`: C's value is the new one for a prefix operator, the
read one for a postfix one. -/
theorem vincDec_read {pre inc : Bool} {fp : C.Footprint}
    (hty : IncTy L.target (L.enums A.unit) k l ct wl wc sl sc kl kc)
    (hs : styOf? (L.enums A.unit) L.target l.ty.ty fl = some (.int wl sl))
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf (.int wl sl), al))
    (hv : l.ty.quals.volatile = true) (hw : C.MInv m) (hpos : ObjPos m)
    (ha : pa.eval G ρ = some (.ptr p))
    (h : VolInstrStep G ρ (.vload (⟨n₂⟩ : Temp (.int wl sl)) pa al (readKind L.target (L.enums A.unit) l.ty)) m ev ρ' m') :
    ∃ x b off base, ρ' = compT₁ ρ n₂ x wl sl ∧ (∃ blk, m'.blocks b = some blk ∧ blk.alive ∧ blk.addr = some base) ∧
      ((∃ xi z m₆, x = .int xi ∧ C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 = some z ∧
          m'.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₆ ∧
          C.VolRMW L.target (L.enums A.unit) (L.prog A.unit) (incRedex pre inc l k ct fe ty p fp) m
            [ev, .vol true (base + off) (.mk (Sty.int wl sl).width (BitVec.ofInt wl.n (convTo wl sl z)))]
            (.val (.int (if pre then convTo wl sl z else xi)) (fp ++ [rdT m b off l (Cfg.chunkOf (.int wl sl)),
              wrT m b off l (Cfg.chunkOf (.int wl sl))])) m₆) ∨
        VolRMWUBAt L A (incRedex pre inc l k ct fe ty p fp) m [ev] ∨
        VolRMWUBAt L A (incRedex pre inc l k ct fe ty p fp) m []) := by
  have hk := volOk_int_readKind hacc
  obtain ⟨b, off, m₁, x, base, rfl, hl, hr, hev⟩ := vread_inv hacc ha h
  refine ⟨x, b, off, base, rfl, reveal_block hr, ?_⟩
  have hkar := kindR_arith hty.kind
  by_cases hA : ∃ xi z m₆, x = .int xi ∧ C.intArith (if inc then .add else .sub) sc wc.n (convTo wc sc xi) 1 = some z ∧
      m'.Store (Cfg.chunkOf (.int wl sl)) al p (.int (convTo wl sl z)) b off m₆ ∧
      ¬ C.WriteClash fp (wrT m b off l (Cfg.chunkOf (.int wl sl)))
  · obtain ⟨xi, z, m₆, rfl, hi, hst, hwc⟩ := hA
    rcases hev with ⟨xi', hx, rfl⟩ | hnd
    · cases hx
      refine .inl ⟨xi, z, m₆, rfl, hi, hst, ?_⟩
      have hva₁ := volAbi_of_volVal hs hk (VolVal.int (m := m') (n := xi)) trivial
      have hva₂ := volAbi_of_volVal hs hk (VolVal.int (m := m₆) (n := convTo wl sl z)) trivial
      rw [convTo_convInt hty.sc' hty.nbc] at hi
      rw [convTo_convInt hty.sl' hty.nbl] at hst hva₂ ⊢
      exact .incDec hv hacc hty.hlk hty.hct hkar hl hr hva₁ hi hst hwc hva₂
    · exact absurd trivial hnd
  · obtain ⟨mP, hfix, hdet⟩ := loadV_placed hw hpos hl
    have hrp : C.RevealPick L.target (L.enums A.unit) (incRedex pre inc l k ct fe ty p fp) m mP := by
      rcases hfix with hmore | ⟨m₀, xs, hmore, hpc, hsz, hres, hpick⟩
      · exact .reveal hmore
      · exact .pick hmore ⟨l.ty, p, _, al, rfl, hacc, hpc, hsz, hsz ▸ hres⟩ hpick
    have hred : C.VolRMWRedex L.target (L.enums A.unit) (incRedex pre inc l k ct fe ty p fp) :=
      ⟨hv, by rw [hacc]; rfl, by rw [hkar]; rfl, ⟨_, hty.hlk⟩, ⟨_, hty.hct⟩⟩
    have hpl : ∀ pl, m₁.Placement pl → (pl b + off) % al = 0 := fun pl hp =>
      resolve_aligned (resolve_of_loadV hl) (loadV_placement_back hl hp)
    have hno : ¬ ∃ evs' r' m'', C.VolRMW L.target (L.enums A.unit) (L.prog A.unit)
        (incRedex pre inc l k ct fe ty p fp) mP evs' r' m'' := by
      rintro ⟨evs', r', m'', hrmw⟩
      cases hrmw with
      | incDec _ hacc' hkl hkc hk' hl' hr' hva₁ hi hst hwc _ =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [hty.hlk] at hkl; cases hkl
        rw [hty.hct] at hkc; cases hkc
        rw [hkar] at hk'; cases hk'
        obtain ⟨-, _, _, hvv⟩ := volVal_of_volAbi hs hk hva₁
        cases hvv with
        | indet h => exact h trivial
        | int =>
          obtain ⟨m₆, hst'⟩ := store_reveal_swap hr hr' hpl hst
          rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
            ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
          exact hA ⟨_, _, m₆, rfl, by rw [convTo_convInt hty.sc' hty.nbc]; exact hi,
            by rw [convTo_convInt hty.sl' hty.nbl]; exact hst', hwc⟩
    by_cases hR : ∃ ev', C.VolRMWRead L.target (L.enums A.unit) (incRedex pre inc l k ct fe ty p fp) mP ev'
    · obtain ⟨ev', hrd⟩ := hR
      cases hrd with
      | mk hrt hacc' hl' hr' hva =>
        simp only [C.rmwTarget, Option.some.injEq, Prod.mk.injEq] at hrt
        obtain ⟨rfl, rfl⟩ := hrt
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        have hd := (reveal_volDef hr _ _).2 ((reveal_volDef hr' _ _).1 (volVal_of_volAbi hs hk hva).1)
        rcases hev with ⟨xi, rfl, rfl⟩ | hnd
        · exact .inr (.inl ⟨hred, mP, hrp, .inl ⟨_, .mk rfl hacc hl' hr
            (volAbi_of_volVal hs hk (VolVal.int (m := m') (n := xi)) trivial), rfl⟩, hno⟩)
        · exact absurd hd hnd
    · exact .inr (.inr ⟨hred, mP, hrp, .inr ⟨hR, rfl⟩, hno⟩)

end Decide

end VerifiedCC.Proof.Lower
