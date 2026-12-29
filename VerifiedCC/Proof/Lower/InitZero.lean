/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtMain
import VerifiedCC.Proof.Lower.ExprInit
import VerifiedCC.Proof.Progress.Step

/-!
# The zero initialisation of a subobject

The start of a zero initialisation (`ZeroSubH`): C zero-initialises the
subobject in one step (`C.Step.initZero`, every byte `.int 0`), and the
lowered code (the subobject's address, `OffR`, then one store or the
loop of stores, `ZeroL`) runs to C's memory (`ZeroRunS`).

* memory: updating a block twice is updating it once (`update_update`),
  with its own block is nothing (`update_same`); byte writes at adjacent
  offsets compose (`setBytes_append`), and writing none is nothing
  (`setBytes_nil`);
* the lowered zero (`constOf w false 0`, of `wd` bytes) is encoded as
  `wd` zero bytes (`zero_chunk_encode`);
* the number and size of the stores give C's size (`zeroSize_size`);
* runs without C (`ZeroRunS`), from every state of a code (`ZGood`, the
  fuel above `meas`): through the target's stuttering steps
  (`zgood_of_atoms`), an instruction (`zgood_instr`), a conditional
  (`zgood_ite`), a loop, the end of its body and its `exit`
  (`zgood_loop`, `zgood_skipLoop`, `zgood_exit`); the iterations of the
  zeroing loop, each storing one element (`zgood_iter`); the whole
  lowered step (`zgood_zero`);
* a run of zero initialisations of adjacent subobjects lowered as one
  loop (`LowIs.zrun`): C's step of each (`zero_cstep`), which together
  zero the run's bytes (`zrun_cstar`), then the loop (`zeroRunH`);
* `zeroH_of_obj`: `ZeroSubH` (a single zero step's start) from the fact
  that the block of the object is an object (not a function's block).
  The assembled `zeroH` (from `InvAt.objs`) and `stmtFacts_stmt_of_call`
  (`stmtFacts_stmt` with `zeroH`, from the calls' step lemmas, which
  `stmtAt_reach` supplies) are in InitString.lean.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep
variable {bf : Bool}

/-! ### Memory facts -/

theorem update_update (m : C.Mem) (b : C.BlockId) (x y : C.Block) : (m.update b x).update b y = m.update b y := by
  unfold C.Mem.update; congr 1; funext b'; by_cases h : b' = b <;> simp [h]

theorem update_same {m : C.Mem} {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) : m.update b blk = m := by
  cases m; unfold C.Mem.update; congr 1; funext b'; by_cases h : b' = b <;> simp_all

theorem setBytes_nil (blk : C.Block) (off : Nat) : C.Mem.setBytes blk off [] = blk := by
  cases blk; unfold C.Mem.setBytes; congr 1; funext j; simp only [List.length_nil, Nat.add_zero]
  rw [ite_eq_right (by omega)]

theorem setBytes_append (blk : C.Block) (off : Nat) (bs cs : List C.AByte) :
    C.Mem.setBytes (C.Mem.setBytes blk off bs) (off + bs.length) cs = C.Mem.setBytes blk off (bs ++ cs) := by
  unfold C.Mem.setBytes; congr 1; funext j
  simp only [List.length_append]
  by_cases h1 : off + bs.length ≤ j ∧ j < off + bs.length + cs.length
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    congr 2; omega
  · rw [ite_eq_right h1]
    by_cases h2 : off ≤ j ∧ j < off + bs.length
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

@[simp] theorem setBytes_alive (blk : C.Block) (off : Nat) (bs) : (C.Mem.setBytes blk off bs).alive = blk.alive := rfl
@[simp] theorem setBytes_size (blk : C.Block) (off : Nat) (bs) : (C.Mem.setBytes blk off bs).size = blk.size := rfl
@[simp] theorem setBytes_isObject (blk : C.Block) (off : Nat) (bs) :
    (C.Mem.setBytes blk off bs).isObject = blk.isObject := rfl

theorem memEq_update {mC mL : C.Mem} (h : MemEq mC mL) (b : C.BlockId) (blk : C.Block) :
    MemEq (mC.update b blk) (mL.update b blk) := by
  show (mC.update b blk).withExt mL.extCalls = mL.update b blk
  rw [update_ext, h]

/-- **The lowered zero** of `wd` bytes is stored as `wd` zero bytes. -/
theorem zero_chunk_encode {wd : Nat} {w : Bits} (hw : bitsOf (8 * wd) = some w) :
    Cfg.chunkOf (.int w false) = .int wd false ∧
      C.Mem.encode (.int wd false) (.int (constVal false (BitVec.ofInt w.n 0))) =
        some (List.replicate wd (.int 0)) := by
  unfold bitsOf at hw
  split at hw <;> cases hw <;> rename_i h
  all_goals
    first
    | (obtain rfl : wd = 1 := by omega); exact ⟨rfl, by decide⟩
    | (obtain rfl : wd = 2 := by omega); exact ⟨rfl, by decide⟩
    | (obtain rfl : wd = 4 := by omega); exact ⟨rfl, by decide⟩
    | (obtain rfl : wd = 8 := by omega); exact ⟨rfl, by decide⟩

/-- The stores of a zero initialisation cover the subobject. -/
theorem zeroSize_size {T : Target} {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {kk wd n : Nat}
    (hz : ZeroSize T cs es q kk wd) (hn : C.objSize T cs es q.ty = some n) : n = kk * wd := by
  cases hz with
  | arr he hes =>
    rename_i e
    obtain ⟨t, qs, w⟩ := e
    rw [he] at hn
    simp only [C.objSize, QualType.ty] at hn hes
    rw [CStep.objSize_scalar hes] at hn; cases hn; rfl
  | one _ hes => rw [CStep.objSize_scalar hes] at hn; cases hn; simp
  | bytes hs => rw [hs] at hn; cases hn; simp

theorem offR_le {base : Expr .ptr} {off n co a n'} (h : OffR base off n co a n') : n ≤ n' := by
  cases h <;> omega

/-! ### Runs of lowered code without C -/

section
variable {G : Cfg.Ctx} {tgt : List St × Lc.Cont} {mC : C.Mem}

theorem ZeroRunS.mono {N S K ρ mL} (h : ZeroRunS G tgt mC N S K ρ mL) :
    ∀ {N'}, N ≤ N' → ZeroRunS G tgt mC N' S K ρ mL := by
  induction h with
  | done h1 h2 h3 => intro N' hN; exact .done h1 h2 (by omega)
  | step h1 h2 h3 _ ih =>
    intro N' hN
    obtain ⟨M, rfl⟩ : ∃ M, N' = M + 1 := ⟨N' - 1, by omega⟩
    exact .step (by omega) h2 h3 fun us E log a stk h5 h6 l S' K' ρ' mL' hs =>
      ih us E log a stk h5 h6 l S' K' ρ' mL' hs (by omega)

/-- A run from every state of the code `c`, with the fuel `F` above the
state's measure. -/
def ZGood (G : Cfg.Ctx) (tgt : List St × Lc.Cont) (mC : C.Mem) (F : Nat) (c : List St × Lc.Cont)
    (ρ : Cfg.Temps) (mL : C.Mem) : Prop :=
  ∀ S K, cfg S K = c → ZeroRunS G tgt mC (F + meas S K) S K ρ mL

theorem stSize_pos (S : St) : 0 < stSize S := by
  cases S <;> simp only [stSize] <;> omega

theorem kSize_kflat : ∀ K : Lc.Cont, kSize (kflat K).2 ≤ kSize K
  | .seq s k => by simp only [kflat, kSize]; have := kSize_kflat k; omega
  | .stop | .block _ | .loop _ _ | .scope _ _ => Nat.le_refl _

/-- **The target's stuttering steps** keep a run: it is enough to have
one from the states at an atom of the code. -/
theorem zgood_of_atoms {F c ρ mL}
    (h : ∀ S K, cfg S K = c → ¬ Stutter S K → ZeroRunS G tgt mC (F + meas S K) S K ρ mL) :
    ZGood G tgt mC F c ρ mL := by
  suffices ∀ n S K, meas S K ≤ n → cfg S K = c → ZeroRunS G tgt mC (F + meas S K) S K ρ mL from
    fun S K hc => this _ S K (Nat.le_refl _) hc
  intro n
  induction n with
  | zero => intro S K hm; have := stSize_pos S; simp only [meas] at hm; omega
  | succ n ih =>
    intro S K hm hc
    by_cases hs : Stutter S K
    · have hpos := stSize_pos S
      obtain ⟨M, hM⟩ : ∃ M, F + meas S K = M + 1 := ⟨F + meas S K - 1, by simp only [meas] at *; omega⟩
      rw [hM]
      refine .step (by omega) ?_ ?_ ?_
      · intro us E log a stk _ _
        rcases hs with ⟨a', b', rfl⟩ | ⟨rfl, s, k', rfl⟩
        · exact ⟨_, _, .seq⟩
        · exact ⟨_, _, .skipSeq⟩
      · intro us E log a stk _ hρ l t ht
        obtain ⟨rfl, S', K', rfl, -, -⟩ := stutter_cfg ht hs
        exact ⟨rfl, S', K', ρ, mL, by subst hρ; rfl⟩
      · intro us E log a stk _ hρ l S' K' ρ' mL' ht
        obtain ⟨-, S'', K'', he, hc', hm'⟩ := stutter_cfg ht hs
        simp only [Lc.State.stmt.injEq] at he
        obtain ⟨h1, h2, ha, -, h5⟩ := he
        have e : ρ' = ρ := by rw [← hρ]; exact congrArg Lc.Act.temps ha
        subst h1 h2 h5 e
        exact (ih _ _ (by omega) (hc'.trans hc)).mono (by omega)
    · exact h S K hc hs

/-- A state whose only step is a silent one to `S₁` in `K₁` with the
same activation. -/
theorem zrs_det {N S K ρ mL S₁ K₁ mL₁} (hle : meas S K ≤ N + 1)
    (hex : ∀ (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame),
      a.ctx us = G → a.temps = ρ → Lc.Step us E log (.stmt S K a stk mL) none (.stmt S₁ K₁ a stk mL₁))
    (hdet : ∀ (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame) l t,
      a.ctx us = G → a.temps = ρ → Lc.Step us E log (.stmt S K a stk mL) l t →
        l = none ∧ t = .stmt S₁ K₁ a stk mL₁)
    (hn : ZeroRunS G tgt mC N S₁ K₁ ρ mL₁) : ZeroRunS G tgt mC (N + 1) S K ρ mL := by
  refine .step hle (fun us E log a stk hG hρ => ⟨_, _, hex us E log a stk hG hρ⟩) ?_ ?_
  · intro us E log a stk hG hρ l t ht
    obtain ⟨rfl, rfl⟩ := hdet us E log a stk l t hG hρ ht
    exact ⟨rfl, S₁, K₁, ρ, mL₁, by subst hρ; rfl⟩
  · intro us E log a stk hG hρ l S' K' ρ' mL' ht
    obtain ⟨-, he⟩ := hdet us E log a stk _ _ hG hρ ht
    simp only [Lc.State.stmt.injEq] at he
    obtain ⟨h1, h2, ha, -, h5⟩ := he
    have e : ρ' = ρ := by rw [← hρ]; exact congrArg Lc.Act.temps ha
    subst h1 h2 h5 e
    exact hn

theorem instr_inv {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {ins K a stk m l t}
    (ht : Lc.Step us E log (.stmt (.instr ins) K a stk m) l t)
    (hnc : Cfg.isCall ins = false) (hva : ins.isVaArg = false) (hat : ins.isAtomic = false)
    (hex : ∃ ρ' m', InstrStep (a.ctx us) a.temps ins m ρ' m') :
    l = none ∧ ∃ ρ' m', InstrStep (a.ctx us) a.temps ins m ρ' m' ∧ t = .stmt .skip K { a with temps := ρ' } stk m' := by
  cases ht with
  | instr hst => exact ⟨rfl, _, _, hst, rfl⟩
  | instrUB _ _ hno => exact absurd hex hno
  | vaArgPlacedUB hv => rw [hva] at hv; cases hv
  | call hc => cases hc <;> simp [Cfg.isCall] at hnc
  | callUB hc => rw [hnc] at hc; cases hc
  | vol hv => obtain ⟨_, _, hs⟩ := hex; have h' := hv.isVol; rw [hs.isVol] at h'; cases h'
  | volUB hv => obtain ⟨_, _, hs⟩ := hex; rw [hs.isVol] at hv; cases hv
  | atomVol hv => rw [hv.isAtomic] at hat; cases hat

/-- **An instruction** other than a call, a `va_arg` and an atomic
operation (so no `AtomVolInstrStep`), which has a step by `InstrStep`
(so not a volatile access). -/
theorem zgood_instr {F ins L B ρ mL} (hnc : Cfg.isCall ins = false) (hex : ∃ ρ' mL', InstrStep G ρ ins mL ρ' mL')
    (hall : ∀ ρ' mL', InstrStep G ρ ins mL ρ' mL' → ZGood G tgt mC F (L, B) ρ' mL') (hva : ins.isVaArg = false := by rfl)
    (hat : ins.isAtomic = false := by rfl) :
    ZGood G tgt mC F (.instr ins :: L, B) ρ mL := by
  refine zgood_of_atoms fun S K hc hn => ?_
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  rw [show F + meas (.instr ins) K = (F + 1 + kSize K) + 1 by simp only [meas, stSize]; omega]
  refine .step (by simp only [meas, stSize]; omega) ?_ ?_ ?_
  · intro us E log a stk hG hρ
    obtain ⟨ρ', mL', hst⟩ := hex
    exact ⟨_, _, .instr (by rw [hG, hρ]; exact hst)⟩
  · intro us E log a stk hG hρ l t ht
    obtain ⟨rfl, ρ', mL', -, rfl⟩ := instr_inv ht hnc hva hat (by rw [hG, hρ]; exact hex)
    exact ⟨rfl, _, _, _, _, rfl⟩
  · intro us E log a stk hG hρ l S' K' ρ' mL' ht
    obtain ⟨-, ρ'', mL'', hst, he⟩ := instr_inv ht hnc hva hat (by rw [hG, hρ]; exact hex)
    simp only [Lc.State.stmt.injEq] at he
    obtain ⟨h1, h2, ha, -, h5⟩ := he
    have e : ρ' = ρ'' := congrArg Lc.Act.temps ha
    subst h1 h2 h5 e
    rw [hG, hρ] at hst
    exact (hall _ _ hst _ _ (by rw [cfg_skip, hK])).mono (by simp only [meas, stSize]; omega)

theorem ite_inv {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {w s} {c : Expr (.int w s)}
    {s₁ s₂ K a stk m l t v} {bb : Bool}
    (ht : Lc.Step us E log (.stmt (.ite c s₁ s₂) K a stk m) l t) (hv : c.eval (a.ctx us) a.temps = some v)
    (htr : C.truth m v = some bb) : l = none ∧ t = .stmt (if bb then s₁ else s₂) K a stk m := by
  cases ht with
  | ite hv' htr' =>
    rw [hv] at hv'; cases hv'
    rw [htr] at htr'; cases htr'
    exact ⟨rfl, rfl⟩
  | iteUB hno => rw [hno v hv] at htr; cases htr

/-- **A conditional**, whose condition has a truth value. -/
theorem zgood_ite {F w s} {c : Expr (.int w s)} {s₁ s₂ : St} {L B ρ mL v} {bb : Bool}
    (hv : c.eval G ρ = some v) (htr : C.truth mL v = some bb)
    (h : ZGood G tgt mC F (flatS (if bb then s₁ else s₂) ++ L, B) ρ mL) :
    ZGood G tgt mC F (.ite c s₁ s₂ :: L, B) ρ mL := by
  refine zgood_of_atoms fun S K hc hn => ?_
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  rw [show F + meas (.ite c s₁ s₂) K = (F + stSize s₁ + stSize s₂ + kSize K) + 1 by
    simp only [meas, stSize]; omega]
  have hsz : stSize (if bb then s₁ else s₂) ≤ stSize s₁ + stSize s₂ := by
    cases bb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine zrs_det (by simp only [meas, stSize]; omega)
    (fun us E log a stk hG hρ => .ite (by rw [hG, hρ]; exact hv) htr)
    (fun us E log a stk l t hG hρ ht => ite_inv ht (by rw [hG, hρ]; exact hv) htr)
    ((h _ K (by simp only [cfg, hK])).mono (by simp only [meas]; omega))

/-- **A loop**: from every continuation that runs the code after it. -/
theorem zgood_loop {F body L B ρ mL}
    (h : ∀ K, kflat K = (L, B) → ZGood G tgt mC F (flatS body, .loop body K) ρ mL) :
    ZGood G tgt mC F (.loop body :: L, B) ρ mL := by
  refine zgood_of_atoms fun S K hc hn => ?_
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  rw [show F + meas (.loop body) K = (F + stSize body + 1 + kSize K) + 1 by simp only [meas, stSize]; omega]
  refine zrs_det (by simp only [meas, stSize]; omega)
    (fun us E log a stk hG hρ => .loop)
    (fun us E log a stk l t hG hρ ht => by cases ht; exact ⟨rfl, rfl⟩)
    ((h K hK body (.loop body K) (by simp [cfg, kflat])).mono (by simp only [meas, kSize]; omega))

/-- **The end of a loop's body**: the loop again, with less fuel. -/
theorem zgood_skipLoop {F F' body K L B ρ mL} (hK : kflat K = (L, B))
    (h : ZGood G tgt mC F' (.loop body :: L, B) ρ mL) (hF : F' + stSize body < F) :
    ZGood G tgt mC F ([], .loop body K) ρ mL := by
  refine zgood_of_atoms fun S K₀ hc hn => ?_
  obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
  rw [show F + meas .skip (.loop body K) = (F + kSize K + 1) + 1 by simp only [meas, stSize, kSize]; omega]
  refine zrs_det (by simp only [meas, stSize, kSize]; omega)
    (fun us E log a stk hG hρ => .skipLoop)
    (fun us E log a stk l t hG hρ ht => by cases ht; exact ⟨rfl, rfl⟩)
    ((h _ K (by rw [cfg_atom rfl, hK])).mono (by simp only [meas, stSize]; omega))

/-- **The `exit` of a loop**, to the target, with C's memory. -/
theorem zgood_exit {F body K L ρ mL} (hK : kflat K = tgt) (hm : MemEq mC mL) :
    ZGood G tgt mC F (.exit 0 :: L, .loop body K) ρ mL := by
  refine zgood_of_atoms fun S K₀ hc hn => ?_
  obtain ⟨rfl, hK₀⟩ := head_of_cfg hn hc
  have hx : K₀.exitOut 0 = some ([], K) := by rw [exitOut_kflat, hK₀]; rfl
  have hks : kSize K + 1 ≤ kSize K₀ := by
    have := kSize_kflat K₀; rw [hK₀] at this; simpa only [kSize] using this
  rw [show F + meas (.exit 0) K₀ = (F + 1 + kSize K₀) + 1 by simp only [meas, stSize]; omega]
  refine zrs_det (S₁ := .skip) (K₁ := K) (mL₁ := mL.freeAll []) (by simp only [meas, stSize]; omega)
    (fun us E log a stk hG hρ => .exit hx)
    (fun us E log a stk l t hG hρ ht => by
      cases ht with
      | exit hx' => rw [hx] at hx'; cases hx'; exact ⟨rfl, rfl⟩)
    (.done (by rw [cfg_skip, hK]) (by simpa [C.Mem.freeAll] using hm) (by simp only [meas, stSize]; omega))

end

/-! ### The loop of a zero initialisation -/

section
variable {G : Cfg.Ctx}

/-- The memory after the zeroing of `j` bytes from offset `o₀` of the
block `b`. -/
abbrev zmem (mC₀ : C.Mem) (b : C.BlockId) (blk : C.Block) (o₀ j : Nat) : C.Mem :=
  mC₀.update b (C.Mem.setBytes blk o₀ (List.replicate j (.int 0)))

theorem bitsOf_pos {wd : Nat} {w : Bits} (hw : bitsOf (8 * wd) = some w) : 0 < wd := by
  unfold bitsOf at hw
  split at hw <;> first | omega | cases hw

theorem eval_count {ρ : Cfg.Temps} {n j kk : Nat} (hρ : ρ ⟨.offset, ⟨n⟩⟩ = .int j) (hk : kk < 2 ^ 63) :
    (Expr.cmp .lt (.temp (⟨n⟩ : Temp .offset)) (constOf .b64 true kk)).eval G ρ =
      some (.int (if j < kk then 1 else 0)) := by
  have h1 : (Expr.temp (⟨n⟩ : Temp .offset)).eval G ρ = some (.int j) := by
    show some (ρ ⟨.offset, ⟨n⟩⟩) = _; rw [hρ]
  simp only [Expr.eval] at h1 ⊢
  rw [h1, eval_constOf_off hk]
  simp [IR.asInt, C.cmpNum, Cmp.op]

theorem eval_incr {ρ : Cfg.Temps} {n j : Nat} (hρ : ρ ⟨.offset, ⟨n⟩⟩ = .int j) (hj : j + 1 < 2 ^ 63) :
    (Expr.bin .add (.temp (⟨n⟩ : Temp .offset)) (constOf .b64 true 1)).eval G ρ = some (.int ((j + 1 : Nat) : Int)) := by
  have h1 : (Expr.temp (⟨n⟩ : Temp .offset)).eval G ρ = some (.int j) := by
    show some (ρ ⟨.offset, ⟨n⟩⟩) = _; rw [hρ]
  have h2 : (constOf .b64 true 1).eval G ρ = some (.int 1) := by
    have := eval_constOf_off (G := G) (ρ := ρ) (off := 1) (by omega)
    simpa using this
  simp only [Expr.eval] at h1 ⊢
  rw [h1, h2]
  have hf : C.FitsSigned Bits.b64.n ((j : Int) + 1) := by
    show C.FitsSigned 64 _; unfold C.FitsSigned; omega
  simp [IR.asInt, IntBin.op, C.intArith, C.checkS, hf]

/-- **The iterations of the loop** still to run, `d` of them, the counter
at `j`: every byte of the elements before it zeroed. -/
theorem zgood_iter {base : Expr .ptr} {wd kk : Nat} {w : Bits} {n : Nat} {b : C.BlockId} {o₀ : Nat}
    {blk : C.Block} {mC₀ : C.Mem} {L : List St} {B : Lc.Cont}
    (hw : bitsOf (8 * wd) = some w) (hr : ReadsBelow n base) (hs : ∃ s, G.slot s = some b)
    (hb : mC₀.blocks b = some blk) (hal : blk.alive = true) (hob : blk.isObject = true)
    (hsz : blk.size ≤ C.Mem.addrBound) (hle : o₀ + kk * wd ≤ blk.size) (hvb : ∀ j k, ¬ blk.VolatileAt j k) :
    ∀ d j ρ mL, j + d = kk → ρ ⟨.offset, ⟨n⟩⟩ = .int j → base.eval G ρ = some (.ptr (.blk b o₀ .whole)) →
      MemEq (zmem mC₀ b blk o₀ (j * wd)) mL →
      ZGood G (L, B) (zmem mC₀ b blk o₀ (kk * wd)) (d * (stSize (zeroBody base wd kk w ⟨n⟩ ⟨n + 1⟩) + 1))
        (.loop (zeroBody base wd kk w ⟨n⟩ ⟨n + 1⟩) :: L, B) ρ mL := by
  have hes := bitsOf_pos hw
  have hA : C.Mem.addrBound = 2 ^ 47 := rfl
  have hkk : kk ≤ kk * wd := Nat.le_mul_of_pos_right kk hes
  obtain ⟨hch, henc⟩ := zero_chunk_encode hw
  obtain ⟨s, hsb⟩ := hs
  intro d
  induction d with
  | zero =>
    intro j ρ mL hj hρ hbase hm
    simp only [Nat.add_zero] at hj; subst hj
    refine zgood_loop fun K hK => ?_
    refine zgood_ite (bb := false) (eval_count hρ (by omega)) (by simp [C.truth]) ?_
    exact zgood_exit hK hm
  | succ d ih =>
    intro j ρ mL hj hρ hbase hm
    have hjk : j < kk := by omega
    have hje : (j + 1) * wd ≤ kk * wd := Nat.mul_le_mul_right wd hjk
    rw [Nat.succ_mul] at hje
    refine zgood_loop fun K hK => ?_
    refine zgood_ite (bb := true) (eval_count hρ (by omega)) (by simp [C.truth, hjk]) ?_
    -- the address of element `j`
    have hbL : mL.blocks b = some (C.Mem.setBytes blk o₀ (List.replicate (j * wd) (.int 0))) := by
      rw [← hm.blocks]; exact update_self _ _ _
    have hk : (Expr.temp (⟨n⟩ : Temp .offset)).eval G ρ = some (.int j) := by
      show some (ρ ⟨.offset, ⟨n⟩⟩) = _; rw [hρ]
    have hpa : mL.PtrAdd (mL.norm (.blk b o₀ .whole)) ((j : Int) * (wd : Nat)) (.blk b (o₀ + j * wd) .whole) := by
      rw [← Int.natCast_mul]
      have := C.Mem.PtrAdd.blk (m := mL) (b := b) (off := o₀) (s := .whole) (k := ((j * wd : Nat) : Int)) hbL
        (by simpa using hal) (by simpa using hob) (by simp; omega) (by omega) (by simp; omega)
      rwa [show ((o₀ : Int) + ((j * wd : Nat) : Int)).toNat = o₀ + j * wd by omega] at this
    refine zgood_instr rfl ⟨_, _, .ptrAdd hbase hk (fun _ h => by cases h) hpa⟩ fun ρ₁ mL₁ hst₁ => ?_
    cases hst₁ with
    | ptrAdd hs' hk' _ hpa' =>
    rw [hbase] at hs'; cases hs'
    rw [hk] at hk'; cases hk'
    cases ptrAdd_det hpa hpa'
    rw [commitAdd_blk]
    -- the store of a zero
    have ha : (Expr.temp (⟨n + 1⟩ : Temp .ptr)).eval G
        (ρ.set ⟨.ptr, ⟨n + 1⟩⟩ (.ptr (.blk b (o₀ + j * wd) .whole))) = some (.ptr (.blk b (o₀ + j * wd) .whole)) := eval_temp_set
    have hI : mL.Initialise (Cfg.chunkOf (.int w false)) 1 (.blk b (o₀ + j * wd) .whole)
        (.int (constVal false (BitVec.ofInt w.n 0))) b (o₀ + j * wd)
        (mL.update b (C.Mem.setBytes (C.Mem.setBytes blk o₀ (List.replicate (j * wd) (.int 0))) (o₀ + j * wd)
          (List.replicate wd (.int 0)))) := by
      rw [hch]
      exact C.Mem.Initialise.mk (m := mL) (c := .int wd false) (al := 1) (p := .blk b (o₀ + j * wd) .whole)
        (.blk hbL (by simpa using hal) (by simpa using hob) (by simp [C.Chunk.size]; omega) (fun _ _ => Nat.mod_one _))
        hbL henc
    have hv : (constOf w false 0).eval G (ρ.set ⟨.ptr, ⟨n + 1⟩⟩ (.ptr (.blk b (o₀ + j * wd) .whole))) =
        some (.int (constVal false (BitVec.ofInt w.n 0))) := rfl
    refine zgood_instr rfl ⟨_, _, .init ha hv hI hsb (.of_block hbL hvb)⟩ fun ρ₂ mL₂ hst₂ => ?_
    cases hst₂ with
    | init ha' hv' hI' _ _ =>
    rw [ha] at ha'; cases ha'
    rw [hv] at hv'; cases hv'
    obtain ⟨-, -, rfl⟩ := initialise_det hI hI'
    -- the count
    have hρ₁ : (ρ.set ⟨.ptr, ⟨n + 1⟩⟩ (.ptr (.blk b (o₀ + j * wd) .whole))) ⟨.offset, ⟨n⟩⟩ = .int j := by
      have := eval_temp_set_ne (G := G) (ρ := ρ) (t := .ptr) (t' := .offset) (x := n + 1) (y := n)
        (v := .ptr (.blk b (o₀ + j * wd) .whole)) (by omega)
      simp only [Expr.eval] at this
      rw [Option.some.inj this, hρ]
    have hinc := eval_incr (G := G) hρ₁ (by omega)
    refine zgood_instr rfl ⟨_, _, .set hinc⟩ fun ρ₃ mL₃ hst₃ => ?_
    cases hst₃ with
    | set hv'' =>
    rw [hinc] at hv''; cases hv''
    -- the next iteration
    refine zgood_skipLoop hK (ih (j + 1) _ _ (by omega) ?_ ?_ ?_) (by rw [Nat.succ_mul]; omega)
    · simp [Cfg.Temps.set]
    · rw [← eval_agree ((agree_set (Nat.le_succ n) _).trans (agree_set (Nat.le_refl n) _)) _ hr]; exact hbase
    · have hX : C.Mem.setBytes (C.Mem.setBytes blk o₀ (List.replicate (j * wd) (.int 0))) (o₀ + j * wd)
          (List.replicate wd (.int 0)) = C.Mem.setBytes blk o₀ (List.replicate ((j + 1) * wd) (.int 0)) := by
        rw [show o₀ + j * wd = o₀ + (List.replicate (j * wd) ((.int 0 : C.AByte))).length by simp,
          setBytes_append, List.replicate_append_replicate, Nat.succ_mul]
      rw [hX]
      simp only [zmem] at hm ⊢
      have := memEq_update hm b (C.Mem.setBytes blk o₀ (List.replicate ((j + 1) * wd) (.int 0)))
      rwa [update_update] at this

/-- **The lowered zero initialisation**: its address, its counter, then
its loop reach C's memory after `C.Step.initZero` or `C.Step.initAgg`,
from every state that runs it before the code `L` and the boundary
`B`. -/
theorem zgood_zero_u {mC : C.Mem} {s : SlotId} {b : C.BlockId} {blk : C.Block}
    {off n co base n₁ wd kk cs n₂} {L : List St} {B : Lc.Cont} (ho : OffR (.slot s) off n co base n₁)
    (hz : ZeroL base wd kk n₁ cs n₂)
    (hs : G.slot s = some b) (hb : mC.blocks b = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : blk.size ≤ C.Mem.addrBound) (hle : off + kk * wd ≤ blk.size)
    (hvb : ∀ j k, ¬ blk.VolatileAt j k) :
    ∃ F, ∀ ρ mL, MemEq mC mL → ZGood G (L, B) (mC.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0)))) F
      (co ++ cs ++ L, B) ρ mL := by
  -- the code after the address, from temporaries `ρ'` in which the base has its value
  obtain ⟨F, hcount⟩ : ∃ F, ∀ mL, MemEq mC mL → ∀ ρ', base.eval G ρ' = some (.ptr (.blk b off .whole)) → ReadsBelow n₁ base →
      ZGood G (L, B) (mC.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0)))) F
        (cs ++ L, B) ρ' mL := by
    cases hz with
    | @one _ w hw =>
      -- one store
      refine ⟨0, fun mL hm ρ' hbase hr => ?_⟩
      have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
      obtain ⟨hch, henc⟩ := zero_chunk_encode hw
      have hI : mL.Initialise (Cfg.chunkOf (.int w false)) 1 (.blk b off .whole)
          (.int (constVal false (BitVec.ofInt w.n 0))) b off
          (mL.update b (C.Mem.setBytes blk off (List.replicate wd (.int 0)))) := by
        rw [hch]
        exact C.Mem.Initialise.mk (m := mL) (c := .int wd false) (al := 1) (p := .blk b off .whole)
          (.blk hbL hal hob (by simp [C.Chunk.size]; omega) (fun _ _ => Nat.mod_one _)) hbL henc
      have hv : (constOf w false 0).eval G ρ' = some (.int (constVal false (BitVec.ofInt w.n 0))) := rfl
      refine zgood_instr rfl ⟨_, _, .init hbase hv hI hs (.of_block hbL hvb)⟩ fun ρ₂ mL₂ hst => ?_
      cases hst with
      | init ha' hv' hI' _ _ =>
      rw [hbase] at ha'; cases ha'
      rw [hv] at hv'; cases hv'
      obtain ⟨-, -, rfl⟩ := initialise_det hI hI'
      intro S K hc
      refine .done hc ?_ (by omega)
      rw [Nat.one_mul]; exact memEq_update hm _ _
    | @mk _ _ w hw _ =>
      refine ⟨kk * (stSize (zeroBody base wd kk w ⟨n₁⟩ ⟨n₁ + 1⟩) + 1), fun mL hm ρ' hbase hr => ?_⟩
      have hm0 : MemEq (zmem mC b blk off (0 * wd)) mL := by
        simp only [zmem, Nat.zero_mul, List.replicate_zero, setBytes_nil, update_same hb]; exact hm
      have hv : (constOf .b64 true 0).eval G ρ' = some (.int 0) := by
        have := eval_constOf_off (G := G) (ρ := ρ') (off := 0) (by omega)
        simpa using this
      refine zgood_instr rfl ⟨_, _, .set hv⟩ fun ρ₁ mL₁ hst => ?_
      cases hst with
      | set hv' =>
      rw [hv] at hv'; cases hv'
      refine zgood_iter (o₀ := off) (mC₀ := mC) hw hr ⟨s, hs⟩ hb hal hob hsz hle hvb kk 0 _ _ (by omega)
        (by simp [Cfg.Temps.set]) ?_ hm0
      rw [← eval_agree (agree_set (Nat.le_refl n₁) _) _ hr]; exact hbase
  refine ⟨F, fun ρ mL hm => ?_⟩
  have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
  rw [List.append_assoc]
  cases ho with
  | zero =>
    exact hcount mL hm ρ (by simp [Expr.eval, hs]) (by intro p hp; simp [Expr.temps] at hp)
  | @pos _ _ hoff =>
    have hsm : off < 2 ^ 63 := by have : C.Mem.addrBound = 2 ^ 47 := rfl; omega
    have hslot : (Expr.slot s).eval G ρ = some (.ptr (.blk b 0 .whole)) := by simp [Expr.eval, hs]
    have hpa : mL.PtrAdd (mL.norm (.blk b 0 .whole)) ((off : Int) * 1) (.blk b off .whole) := by
      have := C.Mem.PtrAdd.blk (m := mL) (b := b) (off := 0) (s := .whole) (k := (off : Int) * 1) hbL hal hob (by omega) (by omega) (by omega)
      rwa [show ((0 : Nat) + (off : Int) * 1).toNat = off by omega] at this
    refine zgood_instr rfl ⟨_, _, .ptrAdd hslot (eval_constOf_off hsm) (fun _ h => by cases h) hpa⟩ fun ρ' mL' hst => ?_
    cases hst with
    | ptrAdd hs' hk' _ hpa' =>
    rw [hslot] at hs'; cases hs'
    rw [eval_constOf_off hsm] at hk'; cases hk'
    cases ptrAdd_det hpa hpa'
    rw [commitAdd_blk]
    exact hcount mL hm _ eval_temp_set (.temp (Nat.lt_succ_self _))

theorem zgood_zero {ρ : Cfg.Temps} {mC mL : C.Mem} {s : SlotId} {b : C.BlockId} {blk : C.Block}
    {off n co base n₁ wd kk cs n₂} {L : List St} {B : Lc.Cont} (ho : OffR (.slot s) off n co base n₁)
    (hz : ZeroL base wd kk n₁ cs n₂)
    (hs : G.slot s = some b) (hm : MemEq mC mL) (hb : mC.blocks b = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : blk.size ≤ C.Mem.addrBound) (hle : off + kk * wd ≤ blk.size)
    (hvb : ∀ j k, ¬ blk.VolatileAt j k) :
    ∃ F, ZGood G (L, B) (mC.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0)))) F
      (co ++ cs ++ L, B) ρ mL := by
  obtain ⟨F, hF⟩ := zgood_zero_u (L := L) (B := B) ho hz hs hb hal hob hsz hle hvb
  exact ⟨F, hF ρ mL hm⟩

end

/-! ### The start of a zero initialisation -/

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}

/-- **The object a zeroing initialises has no volatile bit**: the typing
asks `!C.hasVolatile sty` of the zeroed subobject `sty`
(`Typed.initStep`), a shallow check (an unqualified aggregate with a
volatile member passes it). It suffices here: every subobject of an
automatic volatile object has `C.hasVolatile`
(`AutoVolTy.subobject_hasVolatile`), so the object is not one, and
`ObjsVolOK` then gives it `TyNoVol`. -/
theorem InvAt.zeroNoVol {am mem : Bool} {vo : Bool} (hV : ObjsVolOK ps) {b ty path rest k a stk m}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) bf) : LocalNoVol m b := by
  obtain ⟨-, -, P₀, B₀, -, -, hk⟩ := hinv.sinv
  replace hk := hk.resolve_right (by rintro ⟨h, -⟩; cases h)
  obtain ⟨hsteps, ⟨x, lv, -, hbx, hlv, hty⟩, -⟩ := hk
  obtain ⟨h₁, -⟩ := hsteps _ (List.mem_cons_self ..)
  refine hinv.stmtNoVol hV hbx hlv fun hA => ?_
  rw [hty] at hA
  simp only [Frontend.Typed.initStep, Bool.not_false, Bool.true_or, Bool.true_and] at h₁
  split at h₁
  · rename_i hsub
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₁
    rw [hA.subobject_hasVolatile hsub] at h₁
    simp at h₁
  · cases h₁

/-- **`ZeroSubH`**, given that the blocks of a state's scopes are objects
(`ScopeObjs`). -/
theorem zeroH_of_obj {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf)
    (hobj : ∀ {b ty path rest k a stk m}, InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) bf →
      ∀ b' ∈ k.scopes, ∀ blk, m.blocks b' = some blk → blk.isObject = true) :
    ZeroSubHAt ⟨fl, vo, false, am, false⟩ bf ps us E := by
  intro log a' X P s b ty path rest k a stk m m' off sty kk wd co base n n₁ cs n₂ hA hX hb hinv hm hsub hz ho hzr
  have hTX : X.E.T = (srcL ps).target := (target_eq hS hX).symm
  have hCX : X.E.P.composites = (srcL ps).comps a.unit := (comps_eq hA hX).symm
  have hEX : X.E.P.enums = (srcL ps).enums a.unit := (enums_eq hA hX).symm
  have hsub' : C.subobject (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) ty path.toList = some (off, sty) := by
    rw [← hTX, ← hCX, ← hEX]; exact hsub
  obtain ⟨hmo, hact, P₀, B₀, hP₀, -, hk⟩ := hinv.sinv
  replace hk := hk.resolve_right (by rintro ⟨h, -⟩; cases h)
  obtain ⟨hsteps, ⟨x, lv, hx, hbx, hlv, hty⟩, hk'⟩ := hk
  have hT₀ : (Progress.ctxOf P₀ a).T = (srcL ps).target := by rw [hS.units.target]; rfl
  have hC₀ : (Progress.ctxOf P₀ a).P.composites = (srcL ps).comps a.unit := by
    rw [CStep.comps_of_unit hP₀]; rfl
  have hE₀ : (Progress.ctxOf P₀ a).P.enums = (srcL ps).enums a.unit := by
    rw [CStep.enums_of_unit hP₀]; rfl
  obtain ⟨h₁, -⟩ := hsteps _ (List.mem_cons_self ..)
  simp only [Frontend.Typed.initStep, Bool.not_false, Bool.true_or, Bool.true_and] at h₁
  rw [hT₀, hC₀, hE₀, hsub'] at h₁
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₁
  obtain ⟨⟨h₁, hnv⟩, hva⟩ := h₁
  have hinh : C.inheritsVol ((srcL ps).comps a.unit) ty path.toList sty = false := C.inheritsVol_of_volAbove hva
  obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hbx
  rw [hlv] at hlv'; cases hlv'
  rw [hty] at hsz
  obtain ⟨nn, hn, hle⟩ := VerifiedCC.Proof.Progress.fits_bound h₁ (by rw [hT₀, hC₀, hE₀]; exact hsz)
  rw [hT₀, hC₀, hE₀] at hn
  obtain ⟨b', hb'm, hb'⟩ := VerifiedCC.Proof.Progress.GoodKAt.bound hk' x hx
  rw [hbx] at hb'; cases hb'
  obtain ⟨blk', hblk', hal, -⟩ := hmo.2.1.2 b (List.mem_append_left _ hb'm)
  rw [hblk] at hblk'; cases hblk'
  have hob := hobj hinv b hb'm blk hblk
  have hnn : nn = kk * wd := zeroSize_size hz (by rw [hTX, hCX, hEX]; exact hn)
  subst hnn
  refine ⟨_, .initZero hsub' hnv (.inl hinh) hn hblk hal hle, fun code B S K hc => ?_⟩
  obtain ⟨F, hF⟩ := zgood_zero (ρ := a'.temps) (L := code) (B := B) ho hzr hb hm hblk hal hob
    (block_size_le hmo.1 hblk) hle (hinv.zeroNoVol hS.novol _ hblk)
  exact ⟨_, hF S K hc⟩

/-- **C's step of a zero initialisation** (`C.Step.initZero`): the
object's block, alive and an object, holds the subobject, which the step
zeroes. -/
theorem zero_cstep {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {log : List C.Event} {a' : Lc.Act} {X : SCtx} {P b ty path rest k a stk m off sty kk wd}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) bf)
    (hsub : C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty))
    (hz : ZeroSize X.E.T X.E.P.composites X.E.P.enums sty kk wd) :
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ off + kk * wd ≤ blk.size ∧
      C.Step (srcL ps) E log (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none
        (.stmt .null (.initRest b ty rest k) a stk (m.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0))))) := by
  have hTX : X.E.T = (srcL ps).target := (target_eq hS hX).symm
  have hCX : X.E.P.composites = (srcL ps).comps a.unit := (comps_eq hA hX).symm
  have hEX : X.E.P.enums = (srcL ps).enums a.unit := (enums_eq hA hX).symm
  have hsub' : C.subobject (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) ty path.toList = some (off, sty) := by
    rw [← hTX, ← hCX, ← hEX]; exact hsub
  obtain ⟨hmo, hact, P₀, B₀, hP₀, -, hk⟩ := hinv.sinv
  replace hk := hk.resolve_right (by rintro ⟨h, -⟩; cases h)
  obtain ⟨hsteps, ⟨x, lv, hx, hbx, hlv, hty⟩, hk'⟩ := hk
  have hT₀ : (Progress.ctxOf P₀ a).T = (srcL ps).target := by rw [hS.units.target]; rfl
  have hC₀ : (Progress.ctxOf P₀ a).P.composites = (srcL ps).comps a.unit := by
    rw [CStep.comps_of_unit hP₀]; rfl
  have hE₀ : (Progress.ctxOf P₀ a).P.enums = (srcL ps).enums a.unit := by
    rw [CStep.enums_of_unit hP₀]; rfl
  obtain ⟨h₁, -⟩ := hsteps _ (List.mem_cons_self ..)
  simp only [Frontend.Typed.initStep, Bool.not_false, Bool.true_or, Bool.true_and] at h₁
  rw [hT₀, hC₀, hE₀, hsub'] at h₁
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₁
  obtain ⟨⟨h₁, hnv⟩, hva⟩ := h₁
  have hinh : C.inheritsVol ((srcL ps).comps a.unit) ty path.toList sty = false := C.inheritsVol_of_volAbove hva
  obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hbx
  rw [hlv] at hlv'; cases hlv'
  rw [hty] at hsz
  obtain ⟨nn, hn, hle⟩ := VerifiedCC.Proof.Progress.fits_bound h₁ (by rw [hT₀, hC₀, hE₀]; exact hsz)
  rw [hT₀, hC₀, hE₀] at hn
  obtain ⟨b', hb'm, hb'⟩ := VerifiedCC.Proof.Progress.GoodKAt.bound hk' x hx
  rw [hbx] at hb'; cases hb'
  obtain ⟨blk', hblk', hal, -⟩ := hmo.2.1.2 b (List.mem_append_left _ hb'm)
  rw [hblk] at hblk'; cases hblk'
  have hob := hinv.objs b (List.mem_append_left _ hb'm) blk hblk
  have hnn : nn = kk * wd := zeroSize_size hz (by rw [hTX, hCX, hEX]; exact hn)
  subst hnn
  exact ⟨blk, hblk, hal, hob, hle, .initZero hsub' hnv (.inl hinh) hn hblk hal hle⟩

/-- **C's steps of a run of zero initialisations** (`ZRun`) of adjacent
subobjects: one each, which together zero the bytes of the run. -/
theorem zrun_cstar {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {log : List C.Event} {a' : Lc.Act} {X : SCtx} {P b ty rest k a stk}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) :
    ∀ {off wd zs K m blk}, ZRun X ty off wd zs K → InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt .null (.initRest b ty (zs ++ rest) k) a stk m) bf →
      m.blocks b = some blk → off ≤ blk.size →
      off + K * wd ≤ blk.size ∧
      Star (C.openLTS (srcL ps) E) (.stmt .null (.initRest b ty (zs ++ rest) k) a stk m, log) []
        (.stmt .null (.initRest b ty rest k) a stk
          (m.update b (C.Mem.setBytes blk off (List.replicate (K * wd) (.int 0)))), log)
  | off, wd, _, _, m, blk, .nil, _, hb, hle => by
    refine ⟨by simpa using hle, ?_⟩
    simp only [Nat.zero_mul, List.replicate_zero, setBytes_nil, update_same hb, List.nil_append]
    exact .refl _
  | off, wd, _, _, m, blk, @ZRun.cons _ _ _ _ path sty kk zs K hsub hz hzr, hinv, hb, _ => by
    obtain ⟨blk₀, hb₀, -, -, hle₀, hst⟩ := zero_cstep (log := log) (rest := zs ++ rest) hS hA hX hinv hsub hz
    rw [hb] at hb₀; cases hb₀
    have hinv₁ := InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv
    have hb₁ : (m.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0)))).blocks b =
        some (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0))) := update_self _ _ _
    obtain ⟨hle', hstar⟩ := zrun_cstar hS hA hX hzr hinv₁ hb₁ (by simpa using hle₀)
    simp only [setBytes_size] at hle'
    refine ⟨by rw [Nat.add_mul]; omega, ?_⟩
    have hmem : (m.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0)))).update b
        (C.Mem.setBytes (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0))) (off + kk * wd)
          (List.replicate (K * wd) (.int 0))) =
        m.update b (C.Mem.setBytes blk off (List.replicate ((kk + K) * wd) (.int 0))) := by
      rw [update_update]
      have := setBytes_append blk off (List.replicate (kk * wd) (.int 0)) (List.replicate (K * wd) (.int 0))
      rw [List.length_replicate] at this
      rw [this, Nat.add_mul, List.replicate_append_replicate]
    rw [hmem] at hstar
    simpa using Star.step (L := C.openLTS (srcL ps) E) (s := (_, log)) (s' := (_, log)) (l := none) ⟨hst, by simp⟩ hstar

/-- **The start of a run of zero initialisations** (`ZeroRunH`): C's
steps of the run (`zrun_cstar`), and the lowered loop of all its
elements to the same memory (`zgood_zero`). -/
theorem zeroRunH {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) : ZeroRunHAt ⟨fl, vo, false, am, false⟩ bf ps us E := by
  intro log a' X P s b ty path zs rest k a stk m m' off sty kk wd K co base n n₁ cs n₂ hA hX hb hinv hm hsub hz hzr ho hzl
  obtain ⟨blk, hblk, hal, hob, hle₀, hst⟩ := zero_cstep (log := log) hS hA hX hinv hsub hz
  have hinv₁ := InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv
  have hb₁ : (m.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0)))).blocks b =
      some (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0))) := update_self _ _ _
  obtain ⟨hle', hstar⟩ := zrun_cstar (log := log) (rest := rest) hS hA hX hzr hinv₁ hb₁ (by simpa using hle₀)
  simp only [setBytes_size] at hle'
  have hmem : (m.update b (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0)))).update b
      (C.Mem.setBytes (C.Mem.setBytes blk off (List.replicate (kk * wd) (.int 0))) (off + kk * wd)
        (List.replicate (K * wd) (.int 0))) =
      m.update b (C.Mem.setBytes blk off (List.replicate ((kk + K) * wd) (.int 0))) := by
    rw [update_update]
    have := setBytes_append blk off (List.replicate (kk * wd) (.int 0)) (List.replicate (K * wd) (.int 0))
    rw [List.length_replicate] at this
    rw [this, Nat.add_mul, List.replicate_append_replicate]
  rw [hmem] at hstar
  have hpl : Plus (C.openLTS (srcL ps) E) (.stmt .null (.initRest b ty (.zero path :: (zs ++ rest)) k) a stk m, log) []
      (.stmt .null (.initRest b ty rest k) a stk
        (m.update b (C.Mem.setBytes blk off (List.replicate ((kk + K) * wd) (.int 0)))), log) := by
    simpa using Plus.step (L := C.openLTS (srcL ps) E) (s := (_, log)) (s' := (_, log)) (l := none) ⟨hst, by simp⟩ hstar
  refine ⟨_, hpl, InvAt.star hS.units hS.objs (SettingAt.novol hS) hpl.star hinv, fun code B S K hc => ?_⟩
  obtain ⟨hmo, -⟩ := hinv.sinv
  obtain ⟨F, hF⟩ := zgood_zero (ρ := a'.temps) (L := code) (B := B) ho hzl hb hm hblk hal hob
    (block_size_le hmo.1 hblk) (by rw [Nat.add_mul]; omega) (hinv.zeroNoVol hS.novol _ hblk)
  exact ⟨_, hF S K hc⟩

/-- **The start of the initialisation of a structure or union**
(`ZeroAggH`): C zeroes its block, of the object's size, and the lowered
zeroing of the whole object runs to the same memory. -/
theorem zeroAggH {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) : ZeroAggHAt ⟨fl, vo, false, am, false⟩ bf ps us E := by
  intro log a' X P s b x lv steps k a stk m m' kk wd co base n n₁ cs n₂ hA hX hV hslot hb hlv hinv hco hm hz ho hzr
  have hTX : X.E.T = (srcL ps).target := (target_eq hS hX).symm
  have hCX : X.E.P.composites = (srcL ps).comps a.unit := (comps_eq hA hX).symm
  obtain ⟨hmo, hact, P₀, B₀, hP₀, hg, hk⟩ := hinv.sinv
  replace hk := hk.resolve_right (by rintro ⟨-, h⟩; cases h)
  obtain ⟨hx, ty, hty, hsteps⟩ := hg.init
  have hlv' : a.localVar x = some lv := by rw [← hlv, hV]; rfl
  have hw : C.wholeInit steps = false := by
    obtain ⟨lv₁, hlv₁, hty₁⟩ := VerifiedCC.Proof.Progress.varTy_localVar hty
    rw [hlv'] at hlv₁; cases hlv₁
    subst hty₁; exact VerifiedCC.Proof.Progress.wholeInit_false hco hsteps
  obtain ⟨lv', blk, hlv'', hblk, hsz⟩ := hact.bound x b hb
  rw [hlv'] at hlv''; cases hlv''
  obtain ⟨b', hb'm, hb'⟩ := VerifiedCC.Proof.Progress.GoodKAt.bound hk x hx
  rw [hb] at hb'; cases hb'
  obtain ⟨blk', hblk', hal, -⟩ := hmo.2.1.2 b (List.mem_append_left _ hb'm)
  rw [hblk] at hblk'; cases hblk'
  have hob := hinv.objs b (List.mem_append_left _ hb'm) blk hblk
  have hnn : blk.size = kk * wd := zeroSize_size hz (by rw [hTX, hCX, (enums_eq hA hX).symm]; exact hsz)
  refine ⟨_, .initAgg hb hlv' hco hw hsz hblk hal (Nat.le_refl _), fun code B S K hc => ?_⟩
  obtain ⟨F, hF⟩ := zgood_zero (ρ := a'.temps) (L := code) (B := B) ho hzr hslot hm hblk hal hob
    (block_size_le hmo.1 hblk) (by omega) (hinv.stmtNoVol hS.novol hb hlv' (fun hA => by rw [hA.holdsComp] at hco; cases hco) _ hblk)
  rw [← hnn] at hF
  exact ⟨_, hF S K hc⟩

end VerifiedCC.Proof.Lower
