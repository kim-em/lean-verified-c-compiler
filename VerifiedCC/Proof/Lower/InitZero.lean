/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtMain
import VerifiedCC.Proof.Lower.ExprInit
import VerifiedCC.Proof.Progress.Step

/-!
# The zero initialisation of a subobject

The start of a zero initialisation (`ZeroH`): C zero-initialises the
subobject in one step (`C.Step.initZero`, every byte `.int 0`), and the
lowered code (the subobject's address, `OffR`, then the zero stores,
`ZeroR`) runs to C's memory (`ZeroRun`).

* memory: updating a block twice is updating it once (`update_update`),
  with its own block is nothing (`update_same`); byte writes at adjacent
  offsets compose (`setBytes_append`), and writing none is nothing
  (`setBytes_nil`);
* the lowered zero (`constOf w false 0`, of `es` bytes) is encoded as
  `es` zero bytes (`zero_chunk_encode`);
* the number and size of the stores give C's size (`zeroSize_size`);
* runs: an address computation (`zeroRun_off`), a store then the rest
  (`zeroRun_stores`), the whole lowered step (`zeroRun_zero`);
* `zeroH_of_obj`: `ZeroH` from the fact that the block of the object is
  an object (not a function's block); `zeroH`: from `Inv.objs`;
  `stmtFacts_stmt_of_call`: `StmtFacts.stmt` from the calls' step lemmas.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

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
  show (mC.update b blk).withExt mL.extDefs = mL.update b blk
  rw [update_ext, h]

/-- **The lowered zero** of `es` bytes is stored as `es` zero bytes. -/
theorem zero_chunk_encode {es : Nat} {w : Bits} (hw : bitsOf (8 * es) = some w) :
    Cfg.chunkOf (.int w false) = .int es false ∧
      C.Mem.encode (.int es false) (.int (constVal false (BitVec.ofInt w.n 0))) =
        some (List.replicate es (.int 0)) := by
  unfold bitsOf at hw
  split at hw <;> cases hw <;> rename_i h
  all_goals
    first
    | (obtain rfl : es = 1 := by omega); exact ⟨rfl, by decide⟩
    | (obtain rfl : es = 2 := by omega); exact ⟨rfl, by decide⟩
    | (obtain rfl : es = 4 := by omega); exact ⟨rfl, by decide⟩
    | (obtain rfl : es = 8 := by omega); exact ⟨rfl, by decide⟩

/-- The stores of a zero initialisation cover the subobject. -/
theorem zeroSize_size {T : Target} {q : QualType} {kk es n : Nat} (hz : ZeroSize T q kk es)
    (hn : C.sizeOf T q.ty = some n) : n = kk * es := by
  cases hz with
  | arr he hes =>
    rename_i e
    obtain ⟨t, qs, w⟩ := e
    rw [he] at hn
    simp only [C.sizeOf, QualType.ty] at hn hes
    rw [hes] at hn; cases hn; rfl
  | one hne hes =>
    unfold C.sizeOf at hn
    split at hn
    · rename_i t _ _ k' h; exact absurd h (hne ⟨t, _, _⟩ k')
    · rw [hes] at hn; cases hn; simp

theorem offR_le {base : Expr .ptr} {off n co a n'} (h : OffR base off n co a n') : n ≤ n' := by
  cases h <;> omega

/-! ### Runs -/

section
variable {G : Cfg.Ctx}

/-- **An address computation** `base + o`, then a run. -/
theorem zeroRun_off {base : Expr .ptr} {o n co a n₁} (ho : OffR base o n co a n₁) {ρ : Cfg.Temps} {mL : C.Mem}
    {rest : List St} {mC : C.Mem} {b : C.BlockId} {o₀ : Nat} {blk : C.Block}
    (hbase : base.eval G ρ = some (.ptr (.blk b o₀))) (hb : mL.blocks b = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : blk.size ≤ C.Mem.addrBound) (hle : o₀ + o ≤ blk.size)
    (hk : ∀ ρ', AgreeBelow n ρ ρ' → a.eval G ρ' = some (.ptr (.blk b (o₀ + o))) → ReadsBelow n₁ a →
      ZeroRun G ρ' mL rest mC) (hr : ReadsBelow n base) :
    ZeroRun G ρ mL (co ++ rest) mC := by
  cases ho with
  | zero => exact hk ρ (.refl _) (by simpa using hbase) hr
  | @pos _ _ hoff =>
    have hsm : o < 2 ^ 63 := by have : C.Mem.addrBound = 2 ^ 47 := rfl; omega
    have hpa : mL.PtrAdd (mL.norm (.blk b o₀)) ((o : Int) * 1) (.blk b (o₀ + o)) := by
      have := C.Mem.PtrAdd.blk (m := mL) (b := b) (off := o₀) (k := (o : Int) * 1) hb hal hob (by omega) (by omega) (by omega)
      rwa [show ((o₀ : Int) + (o : Int) * 1).toNat = o₀ + o by omega] at this
    refine .step rfl ⟨_, _, .ptrAdd hbase (eval_constOf_off hsm) hpa⟩ fun ρ' mL' hst => ?_
    cases hst with
    | ptrAdd hs' hk' hpa' =>
      rw [hbase] at hs'; cases hs'
      rw [eval_constOf_off hsm] at hk'; cases hk'
      cases ptrAdd_det hpa hpa'
      rw [commitAdd_blk]
      exact hk _ (agree_set (Nat.le_refl _) _) eval_temp_set (.temp (Nat.lt_succ_self _))

/-- **The zero stores** from offset `o` of the object at `base` (the
block `b` at `o₀`) reach C's memory with the bytes zeroed. -/
theorem zeroRun_stores {base : Expr .ptr} {es : Nat} :
    ∀ {o kk n cs n'}, ZeroR base es o kk n cs n' →
    ∀ {ρ : Cfg.Temps} {mC mL : C.Mem} {b : C.BlockId} {o₀ : Nat} {blk : C.Block},
      (∃ s, G.slot s = some b) → ReadsBelow n base → base.eval G ρ = some (.ptr (.blk b o₀)) → MemEq mC mL → mC.blocks b = some blk →
      blk.alive = true → blk.isObject = true → blk.size ≤ C.Mem.addrBound → o₀ + o + kk * es ≤ blk.size →
      ZeroRun G ρ mL cs (mC.update b (C.Mem.setBytes blk (o₀ + o) (List.replicate (kk * es) (.int 0))))
  | _, _, _, _, _, .nil, ρ, mC, mL, b, o₀, blk, _, _, _, hm, hb, _, _, _, _ => by
    simp only [Nat.zero_mul, List.replicate_zero, setBytes_nil, update_same hb]
    exact .done hm
  | o, _, n, _, _, @ZeroR.cons _ _ _ k _ w co a n₁ cs n₂ hw ho hz, ρ, mC, mL, b, o₀, blk, ⟨s, hsb⟩, hr, hbase, hm, hb, hal,
      hob, hsz, hle => by
    obtain ⟨hch, henc⟩ := zero_chunk_encode hw
    have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
    rw [List.append_assoc]
    refine zeroRun_off ho hbase hbL hal hob hsz (by rw [Nat.add_mul] at hle; omega) (fun ρ' hag ha hra => ?_) hr
    -- the store
    have hI : mL.Initialise (Cfg.chunkOf (.int w false)) 1 (.blk b (o₀ + o)) (.int (constVal false (BitVec.ofInt w.n 0)))
        b (o₀ + o) (mL.update b (C.Mem.setBytes blk (o₀ + o) (List.replicate es (.int 0)))) := by
      rw [hch]
      have := C.Mem.Initialise.mk (m := mL) (c := .int es false) (al := 1) (p := .blk b (o₀ + o))
        (.blk hbL hal hob (by rw [Nat.add_mul] at hle; simp [C.Chunk.size]; omega) (fun _ _ => Nat.mod_one _)) hbL henc
      exact this
    have hv : (constOf w false 0).eval G ρ' = some (.int (constVal false (BitVec.ofInt w.n 0))) := rfl
    refine .step rfl ⟨_, _, .init ha hv hI hsb⟩ fun ρ'' mL' hst => ?_
    cases hst with
    | init ha' hv' hI' _ =>
      rw [ha] at ha'; cases ha'
      rw [hv] at hv'; cases hv'
      obtain ⟨-, -, rfl⟩ := initialise_det hI hI'
      have hr' : ReadsBelow n₁ base := hr.mono (offR_le ho)
      have hbase' : base.eval G ρ' = some (.ptr (.blk b o₀)) := by rw [← eval_agree hag _ hr]; exact hbase
      have := zeroRun_stores hz (ρ := ρ') (mC := mC.update b (C.Mem.setBytes blk (o₀ + o) (List.replicate es (.int 0))))
        (mL := mL.update b (C.Mem.setBytes blk (o₀ + o) (List.replicate es (.int 0)))) (o₀ := o₀) ⟨s, hsb⟩ hr' hbase'
        (memEq_update hm _ _) (update_self _ _ _) (by simpa using hal) (by simpa using hob) (by simpa using hsz)
        (by simp; rw [Nat.add_mul] at hle; omega)
      rw [update_update, show o₀ + (o + es) = o₀ + o + (List.replicate es ((.int 0 : C.AByte))).length by simp; omega,
        setBytes_append, List.replicate_append_replicate] at this
      rwa [show es + k * es = (k + 1) * es by rw [Nat.add_mul]; omega] at this

/-- **The lowered zero initialisation of a subobject**: its address,
then its stores, reach C's memory after `C.Step.initZero`. -/
theorem zeroRun_zero {ρ : Cfg.Temps} {mC mL : C.Mem} {s : SlotId} {b : C.BlockId} {blk : C.Block}
    {off n co base n₁ es kk cs n₂} (ho : OffR (.slot s) off n co base n₁) (hz : ZeroR base es 0 kk n₁ cs n₂)
    (hs : G.slot s = some b) (hm : MemEq mC mL) (hb : mC.blocks b = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : blk.size ≤ C.Mem.addrBound) (hle : off + kk * es ≤ blk.size) :
    ZeroRun G ρ mL (co ++ cs) (mC.update b (C.Mem.setBytes blk off (List.replicate (kk * es) (.int 0)))) := by
  have hbL : mL.blocks b = some blk := by rw [← hm.blocks]; exact hb
  have hslot : (Expr.slot s).eval G ρ = some (.ptr (.blk b 0)) := by simp [Expr.eval, hs]
  refine zeroRun_off ho hslot hbL hal hob hsz (by omega) (fun ρ' _ ha hra => ?_) (by intro p hp; simp [Expr.temps] at hp)
  have := zeroRun_stores hz ⟨s, hs⟩ hra ha hm hb hal hob hsz (by omega)
  simpa using this

end

/-! ### The start of a zero initialisation -/

variable {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec}

/-- **`ZeroH`**, given that the blocks of a state's scopes are objects
(`ScopeObjs`). -/
theorem zeroH_of_obj (hS : Setting ps us)
    (hobj : ∀ {b ty path rest k a stk m}, Inv ps (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) →
      ∀ b' ∈ k.scopes, ∀ blk, m.blocks b' = some blk → blk.isObject = true) :
    ZeroH ps us E := by
  intro log a' X P s b ty path rest k a stk m m' off sty kk es co base n n₁ cs n₂ hA hX hb hinv hm hsub hz ho hzr
  have hsub' : C.subobject (srcL ps).target ty path.toList = some (off, sty) := by rw [target_eq hS hX]; exact hsub
  obtain ⟨hmo, hact, P₀, B₀, -, -, hk⟩ := hinv.sinv
  obtain ⟨-, ⟨x, lv, hx, hbx, hlv, hty⟩, hk'⟩ := hk
  obtain ⟨lv', blk, hlv', hblk, hsz⟩ := hact.bound x b hbx
  rw [hlv] at hlv'; cases hlv'
  rw [hty] at hsz
  obtain ⟨nn, hn, hle⟩ := VerifiedCC.Proof.Progress.subobject_bound hsub' hsz
  obtain ⟨b', hb'm, hb'⟩ := VerifiedCC.Proof.Progress.GoodK.bound hk' x hx
  rw [hbx] at hb'; cases hb'
  obtain ⟨blk', hblk', hal, -⟩ := hmo.2.1.2 b (List.mem_append_left _ hb'm)
  rw [hblk] at hblk'; cases hblk'
  have hob := hobj hinv b hb'm blk hblk
  have hnn : nn = kk * es := zeroSize_size hz (by rw [← target_eq hS hX]; exact hn)
  subst hnn
  exact ⟨_, .initZero (i := 0) rfl hsub' hn hblk hal hle,
    zeroRun_zero ho hzr hb hm hblk hal hob (block_size_le hmo.1 hblk) hle⟩

/-- **The start of a zero initialisation** (`ZeroH`): the object's block
is a block of a scope, so an object (`Inv.objs`). -/
theorem zeroH (hS : Setting ps us) : ZeroH ps us E :=
  zeroH_of_obj hS fun hinv b hb blk h => hinv.objs b (List.mem_append_left _ hb) blk h

/-- **`StmtFacts.stmt`**, from the step lemmas of calls alone. -/
theorem stmtFacts_stmt_of_call (F : ExprFacts)
    (hcall : ∀ {ps us}, Setting ps us → ∀ {E}, CallH (F.EM ps us) ps us E) :
    ∀ {ps us}, Setting ps us → ∀ {E log i S K a' stk' m' s k a stk m l t'},
      MS (F.EM ps us) ps us i (.stmt S K a' stk' m') (.stmt s k a stk m) → Inv ps (.stmt s k a stk m) →
      Lc.Step us E log (.stmt S K a' stk' m') l t' → Reach (F.EM ps us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtFacts_stmt F hcall fun hS => zeroH hS

end VerifiedCC.Proof.Lower
