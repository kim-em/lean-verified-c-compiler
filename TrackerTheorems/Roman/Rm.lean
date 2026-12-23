/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Step

/-!
# `roman(n, buf)` writes `n`'s numeral into `buf`

`RmSpec`: from `roman`'s entry for a call `roman(n, buf)`, `n < 4000`,
`letters` (block `bl`) holding `"IVXLCDM"` and `buf` (block `bd`) a
writable, private block of at least 16 bytes, `roman` returns the length
of `numeral n` (`Output.lean`), silently, in a memory that keeps the
caller's with writes into `buf` only (`WrIn`, then `Keeps`), `buf`'s
first bytes holding the numeral (`RmRet`). `rmSpecOK` proves it.

The proof is by the loop's invariant (`exec_rmLoop`, by induction on the
passes left): after `j` passes `n` holds `n % 10 ^ (4 - j)`, `place`
holds `6 - 2 * j`, `unit` holds `1000 / 10 ^ j`, and `buf` the text of
the first `j` places (`placesText`); each pass is `exec_pass`, its
arithmetic facts `loop_facts`, and the text stays within 15 letters
(`placesText_len`: the thousands digit is at most 3).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The arithmetic -/

theorem digitText_len_le (p : Nat) {d : Nat} (hd : d < 10) : (digitText p d).length ≤ 4 := by
  unfold digitText
  split
  · simp
  split
  · simp
  split
  · simp; omega
  · simp; omega

theorem digitText_len_small (p : Nat) {d : Nat} (hd : d ≤ 3) : (digitText p d).length = d := by
  unfold digitText
  simp [show d ≠ 9 by omega, show d ≠ 4 by omega, show ¬ 5 ≤ d by omega]

/-- The text of the first `j` places has at most `4 * j - 1` letters. -/
theorem placesText_len {n : Nat} (hn : n < 4000) : ∀ j, (placesText n j).length + 1 ≤ 4 * j ∨ j = 0
  | 0 => .inr rfl
  | 1 => by
    left
    have h : digitOf n 0 ≤ 3 := by simp [digitOf]; omega
    simp only [placesText, List.nil_append, digitText_len_small _ h]
    omega
  | j + 2 => by
    left
    have ih := placesText_len hn (j + 1)
    have hd : digitOf n (j + 1) < 10 := by
      unfold digitOf
      exact Nat.div_lt_of_lt_mul (by
        rw [← Nat.pow_succ]
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          (Nat.pow_le_pow_right (by decide) (by omega)))
    have := digitText_len_le (6 - 2 * (j + 1)) hd
    rw [placesText, List.length_append]
    omega

/-- The facts of pass `j` (module documentation). -/
theorem loop_facts {j : Nat} (hj : j < 4) {n : Nat} (hn : n < 4000) :
    0 < 1000 / 10 ^ j ∧ 1000 / 10 ^ j < 2 ^ 31 ∧ n % 10 ^ (4 - j) < 2 ^ 31 ∧
      n % 10 ^ (4 - j) / (1000 / 10 ^ j) < 10 ∧ (4 ≤ n % 10 ^ (4 - j) / (1000 / 10 ^ j) → 6 - 2 * j + 2 ≤ 6) ∧
      n % 10 ^ (4 - j) % (1000 / 10 ^ j) = n % 10 ^ (4 - (j + 1)) ∧ 1000 / 10 ^ j / 10 = 1000 / 10 ^ (j + 1) ∧
      n % 10 ^ (4 - j) / (1000 / 10 ^ j) = digitOf n j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [digitOf] <;> omega

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {m : Mem} {bd bl : BlockId}
  {K : Cont} {stk : List Frame}
  {lu0 : List SrcPos} {ld lc : List SrcPos} {l9 l9c lo₁ li₁ lo₂ li₂ lp₂ : List SrcPos} {a₁ a₂ : SrcPos}
  {l4 l4c lo₃ li₃ lo₄ li₄ lp₄ : List SrcPos} {a₃ a₄ : SrcPos} {lg lg5 lo₅ li₅ lp₅ : List SrcPos} {a₅ : SrcPos}
  {ls lw lw0 lo₆ li₆ : List SrcPos} {a₆ : SrcPos} {lu lpl : List SrcPos}

/-- **`roman`'s loop** (module documentation), after `j` passes, makes
the rest, then the continuation `hk` goes on from the state after 4. -/
theorem exec_rmLoop (hL : RmLink L u bl) {n : Nat} (hn : n < 4000)
    (hk : ∀ A P, RmA u m.next A → LS m bd bl P ((n % 10 ^ (4 - 4) : Nat) : Int) (6 - 2 * ((4 : Nat) : Int))
      ((1000 / 10 ^ 4 : Nat) : Int) (placesText n 4) → Exec L E log Q (.stmt .null K A stk P)) :
    ∀ (i j : Nat), i + j = 4 → ∀ A P, RmA u m.next A →
      LS m bd bl P ((n % 10 ^ (4 - j) : Nat) : Int) (6 - 2 * (j : Int)) ((1000 / 10 ^ j : Nat) : Int)
        (placesText n j) →
      Exec L E log Q (.stmt (.while (cmpK .gt (rdL "unit" lu0[0]! lu0[1]!) 0 [lu0[2]!, lu0[3]!])
        (passS ld lc l9 l9c lo₁ li₁ lo₂ li₂ lp₂ a₁ a₂ l4 l4c lo₃ li₃ lo₄ li₄ lp₄ a₃ a₄ lg lg5 lo₅ li₅ lp₅ a₅
          ls lw lw0 lo₆ li₆ a₆ lu lpl)) K A stk P) := by
  have hT := hL.target
  intro i
  induction i with
  | zero =>
    intro j hj A P hA h
    obtain rfl : j = 4 := by omega
    have hv := pv_cmpK (pv_rdL hT hA (by simp [rmNames]) hA.uni h.rv.unit lu0[0]! lu0[1]!) (o := .gt) rfl 0 [lu0[2]!, lu0[3]!]
    refine exec_while hv (fun h1 => by simp [cmpNum] at h1) fun _ => hk A P hA h
  | succ i ih =>
    intro j hj A P hA h
    have hj4 : j < 4 := by omega
    obtain ⟨hun, hu, hnv, hdg, h4, hmod, hdiv, hdig⟩ := loop_facts hj4 hn
    have hv := pv_cmpK (pv_rdL hT hA (by simp [rmNames]) hA.uni h.rv.unit lu0[0]! lu0[1]!) (o := .gt) rfl 0 [lu0[2]!, lu0[3]!]
    refine exec_while hv (fun _ => ?_) fun h0 => by
      have hc : cmpNum .gt ((1000 / 10 ^ j : Nat) : Int) 0 = true := by
        simp only [cmpNum, decide_eq_true_eq]; exact_mod_cast hun
      simp only [hc, ↓reduceIte] at h0
      exact absurd h0 (by decide)
    rw [show (6 - 2 * (j : Int)) = ((6 - 2 * j : Nat) : Int) by omega] at h
    have hl := placesText_len hn (j + 1)
    have hlen : (placesText n j).length + (digitText (6 - 2 * j) (n % 10 ^ (4 - j) / (1000 / 10 ^ j))).length ≤ 16 := by
      rw [hdig, ← List.length_append]
      show (placesText n (j + 1)).length ≤ 16
      omega
    refine exec_pass hL hA h hun hnv hu hdg (by omega) h4 hlen fun A' P' hA' h' => exec_nullWhile ?_
    refine ih (j + 1) (by omega) A' P' hA' ?_
    rw [hmod, hdiv, hdig, show ((6 - 2 * j : Nat) : Int) - 2 = 6 - 2 * ((j + 1 : Nat) : Int) by omega] at h'
    exact h'
end

/-! ### The specification -/

/-- **The memory `roman(n, buf)` returns in**, from the caller's `m`:
one keeping `m` with writes into `buf`'s block `bd` only, `buf` holding
`numeral n` in its first bytes. -/
def RmRet (bd : BlockId) (n : Nat) (m M : Mem) : Prop :=
  (∃ mc, WrIn bd m mc ∧ Keeps mc M) ∧ BufHas bd M (numeral n)

/-- **`roman(n, buf)` writes `n`'s numeral** (module documentation): for
the link and environment `L`, `E`, from `roman`'s entry, its parameters
bound on the caller's sound `m` (`rmEntry`) to `n < 4000` and the start
of `buf`'s block `bd`, `letters`' block `bl` holding the letters
(`LetBlock`) and `buf` a writable private block of at least 16 bytes
(`BufBlk`), a silent segment (`Exec`) to its return of the numeral's
length, the continuation receiving the activation this call returns in
(of which it may use `a'.fn = rmDecl`) and the continuation `k` whose
scopes `k.scopes` die at the return, and, once they are freed, a memory
`RmRet` relates to `m`, sound. -/
def RmSpec (L : Linked) (E : EnvSpec) (u bl : Nat) : Prop :=
  ∀ {Q : State → Prop} (n : Nat), n < 4000 → ∀ (m : Mem) (log : List Event) (stk : List Frame) (bd : BlockId),
    MemOK m → LetBlock bl m → BufBlk bd m →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = rmDecl → RmRet bd n m (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int ((numeral n).length : Int)) k a' stk m₂)) →
    Exec L E log Q (.stmt rmBody.body (.endBlock (List.range' m.next 2) .stop) (rmAct u m.next) stk
      (rmEntry L u m (n : Int) bd))

/-- **`roman`'s specification holds** at every link with `RmLink`, in
every environment. -/
theorem rmSpecOK {L : Linked} {E : EnvSpec} {u bl : Nat} (hL : RmLink L u bl) : RmSpec L E u bl := by
  intro Q n hn m log stk bd hok hlet hbuf hk
  have hT := hL.target
  have hn0 : -2 ^ 31 ≤ (n : Int) := by omega
  have hn1 : (n : Int) < 2 ^ 31 := by omega
  obtain ⟨hE, hEn, hEv, hEo⟩ := rmEntry_facts hT hn0 hn1 m bd
  have hokE : MemOK (rmEntry L u m n bd) := MemOK.pushArgs (rmArgs_fit hT hn0 hn1 bd) hok
  have hfr : ∀ {c' blk}, m.blocks c' = some blk → c' < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  have hbdl : bd < m.next := by obtain ⟨blk, hb, -⟩ := hbuf; exact hfr hb
  have hbll : bl < m.next := by obtain ⟨blk, hb, -⟩ := hlet; exact hfr hb
  obtain ⟨z₀, z₁, z₂, lu0, ld, lc, l9, l9c, lo₁, li₁, lo₂, li₂, lp₂, a₁, a₂, l4, l4c, lo₃, li₃, lo₄, li₄, lp₄, a₃, a₄,
    lg, lg5, lo₅, li₅, lp₅, a₅, ls, lw, lw0, lo₆, li₆, a₆, lu, lpl, r₁, r₂, hbody⟩ := rmBody_body
  rw [hbody]
  have hloc : ∀ x ∈ ["len", "place", "unit"], ∃ lv n al, (rmAct u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (rmAct u m.next).unit) (L.enums (rmAct u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, 4, 4, rfl, (rmLV_int (x := "len") hT (by simp)).obj.local _ _⟩
    · exact ⟨_, 4, 4, rfl, (rmLV_int (x := "place") hT (by simp)).obj.local _ _⟩
    · exact ⟨_, 4, 4, rfl, (rmLV_int (x := "unit") hT (by simp)).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal ?_
  have hA : RmA u m.next (rmBAct u m.next) := rmA_start
  have hcl : CellAt M₁ (m.next + 2) 4 4 := by
    simpa using hc₁ 0 (by decide) rfl ((rmLV_int (x := "len") hT (by simp)).obj.local _ _)
  have hcp : CellAt M₁ (m.next + 3) 4 4 := by
    have := hc₁ 1 (by decide) rfl ((rmLV_int (x := "place") hT (by simp)).obj.local _ _)
    simpa [Nat.add_assoc] using this
  have hcu : CellAt M₁ (m.next + 4) 4 4 := by
    have := hc₁ 2 (by decide) rfl ((rmLV_int (x := "unit") hT (by simp)).obj.local _ _)
    simpa [Nat.add_assoc] using this
  have hpriv : ∀ {X : Mem}, Pushed (rmEntry L u m n bd) X 3 → ∀ c', m.next + 2 ≤ c' → c' < m.next + 5 →
      ∀ blk, X.blocks c' = some blk → blk.shared = false := by
    intro X hX c' h1 h2 blk hb
    obtain ⟨blk', hb', hs, -⟩ := hX.new c' (by rw [hEn]; exact h1) (by rw [hEn]; bomega)
    rw [hb'] at hb; cases hb; exact hs
  -- `int len = 0, place = 6, unit = 1000;`
  refine exec_nullSeq (exec_initInt hA.len (hA.lv_eq (by simp [rmNames])) (rmLV_int (x := "len") hT (by simp)) hcl
    (pv_cK 0 z₀) (exec_nullSeq ?_))
  have hp₂ := hp₁.store (b := m.next + 2) (by rw [hEn]; bomega) 4 0
  refine exec_initInt hA.place (hA.lv_eq (by simp [rmNames])) (rmLV_int (x := "place") hT (by simp))
    (cellAt_storeMem_ne (by bomega) hcp) (pv_cK 6 z₁) (exec_nullSeq ?_)
  have hp₃ := hp₂.store (b := m.next + 3) (by rw [hEn]; bomega) 4 6
  refine exec_initInt hA.uni (hA.lv_eq (by simp [rmNames])) (rmLV_int (x := "unit") hT (by simp))
    (cellAt_storeMem_ne (by bomega) (cellAt_storeMem_ne (by bomega) hcu)) (pv_cK 1000 z₂) (exec_nullSeq ?_)
  have hp₄ := hp₃.store (b := m.next + 4) (by rw [hEn]; bomega) 4 1000
  generalize hF : storeMem (storeMem (storeMem M₁ (m.next + 2) 4 0) (m.next + 3) 4 6) (m.next + 4) 4 1000 = F
    at hp₄
  have hokF : MemOK F := by
    rw [← hF]
    refine ((hok₁.storeMem (hpriv hp₁ (m.next + 2) (by bomega) (by bomega)) 4 0).storeMem
      (hpriv hp₂ (m.next + 3) (by bomega) (by bomega)) 4 6).storeMem (hpriv hp₃ (m.next + 4) (by bomega) (by bomega)) 4 1000
  have hold : ∀ c, c < m.next + 2 → F.blocks c = (rmEntry L u m n bd).blocks c := fun c hc => hp₄.old c (by rw [hEn]; exact hc)
  have hold' : ∀ c, c < m.next → F.blocks c = m.blocks c := fun c hc => by rw [hold c (by bomega), hE.old c hc]
  have hfr₀ : RFr m bd 0 m (rmEntry L u m n bd) F F F :=
    ⟨.refl, hE, hp₄, Keeps.refl hokF.fresh, Pushed.refl F, hok.fresh, hokE.fresh, hokF, hokF, hok, hbdl, hbuf.priv⟩
  have hv₀ : RV m.next bd bl F n 6 1000 [] := {
    n := by rw [cellVal_eqB (hold _ (by bomega))]; exact hEv
    out := by rw [ptrCellAt_eqB (hold _ (by bomega))]; exact hEo
    len := by
      rw [← hF, cellVal_storeMem_ne (by bomega), cellVal_storeMem_ne (by bomega), cellVal_storeMem' hcl,
        RV.wrap4 (by omega) (by omega)]
      rfl
    place := by
      rw [← hF, cellVal_storeMem_ne (by bomega), cellVal_storeMem' (cellAt_storeMem_ne (by bomega) hcp),
        RV.wrap4 (by omega) (by omega)]
    unit := by
      rw [← hF, cellVal_storeMem' (cellAt_storeMem_ne (by bomega) (cellAt_storeMem_ne (by bomega) hcu)),
        RV.wrap4 (by omega) (by omega)]
    lets := hlet.of_blocks (hold' _ hbll)
    buf := hbuf.of_blocks (hold' _ hbdl)
    has := fun i hi => by simp at hi
    bdb := hbdl
    blb := hbll }
  have hLS : LS m bd bl F ((n % 10 ^ (4 - 0) : Nat) : Int) (6 - 2 * ((0 : Nat) : Int)) ((1000 / 10 ^ 0 : Nat) : Int)
      (placesText n 0) := by
    rw [show n % 10 ^ (4 - 0) = n by simp; omega]
    exact ⟨m, _, F, hfr₀, hv₀⟩
  refine exec_rmLoop hL hn (fun A P hA' h => exec_nullSeq ?_) 4 0 rfl _ _ hA hLS
  -- `return len;`
  refine exec_ret (pv_rdL hT hA' (by simp [rmNames]) hA'.len h.rv.len r₁ r₂) ?_
  obtain ⟨mc, E₁, F₁, hf, hv⟩ := h
  obtain ⟨hK, hokX⟩ := hf.ret
  have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock (List.range' (m.next + 2) ["len", "place", "unit"].length)
      (.endBlock (List.range' m.next 2) .stop))).scopes =
      (M'.freeAll (List.range' (m.next + 2) 3)).freeAll (List.range' m.next 2) := fun M' => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, List.length_cons, List.length_nil]
  refine hk _ P _ hA'.fn ?_ (by rw [hsc]; exact hokX)
  rw [hsc]
  refine ⟨⟨mc, hf.wr, hK⟩, fun i hi => ?_⟩
  have hbd : ((P.freeAll (List.range' (m.next + 2) 3)).freeAll (List.range' m.next 2)).blocks bd = P.blocks bd := by
    rw [freeAll_blocks_notMem _ _ (by simp only [List.mem_range'_1]; have := hbdl; bomega),
      freeAll_blocks_notMem _ _ (by simp only [List.mem_range'_1]; have := hbdl; bomega)]
  rw [cellValAt_eqB hbd]
  exact hv.has i hi

end TrackerTheorems.Roman
