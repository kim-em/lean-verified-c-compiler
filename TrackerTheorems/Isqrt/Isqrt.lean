/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.IsqrtFacts
import TrackerTheorems.Isqrt.Model
import TrackerTheorems.Logic.Bits

/-!
# `isqrt(n)` returns `isqrtN n`

`IsqrtSpec`: from `isqrt`'s entry for a call `isqrt(n)`, `n < 2 ^ 63`,
every execution returns `isqrtN n` (`Model.lean`), silently, in a memory
that keeps the caller's (`Keeps`) once the frame dies, and sound.
`isqrtSpecOK` proves it.

The body's block allocates `x` and `y` (C17 6.2.4p6) and stores `n` and
`(n + 1) / 2` in them: `n + 1` does not wrap (6.2.5p9), as `n < 2 ^ 63`.
For `n < 2` the body returns `n`, which is `isqrtN n`. Otherwise the
loop's invariant (`IS`, `i_loop`, by induction on a bound of `x`'s value)
is that `x` and `y` hold estimates `x` and `y`, `1 ≤ x ≤ n` and
`1 ≤ y`, from which the iteration with fuel `x` gives `isqrtN n`
(`newton n x x y = isqrtN n`); the memory sound, and the entry's with
the blocks of `x` and `y` pushed and written since, kept
(`Pushed E₀ E 2`, `Keeps E P`). The test `y < x` (C17 6.5.8p6) ends the
loop when `y ≥ x`, where the iteration's result is `x`
(`newton_stop`); a pass with `y < x` stores `y` in `x`, then
`(y + n / y) / 2` in `y`, with no division by zero (`y ≥ 1`, 6.5.5p5)
and no wrap (`y + n / y ≤ 2 * n`), so the pass keeps the invariant for
the next estimates (`newton_step`, `newton_next_pos`), and `x` is
smaller. At either `return`, the blocks of `x` and `y` die, then `n`'s
(6.2.4p2), and the memory keeps the caller's (`IS.ret`).
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem wrap_ulong {v : Nat} (h : v < 2 ^ 64) : wrapInt false 8 (v : Int) = (v : Int) := by
  simp [wrapInt]; omega

/-- **`isqrt`'s state in its body's block**, for the entry memory `E₀`
and `n`'s block `b`: `n`, `x` and `y` holding `n`, `x` and `y` (module
documentation). -/
structure IS (E₀ : Mem) (b : BlockId) (n x y : Nat) (P : Mem) : Prop where
  ok : MemOK P
  fr : ∃ E, Pushed E₀ E 2 ∧ Keeps E P
  cn : cellVal P b 8 false 8 = some (n : Int)
  cx : cellVal P (b + 1) 8 false 8 = some (x : Int)
  cy : cellVal P (b + 2) 8 false 8 = some (y : Int)

section
variable {E₀ P : Mem} {b : BlockId} {n x y : Nat}

/-- The blocks of `x` and `y` are private. -/
theorem IS.priv (hn : E₀.next = b + 1) (h : IS E₀ b n x y P) {c : BlockId} (h1 : b + 1 ≤ c) (h2 : c < b + 3) :
    ∀ blk, P.blocks c = some blk → blk.shared = false := by
  obtain ⟨E, hE, hK⟩ := h.fr
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := hE.new c (by rw [hn]; exact h1) (by rw [hn]; bomega)
  rw [hK.old c (by rw [hE.next, hn]; bomega), hb'] at hb
  cases hb; exact hs

/-- **The frame's end**: the blocks of `x` and `y` die, then `n`'s; the
memory keeps the caller's `m` and is sound. -/
theorem IS.ret {m : Mem} (hf : VerifiedCC.Logic.Mem.Fresh m) (hf₀ : VerifiedCC.Logic.Mem.Fresh E₀)
    (hE₀ : Pushed m E₀ 1) (h : IS E₀ m.next n x y P) :
    Keeps m (P.freeAll (List.range' (m.next + 1) 2 ++ (List.range' m.next 1 ++ []))) ∧
      MemOK (P.freeAll (List.range' (m.next + 1) 2 ++ (List.range' m.next 1 ++ []))) := by
  obtain ⟨E, hE, hK⟩ := h.fr
  have hn : E₀.next = m.next + 1 := hE₀.next
  rw [List.append_nil]
  refine ⟨?_, ?_⟩
  · rw [freeAll_append]
    have h₁ := Keeps.callN hf₀ hE hK
    rw [hn] at h₁
    exact Keeps.callN hf hE₀ h₁
  · obtain ⟨blk, hb, hc⟩ := cellAt_of_cellVal h.cn
    obtain ⟨blk', hb', hc'⟩ := cellAt_of_cellVal h.cx
    obtain ⟨blk'', hb'', hc''⟩ := cellAt_of_cellVal h.cy
    have e : List.range' (m.next + 1) 2 ++ List.range' m.next 1 = [m.next + 1, m.next + 2, m.next] := by
      simp [List.range', Nat.add_assoc]
    rw [e]
    refine h.ok.freeAll_alive (by simp <;> bomega) fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨blk', hb', hc'.2.1⟩
    · exact ⟨blk'', hb'', hc''.2.1⟩
    · exact ⟨blk, hb, hc.2.1⟩
end

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {E₀ : Mem} {b : BlockId}
  {K : Cont} {stk : List Frame} {lw l₁ l₂ ln : List SrcPos}

/-- **`isqrt`'s loop** (module documentation): from the test with `x`
and `y` holding estimates `x < N` and `y` from which the iteration gives
`R`, the loop ends with `x` holding `R`, and the continuation `hk` goes
on. -/
theorem i_loop (hT : L.target = Target.x86_64_linux) (hn₀ : E₀.next = b + 1) {n R : Nat} (hn2 : 2 ≤ n)
    (hn : n < 2 ^ 63)
    (hk : ∀ A P y, IA u b A → IS E₀ b n R y P → Exec L E log Q (.stmt .null K A stk P)) :
    ∀ (N x y : Nat), x < N → 1 ≤ x → x ≤ n → 1 ≤ y → y < 2 ^ 64 → newton n x x y = R → ∀ A P, IA u b A →
      IS E₀ b n x y P → Exec L E log Q (.stmt (.while (yLtX lw) (passS l₁ l₂ ln)) K A stk P) := by
  intro N
  induction N with
  | zero => intro x y h; omega
  | succ N ih =>
    intro x y hxN hx1 hxn hy1 hy64 hR A P hA hS
    by_cases hyx : y < x
    · refine exec_while (pv_yLtX hT hA hS.cx hS.cy lw) (fun _ => ?_) fun h => by simp [hyx] at h
      refine exec_block_nil (exec_nullSeq ?_)
      -- `x = y;`
      have hasg₁ : Asg ⟨L, A⟩ P (lvU "x" l₁[0]!) (rdU "y" l₁[1]! l₁[2]!) (b + 1) 8 false 8 (y : Int) :=
        ⟨⟨.local "x", tULong, l₁[0]!, rfl, by simpa [refBlock] using hA.x, rfl, hA.declVol (by simp [iNames]),
          access_ulong hT⟩, cellAt_of_cellVal hS.cx, pv_y hT hA hS.cy _ _⟩
      refine exec_assignStmt hasg₁ (exec_nullSeq ?_)
      generalize hM₁ : storeMem P (b + 1) 8 (y : Int) = M₁
      have hok₁ : MemOK M₁ := hM₁ ▸ hS.ok.storeMem (hS.priv hn₀ (by bomega) (by bomega)) 8 _
      have hcn₁ : cellVal M₁ b 8 false 8 = some (n : Int) := by
        rw [← hM₁, cellVal_storeMem_ne (by bomega)]; exact hS.cn
      have hcx₁ : cellVal M₁ (b + 1) 8 false 8 = some (y : Int) := by
        rw [← hM₁, cellVal_storeMem' (cellAt_of_cellVal hS.cx), wrap_ulong hy64]
      have hcy₁ : cellVal M₁ (b + 2) 8 false 8 = some (y : Int) := by
        rw [← hM₁, cellVal_storeMem_ne (by bomega)]; exact hS.cy
      -- `y = (x + n / x) / 2;`
      have hyn : y < n := by omega
      have h64 : y + n / y < 2 ^ 64 := by have := Nat.div_le_self n y; omega
      have hy' : (y + n / y) / 2 < 2 ^ 64 := by omega
      have hasg₂ : Asg ⟨L, A⟩ M₁ (lvU "y" l₂[0]!) (nextE ln) (b + 2) 8 false 8 (((y + n / y) / 2 : Nat) : Int) :=
        ⟨⟨.local "y", tULong, l₂[0]!, rfl, by simpa [refBlock] using hA.y, rfl, hA.declVol (by simp [iNames]),
          access_ulong hT⟩, cellAt_of_cellVal hcy₁, pv_next hT hA hcn₁ hcx₁ (by omega) h64 ln⟩
      refine exec_assignStmt hasg₂ (exec_nullSeqEnd (exec_nullEnd (exec_nullWhile ?_)))
      generalize hM₂ : storeMem M₁ (b + 2) 8 (((y + n / y) / 2 : Nat) : Int) = M₂
      rw [show M₂.freeAll [] = M₂ from rfl]
      have hok₂ : MemOK M₂ := hM₂ ▸ hok₁.storeMem (fun blk hb' => hS.priv hn₀ (c := b + 2) (by bomega) (by bomega) blk
        (by rw [← hM₁, storeMem_blocks_ne (by bomega)] at hb'; exact hb')) 8 _
      refine ih y ((y + n / y) / 2) (by omega) hy1 (by omega) (newton_next_pos hn2 hy1) hy'
        (by rw [← hR, newton_step hyx]) _ _ hA ⟨hok₂, ?_, ?_, ?_, ?_⟩
      · obtain ⟨E', hE, hK⟩ := hS.fr
        refine ⟨storeMem (storeMem E' (b + 1) 8 (y : Int)) (b + 2) 8 (((y + n / y) / 2 : Nat) : Int),
          (hE.store (by rw [hn₀]; bomega) _ _).store (by rw [hn₀]; bomega) _ _, ?_⟩
        rw [← hM₂, ← hM₁]
        exact (hK.storeMem (by rw [hE.next, hn₀]; bomega) 8 _).storeMem
          (by rw [storeMem_next, hE.next, hn₀]; bomega) 8 _
      · rw [← hM₂, cellVal_storeMem_ne (by bomega)]; exact hcn₁
      · rw [← hM₂, cellVal_storeMem_ne (by bomega)]; exact hcx₁
      · rw [← hM₂, cellVal_storeMem' (cellAt_of_cellVal hcy₁), wrap_ulong hy']
    · refine exec_while (pv_yLtX hT hA hS.cx hS.cy lw) (fun h => by simp [hyx] at h) fun _ => ?_
      rw [newton_stop hx1 hyx] at hR
      subst hR
      exact hk A P y hA hS
end

/-! ### The specification -/

/-- **`isqrt(n)` returns `isqrtN n`** (module documentation): for the
link and environment `L`, `E`, from `isqrt`'s entry, its parameter bound
on the caller's sound `m` (`iEntry`) to `n < 2 ^ 63`, a silent segment
(`Exec`) to its return of `isqrtN n`, the continuation receiving the
activation this call returns in (of which it may use `a'.fn = iDecl`)
and the continuation `k` (whose scopes `k.scopes` die at the return),
and, once they are freed, a memory that keeps `m` and is sound. -/
def IsqrtSpec (L : Linked) (E : EnvSpec) (u : Nat) : Prop :=
  ∀ {Q : State → Prop} (n : Nat), n < 2 ^ 63 →
    ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = iDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (isqrtN n : Nat)) k a' stk m₂)) →
    Exec L E log Q (.stmt iBody.body (.endBlock (List.range' m.next 1) .stop) (iAct u m.next) stk (iEntry L u m n))

/-- **`isqrt`'s specification holds** at every x86-64 link, in every
environment. -/
theorem isqrtSpecOK {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux) : IsqrtSpec L E u := by
  intro Q n hn m log stk hok hk
  have hn64 : n < 2 ^ 64 := by omega
  obtain ⟨hE, hEn, hcn⟩ := iEntry_facts (u := u) hT hn64 m
  have hokE : MemOK (iEntry L u m n) := MemOK.pushArgs (iArgs_fit hT hn64) hok
  obtain ⟨lx₁, lx₂, ly, lc, lw, l₁, l₂, ln, rn₁, rn₂, r₁, r₂, hbody⟩ := iBody_body
  rw [hbody]
  -- The block: `x` and `y` allocated.
  have hloc : ∀ z ∈ ["x", "y"], ∃ lv n al, (iAct u m.next).localVar z = some lv ∧
      LocalObj L.target (L.comps (iAct u m.next).unit) (L.enums (iAct u m.next).unit) lv n al := by
    intro z hz
    have hz' : z ∈ iNames := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> simp [iNames]
    exact ⟨_, 8, 8, iAct_localVar hz', (iLV_int hT hz').obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal (exec_nullSeq ?_)
  have hA : IA u m.next (iBAct u m.next) := iA_start
  have hcx : CellAt M₁ (m.next + 1) 8 8 := by
    simpa using hc₁ 0 (by decide) (iAct_localVar (by simp [iNames])) ((iLV_int hT (by simp [iNames])).obj.local _ _)
  have hcy : CellAt M₁ (m.next + 2) 8 8 := by
    have := hc₁ 1 (by decide) (iAct_localVar (by simp [iNames])) ((iLV_int hT (by simp [iNames])).obj.local _ _)
    simpa [Nat.add_assoc] using this
  have hcn₁ : cellVal M₁ m.next 8 false 8 = some (n : Int) := by
    rw [cellVal_eqB (hp₁.old _ (by rw [hEn]; bomega))]; exact hcn
  have hpriv : ∀ c, m.next + 1 ≤ c → c < m.next + 3 → ∀ blk, M₁.blocks c = some blk → blk.shared = false := by
    intro c h1 h2 blk hb
    obtain ⟨blk', hb', hs, -⟩ := hp₁.new c (by rw [hEn]; exact h1) (by rw [hEn]; simp; bomega)
    rw [hb] at hb'; cases hb'; exact hs
  -- `unsigned long x = n, y = (n + 1) / 2;`
  refine exec_initInt hA.x (hA.lv_eq (by simp [iNames])) (iLV_int hT (by simp [iNames])) hcx
    (pv_n hT hA hcn₁ lx₁ lx₂) (exec_nullSeq ?_)
  generalize hM₂ : storeMem M₁ (m.next + 1) 8 (n : Int) = M₂
  have hcn₂ : cellVal M₂ m.next 8 false 8 = some (n : Int) := by
    rw [← hM₂, cellVal_storeMem_ne (by bomega)]; exact hcn₁
  have hcy₂ : CellAt M₂ (m.next + 2) 8 8 := by
    rw [← hM₂]; exact cellAt_eqB (storeMem_blocks_ne (by bomega)) hcy
  refine exec_initInt hA.y (hA.lv_eq (by simp [iNames])) (iLV_int hT (by simp [iNames])) hcy₂
    (pv_y0 hT hA hcn₂ (by omega) ly) (exec_nullSeq ?_)
  generalize hM₃ : storeMem M₂ (m.next + 2) 8 (((n + 1) / 2 : Nat) : Int) = M₃
  have hS : IS (iEntry L u m n) m.next n n ((n + 1) / 2) M₃ := by
    have hfr : VerifiedCC.Logic.Mem.Fresh M₃ := by
      rw [← hM₃, ← hM₂]; exact fresh_storeMem (fresh_storeMem hok₁.fresh _ _ _) _ _ _
    refine ⟨?_, ⟨M₃, ?_, Keeps.refl hfr⟩, ?_, ?_, ?_⟩
    · rw [← hM₃, ← hM₂]
      exact (hok₁.storeMem (hpriv (m.next + 1) (by bomega) (by bomega)) 8 _).storeMem (fun blk hb => hpriv (m.next + 2)
        (by bomega) (by bomega) blk
          (by rw [storeMem_blocks_ne (show m.next + 2 ≠ m.next + 1 by bomega)] at hb; exact hb)) 8 _
    · rw [← hM₃, ← hM₂]
      exact (hp₁.store (b := m.next + 1) (by rw [hEn]; bomega) _ _).store (b := m.next + 2) (by rw [hEn]; bomega) _ _
    · rw [← hM₃, cellVal_storeMem_ne (by bomega)]; exact hcn₂
    · rw [← hM₃, cellVal_storeMem_ne (by bomega), ← hM₂, cellVal_storeMem' hcx, wrap_ulong hn64]
    · rw [← hM₃, cellVal_storeMem' hcy₂, wrap_ulong (by omega)]
  have hret : ∀ {x y : Nat} {P : Mem}, IS (iEntry L u m n) m.next n x y P → ∀ rest : List Stmt,
      Keeps m (P.freeAll (Cont.seq rest (.endBlock (List.range' (m.next + 1) ["x", "y"].length)
        (.endBlock (List.range' m.next 1) .stop))).scopes) ∧
      MemOK (P.freeAll (Cont.seq rest (.endBlock (List.range' (m.next + 1) ["x", "y"].length)
        (.endBlock (List.range' m.next 1) .stop))).scopes) := fun h _ => h.ret hok.fresh hokE.fresh hE
  -- `if (n < 2) return n;`
  refine exec_ite (pv_nLt2 hT hA hS.cn lc) (fun h2 => ?_) fun h2 => exec_nullSeq ?_
  · have hn2 : n < 2 := by
      rcases Nat.lt_or_ge n 2 with h | h
      · exact h
      · simp [Nat.not_lt.2 h] at h2
    have hv : isqrtN n = n := by simp [isqrtN, hn2]
    refine exec_ret (pv_n hT hA hS.cn rn₁ rn₂) ?_
    obtain ⟨hK, hokF⟩ := hret hS _
    have := hk _ M₃ (iBAct u m.next) rfl hK hokF
    rwa [hv] at this
  -- The loop, then `return x;`.
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · simp [h] at h2
    · exact h
  refine i_loop hT hEn hn2 hn (R := isqrtN n) (fun A P y hA' hS' => ?_) (n + 1) n ((n + 1) / 2) (by omega)
    (by omega) (Nat.le_refl _) (by omega) (by omega) (by simp [isqrtN, show ¬ n < 2 by omega]) _ _ hA hS
  refine exec_nullSeq (exec_ret (pv_x hT hA' hS'.cx r₁ r₂) ?_)
  obtain ⟨hK, hokF⟩ := hret hS' _
  exact hk _ P A hA'.fn hK hokF

end TrackerTheorems.Isqrt
