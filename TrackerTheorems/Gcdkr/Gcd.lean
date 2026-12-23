/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.GcdFacts
import TrackerTheorems.Logic.Bits

/-!
# `gcd(x, y)` returns `Nat.gcd x y`

`GcdSpec`: from `gcd`'s entry for a call `gcd(x, y)`, `x` and `y` below
`2 ^ 64`, every execution returns `Nat.gcd x y`, silently, in a memory
that keeps the caller's (`Keeps`) once the frame dies, and sound.
`gcdSpecOK` proves it.

The loop's invariant (`GS`, `g_loop`, by induction on a bound of `b`'s
value) is that `a` and `b` hold `x` and `y` with `Nat.gcd x y` the
greatest common divisor of the arguments, the memory sound and the
caller's with the two parameters' blocks pushed and written since, kept
(`Pushed m E 2`, `Keeps E P`: the blocks of past passes' `t` dead). The
test `b != 0` (C17 6.5.9p3) ends the loop at `y = 0`, where `x` is the
divisor (`Nat.gcd_zero_right`); a pass with `y ≠ 0` allocates `t` (C17
6.2.4p6), stores `x % y` in it (6.5.5p5: exact, `y ≠ 0`), then `y` in
`a` and `x % y` in `b`, and `t` dies at the block's end (6.2.4p2): the
writes of `a` and `b`, below the pushed `t`, can be made first on both
sides (`Pushed.storeMem`, `Keeps.storeMem`), so the pass keeps the
invariant for `(y, x % y)`, whose divisor is the same (Euclid,
`Nat.gcd_rec`) and whose `b` is smaller (`Nat.mod_lt`).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **`gcd`'s state between passes**, for a call from `m`: `a` and `b`
holding `x` and `y` (module documentation). -/
structure GS (m : Mem) (x y : Nat) (P : Mem) : Prop where
  ok : MemOK P
  fr : ∃ E, Pushed m E 2 ∧ Keeps E P
  ca : cellVal P m.next 8 false 8 = some (x : Int)
  cb : cellVal P (m.next + 1) 8 false 8 = some (y : Int)

/-- The parameters' blocks are private. -/
theorem GS.priv {m P : Mem} {x y : Nat} (h : GS m x y P) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 2) :
    ∀ blk, P.blocks c = some blk → blk.shared = false := by
  obtain ⟨E, hE, hK⟩ := h.fr
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := hE.new c h1 h2
  rw [hK.old c (by rw [hE.next]; exact h2), hb'] at hb
  cases hb; exact hs

theorem wrap_ulong {v : Nat} (h : v < 2 ^ 64) : wrapInt false 8 (v : Int) = (v : Int) := by
  simp [wrapInt]; omega

/-- The frame's end: `Keeps` of the caller's memory once the parameters'
blocks die, and sound. -/
theorem GS.ret {m P : Mem} {x y : Nat} (hf : VerifiedCC.Logic.Mem.Fresh m) (h : GS m x y P) :
    Keeps m (P.freeAll (List.range' m.next 2)) ∧ MemOK (P.freeAll (List.range' m.next 2)) := by
  obtain ⟨E, hE, hK⟩ := h.fr
  refine ⟨Keeps.callN hf hE hK, ?_⟩
  obtain ⟨blk, hb, hc⟩ := cellAt_of_cellVal h.ca
  obtain ⟨blk', hb', hc'⟩ := cellAt_of_cellVal h.cb
  have e : List.range' m.next 2 = [m.next, m.next + 1] := by simp [List.range']
  rw [e]
  exact h.ok.freeAll_two hb hc.2.1 hb' hc'.2.1 (by bomega)

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {m : Mem} {K : Cont}
  {stk : List Frame} {lc lr l₁ l₂ : List SrcPos}

/-- **`gcd`'s loop** (module documentation): from the test with `a` and
`b` holding `x` and `y`, `y < n`, of divisor `g`, the loop ends with `a`
holding `g` and `b` holding 0, and the continuation `hk` goes on. -/
theorem g_loop (hT : L.target = Target.x86_64_linux) {g : Nat}
    (hk : ∀ A P, GA u m.next A → GS m g 0 P → Exec L E log Q (.stmt .null K A stk P)) :
    ∀ (n x y : Nat), y < n → x < 2 ^ 64 → y < 2 ^ 64 → Nat.gcd x y = g → ∀ A P, GA u m.next A → GS m x y P →
      Exec L E log Q (.stmt (.while (bNe0 lc) (passS lr l₁ l₂)) K A stk P) := by
  intro n
  induction n with
  | zero => intro x y h; omega
  | succ n ih =>
    intro x y hyn hx hy hg A P hA hS
    by_cases hy0 : y = 0
    · subst hy0
      rw [Nat.gcd_zero_right] at hg; subst hg
      exact exec_while (pv_bNe0 hT hA hS.cb lc) (fun h => absurd rfl h) fun _ => hk A P hA hS
    refine exec_while (pv_bNe0 hT hA hS.cb lc) (fun _ => ?_) fun h => by simp [hy0] at h
    -- The pass's block: `t` allocated.
    have hloc : ∀ z ∈ ["t"], ∃ lv n al, A.localVar z = some lv ∧ LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv n al := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact ⟨_, 8, 8, hA.lv_eq (by simp [gNames]), (gLV_int hT (by simp [gNames])).obj.local _ _⟩
    obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hS.ok
    have hcD : CellAt M₁ P.next 8 8 := by
      simpa using hc₁ 0 (by decide) (hA.lv_eq (by simp [gNames])) ((gLV_int hT (by simp [gNames])).obj.local _ _)
    refine exec_block hal (exec_nullSeq ?_)
    have hPn : m.next + 2 ≤ P.next := by
      obtain ⟨E', hE, hK⟩ := hS.fr; have := hK.next_le; rw [hE.next] at this; exact this
    generalize hD : P.next = D at hcD hp₁ hPn
    have hA' : GA u m.next (bindFrom A ["t"] D) := hA.pass D
    have hold : ∀ c, c < D → M₁.blocks c = P.blocks c := fun c hc => hp₁.old c (by bomega)
    have hca₁ : cellVal M₁ m.next 8 false 8 = some (x : Int) := by rw [cellVal_eqB (hold _ (by bomega))]; exact hS.ca
    have hcb₁ : cellVal M₁ (m.next + 1) 8 false 8 = some (y : Int) := by
      rw [cellVal_eqB (hold _ (by bomega))]; exact hS.cb
    have hprivD : ∀ blk, M₁.blocks D = some blk → blk.shared = false := by
      intro blk hb
      obtain ⟨blk', hb', hs, -⟩ := hp₁.new D (by bomega) (by simp; bomega)
      rw [hb] at hb'; cases hb'; exact hs
    have hpriv₁ : ∀ c, m.next ≤ c → c < m.next + 2 → ∀ blk, M₁.blocks c = some blk → blk.shared = false :=
      fun c h1 h2 blk hb => hS.priv h1 h2 blk (by rw [← hold c (by bomega)]; exact hb)
    -- `unsigned long t = a % b;`
    have hxy : x % y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_of_lt (Nat.mod_lt _ (by omega))) hy
    refine exec_initInt pass_t (hA'.lv_eq (by simp [gNames])) (gLV_int hT (by simp [gNames])) hcD
      (pv_aRemB hT hA' hca₁ hcb₁ hy0 lr) (exec_nullSeq ?_)
    generalize hM₂ : storeMem M₁ D 8 ((x % y : Nat) : Int) = M₂
    have hok₂ : MemOK M₂ := hM₂ ▸ hok₁.storeMem hprivD 8 _
    have htv₂ : cellVal M₂ D 8 false 8 = some ((x % y : Nat) : Int) := by
      rw [← hM₂, cellVal_storeMem' hcD, wrap_ulong hxy]
    have hcb₂ : cellVal M₂ (m.next + 1) 8 false 8 = some (y : Int) := by
      rw [← hM₂, cellVal_storeMem_ne (by bomega)]; exact hcb₁
    have hca₂ : cellVal M₂ m.next 8 false 8 = some (x : Int) := by
      rw [← hM₂, cellVal_storeMem_ne (by bomega)]; exact hca₁
    -- `a = b;`
    have hasg₁ : Asg ⟨L, bindFrom A ["t"] D⟩ M₂ (lvU "a" l₁[0]!) (rdU "b" l₁[1]! l₁[2]!) m.next 8 false 8 (y : Int) :=
      ⟨⟨.local "a", tULong, l₁[0]!, rfl, by simpa [refBlock] using hA'.a, rfl, hA'.declVol (by simp [gNames]),
        access_ulong hT⟩, cellAt_of_cellVal hca₂,
        pv_rdU hT hA'.b (hA'.declVol (by simp [gNames])) hcb₂ _ _⟩
    refine exec_assignStmt hasg₁ (exec_nullSeq ?_)
    generalize hM₃ : storeMem M₂ m.next 8 (y : Int) = M₃
    have hok₃ : MemOK M₃ := hM₃ ▸ hok₂.storeMem (fun blk hb => hpriv₁ m.next (by bomega) (by bomega) blk
      (by rw [← hM₂, storeMem_blocks_ne (by bomega)] at hb; exact hb)) 8 _
    have htv₃ : cellVal M₃ D 8 false 8 = some ((x % y : Nat) : Int) := by
      rw [← hM₃, cellVal_storeMem_ne (by bomega)]; exact htv₂
    have hcb₃ : cellVal M₃ (m.next + 1) 8 false 8 = some (y : Int) := by
      rw [← hM₃, cellVal_storeMem_ne (by bomega)]; exact hcb₂
    have hca₃ : cellVal M₃ m.next 8 false 8 = some (y : Int) := by
      rw [← hM₃, cellVal_storeMem' (cellAt_of_cellVal hca₂), wrap_ulong hy]
    -- `b = t;`
    have hasg₂ : Asg ⟨L, bindFrom A ["t"] D⟩ M₃ (lvU "b" l₂[0]!) (rdU "t" l₂[1]! l₂[2]!) (m.next + 1) 8 false 8
        ((x % y : Nat) : Int) :=
      ⟨⟨.local "b", tULong, l₂[0]!, rfl, by simpa [refBlock] using hA'.b, rfl, hA'.declVol (by simp [gNames]),
        access_ulong hT⟩, cellAt_of_cellVal hcb₃,
        pv_rdU hT pass_t (hA'.declVol (by simp [gNames])) htv₃ _ _⟩
    refine exec_assignStmt hasg₂ (exec_nullSeqEnd (exec_nullEnd (exec_nullWhile ?_)))
    generalize hM₄ : storeMem M₃ (m.next + 1) 8 ((x % y : Nat) : Int) = M₄
    have hok₄ : MemOK M₄ := hM₄ ▸ hok₃.storeMem (fun blk hb => hpriv₁ (m.next + 1) (by bomega) (by bomega) blk
      (by rw [← hM₃, storeMem_blocks_ne (by bomega), ← hM₂, storeMem_blocks_ne (by bomega)] at hb; exact hb)) 8 _
    rw [show List.range' D ["t"].length = [D] from rfl]
    -- `t` dies; the next pass.
    have hDal : ∃ blk, M₄.blocks D = some blk ∧ blk.alive = true := by
      obtain ⟨blk, hb, hc⟩ := cellAt_of_cellVal htv₃
      exact ⟨blk, by rw [← hM₄, storeMem_blocks_ne (by bomega)]; exact hb, hc.2.1⟩
    obtain ⟨blkD, hbD, haD⟩ := hDal
    refine ih y (x % y) (by have := Nat.mod_lt x (Nat.pos_of_ne_zero hy0); omega) hy hxy
      (by rw [← hg, Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm]) _ _ hA' ⟨hok₄.freeAll_one hbD haD, ?_, ?_, ?_⟩
    · -- The frame: the writes of `a` and `b` made first, then `t`'s push and death.
      obtain ⟨E', hE, hK⟩ := hS.fr
      have hEn : E'.next = m.next + 2 := by rw [hE.next]
      have hp₂ : Pushed P M₂ 1 := by rw [← hM₂]; exact hp₁.store (by bomega) _ _
      have hp₄ : Pushed (storeMem (storeMem P m.next 8 (y : Int)) (m.next + 1) 8 ((x % y : Nat) : Int)) M₄ 1 := by
        rw [← hM₄, ← hM₃]
        exact (hp₂.storeMem (by bomega) 8 _).storeMem (by rw [storeMem_next]; bomega) 8 _
      have hfr₃ : VerifiedCC.Logic.Mem.Fresh (storeMem (storeMem P m.next 8 (y : Int)) (m.next + 1) 8
          ((x % y : Nat) : Int)) :=
        fresh_storeMem (fresh_storeMem hS.ok.fresh _ _ _) _ _ _
      have hK₄ := Keeps.callN hfr₃ hp₄ (Keeps.refl hok₄.fresh)
      rw [storeMem_next, storeMem_next, hD] at hK₄
      refine ⟨storeMem (storeMem E' m.next 8 (y : Int)) (m.next + 1) 8 ((x % y : Nat) : Int),
        (hE.store (by bomega) _ _).store (by bomega) _ _, ?_⟩
      exact ((hK.storeMem (by bomega) 8 _).storeMem (by rw [storeMem_next]; bomega) 8 _).trans hK₄
    · rw [cellVal_freeAll (by simp; bomega), ← hM₄, cellVal_storeMem_ne (by bomega)]; exact hca₃
    · rw [cellVal_freeAll (by simp; bomega), ← hM₄, cellVal_storeMem' (cellAt_of_cellVal hcb₃), wrap_ulong hxy]
end

/-! ### The specification -/

/-- **`gcd(x, y)` returns `Nat.gcd x y`** (module documentation): for
the link and environment `L`, `E`, from `gcd`'s entry, its parameters
bound on the caller's sound `m` (`gEntry`) to `x` and `y` below `2 ^ 64`,
a silent segment (`Exec`) to its return of `Nat.gcd x y`, the
continuation receiving the activation this call returns in (of which it
may use `a'.fn = gDecl`) and the continuation `k` (whose scopes
`k.scopes` die at the return), and, once they are freed, a memory that
keeps `m` and is sound. -/
def GcdSpec (L : Linked) (E : EnvSpec) (u : Nat) : Prop :=
  ∀ {Q : State → Prop} (x y : Nat), x < 2 ^ 64 → y < 2 ^ 64 →
    ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = gDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂)) →
    Exec L E log Q (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y))

/-- **`gcd`'s specification holds** at every x86-64 link, in every
environment. -/
theorem gcdSpecOK {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux) : GcdSpec L E u := by
  intro Q x y hx hy m log stk hok hk
  obtain ⟨hE, hEn, hca, hcb⟩ := gEntry_facts (u := u) hT hx hy m
  have hokE : MemOK (gEntry L u m x y) := MemOK.pushArgs (gArgs_fit hT hx hy) hok
  obtain ⟨lc, lr, l₁, l₂, r₁, r₂, hbody⟩ := gBody_body
  rw [hbody]
  refine exec_block_nil (exec_nullSeq ?_)
  refine g_loop hT (g := Nat.gcd x y) (fun A P hA hS => ?_) (y + 1) x y (by omega) hx hy rfl _ _ gA_start
    ⟨hokE, ⟨_, hE, Keeps.refl hokE.fresh⟩, hca, hcb⟩
  refine exec_nullSeq (exec_ret (pv_rdU hT hA.a (hA.declVol (by simp [gNames])) hS.ca r₁ r₂) ?_)
  obtain ⟨hK, hokF⟩ := hS.ret hok.fresh
  have hsc : P.freeAll (Cont.seq [] (.endBlock [] (.endBlock (List.range' m.next 2) .stop))).scopes =
      P.freeAll (List.range' m.next 2) := by simp [Cont.scopes]
  exact hk _ P A hA.fn (by rw [hsc]; exact hK) (by rw [hsc]; exact hokF)

end TrackerTheorems.Gcdkr
