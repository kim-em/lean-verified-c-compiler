/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.MainForms

/-!
# `print_ulong((unsigned long)fib(i))` up to the call of `print_ulong`

From the statement's expression, every execution makes the call
`fib(i)` (`body_spec`) and reaches the call of `print_ulong` ready to be
made, its argument `fib i`, the memory kept (`exec_puCall`).
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### A frame for a call of `fib` -/

/-- The end of the block `b` as `pl` places it, if any. -/
def blkEnd (m : Mem) (pl : BlockId → Nat) (b : BlockId) : Nat :=
  match m.blocks b with
  | some blk => pl b + blk.size
  | none => 0

/-- The blocks below `n` end below some bound. -/
theorem bound_below (m : Mem) (pl : BlockId → Nat) :
    ∀ n, ∃ B, ∀ b blk, b < n → m.blocks b = some blk → pl b + blk.size ≤ B
  | 0 => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨B, hB⟩ := bound_below m pl n
    refine ⟨B + blkEnd m pl n, fun b blk hb h => ?_⟩
    by_cases e : b = n
    · subst e
      have : blkEnd m pl b = pl b + blk.size := by simp [blkEnd, h]
      omega
    · have := hB b blk (by bomega) h; omega

theorem exists_below {m : Mem} (hf : VerifiedCC.Logic.Mem.Fresh m) (pl : BlockId → Nat) :
    ∃ X, Below m pl X ∧ X % 16 = 0 ∧ 0 < X := by
  obtain ⟨B, hB⟩ := bound_below m pl m.next
  refine ⟨16 * (B + 1), fun b blk h _ => ?_, by omega, by omega⟩
  have hb : b < m.next := Nat.lt_of_not_le fun hle => by rw [hf b hle] at h; cases h
  have := hB b blk hb h; omega

/-- The live block of `fib`. -/
abbrev FibBlock (u : Nat) (bf : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "fib"

/-- **A memory that is `MemOK` is one to call `fib` in.** -/
theorem pre_of_memOK {L : Linked} {u bf N : Nat} (hL : Link L u bf N) {m : Mem} (hok : MemOK m)
    (hfb : FibBlock u bf m) (hN : N ≤ m.next) : ∃ pl X, Pre u bf N m pl X := by
  obtain ⟨pl, hc⟩ := hok.minv.consistent
  obtain ⟨X, hb, h16, h0⟩ := exists_below hok.fresh pl
  exact ⟨pl, X, hc, hok.fresh, hok.clocked, hb, (fun c hc' => by rw [hok.cons] at hc'; cases hc'), hN, hfb,
    hL.globals _ _ hL.resolve, h16, h0⟩

/-- `main`'s variables read alike after a call. -/
theorem readsAlike_main {L : Linked} {u bf N : Nat} (hL : Link L u bf N) {bi : BlockId} {m₁ m₂ : Mem}
    (hk : Keeps m₁ m₂) (hbi : bi < m₁.next) (hN : N ≤ m₁.next) : ReadsAlike (mCtx L u bi) m₂ m₁ := by
  refine readsAlike_of_cells fun r b' hr n s al => hk.cellVal ?_ n s al
  cases r with
  | «local» x =>
    simp only [refBlock, mainAct, Act.bind, Act.start] at hr
    split at hr
    · cases hr; exact hbi
    · cases hr
  | global g nm =>
    cases nm with
    | none => exact Nat.lt_of_lt_of_le (hL.globals g b' hr) hN
    | some _ => cases hr

/-! ### The statement's expression -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bf bp N : Nat} {bi : BlockId} {j : Nat}
  {fnT pT gnT gT : QualType} {l : List SrcPos} {a b c : SrcPos} {K : Cont} {stk : List Frame}

/-- **Up to the call of `print_ulong`** (module documentation). -/
theorem exec_puCall (hL : Link L u bf N) (hresp : L.resolve u "print_ulong" = some bp) (hj : j ≤ 38)
    {m₀ : Mem} (hok₀ : MemOK m₀) (hc₀ : cellVal m₀ bi 4 true 4 = some (j : Int)) (hbi : bi < m₀.next)
    (hfb : FibBlock u bf m₀) (hN : N ≤ m₀.next) :
    Exec L E log (fun s => ∃ m' fpa, Reads fpa ∧ Keeps m₀ m' ∧ MemOK m' ∧
        s = .expr (puReady gnT a gT b (argF fnT pT l) bp (fib j) fpa) .discard K (mainAct u bi) stk m')
      (.expr (.src (puCallE fnT pT gnT gT l a b c)) .discard K (mainAct u bi) stk m₀) := by
  have hT := hL.target
  have hfb' : ∀ {m}, Keeps m₀ m → FibBlock u bf m := fun hk => by
    obtain ⟨blk, hb, ha, hkd⟩ := hfb; exact ⟨blk, hk.blocks_of hok₀.fresh hb, ha, hkd⟩
  have hcell : ∀ {m}, Keeps m₀ m → cellVal m bi 4 true 4 = some (j : Int) := fun hk => by
    rw [hk.cellVal hbi]; exact hc₀
  have hN' : ∀ {m : Mem}, Keeps m₀ m → N ≤ m.next := fun hk => Nat.le_trans hN hk.next_le
  refine exec_calls_stop (L := L) (E := E) (log := log) (c := .discard) (k := K) (a := mainAct u bi) (stk := stk)
    (fun m r => (Keeps m₀ m ∧ MemOK m) ∧ OutF L u bi bf bp j fnT pT gnT gT l a b c m r)
    (fun _ r => OutStop gnT gT fnT pT l a b bp j r) μo notAsm_discard ?_ ?_ ?_ ?_ ?_ m₀ _
    ⟨⟨Keeps.refl hok₀.fresh, hok₀⟩, .src⟩
  · rintro m r ⟨⟨hk, hok⟩, hf⟩ (hd | ⟨fpa, hfa, rfl⟩)
    · rw [hf.done] at hd; cases hd
    · exact .done ⟨m, fpa, hfa, hk, hok, rfl⟩
  · rintro m r ⟨⟨hk, hok⟩, hf⟩ hd hS
    have hrd := hf.redexes
    refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads hf.reads, ?_⟩
    intro fn args fty gen ty kids x e' hplug hkd _
    rcases hf.call_pos hT (hcell hk) hplug hkd with hS' | ⟨kf, fpa, -, hfa, rfl, rfl, he⟩
    · exact absurd hS' hS
    · obtain ⟨pl, X, hpre⟩ := pre_of_memOK hL hok (hfb' hk) (hN' hk)
      rw [he] at hplug
      obtain ⟨s, hs⟩ := fib_callStep_main (E := E) (log := log) (c := .discard) (k := K) (a := mainAct u bi)
        (stk := stk) hL hpre rfl (by omega) hfa hplug
      exact ⟨none, s, hs⟩
  · rintro m r ⟨⟨hk, hok⟩, hf⟩ hd hS
    have hnc := not_exprConflict_of_reads hf.reads
    rcases hf.progress hT (hcell hk) hS with ⟨r₀, x, r', hp₀, hb, hr⟩ | ⟨fpa, x, r', hp₀⟩
    · exact ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hb]; exact hp₀) hr⟩
    · rcases hf.call_pos hT (hcell hk) hp₀ (by simp [RExpr.done]) with hS' | ⟨kf, fpa', -, hfa, -, -, he⟩
      · exact absurd hS' hS
      · cases he
        obtain ⟨pl, X, hpre⟩ := pre_of_memOK hL hok (hfb' hk) (hN' hk)
        obtain ⟨s, hs⟩ := fib_callStep_main (E := E) (log := log) (c := .discard) (k := K) (a := mainAct u bi) (stk := stk)
          hL hpre rfl (by omega) hfa hp₀
        exact ⟨s, .call hnc hs hf.rmwOpen⟩
  · rintro m r ⟨⟨hk, hok⟩, hf⟩ hd hS r₀ x r' m' hp₀ hin hr
    obtain ⟨rfl, hf', hlt⟩ := hf.step hT (hcell hk) hj hL.resolve hresp hp₀ hin hr
    exact ⟨⟨⟨hk, hok⟩, hf'⟩, hlt⟩
  · rintro m r ⟨⟨hk, hok⟩, hf⟩ hd hS l' s hcs'
    obtain ⟨blk₀, hb₀, -, hk₀⟩ := hfb' hk
    have hint : CallsInternal L m r := by
      intro fn args fty gen ty kids x e' p vs fps b' blk hplug hv hnorm hb'
      rcases hf.call_pos hT (hcell hk) hplug (valsOf_done hv) with hS' | ⟨kf, fpa, -, hfa, rfl, rfl, he⟩
      · exact absurd hS' hS
      · cases he; simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        simp [Mem.norm] at hnorm; subst hnorm
        rw [hb₀] at hb'; cases hb'
        exact ⟨u, "fib", fibDecl, fibBody, hk₀, hL.defn, rfl, rfl⟩
    obtain ⟨rfl, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv,
      hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal hint hcs'
    refine ⟨rfl, ?_⟩
    rcases hf.call_pos hT (hcell hk) hplug (valsOf_done hv) with hS' | ⟨kf, fpa, hff, hfa, rfl, rfl, he⟩
    · exact absurd hS' hS
    cases he
    simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
    simp [Mem.norm] at hnorm; subst hnorm
    rw [hb₀] at hb'; cases hb'; rw [hk₀] at hkd; cases hkd; rw [hL.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_fib_inv hT (by omega) (by omega) hbind
    obtain ⟨pl, X, hpre⟩ := pre_of_memOK hL hok (hfb' hk) (hN' hk)
    refine (body_spec hL E log j (by omega) m pl X _ hpre).bind ?_
    rintro s ⟨m₂, rfl, hk₂', pl₂, hc₂, -⟩
    refine exec_retInternal (by simp [Passable, Val.Indet]) (fibDecl_noreturn L)
      ⟨_, _, .kid (i := 1) rfl (.kid (i := 0) rfl .here)⟩ ?_
    intro fp₀ e'' hpr
    rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁'', hpr₁, rfl⟩ | ⟨k₂'', hpr₂, rfl⟩
    · cases he
    · exact (hff.not_plugRet_hole hpr₁).elim
    rcases plugRet_single_eq hpr₂ with ⟨he, -⟩ | ⟨k₃, hpr₃, rfl⟩
    · cases he
    obtain ⟨he, rfl⟩ := plugRet_hole hpr₃; cases he
    have hsc : (retK m.next).scopes = [m.next] := by simp [Cont.scopes]
    rw [hsc]
    have hk3 : Keeps m (m₂.freeAll [m.next]) := Keeps.call hok.fresh hk₂'
    have hbi' : bi < m.next := Nat.lt_of_lt_of_le hbi hk.next_le
    refine .done (.inr ⟨_, _, rfl, ⟨⟨hk.trans hk3, hok.keeps hk3 ⟨pl₂, Keeps.call_consistent hk₂' hc₂⟩⟩,
      .op (hff.alike (readsAlike_main hL hk3 hbi' (hN' hk))) (.op (.val (reads_settleCall (by simpa using hfa))))⟩,
      ?_⟩)
    simp [μo, μ, μl]
end

end TrackerTheorems.Fib
