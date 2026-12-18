/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Frame

/-!
# `fib`'s body

**`fib` returns `fib n`** (`body_spec`): from a call with `n < 63` and
room for its stack slots, every execution of the body returns `fib n`,
keeping the caller's memory (`Keeps`) and a placement of it, by strong
induction on `n`. Its return expression runs by `exec_calls`, whose
calls are this theorem for `n - 1` and `n - 2`.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The continuation of `fib`'s `return`. -/
abbrev retK (b : BlockId) : Cont := .seq [] (.endBlock [] (.endBlock [b] .stop))

/-- **What a call of `fib` from `m` ends in**: its return of `fib n`, in
a memory that keeps the entry memory and has a placement agreeing with
the caller's. -/
def Post (L : Linked) (u : Nat) (m : Mem) (pl : BlockId → Nat) (X n : Nat) (stk : List Frame) (s : State) : Prop :=
  ∃ m₂, s = .ret (.int (fib n)) (retK m.next) (actOf u m.next) stk m₂ ∧ Keeps (entryMem L u m n) m₂ ∧
    ∃ pl₂, Consistent m₂ pl₂ ∧ ∀ b, b ≤ m.next → pl₂ b = plAt m pl X b

/-- The memory `m'` during the body of a call from `m`. -/
def Inv (L : Linked) (u : Nat) (m : Mem) (pl : BlockId → Nat) (X n : Nat) (m' : Mem) : Prop :=
  Keeps (entryMem L u m n) m' ∧
    ∃ pl', Consistent m' pl' ∧ Below m' pl' (X + 16) ∧ ∀ b, b ≤ m.next → pl' b = plAt m pl X b

section
variable {L : Linked} {u bf N : Nat} {m m' : Mem} {pl : BlockId → Nat} {X n : Nat}

theorem Inv.cell (hT : L.target = Target.x86_64_linux) (hn : n < 63) (h : Inv L u m pl X n m') :
    cellVal m' m.next 4 true 4 = some (n : Int) := by
  rw [h.1.cellVal (by rw [entry_next]; bomega), entry_cell hT (by omega) (by omega)]

theorem Inv.next (h : Inv L u m pl X n m') : m.next + 1 ≤ m'.next := by
  have := h.1.next_le; rw [entry_next] at this; exact this

theorem Inv.pre {pl' : BlockId → Nat} (hp : Pre u bf N m pl X) (hk : Keeps (entryMem L u m n) m')
    (hc : Consistent m' pl') (hb : Below m' pl' (X + 16)) : Pre u bf N m' pl' (X + 16) where
  cons := hc
  fresh := hk.fresh
  clocked := hk.clocked (entry_clocked hp.clocked _)
  below := hb
  consBelow := hk.consBelow (entry_consBelow hp.consBelow _)
  hN := by have := hk.next_le; rw [entry_next] at this; have := hp.hN; bomega
  fblk := by
    have hlt : bf < m.next := Nat.lt_of_lt_of_le hp.bfN hp.hN
    rw [hk.old bf (by rw [entry_next]; bomega), entry_blocks_ne _ (by bomega)]; exact hp.fblk
  bfN := hp.bfN
  align := by have := hp.align; omega
  pos := by have := hp.pos; omega

/-- The variables of the activation read alike after a call. -/
theorem readsAlike_call (hL : Link L u bf N) {b : BlockId} {m₁ m₂ : Mem} (hk : Keeps m₁ m₂) (hb : b < m₁.next)
    (hN : N ≤ m₁.next) : ReadsAlike (ctx L u b) m₂ m₁ := by
  refine readsAlike_of_cells fun r b' hr n s al => hk.cellVal ?_ n s al
  cases r with
  | «local» x =>
    simp only [refBlock, actOf, Act.bind, Act.start] at hr
    split at hr
    · cases hr; exact hb
    · cases hr
  | global g nm =>
    cases nm with
    | none => exact Nat.lt_of_lt_of_le (hL.globals g b' hr) hN
    | some _ => cases hr
end

theorem valsOf_done {kids : List RExpr} {vs : List Val} {fps : List Footprint} (h : valsOf kids = some (vs, fps)) :
    ∀ k ∈ kids, k.done.isSome := by
  induction kids generalizing vs fps with
  | nil => simp
  | cons k ks ih =>
    cases k <;> simp [valsOf] at h
    obtain ⟨vs', fps', h', -⟩ := h
    intro k hk
    simp at hk; rcases hk with rfl | hk
    · simp [RExpr.done]
    · exact ih h' k hk

/-! ### A call -/

section
variable {L : Linked} {u bf N : Nat} {n : Nat} {fnT pT : QualType}

theorem bindParams_fib (hT : L.target = Target.x86_64_linux) {m : Mem} {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31)
    (hpl : ∃ pl, Consistent (paramAlloc L (Act.start u fibDecl fibBody) m fibParam 4).1 pl) :
    BindParams L (Act.start u fibDecl fibBody) m fibBody.params.toList [.int v] (actOf u m.next) (entryMem L u m v)
      [m.next] := by
  rw [fibBody_params]
  have hev : entryVal L.target fibParam.incoming.ty fibParam.var.type.ty (.int v) = .int v := by
    rw [fibParam_incoming, fibParam_type]
    show Val.int (convInt L.target .int v) = _
    rw [convInt_int hT h0 h1]
  have := bindParams_one_exists (by rw [fibParam_type]; exact size_int hT) (by rw [fibParam_type]; exact access_int hT)
    hev (entry_cellAt hT) hpl
  rwa [fibParam_name] at this

theorem bindParams_fib_inv (hT : L.target = Target.x86_64_linux) {m : Mem} {v : Int} {a' : Act} {m'' : Mem}
    {bs : List BlockId} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31)
    (h : BindParams L (Act.start u fibDecl fibBody) m fibBody.params.toList [.int v] a' m'' bs) :
    bs = [m.next] ∧ a' = actOf u m.next ∧ m'' = entryMem L u m v := by
  rw [fibBody_params] at h
  have hev : entryVal L.target fibParam.incoming.ty fibParam.var.type.ty (.int v) = .int v := by
    rw [fibParam_incoming, fibParam_type]
    show Val.int (convInt L.target .int v) = _
    rw [convInt_int hT h0 h1]
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_one h (by rw [fibParam_type]; exact size_int hT)
    (by rw [fibParam_type]; exact access_int hT) hev (entry_cellAt hT)
  exact ⟨rfl, by rw [fibParam_name], rfl⟩

/-- **A ready call of `fib` has a step**: into the body, its parameter
placed at the next stack slot. -/
theorem callStep_exists (hL : Link L u bf N) {E : EnvSpec} {log : List Event} {r x e' : RExpr} {c : ExprCont}
    {k : Cont} {b : BlockId} {stk : List Frame} {m : Mem} {pl : BlockId → Nat} {Y : Nat}
    (hp : Pre u bf N m pl Y) (hfit : Y + 4 ≤ addrBound) {j : Nat} {ls : List SrcPos} {fpa : Footprint}
    (hjn : j ≤ n) (hn : n < 63) (hfa : Reads fpa) (hplug : Plug r (readyCall bf n fnT pT j ls fpa) x e') :
    ∃ s, CallStep L E log r c k (actOf u b) stk m none s := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole ([[], fpa].flatten))
  obtain ⟨blk, hblk, hal, hkd⟩ := hp.fblk
  have h0 : -2 ^ 31 ≤ (n : Int) - j := by omega
  have h1 : (n : Int) - j < 2 ^ 31 := by omega
  refine ⟨_, .internal hp' rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defn rfl hL.compat
    (.cons (.inl hL.argCompat) .nil) (fun v hv => by simp at hv; subst hv; simp [Passable, Val.Indet]) rfl
    (bindParams_fib hL.target h0 h1 (entry_alloc_consistent hp hfit))⟩
end

/-! ### The body -/

section
variable {L : Linked} {u bf N : Nat}

/-- **`fib`'s body returns `fib n`**: from a call in a memory `m` placed
by `pl` with its live blocks below the stack slot `X`, with room for
`n + 1` slots of 16 bytes, every execution of the body returns `fib n`
(`Post`). -/
theorem body_spec (hL : Link L u bf N) (E : EnvSpec) (log : List Event) (n : Nat) (hn : n < 63) :
    ∀ (m : Mem) (pl : BlockId → Nat) (X : Nat) (stk : List Frame), Pre u bf N m pl X →
      X + 16 * (n + 1) ≤ addrBound →
      Exec L E log (Post L u m pl X n stk)
        (.stmt fibBody.body (.endBlock [m.next] .stop) (actOf u m.next) stk (entryMem L u m n)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m pl X stk hp hroom
  have hT := hL.target
  obtain ⟨fnT, pT, l, ls₁, ls₂, he⟩ := fibE_shape'
  rw [fibBody_body]
  refine exec_block_nil (exec_nullSeq (only_retSome.exec ?_))
  rw [he]
  have hfit : X + 4 ≤ addrBound := by omega
  -- A ready call has a step.
  have hcs : ∀ m' r, Inv L u m pl X n m' ∧ FibS L u m.next bf n fnT pT ls₁ ls₂ l m' r →
      ∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
        (∀ k ∈ kids, k.done.isSome) → ∃ s, CallStep L E log r .ret (retK m.next) (actOf u m.next) stk m' none s := by
    rintro m' r ⟨hi, hf⟩ fn args fty gen ty kids x e' hplug hkd
    have hc := hi.cell hT hn
    obtain ⟨pl', hcons, hbel, -⟩ := hi.2
    have hpre := Inv.pre hp hi.1 hcons hbel
    obtain ⟨h2, fp, k, k', -, hk, rfl, rfl, hpk⟩ := hf.call_pos hplug
    rcases hk.call_pos hT hc hn hpk hkd with ⟨k₂, fpa, hfa, -, rfl, rfl, he'⟩ | ⟨k₁, fpa, hfa, -, rfl, rfl, he'⟩
    · cases he'; exact callStep_exists hL hpre (by omega) (by omega) hn hfa hplug
    · cases he'; exact callStep_exists hL hpre (by omega) (by omega) hn hfa hplug
  have key : ∀ m' r, Inv L u m pl X n m' ∧ FibS L u m.next bf n fnT pT ls₁ ls₂ l m' r →
      Exec L E log (fun s => ∃ m', s = .ret (.int (fib n)) (retK m.next) (actOf u m.next) stk m' ∧
        Inv L u m pl X n m') (.expr r .ret (retK m.next) (actOf u m.next) stk m') := by
    refine exec_calls (fun m' r => Inv L u m pl X n m' ∧ FibS L u m.next bf n fnT pT ls₁ ls₂ l m' r) μ notAsm_ret
      ?_ ?_ ?_ ?_ ?_
    · rintro m' r ⟨hi, hf⟩ hd
      obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hd
      rw [hf.done hfp]
      exact only_retV.exec (.done ⟨m', rfl, hi⟩)
    · rintro m' r ⟨hi, hf⟩ hd
      have hrd := hf.redexes hn
      refine ⟨hrd.plug, hrd.plugRet,
        not_exprConflict_of_reads (hf.reads fun fp he => by subst he; simp [RExpr.done] at hd), ?_⟩
      intro fn args fty gen ty kids x e' hplug hkd _
      obtain ⟨s, hs⟩ := hcs m' r ⟨hi, hf⟩ fn args fty gen ty kids x e' hplug hkd
      exact ⟨none, s, hs⟩
    · rintro m' r ⟨hi, hf⟩ hd
      have hnc := not_exprConflict_of_reads (hf.reads fun fp he => by subst he; simp [RExpr.done] at hd)
      rcases hf.progress hT (hi.cell hT hn) hn hd with ⟨r₀, x, r', hp₀, hb, hr⟩ | ⟨j, ls, fpa, x, r', hp₀⟩
      · exact ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hb]; exact hp₀) hr⟩
      · obtain ⟨s, hs⟩ := hcs m' r ⟨hi, hf⟩ _ _ _ _ _ _ x r' hp₀ (by simp [RExpr.done])
        exact ⟨s, .call hnc hs hf.rmwOpen⟩
    · rintro m' r ⟨hi, hf⟩ hd r₀ x r' m'' hp₀ hin hr
      obtain ⟨rfl, hf', hlt⟩ := hf.step hT (hi.cell hT hn) hn hL.resolve hp₀ hin hr
      exact ⟨⟨hi, hf'⟩, hlt⟩
    · rintro m' r ⟨hi, hf⟩ hd l s hcs'
      have hc := hi.cell hT hn
      obtain ⟨pl', hcons, hbel, hag⟩ := hi.2
      have hpre := Inv.pre hp hi.1 hcons hbel
      obtain ⟨blk₀, hblk₀, -, hkd₀⟩ := hpre.fblk
      have hint : CallsInternal L m' r := by
        intro fn args fty gen ty kids x e' p vs fps b' blk hplug hv hnorm hb'
        obtain ⟨h2, fp, k, k', hfp, hk, rfl, rfl, hpk⟩ := hf.call_pos hplug
        rcases hk.call_pos hT hc hn hpk (valsOf_done hv) with ⟨k₂, fpa, hfa, -, rfl, rfl, he'⟩ |
            ⟨k₁, fpa, hfa, -, rfl, rfl, he'⟩ <;>
        · cases he'
          simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
          simp [Mem.norm] at hnorm; subst hnorm
          rw [hblk₀] at hb'; cases hb'
          exact ⟨u, "fib", fibDecl, fibBody, hkd₀, hL.defn, rfl, rfl⟩
      obtain ⟨rfl, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv,
        hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal hint hcs'
      refine ⟨rfl, ?_⟩
      obtain ⟨h2, fp, k, k', hfp, hk, rfl, rfl, hpk⟩ := hf.call_pos hplug
      have hnx := hi.next
      have hsc : ∀ b : BlockId, (retK b).scopes = [b] := fun b => by simp [Cont.scopes]
      rcases hk.call_pos hT hc hn hpk (valsOf_done hv) with ⟨k₂, fpa, hfa, hk₂, rfl, rfl, he'⟩ |
          ⟨k₁, fpa, hfa, hk₁, rfl, rfl, he'⟩
      · cases he'
        simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        simp [Mem.norm] at hnorm; subst hnorm
        rw [hblk₀] at hb'; cases hb'
        rw [hkd₀] at hkd; cases hkd
        rw [hL.defn] at hdef; cases hdef
        obtain ⟨rfl, rfl, rfl⟩ := bindParams_fib_inv hT (by omega) (by omega) hbind
        have hcast : (((n - 1 : Nat) : Int)) = (n : Int) - 1 := by omega
        rw [← hcast]
        refine (ih (n - 1) (by omega) (by omega) m' pl' (X + 16) _ hpre (by omega)).bind ?_
        rintro s ⟨m₂, rfl, hk₂', pl₂, hc₂, hag₂⟩
        refine exec_retInternal (by simp [Passable, Val.Indet]) (fibDecl_noreturn L)
          ⟨_, _, .seqd (.kid (i := 0) rfl .here)⟩ ?_
        intro fp₀ e'' hpr
        rcases plugRet_seqd_inv hpr with ⟨he, -⟩ | ⟨k'', hpr', rfl⟩
        · cases he
        rcases plugRet_pair_eq hpr' with ⟨he, -⟩ | ⟨k₁'', hpr₁, rfl⟩ | ⟨k₂'', hpr₂, rfl⟩
        · cases he
        · obtain ⟨he, rfl⟩ := plugRet_hole hpr₁; cases he
          rw [hsc]
          have hk3 : Keeps m' (m₂.freeAll [m'.next]) := Keeps.call hi.1.fresh hk₂'
          refine .done (.inr ⟨_, _, rfl, ⟨⟨hi.1.trans hk3, pl₂, Keeps.call_consistent hk₂' hc₂,
            Keeps.below hk3 hbel fun b hb => ?_, fun b hb => ?_⟩,
            .hi h2 (.op (.val (reads_settleCall (by simpa using hfa)))
              (hk₂.alike (readsAlike_call hL hk3 (by bomega) hpre.hN))) (reads_settleCall hfp)⟩, ?_⟩)
          · rw [hag₂ b (by bomega)]; simp [plAt, show b ≠ m'.next by bomega]
          · rw [hag₂ b (by bomega)]; simp only [plAt, show b ≠ m'.next by bomega, ↓reduceIte]; exact hag b hb
          · simp [μ, μl]
        · exact (hk₂.not_plugRet_hole hpr₂).elim
      · cases he'
        simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        simp [Mem.norm] at hnorm; subst hnorm
        rw [hblk₀] at hb'; cases hb'
        rw [hkd₀] at hkd; cases hkd
        rw [hL.defn] at hdef; cases hdef
        obtain ⟨rfl, rfl, rfl⟩ := bindParams_fib_inv hT (by omega) (by omega) hbind
        have hcast : (((n - 2 : Nat) : Int)) = (n : Int) - 2 := by omega
        rw [← hcast]
        refine (ih (n - 2) (by omega) (by omega) m' pl' (X + 16) _ hpre (by omega)).bind ?_
        rintro s ⟨m₂, rfl, hk₂', pl₂, hc₂, hag₂⟩
        refine exec_retInternal (by simp [Passable, Val.Indet]) (fibDecl_noreturn L)
          ⟨_, _, .seqd (.kid (i := 1) rfl .here)⟩ ?_
        intro fp₀ e'' hpr
        rcases plugRet_seqd_inv hpr with ⟨he, -⟩ | ⟨k'', hpr', rfl⟩
        · cases he
        rcases plugRet_pair_eq hpr' with ⟨he, -⟩ | ⟨k₁'', hpr₁, rfl⟩ | ⟨k₂'', hpr₂, rfl⟩
        · cases he
        · exact (hk₁.not_plugRet_hole hpr₁).elim
        · obtain ⟨he, rfl⟩ := plugRet_hole hpr₂; cases he
          rw [hsc]
          have hk3 : Keeps m' (m₂.freeAll [m'.next]) := Keeps.call hi.1.fresh hk₂'
          refine .done (.inr ⟨_, _, rfl, ⟨⟨hi.1.trans hk3, pl₂, Keeps.call_consistent hk₂' hc₂,
            Keeps.below hk3 hbel fun b hb => ?_, fun b hb => ?_⟩,
            .hi h2 (.op (hk₁.alike (readsAlike_call hL hk3 (by bomega) hpre.hN))
              (.val (reads_settleCall (by simpa using hfa)))) (reads_settleCall hfp)⟩, ?_⟩)
          · rw [hag₂ b (by bomega)]; simp [plAt, show b ≠ m'.next by bomega]
          · rw [hag₂ b (by bomega)]; simp only [plAt, show b ≠ m'.next by bomega, ↓reduceIte]; exact hag b hb
          · simp [μ, μl]
  have hc₀ := entry_consistent (L := L) hp hfit n
  refine (key _ _ ⟨⟨Keeps.refl (entry_fresh hp.fresh _), plAt m pl X, hc₀.1, below_mono hc₀.2 (by omega),
    fun b _ => rfl⟩, .src⟩).mono ?_
  rintro s ⟨m', rfl, hk, pl', hc, -, hag⟩
  exact ⟨m', rfl, hk, pl', hc, hag⟩
end

end TrackerTheorems.Fib
