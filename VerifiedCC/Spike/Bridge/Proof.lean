/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Reserved

/-!
# The memory bridge: the simulation

A lockstep backward simulation from `Flat.lts` to `lts`: every flat step is
matched by exactly one source step with the same label, unless the source
silently reaches undefined behaviour. The flat stack-exhaustion faults are
matched by the source `scope`, `call` and `callIn` steps (anything is
related to `fault`). A flat access to reserved stack bytes (`.wrong`) is
matched by source UB: those bytes hold no live block, so the program's
pointer is invalid, or the environment's access is outside exposed memory.
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

variable {ta : TA} {m : Mem}

/-! ### Expressions and locals -/

theorem LocRel.set {env : Locals} {env' : FLocals} (h : LocRel ta m env env') {v : Val} {w : BitVec 64}
    (hv : ValRel ta m v w) (x : Var) : LocRel ta m (env.set x v) (env'.set x w) := by
  intro y
  simp only [Locals.set, FLocals.set]
  split
  · exact hv
  · exact h y

theorem evalExpr_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') :
    ∀ (e : Expr) (v : Val), evalExpr env e = some v → ValRel ta m v (Flat.evalExpr env' e)
  | .const c, v, hv => by simp [evalExpr] at hv; subst hv; rfl
  | .var x, v, hv => by simp [evalExpr] at hv; subst hv; exact h x
  | .binop op a b, v, hv => by
    simp only [evalExpr] at hv
    cases ha : evalExpr env a with
    | none => simp [ha] at hv
    | some va =>
      cases hb : evalExpr env b with
      | none => simp [ha, hb] at hv
      | some vb =>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at hv
        cases va <;> cases vb <;> simp at hv
        subst hv
        have h1 := evalExpr_rel h a _ ha
        have h2 := evalExpr_rel h b _ hb
        simp only [ValRel] at h1 h2
        simp [ValRel, Flat.evalExpr, h1, h2]

theorem evalInt_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') {e : Expr} {v : BitVec 64}
    (hv : evalInt env e = some v) : Flat.evalExpr env' e = v := by
  simp only [evalInt] at hv
  split at hv
  · rename_i x hx; cases hv; exact evalExpr_rel h e _ hx
  · cases hv

/-- A condition's truth value is the flat machine's test for zero: an
integer is its own bits, and a pointer the source can test is null only if
its provenance is empty and its address is `0`; any other pointer the source
can test targets a placed block, whose address (one past the end included)
is nonzero and does not wrap. -/
theorem evalCond_rel {lo top sp : Nat} {f : FMem} (hI : Inv ta lo top sp m f) {env : Locals} {env' : FLocals}
    (h : LocRel ta m env env') {e : Expr} {r : Bool} (hc : evalCond env m e = some r) :
    (r = true ↔ Flat.evalExpr env' e ≠ 0) := by
  simp only [evalCond] at hc
  split at hc
  · rename_i v hv
    have := evalExpr_rel h e _ hv
    simp only [ValRel] at this
    rw [this]; cases hc; simp
  · rename_i p hv
    obtain ⟨t, ht, hw⟩ := evalExpr_rel h e _ hv
    rw [hw]
    -- A pointer with provenance targets a placed block, at a nonzero address.
    have hpos : ∀ b blk a, m.blocks b = some blk → ta b = some a → ∀ off, off ≤ blk.size →
        BitVec.ofNat 64 (a + off) ≠ 0 := by
      intro b blk a hb hta off hoff
      obtain ⟨a', hta', -, hpos, hlt⟩ := hI.placed b blk hb
      rw [hta] at hta'; cases hta'
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    cases p with
    | addr a =>
      simp only [Mem.norm, Mem.ptrTruth, Option.some.injEq] at hc
      simp only [PtrTgt] at ht
      subst ht hc
      simp
    | blk b off =>
      simp only [Mem.norm, Mem.ptrTruth] at hc
      split at hc
      · cases hc
        obtain ⟨blk, a, hb, hta, hoff, rfl⟩ := ht
        simpa using hpos b blk a hb hta off hoff
      · cases hc
    | amb b₁ b₂ i =>
      obtain ⟨blk₁, blk₂, a₁, -, hb₂, -, hta₂, -, -, -⟩ := ht
      have hr : r = true := by
        cases r
        · cases Mem.ptrTruth_norm_false hc
        · rfl
      subst hr
      simpa using hpos b₂ blk₂ t hb₂ hta₂ 0 (Nat.zero_le _)
  · cases hc

theorem evalPtr_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') {e : Expr} {p : Ptr}
    (hv : evalPtr env e = some p) : ∃ t, PtrTgt ta m p t ∧ Flat.evalExpr env' e = BitVec.ofNat 64 t := by
  simp only [evalPtr] at hv
  split at hv
  · rename_i x hx; cases hv; exact evalExpr_rel h e _ hx
  · cases hv

theorem mapM_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') :
    ∀ (args : List Expr) (vs : List Val), args.mapM (evalExpr env) = some vs →
      LRel (ValRel ta m) vs (args.map (Flat.evalExpr env'))
  | [], vs, hv => by simp at hv; subst hv; exact .nil
  | e :: es, vs, hv => by
    rw [List.mapM_cons] at hv
    cases he : evalExpr env e with
    | none => simp [he] at hv
    | some v =>
      cases hes : es.mapM (evalExpr env) with
      | none => simp [he, hes] at hv
      | some vs' =>
        simp [he, hes] at hv; subst hv
        exact .cons (evalExpr_rel h e v he) (mapM_rel h es vs' hes)

theorem mapM_length {α β : Type} {g : α → Option β} {l : List α} {bs : List β} (h : l.mapM g = some bs) :
    bs.length = l.length :=
  ((mapM_eq_some_iff g l bs).1 h).1

theorem foldl_set_rel : ∀ (ps : List Var) (vs : List Val) (ws : List (BitVec 64)) (env : Locals) (env' : FLocals),
    LRel (ValRel ta m) vs ws → LocRel ta m env env' →
    LocRel ta m ((ps.zip vs).foldl (fun env (x, v) => env.set x v) env)
      ((ps.zip ws).foldl (fun env (x, v) => env.set x v) env')
  | [], _, _, _, _, _, h => h
  | _ :: _, [], [], _, _, _, h => h
  | p :: ps, v :: vs, w :: ws, env, env', hr, h => by
    cases hr with
    | cons hvw hr => exact foldl_set_rel ps vs ws _ _ hr (h.set hvw p)
  | _ :: _, [], _ :: _, _, _, hr, _ => by cases hr
  | _ :: _, _ :: _, [], _, _, hr, _ => by cases hr

theorem bindParams_rel {ps : List Var} {vs : List Val} {ws : List (BitVec 64)}
    (hr : LRel (ValRel ta m) vs ws) : LocRel ta m (bindParams ps vs) (Flat.bindParams ps ws) :=
  foldl_set_rel ps vs ws _ _ hr fun _ => trivial

theorem lrel_int (args : List (BitVec 64)) : LRel (ValRel ta m) (args.map Val.int) args := by
  induction args with
  | nil => exact .nil
  | cons a as ih => exact .cons rfl ih

theorem ContRel.base_eq {sp base : Nat} {k : Cont} {k' : FCont} (h : ContRel ta m sp base k k') :
    k'.base = base := by
  induction h with
  | stop => rfl
  | seq _ ih | loop _ ih | endScope _ _ _ _ _ ih => exact ih

theorem StackRel.noInt {top sp : Nat} {stk : List Frame} {stk' : List FFrame}
    (h : StackRel ta m top sp stk stk') :
    (∀ x k env s, stk ≠ .internal x k env :: s) → (∀ x k env s, stk' ≠ .internal x k env :: s) := by
  cases h with
  | nil => intro _; simp
  | internal => intro h; exact (h _ _ _ _ rfl).elim
  | pending => intro _; simp

theorem StackRel.noInt' {top sp : Nat} {stk : List Frame} {stk' : List FFrame}
    (h : StackRel ta m top sp stk stk') :
    (∀ x k env s, stk' ≠ .internal x k env :: s) → (∀ x k env s, stk ≠ .internal x k env :: s) := by
  cases h with
  | nil => intro _; simp
  | internal => intro h; exact (h _ _ _ _ rfl).elim
  | pending => intro _; simp

/-! ### Steps -/

section Sim
variable {fm : FloatModel} {P : Prog} {genv : String → Option BlockId} {L : Layout} {top : Nat}

theorem silent_ub {s : State} (h : Step fm P genv s none .wrong) : SilentBad (lts fm P genv) s := by
  refine ⟨.wrong, ?_, Or.inl trivial⟩
  exact Star.single (L := lts fm P genv) (a := s) (b := .wrong) (l := none) h

theorem step_ret {v : Val} {w : BitVec 64} {stk : List Frame} {stk' : List FFrame} {f : FMem} {sp : Nat}
    (hI : Inv ta L.stackLo top sp m f) (hsp : sp % 8 = 0) (hG : GlobOK genv L ta m)
    (hv : ValRel ta m v w) (hS : StackRel ta m top sp stk stk') {l : Option Event} {t' : FState}
    (hst : Flat.Step fm P L (.ret w stk' f sp) l t') :
    SilentBad (lts fm P genv) (.ret v stk m) ∨
      ∃ s', StateRel genv L top t' s' ∧ Step fm P genv (.ret v stk m) l s' := by
  cases hst with
  | retInternal =>
    cases hS with
    | internal hK hE hP hS => exact Or.inr ⟨_, .run hI hsp hG hK (hE.set hv _) hP hS, .retInternal⟩
  | retOut hni =>
    have hni' := hS.noInt' hni
    by_cases hex : ∃ m₁ i, ToAbi m [v] m₁ [i]
    · obtain ⟨m₁₀, i₀, h₀⟩ := hex
      obtain ⟨hu, hl⟩ := toAbi_spec h₀
      obtain ⟨m₁, hab, hI₁, hg₁⟩ := Inv.toAbi_exists [v] [w] hI (.cons hv .nil) hu hl
      obtain ⟨m', hc, hI', hg'⟩ := hI₁.exposeClosure_exists [v]
      have hle := (hg₁.trans hg').memLe ta 0
      exact Or.inr ⟨_, .wait hI' hsp (hle.globOK hG) (hle.stackRel hS (Nat.zero_le _)) hni',
        .retOut hni' hab hc⟩
    · exact Or.inl (silent_ub (.retOutUB hni' hex))

theorem envTop_le (stk : List FFrame) (sp : Nat) : envTop stk sp ≤ sp := by
  unfold envTop; split
  · unfold frameBase; omega
  · omega

theorem step_wait (hLo : LayoutOK L top) {stk : List Frame} {stk' : List FFrame} {f : FMem} {sp : Nat}
    (hI : Inv ta L.stackLo top sp m f) (hsp : sp % 8 = 0) (hG : GlobOK genv L ta m)
    (hS : StackRel ta m top sp stk stk') (hni : ∀ x k env s, stk ≠ .internal x k env :: s)
    {l : Option Event} {t' : FState} (hst : Flat.Step fm P L (.wait stk' f sp) l t') :
    SilentBad (lts fm P genv) (.wait stk m) ∨
      ∃ s', StateRel genv L top t' s' ∧ Step fm P genv (.wait stk m) l s' := by
  cases hst with
  | @extRet x k' env' stk'' _ _ v acc fh f' _ hem hacc =>
    cases hS with
    | @pending _ base _ k _ env _ stk₀ _ hK hE hP hS =>
      rcases (hI.envMem hem).envAccess hacc with hbad | ⟨m', haw, hI', hle⟩
      · exact Or.inr ⟨_, .envWrong, .envBad (e := .extRet v acc) ⟨⟨_, _, _, _, rfl⟩, hbad⟩⟩
      · exact Or.inr ⟨_, .run hI' hsp ((hle 0).globOK hG) ((hle 0).contRel hK (Nat.zero_le _))
          (((hle 0).locRel hE).set (show ValRel ta m' (.int v) v from rfl) _) hP
          ((hle 0).stackRel hS (Nat.zero_le _)), .extRet haw⟩
  | @callIn _ _ _ sp' g args acc fn fh f' hni' hf hexp hlen _ hem hacc hsp' hfit =>
    rcases (hI.envMem hem).envAccess hacc with hbad | ⟨m', haw, hI'', hle⟩
    · exact Or.inr ⟨_, .envWrong, .envBad (e := .callIn g args acc) ⟨hni, Or.inl hbad⟩⟩
    · obtain ⟨h16, hlo8, htop'⟩ := hsp'
      have htl := envTop_le stk' sp
      have ho := hLo.ovh_align g
      have hsp₀ : L.stackLo ≤ sp' - L.overhead g := by omega
      have hpad : PadOK (.stop sp (sp' - L.overhead g) sp') stk' := by
        intro x k₁ env s hs
        subst hs
        simp only [envTop] at htop'
        show sp' ≤ frameBase sp
        exact htop'
      exact Or.inr ⟨_, .run (hI''.lower hsp₀ (by omega)) (by omega) ((hle 0).globOK hG)
        (.stop (by omega) (by omega) hsp (hI''.clear hsp₀)) (bindParams_rel (lrel_int args)) hpad
        ((hle 0).stackRel hS (Nat.zero_le _)), .callIn hni hf hexp hlen haw⟩
  | @callInFault _ _ _ sp' g args acc fn fh f' hni' hf hexp hlen _ hem hacc _ _ =>
    rcases (hI.envMem hem).envAccess hacc with hbad | ⟨m', haw, -, -⟩
    · exact Or.inr ⟨_, .envWrong, .envBad (e := .callIn g args acc) ⟨hni, Or.inl hbad⟩⟩
    · exact Or.inr ⟨_, .fault, .callIn hni hf hexp hlen haw⟩
  | @envWrong _ _ _ e he =>
    refine Or.inr ⟨_, .envWrong, .envBad ?_⟩
    have hR : ∀ a, StackReserved stk' sp a → NoLive ta m a := fun a hr => wait_reserved hI hS hr
    cases e with
    | extRet v acc =>
      obtain ⟨⟨x, k', env', stk'', rfl⟩, fh, hem, he⟩ := he
      cases hS with
      | pending => exact ⟨⟨_, _, _, _, rfl⟩, (hI.envMem hem).envBadAccess hR he⟩
    | callIn g args acc =>
      obtain ⟨-, he⟩ := he
      refine ⟨hni, ?_⟩
      rcases he with ⟨fh, hem, he⟩ | he
      · exact Or.inl ((hI.envMem hem).envBadAccess hR he)
      · exact Or.inr he
    | _ => exact he.elim

theorem step_run (hLo : LayoutOK L top) {s : Stmt} {k : Cont} {k' : FCont} {env : Locals}
    {env' : FLocals} {stk : List Frame} {stk' : List FFrame} {f : FMem} {sp base : Nat}
    (hI : Inv ta L.stackLo top sp m f) (hsp : sp % 8 = 0) (hG : GlobOK genv L ta m)
    (hK : ContRel ta m sp base k k') (hE : LocRel ta m env env') (hP : PadOK k' stk')
    (hS : StackRel ta m top base stk stk')
    {l : Option Event} {t' : FState} (hst : Flat.Step fm P L (.run s k' env' stk' f sp) l t') :
    SilentBad (lts fm P genv) (.run s k env stk m) ∨
      ∃ s', StateRel genv L top t' s' ∧ Step fm P genv (.run s k env stk m) l s' := by
  have hz : (0 : Nat) ≤ sp := Nat.zero_le _
  cases s with
  | skip =>
    cases hst with
    | skipSeq => cases hK with | seq hK => exact Or.inr ⟨_, .run hI hsp hG hK hE hP hS, .skipSeq⟩
    | skipLoop => cases hK with | loop hK => exact Or.inr ⟨_, .run hI hsp hG hK hE hP hS, .skipLoop⟩
    | skipEnd =>
      cases hK with
      | @endScope _ _ b blk k₀ k₀' hb hal hpos hta hK =>
        have hle₀ := hK.le
        have htop := hS.le
        have hap := alignUp_pos hpos
        have ham := alignUp_mod blk.size
        have hI' := hI.free hb hal hta hsp (by omega)
        have hle := memLe_free (ta := ta) hb hta
        have hfa : freeAll m [b] = m.free b blk := by simp [freeAll, hb]
        refine Or.inr ⟨_, .run hI' (by omega) (hle.globOK hG) (hle.contRel hK (by omega)) (hle.locRel hE)
          hP (hle.stackRel hS (by omega)), ?_⟩
        have := Step.skipEnd (fm := fm) (P := P) (genv := genv) (b := b) (k := k₀) (env := env) (stk := stk) (m := m)
        rwa [hfa] at this
    | skipStop hfm =>
      cases hK with
      | stop h₁ h₂ h₃ hc =>
        exact Or.inr ⟨_, (.ret ((hI.frameMem (hc.mono (Nat.le_refl _) h₂) hfm).raise hc (by omega) hS.le) h₃ hG (show ValRel ta m (.int 0) 0 from rfl) hS),
          .skipStop⟩
  | seq s₁ s₂ =>
    cases hst with
    | seq => exact Or.inr ⟨_, .run hI hsp hG (.seq hK) hE hP hS, .seq⟩
  | ite c s₁ s₂ =>
    cases hc : evalCond env m c with
    | none => exact Or.inl (silent_ub (.condUB (body := .skip) (Or.inl rfl) hc))
    | some r =>
      have hev := evalCond_rel hI hE hc
      cases hst with
      | iteT hne =>
        exact Or.inr ⟨_, .run hI hsp hG hK hE hP hS, .iteT (by rw [hc, hev.2 hne])⟩
      | iteF heq =>
        have : r = false := by cases r <;> simp_all
        exact Or.inr ⟨_, .run hI hsp hG hK hE hP hS, .iteF (by rw [hc, this])⟩
  | loop c body =>
    cases hc : evalCond env m c with
    | none => exact Or.inl (silent_ub (.condUB (s₁ := .skip) (s₂ := .skip) (Or.inr rfl) hc))
    | some r =>
      have hev := evalCond_rel hI hE hc
      cases hst with
      | loopT hne =>
        exact Or.inr ⟨_, .run hI hsp hG (.loop hK) hE hP hS, .loopT (by rw [hc, hev.2 hne])⟩
      | loopF heq =>
        have : r = false := by cases r <;> simp_all
        exact Or.inr ⟨_, .run hI hsp hG hK hE hP hS, .loopF (by rw [hc, this])⟩
  | assign x e =>
    cases hst with
    | assign =>
      cases hv : evalExpr env e with
      | none => exact Or.inl (silent_ub (.memUB hv))
      | some v => exact Or.inr ⟨_, .run hI hsp hG hK (hE.set (evalExpr_rel hE e v hv) x) hP hS, .assign hv⟩
  | load x c e =>
    cases hst with
    | load _ hread =>
      by_cases hex : ∃ p m' v, evalPtr env e = some p ∧ Mem.Load m c p m' v
      · obtain ⟨p, m₀, v₀, hp, hL⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)] at hread
        obtain ⟨m', v, hL', hI', hle, hv⟩ := hI.load ht ⟨m₀, v₀, hL⟩ hread
        exact Or.inr ⟨_, .run hI' hsp (hle.globOK hG) (hle.contRel hK hz) ((hle.locRel hE).set hv x)
          hP (hle.stackRel hS (Nat.zero_le _)), .load hp hL'⟩
      · exact Or.inl (silent_ub (.memUB fun p hp ⟨m', v, hL⟩ => hex ⟨p, m', v, hp, hL⟩))
    | loadWrong htch =>
      refine Or.inl (silent_ub (.memUB fun p hp ⟨m', v, hL⟩ => ?_))
      obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
      obtain ⟨i, hi, hr⟩ := htch
      rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)] at hr
      cases hL with
      | mk hR _ _ => exact hI.resolve_live ht.norm hR hi (run_reserved hK hP hS hr)
  | store c e₁ e₂ =>
    cases hst with
    | store _ hw =>
      by_cases hex : ∃ p v m', evalPtr env e₁ = some p ∧ evalExpr env e₂ = some v ∧ Mem.Store m c p v m'
      · obtain ⟨p, v, m', hp, hv, hS'⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        have hvw := evalExpr_rel hE e₂ v hv
        rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)] at hw
        obtain ⟨hI', hle⟩ := hI.store ht hvw hS' hw
        exact Or.inr ⟨_, .run hI' hsp ((hle 0).globOK hG) ((hle 0).contRel hK hz) ((hle 0).locRel hE)
          hP ((hle 0).stackRel hS (Nat.zero_le _)), .store hp hv hS'⟩
      · exact Or.inl (silent_ub (.memUB fun p v hp hv ⟨m', hs⟩ => hex ⟨p, v, m', hp, hv, hs⟩))
    | storeWrong htch =>
      refine Or.inl (silent_ub (.memUB fun p v hp hv ⟨m', hs⟩ => ?_))
      obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
      obtain ⟨i, hi, hr⟩ := htch
      rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)] at hr
      cases hs with
      | mk hR _ _ => exact hI.resolve_live ht.norm hR hi (run_reserved hK hP hS hr)
  | ptrAdd x e₁ e₂ =>
    cases hst with
    | ptrAdd =>
      by_cases hex : ∃ p n p', evalPtr env e₁ = some p ∧ evalInt env e₂ = some n ∧
          Mem.PtrAdd m (m.norm p) n.toInt p'
      · obtain ⟨p, n, p', hp, hn, hpa⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        have hen := evalInt_rel hE hn
        obtain ⟨t', ht', heq⟩ := hI.ptrAdd_tgt ht.norm hpa
        have hle : MemLe ta ta 0 m (m.commitAdd p n.toInt) := MemLe.ofBlocks (by simp)
        exact Or.inr ⟨_, .run (hI.congr (by simp) (by simp) (by simp) (by simp)) hsp (hle.globOK hG) (hle.contRel hK hz)
          ((hle.locRel hE).set (hle.valRel (show ValRel ta m (.ptr p') (Flat.evalExpr env' e₁ + Flat.evalExpr env' e₂) from
          ⟨t', ht', by rw [hev, hen, heq]⟩)) x) hP (hle.stackRel hS (Nat.zero_le _)), .ptrAdd hp hn hpa⟩
      · exact Or.inl (silent_ub (.memUB fun p n hp hn ⟨p', h⟩ => hex ⟨p, n, p', hp, hn, h⟩))
  | ptrToInt x e =>
    cases hst with
    | ptrToInt =>
      by_cases hex : ∃ p, evalPtr env e = some p ∧ Mem.LivePtr m (m.norm p)
      · obtain ⟨p, hp, hl⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        obtain ⟨m', hpi, hI', hg, -⟩ := hI.ptrToInt_exists ht.norm hl
        have hle := hg.memLe ta 0
        exact Or.inr ⟨_, .run hI' hsp (hle.globOK hG) (hle.contRel hK hz)
          ((hle.locRel hE).set (show ValRel ta m' (.int _) _ from hev) x) hP (hle.stackRel hS (Nat.zero_le _)),
          .ptrToInt hp hl hpi⟩
      · exact Or.inl (silent_ub (.memUB fun p hp ⟨hl, _⟩ => hex ⟨p, hp, hl⟩))
  | intToPtr x e =>
    cases hst with
    | intToPtr =>
      cases hv : evalInt env e with
      | none => exact Or.inl (silent_ub (.memUB hv))
      | some v =>
        have hev := evalInt_rel hE hv
        obtain ⟨q, hq⟩ := hI.intToPtr_exists v
        have hle : MemLe ta ta 0 m m.bumpAmb := MemLe.ofBlocks rfl
        exact Or.inr ⟨_, .run (m := m.bumpAmb) (hI.congr rfl rfl rfl rfl) hsp (hle.globOK hG) (hle.contRel hK hz)
          ((hle.locRel hE).set (hle.valRel (show ValRel ta m (.ptr q) (Flat.evalExpr env' e) from
          ⟨v.toNat, hI.intToPtr_tgt hq, by rw [hev, ofNat_toNat_bv]⟩)) x) hP (hle.stackRel hS (Nat.zero_le _)),
          .intToPtr hv hq⟩
  | ptrEq x e₁ e₂ =>
    cases hst with
    | ptrEq =>
      by_cases hex : ∃ p q r, evalPtr env e₁ = some p ∧ evalPtr env e₂ = some q ∧
          Mem.PtrEq m (m.norm p) (m.norm q) r
      · obtain ⟨p, q, r, hp, hq, hr⟩ := hex
        obtain ⟨t₁, ht₁, he₁⟩ := evalPtr_rel hE hp
        obtain ⟨t₂, ht₂, he₂⟩ := evalPtr_rel hE hq
        have hr' := hI.ptrEq ht₁.norm ht₂.norm hr
        have hle := MemLe.ofBlocks (ta := ta) (lo := 0)
          (show (m.observe (m.norm p) (m.norm q) (decide (t₁ = t₂))).blocks = m.blocks from rfl)
        have hI' : Inv ta L.stackLo top sp (m.observe (m.norm p) (m.norm q) (decide (t₁ = t₂))) f := by
          refine { hI with cons := fun c hc => ?_ }
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨t₁, t₂, ht₁.norm, ht₂.norm, rfl⟩
          · obtain ⟨u₁, u₂, h₁, h₂, h₃⟩ := hI.cons c hc
            exact ⟨u₁, u₂, h₁, h₂, h₃⟩
        refine Or.inr ⟨_, .run hI' hsp (hle.globOK hG) (hle.contRel hK hz) ((hle.locRel hE).set ?_ x) hP
          (hle.stackRel hS (Nat.zero_le _)), .ptrEq hp hq hr'⟩
        show (if Flat.evalExpr env' e₁ = Flat.evalExpr env' e₂ then 1 else 0) =
          (if decide (t₁ = t₂) = true then 1 else 0)
        rw [he₁, he₂]
        by_cases h : t₁ = t₂
        · subst h; simp
        · have := mt (ofNat_inj (hI.lt_of_ptrTgt ht₁) (hI.lt_of_ptrTgt ht₂)) h
          simp [h, this]
      · exact Or.inl (silent_ub (.memUB fun p q hp hq ⟨r, h⟩ => hex ⟨p, q, r, hp, hq, h⟩))
  | addrOf x g =>
    cases hst with
    | @addrOf _ _ _ _ _ _ _ a ha =>
      cases hg : genv g with
      | none => exact Or.inl (silent_ub (.memUB hg))
      | some b =>
        obtain ⟨blk, a', hb, hta, ha'⟩ := hG g b hg
        rw [ha] at ha'; cases ha'
        exact Or.inr ⟨_, .run hI hsp hG hK (hE.set (show ValRel ta m (.ptr (.blk b 0)) (BitVec.ofNat 64 a) from
          ⟨a, ⟨blk, a, hb, hta, Nat.zero_le _, rfl⟩, rfl⟩) x) hP hS,
          .addrOf hg⟩
  | fop x op e₁ e₂ =>
    cases hst with
    | @fop _ _ _ _ _ _ _ _ _ r hp =>
      cases h₁ : evalInt env e₁ with
      | none => exact Or.inl (silent_ub (.memUB (Or.inl h₁)))
      | some a =>
        cases h₂ : evalInt env e₂ with
        | none => exact Or.inl (silent_ub (.memUB (Or.inr h₂)))
        | some b =>
          rw [evalInt_rel hE h₁, evalInt_rel hE h₂] at hp
          exact Or.inr ⟨_, .run hI hsp hG hK (hE.set (show ValRel ta m (.int r) r from rfl) x) hP hS, .fop h₁ h₂ hp⟩
  | scope x n body =>
    cases hst with
    | scope hn hfit =>
      have htop := Nat.le_trans hK.le hS.le
      have hI' := hI.alloc' hLo.lo_pos hn hsp hLo.lo_align hfit htop hLo.top_lt
      have hal := le_alignUp n
      have hle := hI.memLe_alloc n (sp - alignUp n) sp (by omega)
      have ham := alignUp_mod n
      have hsp' : sp - alignUp n + alignUp n = sp := by omega
      have hK' : ContRel (extTa ta m.next (sp - alignUp n)) (m.alloc n).1 (sp - alignUp n) base
          (.endScope m.next k) (.endScope sp k') := by
        have := ContRel.endScope (ta := extTa ta m.next (sp - alignUp n)) (m := (m.alloc n).1) (k := k)
          (sp := sp - alignUp n) (base := base) (b := m.next) (blk := newBlock m n) (by simp [alloc_blocks]) rfl hn (by simp [extTa])
          (by simp only [newBlock]; rw [hsp']; exact hle.contRel hK (Nat.le_refl _))
        simpa only [newBlock, hsp'] using this
      exact Or.inr ⟨_, .run hI' (by omega) (hle.globOK hG) hK'
        ((hle.locRel hE).set (show ValRel (extTa ta m.next (sp - alignUp n)) (m.alloc n).1
          (.ptr (.blk m.next 0)) (BitVec.ofNat 64 (sp - alignUp n)) from
          ⟨sp - alignUp n, ⟨newBlock m n, sp - alignUp n, by simp [alloc_blocks], by simp [extTa],
          Nat.zero_le _, rfl⟩, rfl⟩) x) hP (hle.stackRel hS hK.le), .scope hn ⟨_, hI'.consistent⟩⟩
    | scopeFault hn _ =>
      by_cases hpl : ∃ pl, Mem.Consistent (m.alloc n).1 pl
      · exact Or.inr ⟨_, .fault, .scope hn hpl⟩
      · exact Or.inl (silent_ub (.memUB (Or.inr hpl)))
  | call x g args =>
    cases hst with
    | call hf hlen hfit =>
      cases hv : args.mapM (evalExpr env) with
      | none => exact Or.inl (silent_ub (.callUB fun fn _ vs hvs => by rw [hv] at hvs; cases hvs))
      | some vs =>
        by_cases hind : ∃ v ∈ vs, v.Indet
        · exact Or.inl (silent_ub (.callArgUB hv hind))
        have hdet : ∀ v ∈ vs, ¬ v.Indet := fun v hm hi => hind ⟨v, hm, hi⟩
        have hlr := mapM_rel hE args vs hv
        have ho := hLo.ovh_align g
        have hfb : frameBase sp ≤ sp ∧ frameBase sp % 16 = 0 := by unfold frameBase; omega
        have hsp₀ : L.stackLo ≤ frameBase sp - L.overhead g := by omega
        exact Or.inr ⟨_, .run (hI.lower hsp₀ (by omega)) (by omega) hG
          (.stop (by omega) hfb.1 hsp (hI.clear hsp₀)) (bindParams_rel hlr)
          (fun _ _ _ _ h => by cases h) (.internal hK hE hP hS),
          .call hf hv (by rw [mapM_length hv, hlen]) hdet⟩
    | callFault hf hlen _ =>
      cases hv : args.mapM (evalExpr env) with
      | none => exact Or.inl (silent_ub (.callUB fun fn _ vs hvs => by rw [hv] at hvs; cases hvs))
      | some vs =>
        by_cases hind : ∃ v ∈ vs, v.Indet
        · exact Or.inl (silent_ub (.callArgUB hv hind))
        exact Or.inr ⟨_, .fault, .call hf hv (by rw [mapM_length hv, hlen])
          (fun v hm hi => hind ⟨v, hm, hi⟩)⟩
  | ret e =>
    cases hst with
    | ret hfm =>
      cases hv : evalExpr env e with
      | none => exact Or.inl (silent_ub (.memUB hv))
      | some v =>
        have hvw := evalExpr_rel hE e v hv
        have hfr := hK.frame
        have hIf := hI.frameMem (hfr.2.2.2.2.mono (Nat.le_refl _) hfr.2.2.1) hfm
        by_cases hint : ∃ x k' env' s, stk = .internal x k' env' :: s
        · by_cases hind : v.Indet
          · exact Or.inl (silent_ub (.retUB hv hint hind))
          obtain ⟨hI', hle⟩ := freeScopes k hK hIf hsp hS.le
          rw [hK.base_eq]
          exact Or.inr ⟨_, .ret hI' (hK.aligned hsp) (hle.globOK hG) (hle.valRel hvw)
            (hle.stackRel hS (Nat.le_refl _)), .ret hv hint hind⟩
        · -- Returning to the environment: convert before the objects die.
          have hni : ∀ x k' env' s, stk ≠ .internal x k' env' :: s := fun x k' env' s h => hint ⟨x, k', env', s, h⟩
          by_cases hex : ∃ m₁ i, ToAbi m [v] m₁ [i]
          · obtain ⟨m₁₀, i₀, h₀⟩ := hex
            obtain ⟨hu, hl⟩ := toAbi_spec h₀
            obtain ⟨m₁, hab, hI₁, hg₁⟩ := Inv.toAbi_exists [v] _ hIf (.cons hvw .nil) hu hl
            obtain ⟨hI', hle⟩ := freeScopes k ((hg₁.memLe ta 0).contRel hK (Nat.zero_le _)) hI₁ hsp hS.le
            have hle' := (hg₁.memLe ta _).trans hle
            rw [hK.base_eq]
            exact Or.inr ⟨_, .ret hI' (hK.aligned hsp) (hle'.globOK hG) (show ValRel ta _ (.int _) _ from rfl)
              (hle'.stackRel hS (Nat.le_refl _)), .retTop hv hni hab⟩
          · exact Or.inl (silent_ub (.retTopUB hv hni hex))
  | ext x g args =>
    cases hst with
    | ext =>
      by_cases hex : ∃ vs m₁ is, args.mapM (evalExpr env) = some vs ∧ ToAbi m vs m₁ is
      · obtain ⟨vs, m₁₀, is₀, hv, hta₀⟩ := hex
        obtain ⟨hu, hl⟩ := toAbi_spec hta₀
        have hlr := mapM_rel hE args vs hv
        obtain ⟨m₁, hab, hI₁, hg₁⟩ := Inv.toAbi_exists vs _ hI hlr hu hl
        obtain ⟨m', hc, hI', hg'⟩ := hI₁.exposeClosure_exists vs
        have hle := (hg₁.trans hg').memLe ta 0
        exact Or.inr ⟨_, .wait hI' hsp (hle.globOK hG)
          (.pending (hle.contRel hK hz) (hle.locRel hE) hP (hle.stackRel hS (Nat.zero_le _))) (by simp),
          .ext hv hab hc⟩
      · exact Or.inl (silent_ub (.extUB fun vs hvs ⟨m₁, is, h⟩ => hex ⟨vs, m₁, is, hvs, h⟩))

/-! ### Progress -/

theorem progress_run {s : Stmt} {k : Cont} {k' : FCont} {env : Locals}
    {env' : FLocals} {stk : List Frame} {stk' : List FFrame} {f : FMem} {sp base : Nat}
    (hI : Inv ta L.stackLo top sp m f) (hG : GlobOK genv L ta m)
    (hK : ContRel ta m sp base k k') (hE : LocRel ta m env env') :
    SilentBad (lts fm P genv) (.run s k env stk m) ∨
      (∃ s', Star (lts fm P genv) (.run s k env stk m) [] s' ∧ (lts fm P genv).Stuck s') ∨
      ∃ l t', Flat.Step fm P L (.run s k' env' stk' f sp) l t' := by
  cases s with
  | skip =>
    cases hK with
    | stop => exact Or.inr (Or.inr ⟨_, _, .skipStop (FrameMem.refl _ _ _)⟩)
    | seq => exact Or.inr (Or.inr ⟨_, _, .skipSeq⟩)
    | loop => exact Or.inr (Or.inr ⟨_, _, .skipLoop⟩)
    | endScope => exact Or.inr (Or.inr ⟨_, _, .skipEnd⟩)
  | seq => exact Or.inr (Or.inr ⟨_, _, .seq⟩)
  | ite c =>
    by_cases h : Flat.evalExpr env' c = 0
    · exact Or.inr (Or.inr ⟨_, _, .iteF h⟩)
    · exact Or.inr (Or.inr ⟨_, _, .iteT h⟩)
  | loop c =>
    by_cases h : Flat.evalExpr env' c = 0
    · exact Or.inr (Or.inr ⟨_, _, .loopF h⟩)
    · exact Or.inr (Or.inr ⟨_, _, .loopT h⟩)
  | assign => exact Or.inr (Or.inr ⟨_, _, .assign⟩)
  | ptrAdd => exact Or.inr (Or.inr ⟨_, _, .ptrAdd⟩)
  | ptrToInt => exact Or.inr (Or.inr ⟨_, _, .ptrToInt⟩)
  | intToPtr => exact Or.inr (Or.inr ⟨_, _, .intToPtr⟩)
  | ptrEq => exact Or.inr (Or.inr ⟨_, _, .ptrEq⟩)
  | ext => exact Or.inr (Or.inr ⟨_, _, .ext⟩)
  | ret => exact Or.inr (Or.inr ⟨_, _, .ret (FrameMem.refl _ _ _)⟩)
  | fop x op a b => exact Or.inr (Or.inr ⟨_, _, .fop (fm.eval_permitted _ _ _)⟩)
  | load x c e =>
    by_cases htch : Touches (RunReserved k' stk') (Flat.evalExpr env' e).toNat c.size
    · exact Or.inr (Or.inr ⟨_, _, .loadWrong htch⟩)
    by_cases hrd : ∃ bs, readBytes f (Flat.evalExpr env' e).toNat c.size = some bs
    · obtain ⟨bs, h⟩ := hrd; exact Or.inr (Or.inr ⟨_, _, .load htch h⟩)
    · refine Or.inl (silent_ub (.memUB fun p hp ⟨m', v, hL⟩ => hrd ?_))
      obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
      obtain ⟨ws, hws⟩ := hI.load_read ht hL
      exact ⟨ws, by rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)]; exact hws⟩
  | store c e₁ e₂ =>
    by_cases htch : Touches (RunReserved k' stk') (Flat.evalExpr env' e₁).toNat c.size
    · exact Or.inr (Or.inr ⟨_, _, .storeWrong htch⟩)
    by_cases hw : ∃ f', writeBytes f (Flat.evalExpr env' e₁).toNat (Flat.encode c (Flat.evalExpr env' e₂)) = some f'
    · obtain ⟨f', h⟩ := hw; exact Or.inr (Or.inr ⟨_, _, .store htch h⟩)
    · refine Or.inl (silent_ub (.memUB fun p v hp hv ⟨m', hs⟩ => hw ?_))
      obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
      obtain ⟨f', h⟩ := hI.store_write ht (evalExpr_rel hE e₂ v hv) hs
      exact ⟨f', by rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)]; exact h⟩
  | addrOf x g =>
    cases ha : L.globalAddr g with
    | some a => exact Or.inr (Or.inr ⟨_, _, .addrOf ha⟩)
    | none =>
      refine Or.inl (silent_ub (.memUB ?_))
      show genv g = none
      cases hg : genv g with
      | none => rfl
      | some b =>
        obtain ⟨_, _, _, _, hga⟩ := hG g b hg
        simp [ha] at hga
  | scope x n body =>
    by_cases hn : 0 < n
    · by_cases hfit : L.stackLo + alignUp n ≤ sp
      · exact Or.inr (Or.inr ⟨_, _, .scope hn hfit⟩)
      · exact Or.inr (Or.inr ⟨_, _, .scopeFault hn (by omega)⟩)
    · exact Or.inl (silent_ub (.memUB (Or.inl (by omega))))
  | call x g args =>
    by_cases hc : ∃ fn, findFunc P g = some fn ∧ args.length = fn.params.length
    · obtain ⟨fn, hf, hl⟩ := hc
      by_cases hfit : L.stackLo + L.overhead g ≤ frameBase sp
      · exact Or.inr (Or.inr ⟨_, _, .call hf hl hfit⟩)
      · exact Or.inr (Or.inr ⟨_, _, .callFault hf hl (by omega)⟩)
    · refine Or.inl (silent_ub (.callUB fun fn hf vs hvs hl => hc ⟨fn, hf, ?_⟩))
      rw [← mapM_length hvs, hl]

/-- The lockstep backward simulation of the memory bridge. -/
def sim (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (L : Layout) (top : Nat)
    (hLo : LayoutOK L top) : BSim (Flat.lts fm P L) (lts fm P genv) where
  R := fun _ t s => StateRel genv L top t s
  final := by
    intro _ t s h hf
    cases h with
    | wait _ _ _ hS _ =>
      cases hS with
      | nil => exact Or.inr ⟨_, Star.refl _, trivial⟩
      | internal => exact hf.elim
      | pending => exact hf.elim
    | wrong => exact Or.inl ⟨_, Star.refl _, Or.inl trivial⟩
    | envWrong => exact Or.inl ⟨_, Star.refl _, Or.inr trivial⟩
    | _ => exact hf.elim
  ub := by
    intro _ t s h hu
    cases h with
    | wrong => exact ⟨_, Star.refl _, Or.inl trivial⟩
    | envWrong => exact ⟨_, Star.refl _, Or.inr trivial⟩
    | _ => exact hu.elim
  envBad := by
    intro _ t s h hu
    cases h with
    | wrong => exact ⟨_, Star.refl _, Or.inl trivial⟩
    | envWrong => exact ⟨_, Star.refl _, Or.inr trivial⟩
    | _ => exact hu.elim
  trap := fun _ ht => ht.elim
  progress := by
    intro _ t s h hnf
    cases h with
    | wrong => exact Or.inl ⟨_, Star.refl _, Or.inl trivial⟩
    | envWrong => exact Or.inl ⟨_, Star.refl _, Or.inr trivial⟩
    | fault => exact Or.inr (Or.inr (Or.inl trivial))
    | run hI _ hG hK hE _ _ =>
      rcases progress_run (fm := fm) (P := P) (L := L) hI hG hK hE with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    | ret _ _ _ _ hS =>
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      cases hS with
      | nil => exact ⟨_, _, .retOut (by simp)⟩
      | internal => exact ⟨_, _, .retInternal⟩
      | pending => exact ⟨_, _, .retOut (by simp)⟩
    | wait _ _ _ hS hni =>
      cases hS with
      | nil => exact (hnf trivial).elim
      | internal => exact (hni _ _ _ _ rfl).elim
      | pending =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, .extRet (v := 0) (acc := [])
          (by simp [EnvTouches]) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) .nil⟩)))
  step := by
    intro _ t s l t' h hst
    have key : SilentBad (lts fm P genv) s ∨ ∃ s', StateRel genv L top t' s' ∧ Step fm P genv s l s' := by
      cases h with
      | wrong => exact Or.inl ⟨_, Star.refl _, Or.inl trivial⟩
      | envWrong => exact Or.inl ⟨_, Star.refl _, Or.inr trivial⟩
      | fault => cases hst
      | run hI hsp hG hK hE hP hS => exact step_run hLo hI hsp hG hK hE hP hS hst
      | ret hI hsp hG hv hS => exact step_ret hI hsp hG hv hS hst
      | wait hI hsp hG hS hni => exact step_wait hLo hI hsp hG hS hni hst
    rcases key with hu | ⟨s', h', hs⟩
    · exact Or.inl hu
    · refine Or.inr ⟨0, s', h', Or.inl ?_⟩
      have := Plus.step (L := lts fm P genv) hs (Star.refl s')
      rwa [List.append_nil] at this

end Sim

/-! ### Initial states -/

section Init
variable {P : Prog} {genv : String → Option BlockId} {L : Layout} {m₀ : Mem} {f₀ : FMem} {sp₀ : Nat}

theorem InitRel.inv (h : InitRel P genv L m₀ f₀ sp₀ ta) : Inv ta L.stackLo sp₀ sp₀ m₀ f₀ where
  alloc b := by
    constructor
    · intro hs
      apply Classical.byContradiction; intro hlt
      rw [h.fresh b (Nat.le_of_not_lt hlt)] at hs; cases hs
    · exact h.allocated b
  placed b blk hb := h.placed b blk hb
  revealed := h.revealed
  exposed := h.exposed
  disjoint b b' blk blk' a a' hne hb hb' hta hta' _ := h.disjoint b b' blk blk' a a' hne hb hb' hta hta'
  contents b blk a i hb _ hta hi := by
    obtain ⟨w, hw, hm⟩ := h.contents b blk a i hb hta hi
    refine ⟨w, hw, ?_⟩
    split at hm
    · rename_i hc; rw [hc]; trivial
    · rename_i v hc; rw [hc]; exact hm.symm
    · rename_i b' off j hc
      rw [hc]
      obtain ⟨hj, blk', a', hb', hoff, hta', hbytes⟩ := hm
      exact ⟨hj, a' + off, ⟨blk', a', hb', hta', hoff, rfl⟩, hbytes⟩
    · exact hm.elim
  born b blk hb := (h.alive b blk hb).2.2
  died b blk d hb hd := by rw [(h.alive b blk hb).2.1] at hd; cases hd
  aliveIff b blk hb := by
    obtain ⟨h1, h2, -⟩ := h.alive b blk hb
    simp [h1, h2]
  mapped := h.stackMapped
  stackFree b blk a hb _ hta := h.stackFree b blk a hb hta
  zeroSize b blk a hb hta hz := by
    have := h.stackFree b blk a hb hta
    rw [hz] at this; omega
  loLe := h.stackPos.2.1
  cons c hc := by rw [h.unobserved] at hc; cases hc

theorem InitRel.globOK (h : InitRel P genv L m₀ f₀ sp₀ ta) : GlobOK genv L ta m₀ := by
  intro g b hg
  obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.1 (h.globalsAllocated g b hg)
  obtain ⟨a, hta, hga⟩ := (h.globals g).1 b hg
  exact ⟨blk, a, hb, hta, hga⟩

theorem InitRel.layoutOK (h : InitRel P genv L m₀ f₀ sp₀ ta) : LayoutOK L sp₀ :=
  ⟨h.stackPos.1, h.stackAligned.2, h.stackPos.2.2, h.overheadAligned⟩

theorem InitRel.stateRel (h : InitRel P genv L m₀ f₀ sp₀ ta) :
    StateRel genv L sp₀ (.wait [] f₀ sp₀) (.wait [] m₀) :=
  .wait h.inv h.stackAligned.1 h.globOK (.nil (Nat.le_refl _)) (by simp)

end Init

/-- **The spike's memory bridge.** Running a program over flat memory
refines running it over the provenance model, from related initial states
in which the environment has control. Stack exhaustion is a permitted
target fault after a trace the source can also produce. -/
theorem bridge (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (L : Layout)
    (m₀ : Mem) (f₀ : FMem) (sp₀ : Nat) (ta : TA) (h : InitRel P genv L m₀ f₀ sp₀ ta) :
    Refines (Flat.lts fm P L) (.wait [] f₀ sp₀) (lts fm P genv) (.wait [] m₀) :=
  (sim fm P genv L sp₀ h.layoutOK).refines (i := 0) h.stateRel

/-- The exported global of `initRel_example`: eight bytes, initialised to 1. -/
def exGlobal : Global := { name := "g", size := 8, init := [.int 1], exported := true }

/-- The block of `exGlobal`, shared and exposed at address `0x4000`. -/
def exBlock : Block :=
  { size := 8, contents := fun i => if i = 0 then .int 1 else .int 0, alive := true, addr := some 0x4000,
    exposed := true, born := 0, died := none, shared := true }

/-- The initial memory of `initRel_example`: the one global. -/
def exMem : Mem := { blocks := fun b => if b = 0 then some exBlock else none, next := 1, clock := 1 }

/-- The initial conditions are satisfiable (so `bridge` is not vacuous):
one exported 8-byte global `g` holding 1, at `0x4000`; a 4 KiB stack
`[0x1000, 0x2000)`; 16 bytes of overhead per frame; any functions. -/
theorem initRel_example (fs : List (String × Func)) :
    InitRel { funcs := fs, globals := [exGlobal] } (fun g => if g = "g" then some 0 else none)
      { stackLo := 4096, globalAddr := fun g => if g = "g" then some 0x4000 else none, overhead := fun _ => 16 }
      exMem
      (fun a => if 4096 ≤ a ∧ a < 8192 then some 0 else if a = 0x4000 then some 1
        else if 0x4000 < a ∧ a < 0x4008 then some 0 else none)
      8192 (fun b => if b = 0 then some 0x4000 else none) := by
  constructor
  · intro b hb; have : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb
    simp [exMem, this]
  · intro b hb; have : b = 0 := by simp [exMem] at hb; omega
    subst this; rfl
  · intro b blk hb; simp only [exMem] at hb; split at hb <;> cases hb; exact ⟨rfl, rfl, by decide⟩
  · intro b blk hb; simp only [exMem] at hb; split at hb <;> cases hb
    rename_i h; subst h; exact ⟨0x4000, rfl, by decide, by decide, by decide⟩
  · intro b blk a hb ha; simp only [exMem] at hb; split at hb <;> cases hb
    rename_i h; subst h; cases ha; rfl
  · intro b blk hb _; simp only [exMem] at hb; split at hb <;> cases hb; rfl
  · intro b b' blk blk' a a' hne hb hb'; simp only [exMem] at hb hb'
    split at hb <;> cases hb; split at hb' <;> cases hb'; rename_i h h'; exact absurd (h.trans h'.symm) hne
  · intro b blk a i hb hta hi; simp only [exMem] at hb; split at hb <;> cases hb
    rename_i h; subst h; cases hta
    simp only [exBlock] at hi ⊢
    by_cases h0 : i = 0
    · subst h0; exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp [h0]; omega, by simp [h0]⟩
  · intro g; constructor
    · intro b hb; split at hb <;> cases hb; rename_i h; subst h; exact ⟨0x4000, rfl, rfl⟩
    · intro hg; split at hg <;> simp_all
  · intro g b hg; split at hg <;> cases hg; rfl
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    refine ⟨0, exBlock, rfl, rfl, rfl, fun i hi => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    simp only [exBlock, exGlobal] at hi ⊢
    match i, hi with
    | 0, _ => rfl
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; decide
  · intro name b hg; split at hg <;> cases hg; rename_i h; exact ⟨exGlobal, by simp, h.symm⟩
  · intro n₁ n₂ b h₁ h₂; split at h₁ <;> cases h₁; split at h₂ <;> cases h₂; rename_i e₁ e₂; rw [e₁, e₂]
  · intro b hb; simp only [exMem] at hb; split at hb
    · rename_i h; subst h; exact ⟨"g", rfl⟩
    · cases hb
  · intro a h1 h2; simp [h1, h2]
  · decide
  · decide
  · intro b blk a hb hta; simp only [exMem] at hb; split at hb <;> cases hb
    rename_i h; subst h; cases hta; right; decide
  · intro g; simp [VerifiedCC.Spike.blockAlign]
  · intro b blk _ hb; simp only [exMem] at hb; split at hb <;> cases hb; rfl
  · intro b blk hb; simp only [exMem] at hb; split at hb <;> cases hb; rfl
  · intro b blk hb _; simp only [exMem] at hb; split at hb <;> cases hb
    rename_i h _; subst h; exact .root (g := exGlobal) (by simp) rfl rfl
  · rfl
  · intro _ _; rfl

/-! ### An exported pointer chain -/

/-- `g`, exported, holds a pointer to `h`; `h`, private, holds a pointer to
`j`; `j` is private; `k` is private and unrelated. The pointers name their
targets by symbol. -/
def chG : Global := { name := "g", size := 8, init := (List.range 8).map (InitByte.sym "h" 0), exported := true }
def chH : Global := { name := "h", size := 8, init := (List.range 8).map (InitByte.sym "j" 0) }
def chK : Global := { name := "k", size := 8, init := [.int 7] }
def chJ : Global := { name := "j", size := 8, init := [] }

/-- The globals of the chain fixture. -/
def chGlobals : List Global := [chG, chH, chK, chJ]

def chBlkG : Block :=
  { size := 8, contents := fun i => .frag (.blk 1 0) i, alive := true, addr := some 0x4000, exposed := true,
    born := 0, died := none, shared := true }
/-- `h` is reachable from `g`, so it starts shared and exposed, at its loader address. -/
def chBlkH : Block :=
  { size := 8, contents := fun i => .frag (.blk 3 0) i, alive := true, addr := some 0x4008, exposed := true,
    born := 0, died := none, shared := true }
/-- `k` is reachable from nothing exported, so it starts private, unrevealed. -/
def chBlkK : Block :=
  { size := 8, contents := fun i => if i = 0 then .int 7 else .int 0, alive := true, addr := none,
    exposed := false, born := 0, died := none }
/-- `j` is reachable from `g` through `h`, so it starts shared and exposed too. -/
def chBlkJ : Block :=
  { size := 8, contents := fun _ => .int 0, alive := true, addr := some 0x4018, exposed := true,
    born := 0, died := none, shared := true }

def chBlocks : BlockId → Option Block := fun b =>
  if b = 0 then some chBlkG else if b = 1 then some chBlkH else if b = 2 then some chBlkK
  else if b = 3 then some chBlkJ else none

def chMem : Mem := { blocks := chBlocks, next := 4, clock := 1 }

def chGenv : String → Option BlockId := fun g =>
  if g = "g" then some 0 else if g = "h" then some 1 else if g = "k" then some 2 else if g = "j" then some 3
  else none

def chAddr : String → Option Nat := fun g =>
  if g = "g" then some 0x4000 else if g = "h" then some 0x4008 else if g = "k" then some 0x4010
  else if g = "j" then some 0x4018 else none

def chTa : TA := fun b => if b = 0 then some 0x4000 else if b = 1 then some 0x4008 else if b = 2 then some 0x4010
  else if b = 3 then some 0x4018 else none

/-- The loaded image: the stack, `g` holding `h`'s address `0x4008` and `h`
holding `j`'s address `0x4018`, little-endian, `k` holding 7, `j` zero. -/
def chFlat : FMem := fun a =>
  if 4096 ≤ a ∧ a < 8192 then some 0 else if a = 0x4000 then some 8 else if a = 0x4001 then some 0x40
  else if a = 0x4008 then some 0x18 else if a = 0x4009 then some 0x40
  else if a = 0x4010 then some 7 else if 0x4000 ≤ a ∧ a < 0x4020 then some 0 else none

theorem chBlocks_cases {b : BlockId} {blk : Block} (h : chBlocks b = some blk) :
    (b = 0 ∧ blk = chBlkG) ∨ (b = 1 ∧ blk = chBlkH) ∨ (b = 2 ∧ blk = chBlkK) ∨ (b = 3 ∧ blk = chBlkJ) := by
  simp only [chBlocks] at h
  split at h
  · cases h; left; exact ⟨‹_›, rfl⟩
  · split at h
    · cases h; right; left; exact ⟨‹_›, rfl⟩
    · split at h
      · cases h; right; right; left; exact ⟨‹_›, rfl⟩
      · split at h
        · cases h; right; right; right; exact ⟨‹_›, rfl⟩
        · cases h

theorem chGenv_cases {n : String} {b : BlockId} (h : chGenv n = some b) :
    (n = "g" ∧ b = 0) ∨ (n = "h" ∧ b = 1) ∨ (n = "k" ∧ b = 2) ∨ (n = "j" ∧ b = 3) := by
  simp only [chGenv] at h
  split at h
  · cases h; left; exact ⟨‹_›, rfl⟩
  · split at h
    · cases h; right; left; exact ⟨‹_›, rfl⟩
    · split at h
      · cases h; right; right; left; exact ⟨‹_›, rfl⟩
      · split at h
        · cases h; right; right; right; exact ⟨‹_›, rfl⟩
        · cases h

/-- Only `g`, `h` and `j` are reachable by the environment. -/
theorem ch_reachable {b : BlockId} (h : Mem.Reachable chMem [] b) : b = 0 ∨ b = 1 ∨ b = 3 := by
  obtain ⟨⟨blk, hb, -⟩, ⟨blk', hb', hx⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hs, hi, p, hw, hp⟩⟩ := h
  · rcases chBlocks_cases hb' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · cases hx
    · exact Or.inr (Or.inr rfl)
  · cases hv
  · rcases chBlocks_cases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : i = 0 := by simp [chBlkG] at hi; omega
      subst this
      have : Mem.wholePtr (Mem.getBytes chBlkG 0 8) = some (.blk 1 0) := by decide
      rw [this] at hw; cases hw
      rcases hp with ⟨o, ho⟩ | ⟨_, _, _, ho, -⟩ <;> cases ho
      exact Or.inr (Or.inl rfl)
    · have : i = 0 := by simp [chBlkH] at hi; omega
      subst this
      have : Mem.wholePtr (Mem.getBytes chBlkH 0 8) = some (.blk 3 0) := by decide
      rw [this] at hw; cases hw
      rcases hp with ⟨o, ho⟩ | ⟨_, _, _, ho, -⟩ <;> cases ho
      exact Or.inr (Or.inr rfl)
    · cases hs
    · have : i = 0 := by simp [chBlkJ] at hi; omega
      subst this
      have : Mem.wholePtr (Mem.getBytes chBlkJ 0 8) = none := by decide
      rw [this] at hw; cases hw

/-- Before the unit runs, the image with an exported pointer chain
satisfies the initial conditions: `g` exported, `h` shared because `g`
points to it, `j` shared because `h` points to it, `k` private. -/
theorem initRel_chain (fs : List (String × Func)) :
    InitRel { funcs := fs, globals := chGlobals } chGenv
      { stackLo := 4096, globalAddr := chAddr, overhead := fun _ => 16 } chMem chFlat 8192 chTa := by
  constructor
  · intro b hb
    match b, hb with
    | n + 4, _ => simp [chMem, chBlocks]
  · intro b hb
    match b, hb with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | n + 4, h => exact absurd h (by simp [chMem])
  · intro b blk hb
    rcases chBlocks_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl, by decide⟩
  · intro b blk hb; rcases chBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨_, rfl, by decide, by decide, by decide⟩
  · intro b blk a hb ha
    rcases chBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ha <;> rfl
  · intro b blk hb hx
    rcases chBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | cases hx
  · intro b b' blk blk' a a' hne hb hb' hta hta'
    rcases chBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases chBlocks_cases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [chTa] at hta hta' <;> subst hta hta' <;> simp_all [chBlkG, chBlkH, chBlkK, chBlkJ]
  · intro b blk a i hb hta hi
    rcases chBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [chTa] at hta <;>
      subst hta <;> simp only [chBlkG, chBlkH, chBlkK, chBlkJ] at hi ⊢
    · refine ⟨(Mem.bytesOf (BitVec.ofNat 64 0x4008)).getD i 0, ?_, hi, _, _, rfl, by decide, rfl, ?_⟩
      · match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · refine ⟨(Mem.bytesOf (BitVec.ofNat 64 0x4018)).getD i 0, ?_, hi, _, _, rfl, by decide, rfl, ?_⟩
      · match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · match i, hi with
      | 0, _ => exact ⟨7, rfl, rfl⟩
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact ⟨0, rfl, rfl⟩
    · refine ⟨0, ?_, rfl⟩
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · intro g; constructor
    · intro b hb
      rcases chGenv_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
    · intro hg
      simp only [chGenv] at hg; simp only [chAddr]
      split at hg
      · cases hg
      · split at hg
        · cases hg
        · split at hg
          · cases hg
          · split at hg
            · cases hg
            · simp [*]
  · intro g b hg
    rcases chGenv_cases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro g hg
    simp only [chGlobals, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · refine ⟨0, chBlkG, rfl, rfl, rfl, fun i hi => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      simp only [chG] at hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · refine ⟨1, chBlkH, rfl, rfl, rfl, fun i hi => ?_, fun h => by cases h⟩
      simp only [chH] at hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · refine ⟨2, chBlkK, rfl, rfl, rfl, fun i hi => ?_, fun h => by cases h⟩
      simp only [chK] at hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · exact ⟨3, chBlkJ, rfl, rfl, rfl, fun i hi => rfl, fun h => by cases h⟩
  · intro g hg; simp only [chGlobals, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> decide
  · intro name b hg
    rcases chGenv_cases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨chG, by simp [chGlobals], rfl⟩
    · exact ⟨chH, by simp [chGlobals], rfl⟩
    · exact ⟨chK, by simp [chGlobals], rfl⟩
    · exact ⟨chJ, by simp [chGlobals], rfl⟩
  · intro n₁ n₂ b h₁ h₂
    rcases chGenv_cases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases chGenv_cases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> first | rfl | cases h
  · intro b hb
    obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.1 hb
    rcases chBlocks_cases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨"g", rfl⟩
    · exact ⟨"h", rfl⟩
    · exact ⟨"k", rfl⟩
    · exact ⟨"j", rfl⟩
  · intro a h1 h2; simp [chFlat, h1, h2]
  · decide
  · decide
  · intro b blk a hb hta
    rcases chBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [chTa] at hta <;>
      subst hta <;> right <;> decide
  · intro g; simp [VerifiedCC.Spike.blockAlign]
  · intro b blk hr hb
    rcases ch_reachable hr with rfl | rfl | rfl <;> simp [chMem, chBlocks] at hb <;> subst hb <;> rfl
  · intro b blk hb; rcases chBlocks_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  · intro b blk hb hx
    have hg : ExportReach { funcs := fs, globals := chGlobals } chGenv chMem 0 :=
      .root (g := chG) (by simp [chGlobals]) rfl rfl
    have hh : ExportReach { funcs := fs, globals := chGlobals } chGenv chMem 1 :=
      .frag (b' := 0) (blk' := chBlkG) (i := 0) (p := .blk 1 0) hg rfl (by decide) (by decide) (Or.inl ⟨0, rfl⟩)
    rcases chBlocks_cases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hg
    · exact hh
    · cases hx
    · exact .frag (b' := 1) (blk' := chBlkH) (i := 0) (p := .blk 3 0) hh rfl (by decide) (by decide)
        (Or.inl ⟨0, rfl⟩)
  · rfl
  · intro _ _; rfl

theorem chMem_closed : ∀ b blk, Mem.Reachable chMem [] b → chMem.blocks b = some blk → blk.shared = true :=
  (initRel_chain []).closed

theorem chMem_update_h : chMem.update 1 { chBlkH with exposed := true } = chMem := by
  simp only [Mem.update, chMem]
  congr 1
  funext b
  split
  · subst_vars; rfl
  · rfl

theorem chMem_update_j : chMem.update 3 { chBlkJ with exposed := true } = chMem := by
  simp only [Mem.update, chMem]
  congr 1
  funext b
  split
  · subst_vars; rfl
  · rfl

/-- Before the unit runs, the environment can follow the chain: it reads
`h`'s address from `g` (its low byte, 8), then `j`'s address from `h` (its
low byte, `0x18`), and then reads `j`. -/
theorem chain_env_follows :
    ∃ m', Mem.EnvAccesses chMem [.read 0x4000 8, .read 0x4008 0x18, .read 0x4018 0] m' := by
  have hpi : Mem.PtrToInt chMem (.blk 1 0) chMem (BitVec.ofNat 64 (0x4008 + 0)) := by
    have := Mem.PtrToInt.blk (m := chMem) (b := 1) (off := 0) (blk := chBlkH) (a := 0x4008) rfl (by decide)
      (.mk (.known rfl rfl rfl) rfl)
    rwa [chMem_update_h] at this
  have hpj : Mem.PtrToInt chMem (.blk 3 0) chMem (BitVec.ofNat 64 (0x4018 + 0)) := by
    have := Mem.PtrToInt.blk (m := chMem) (b := 3) (off := 0) (blk := chBlkJ) (a := 0x4018) rfl (by decide)
      (.mk (.known rfl rfl rfl) rfl)
    rwa [chMem_update_j] at this
  refine ⟨_, .read ⟨0, chBlkG, 0x4000, chMem, ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩,
    .fragLive ⟨chBlkH, rfl, rfl⟩ hpi .nil, Or.inl rfl, .done chMem_closed⟩
    (.read ⟨1, chBlkH, 0x4008, chMem, ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩,
      .fragLive ⟨chBlkJ, rfl, rfl⟩ hpj .nil, Or.inl rfl, .done chMem_closed⟩
    (.read ⟨3, chBlkJ, 0x4018, chMem, ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩,
      .other (by intro p i h; cases h) .nil, Or.inl rfl, .done chMem_closed⟩ .nil))⟩

/-- No live shared block contains `k`'s address. -/
theorem ch_not_sharedAt_k (b : BlockId) (blk : Block) (base : Nat) : ¬ Mem.SharedAt chMem 0x4010 b blk base := by
  rintro ⟨hb, -, hs, ha, h1, h2⟩
  rcases chBlocks_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · cases ha; simp [chBlkG] at h2
  · cases ha; simp [chBlkH] at h2
  · cases hs
  · cases ha; simp at h1

/-- But it cannot access the unrelated private global `k`: reading it is a
contract violation, and no source response accepts it. -/
theorem chain_env_private : Mem.EnvBadAccess chMem [.read 0x4010 7] ∧
    ¬ ∃ m', Mem.EnvAccesses chMem [.read 0x4010 7] m' := by
  refine ⟨.readBad ch_not_sharedAt_k, ?_⟩
  rintro ⟨m', h⟩
  cases h with
  | read hr _ =>
    obtain ⟨b, blk, base, -, he, -⟩ := hr
    exact ch_not_sharedAt_k b blk base he

/-! ### Initializer pointers are resolved by symbol -/

/-- In every initial image of the chain program, whatever block
identifiers `genv` assigns, `g` holds a whole pointer to the block of `h`
and `h` one to the block of `j`. -/
theorem chain_points_by_symbol {fs : List (String × Func)} {genv : String → Option BlockId} {L : Layout}
    {m₀ : Mem} {f₀ : FMem} {sp₀ : Nat} {ta : TA}
    (h : InitRel { funcs := fs, globals := chGlobals } genv L m₀ f₀ sp₀ ta) :
    (∃ bg bh blk, genv "g" = some bg ∧ genv "h" = some bh ∧ m₀.blocks bg = some blk ∧
      ∀ i, i < 8 → blk.contents i = .frag (.blk bh 0) i) ∧
    (∃ bh bj blk, genv "h" = some bh ∧ genv "j" = some bj ∧ m₀.blocks bh = some blk ∧
      ∀ i, i < 8 → blk.contents i = .frag (.blk bj 0) i) := by
  obtain ⟨bg, blkg, hg, hbg, -, hcg, -⟩ := h.declared chG (by simp [chGlobals])
  obtain ⟨bh, blkh, hh, hbh, -, hch, -⟩ := h.declared chH (by simp [chGlobals])
  obtain ⟨bj, -, hj, -⟩ := h.declared chJ (by simp [chGlobals])
  change genv "g" = some bg at hg
  change genv "h" = some bh at hh
  change genv "j" = some bj at hj
  refine ⟨⟨bg, bh, blkg, hg, hh, hbg, fun i hi => ?_⟩, ⟨bh, bj, blkh, hh, hj, hbh, fun i hi => ?_⟩⟩
  · have := hcg i hi
    simp only [chG, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some, InitByte.resolve] at this
    change (genv "h").map _ = _ at this
    rw [hh] at this; exact (Option.some.inj this).symm
  · have := hch i hi
    simp only [chH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some, InitByte.resolve] at this
    change (genv "j").map _ = _ at this
    rw [hj] at this; exact (Option.some.inj this).symm

/-- `genv` with the blocks of `h` and `k` swapped. -/
def swGenv : String → Option BlockId := fun g =>
  if g = "g" then some 0 else if g = "h" then some 2 else if g = "k" then some 1 else if g = "j" then some 3
  else none

/-- The image the swap admitted when initializers named raw block
identifiers: block 0 (`g`) points to block 1, which `swGenv` makes `k`
(holding 7, shared because `g` points to it, at `0x4008`); block 2 is `h`
(holding a pointer to `j`, private). -/
def swMem : Mem :=
  { blocks := fun b =>
      if b = 0 then some chBlkG
      else if b = 1 then some { chBlkK with addr := some 0x4008, exposed := true, shared := true }
      else if b = 2 then some { chBlkH with addr := none, exposed := false, shared := false }
      else if b = 3 then some { chBlkJ with addr := none, exposed := false, shared := false }
      else none,
    next := 4, clock := 1 }

/-- The swapped image is rejected, for every layout, flat image and
placement: `g`'s initializer names `h`, which `swGenv` makes block 2, but
`g`'s block points to block 1. -/
theorem swapped_image_rejected (fs : List (String × Func)) (L : Layout) (f₀ : FMem) (sp₀ : Nat) (ta : TA) :
    ¬ InitRel { funcs := fs, globals := chGlobals } swGenv L swMem f₀ sp₀ ta := by
  intro h
  obtain ⟨⟨bg, bh, blk, hg, hh, hb, hc⟩, -⟩ := chain_points_by_symbol h
  cases hg; cases hh; cases hb
  have := hc 0 (by decide)
  cases this

/-! ### The end of the chain must be shared -/

/-- The chain image with `j` left private: unrevealed, unexposed, unshared. -/
def chMemJPriv : Mem :=
  { chMem with blocks := fun b =>
      if b = 3 then some { chBlkJ with addr := none, exposed := false, shared := false } else chBlocks b }

/-- An image that leaves `j`, the end of the chain `g → h → j`, unshared
is rejected before any environment read, for every symbol table, layout,
flat image and placement: `j` is reachable through `h`, which is shared,
so `InitRel.closed` requires it to be shared. -/
theorem chain_end_unshared_rejected (P : Prog) (genv : String → Option BlockId) (L : Layout) (f₀ : FMem)
    (sp₀ : Nat) (ta : TA) : ¬ InitRel P genv L chMemJPriv f₀ sp₀ ta := by
  intro h
  have hr : Mem.Reachable chMemJPriv [] 3 :=
    ⟨⟨_, rfl, rfl⟩, Or.inr (Or.inr ⟨1, chBlkH, 0, rfl, rfl, rfl, by decide,
      ⟨.blk 3 0, by decide, Or.inl ⟨0, rfl⟩⟩⟩)⟩
  have := h.closed 3 _ hr rfl
  cases this

end VerifiedCC.Spike.Bridge
