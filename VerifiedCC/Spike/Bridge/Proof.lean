/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the MIT licence; see LICENSE.
-/
import VerifiedCC.Spike.Bridge.Access

/-!
# The memory bridge: the simulation

A lockstep backward simulation from `Flat.lts` to `lts`: every flat step is
matched by exactly one source step with the same label, unless the source
silently reaches undefined behaviour. The flat stack-exhaustion fault is
matched by the source `scope` step (anything is related to `fault`).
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

theorem silent_ub {s : State} (h : Step fm P genv s none .wrong) : SilentUB (lts fm P genv) s := by
  refine ⟨.wrong, ?_, trivial⟩
  exact Star.single (L := lts fm P genv) (a := s) (b := .wrong) (l := none) h

theorem step_ret {v : Val} {w : BitVec 64} {stk : List Frame} {stk' : List FFrame} {f : FMem} {sp : Nat}
    (hI : Inv ta L.stackLo top sp m f) (hsp : sp % 8 = 0) (hG : GlobOK genv L ta m)
    (hv : ValRel ta m v w) (hS : StackRel ta m top sp stk stk') {l : Option Event} {t' : FState}
    (hst : Flat.Step fm P L (.ret w stk' f sp) l t') :
    SilentUB (lts fm P genv) (.ret v stk m) ∨
      ∃ s', StateRel genv L top t' s' ∧ Step fm P genv (.ret v stk m) l s' := by
  cases hst with
  | retInternal =>
    cases hS with
    | internal hK hE hS => exact Or.inr ⟨_, .run hI hsp hG hK (hE.set hv _) hS, .retInternal⟩
  | retOut hni =>
    have hni' := hS.noInt' hni
    by_cases hex : ∃ m₁ i, ToAbi m [v] m₁ [i]
    · obtain ⟨m₁₀, i₀, h₀⟩ := hex
      obtain ⟨hu, hl⟩ := toAbi_spec h₀
      obtain ⟨m₁, hab, hI₁, hg₁⟩ := Inv.toAbi_exists [v] [w] hI (.cons hv .nil) hu hl
      obtain ⟨m', hc, hI', hg'⟩ := hI₁.exposeClosure_exists (ptrsOf [v])
      have hle := (hg₁.trans hg').memLe ta 0
      exact Or.inr ⟨_, .wait hI' hsp (hle.globOK hG) (hle.stackRel hS (Nat.zero_le _)) hni',
        .retOut hni' hab hc⟩
    · exact Or.inl (silent_ub (.retOutUB hni' hex))

theorem step_wait {stk : List Frame} {stk' : List FFrame} {f : FMem} {sp : Nat}
    (hI : Inv ta L.stackLo top sp m f) (hsp : sp % 8 = 0) (hG : GlobOK genv L ta m)
    (hS : StackRel ta m top sp stk stk') (hni : ∀ x k env s, stk ≠ .internal x k env :: s)
    {l : Option Event} {t' : FState} (hst : Flat.Step fm P L (.wait stk' f sp) l t') :
    SilentUB (lts fm P genv) (.wait stk m) ∨
      ∃ s', StateRel genv L top t' s' ∧ Step fm P genv (.wait stk m) l s' := by
  cases hst with
  | @extRet x k' env' stk'' _ _ v r w f' hr hw =>
    cases hS with
    | @pending _ base _ k _ env _ stk₀ _ hK hE hS =>
      by_cases hbad : EnvViolation P (.pending x k env :: stk₀) m (.extRet v r w)
      · exact Or.inr ⟨_, .wrong, .envBad hbad⟩
      · simp only [EnvViolation, not_or] at hbad
        obtain ⟨hrb, hwb⟩ := hbad
        have hro := hI.readsOK hr hrb
        obtain ⟨m', haw⟩ : ∃ m', Mem.ApplyWrites m w m' := Classical.byContradiction hwb
        obtain ⟨hI', hle⟩ := hI.applyWrites haw hw
        exact Or.inr ⟨_, .run hI' hsp ((hle 0).globOK hG) ((hle 0).contRel hK (Nat.zero_le _))
          (((hle 0).locRel hE).set (show ValRel ta m' (.int v) v from rfl) _) ((hle 0).stackRel hS (Nat.zero_le _)), .extRet hro haw⟩
  | @callIn _ _ _ g args r w fn f' hni' hf hexp hlen hr hw =>
    by_cases hbad : EnvViolation P stk m (.callIn g args r w)
    · exact Or.inr ⟨_, .wrong, .envBad hbad⟩
    · simp only [EnvViolation, not_or] at hbad
      obtain ⟨hrb, hwb, -⟩ := hbad
      have hro := hI.readsOK hr hrb
      obtain ⟨m', haw⟩ : ∃ m', Mem.ApplyWrites m w m' := Classical.byContradiction hwb
      obtain ⟨hI', hle⟩ := hI.applyWrites haw hw
      exact Or.inr ⟨_, .run hI' hsp ((hle 0).globOK hG) .stop (bindParams_rel (lrel_int args))
        ((hle 0).stackRel hS (Nat.zero_le _)), .callIn hni hf hexp hlen hro haw⟩

theorem step_run (hLo : LayoutOK L top) {s : Stmt} {k : Cont} {k' : FCont} {env : Locals}
    {env' : FLocals} {stk : List Frame} {stk' : List FFrame} {f : FMem} {sp base : Nat}
    (hI : Inv ta L.stackLo top sp m f) (hsp : sp % 8 = 0) (hG : GlobOK genv L ta m)
    (hK : ContRel ta m sp base k k') (hE : LocRel ta m env env') (hS : StackRel ta m top base stk stk')
    {l : Option Event} {t' : FState} (hst : Flat.Step fm P L (.run s k' env' stk' f sp) l t') :
    SilentUB (lts fm P genv) (.run s k env stk m) ∨
      ∃ s', StateRel genv L top t' s' ∧ Step fm P genv (.run s k env stk m) l s' := by
  have hz : (0 : Nat) ≤ sp := Nat.zero_le _
  cases s with
  | skip =>
    cases hst with
    | skipSeq => cases hK with | seq hK => exact Or.inr ⟨_, .run hI hsp hG hK hE hS, .skipSeq⟩
    | skipLoop => cases hK with | loop hK => exact Or.inr ⟨_, .run hI hsp hG hK hE hS, .skipLoop⟩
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
          (hle.stackRel hS (by omega)), ?_⟩
        have := Step.skipEnd (fm := fm) (P := P) (genv := genv) (b := b) (k := k₀) (env := env) (stk := stk) (m := m)
        rwa [hfa] at this
    | skipStop => cases hK with | stop => exact Or.inr ⟨_, (.ret hI hsp hG (show ValRel ta m (.int 0) 0 from rfl) hS), .skipStop⟩
  | seq s₁ s₂ =>
    cases hst with
    | seq => exact Or.inr ⟨_, .run hI hsp hG (.seq hK) hE hS, .seq⟩
  | ite c s₁ s₂ =>
    cases hc : evalInt env c with
    | none => exact Or.inl (silent_ub (.condUB (body := .skip) (Or.inl rfl) hc))
    | some v =>
      have hev := evalInt_rel hE hc
      cases hst with
      | iteT hne => exact Or.inr ⟨_, .run hI hsp hG hK hE hS, .iteT hc (by rw [← hev]; exact hne)⟩
      | iteF heq => exact Or.inr ⟨_, .run hI hsp hG hK hE hS, .iteF (by rw [hc, ← hev, heq])⟩
  | loop c body =>
    cases hc : evalInt env c with
    | none => exact Or.inl (silent_ub (.condUB (s₁ := .skip) (s₂ := .skip) (Or.inr rfl) hc))
    | some v =>
      have hev := evalInt_rel hE hc
      cases hst with
      | loopT hne => exact Or.inr ⟨_, .run hI hsp hG (.loop hK) hE hS, .loopT hc (by rw [← hev]; exact hne)⟩
      | loopF heq => exact Or.inr ⟨_, .run hI hsp hG hK hE hS, .loopF (by rw [hc, ← hev, heq])⟩
  | assign x e =>
    cases hst with
    | assign =>
      cases hv : evalExpr env e with
      | none => exact Or.inl (silent_ub (.memUB hv))
      | some v => exact Or.inr ⟨_, .run hI hsp hG hK (hE.set (evalExpr_rel hE e v hv) x) hS, .assign hv⟩
  | load x c e =>
    cases hst with
    | load hread =>
      by_cases hex : ∃ p m' v, evalPtr env e = some p ∧ Mem.Load m c p m' v
      · obtain ⟨p, m₀, v₀, hp, hL⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)] at hread
        obtain ⟨m', v, hL', hI', hg, hv⟩ := hI.load ht ⟨m₀, v₀, hL⟩ hread
        have hle := hg.memLe ta 0
        exact Or.inr ⟨_, .run hI' hsp (hle.globOK hG) (hle.contRel hK hz) ((hle.locRel hE).set hv x)
          (hle.stackRel hS (Nat.zero_le _)), .load hp hL'⟩
      · exact Or.inl (silent_ub (.memUB fun p hp ⟨m', v, hL⟩ => hex ⟨p, m', v, hp, hL⟩))
  | store c e₁ e₂ =>
    cases hst with
    | store hw =>
      by_cases hex : ∃ p v m', evalPtr env e₁ = some p ∧ evalExpr env e₂ = some v ∧ Mem.Store m c p v m'
      · obtain ⟨p, v, m', hp, hv, hS'⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        have hvw := evalExpr_rel hE e₂ v hv
        rw [hev, ofNat_toNat (hI.lt_of_ptrTgt ht)] at hw
        obtain ⟨hI', hle⟩ := hI.store ht hvw hS' hw
        exact Or.inr ⟨_, .run hI' hsp ((hle 0).globOK hG) ((hle 0).contRel hK hz) ((hle 0).locRel hE)
          ((hle 0).stackRel hS (Nat.zero_le _)), .store hp hv hS'⟩
      · exact Or.inl (silent_ub (.memUB fun p v hp hv ⟨m', hs⟩ => hex ⟨p, v, m', hp, hv, hs⟩))
  | ptrAdd x e₁ e₂ =>
    cases hst with
    | ptrAdd =>
      by_cases hex : ∃ p n p', evalPtr env e₁ = some p ∧ evalInt env e₂ = some n ∧ Mem.PtrAdd m p n.toInt p'
      · obtain ⟨p, n, p', hp, hn, hpa⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        have hen := evalInt_rel hE hn
        obtain ⟨t', ht', heq⟩ := hI.ptrAdd_tgt ht hpa
        exact Or.inr ⟨_, .run hI hsp hG hK (hE.set (show ValRel ta m (.ptr p') (Flat.evalExpr env' e₁ + Flat.evalExpr env' e₂) from
          ⟨t', ht', by rw [hev, hen, heq]⟩) x) hS, .ptrAdd hp hn hpa⟩
      · exact Or.inl (silent_ub (.memUB fun p n hp hn ⟨p', h⟩ => hex ⟨p, n, p', hp, hn, h⟩))
  | ptrToInt x e =>
    cases hst with
    | ptrToInt =>
      by_cases hex : ∃ p, evalPtr env e = some p ∧ Mem.LivePtr m p
      · obtain ⟨p, hp, hl⟩ := hex
        obtain ⟨t, ht, hev⟩ := evalPtr_rel hE hp
        obtain ⟨m', hpi, hI', hg, -⟩ := hI.ptrToInt_exists ht hl
        have hle := hg.memLe ta 0
        exact Or.inr ⟨_, .run hI' hsp (hle.globOK hG) (hle.contRel hK hz)
          ((hle.locRel hE).set (show ValRel ta m' (.int _) _ from hev) x) (hle.stackRel hS (Nat.zero_le _)),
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
        exact Or.inr ⟨_, .run hI hsp hG hK (hE.set (show ValRel ta m (.ptr q) (Flat.evalExpr env' e) from
          ⟨v.toNat, hI.intToPtr_tgt hq, by rw [hev, ofNat_toNat_bv]⟩) x) hS,
          .intToPtr hv hq⟩
  | ptrEq x e₁ e₂ =>
    cases hst with
    | ptrEq =>
      by_cases hex : ∃ p q r, evalPtr env e₁ = some p ∧ evalPtr env e₂ = some q ∧ Mem.PtrEq m p q r
      · obtain ⟨p, q, r, hp, hq, hr⟩ := hex
        obtain ⟨t₁, ht₁, he₁⟩ := evalPtr_rel hE hp
        obtain ⟨t₂, ht₂, he₂⟩ := evalPtr_rel hE hq
        have hr' := hI.ptrEq ht₁ ht₂ hr
        refine Or.inr ⟨_, .run hI hsp hG hK (hE.set ?_ x) hS, .ptrEq hp hq hr'⟩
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
          ⟨a, ⟨blk, a, hb, hta, Nat.zero_le _, rfl⟩, rfl⟩) x) hS,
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
          exact Or.inr ⟨_, .run hI hsp hG hK (hE.set (show ValRel ta m (.int r) r from rfl) x) hS, .fop h₁ h₂ hp⟩
  | scope x n body =>
    cases hst with
    | scope hn hfit =>
      have htop := Nat.le_trans hK.le hS.le
      have hI' := hI.alloc' hLo.lo_pos hn hsp hLo.lo_align hfit htop hLo.top_lt
      have hle := hI.memLe_alloc n (sp - alignUp n) 0
      have hal := le_alignUp n
      have ham := alignUp_mod n
      have hsp' : sp - alignUp n + alignUp n = sp := by omega
      have hK' : ContRel (extTa ta m.next (sp - alignUp n)) (m.alloc n).1 (sp - alignUp n) base
          (.endScope m.next k) (.endScope sp k') := by
        have := ContRel.endScope (ta := extTa ta m.next (sp - alignUp n)) (m := (m.alloc n).1) (k := k)
          (sp := sp - alignUp n) (base := base) (b := m.next) (blk := newBlock m n) (by simp [alloc_blocks]) rfl hn (by simp [extTa])
          (by simp only [newBlock]; rw [hsp']; exact hle.contRel hK hz)
        simpa only [newBlock, hsp'] using this
      exact Or.inr ⟨_, .run hI' (by omega) (hle.globOK hG) hK'
        ((hle.locRel hE).set (show ValRel (extTa ta m.next (sp - alignUp n)) (m.alloc n).1
          (.ptr (.blk m.next 0)) (BitVec.ofNat 64 (sp - alignUp n)) from
          ⟨sp - alignUp n, ⟨newBlock m n, sp - alignUp n, by simp [alloc_blocks], by simp [extTa],
          Nat.zero_le _, rfl⟩, rfl⟩) x) (hle.stackRel hS (Nat.zero_le _)), .scope hn⟩
    | scopeFault hn _ => exact Or.inr ⟨_, .fault, .scope hn⟩
  | call x g args =>
    cases hst with
    | call hf hlen =>
      cases hv : args.mapM (evalExpr env) with
      | none => exact Or.inl (silent_ub (.callUB fun fn _ vs hvs => by rw [hv] at hvs; cases hvs))
      | some vs =>
        have hlr := mapM_rel hE args vs hv
        exact Or.inr ⟨_, .run hI hsp hG .stop (bindParams_rel hlr) (.internal hK hE hS),
          .call hf hv (by rw [mapM_length hv, hlen])⟩
  | ret e =>
    cases hst with
    | ret =>
      cases hv : evalExpr env e with
      | none => exact Or.inl (silent_ub (.memUB hv))
      | some v =>
        have hvw := evalExpr_rel hE e v hv
        obtain ⟨hI', hle⟩ := freeScopes k hK hI hsp hS.le
        rw [hK.base_eq]
        exact Or.inr ⟨_, .ret hI' (hK.aligned hsp) (hle.globOK hG) (hle.valRel hvw)
          (hle.stackRel hS (Nat.le_refl _)), .ret hv⟩
  | ext x g args =>
    cases hst with
    | ext =>
      by_cases hex : ∃ vs m₁ is, args.mapM (evalExpr env) = some vs ∧ ToAbi m vs m₁ is
      · obtain ⟨vs, m₁₀, is₀, hv, hta₀⟩ := hex
        obtain ⟨hu, hl⟩ := toAbi_spec hta₀
        have hlr := mapM_rel hE args vs hv
        obtain ⟨m₁, hab, hI₁, hg₁⟩ := Inv.toAbi_exists vs _ hI hlr hu hl
        obtain ⟨m', hc, hI', hg'⟩ := hI₁.exposeClosure_exists (ptrsOf vs)
        have hle := (hg₁.trans hg').memLe ta 0
        exact Or.inr ⟨_, .wait hI' hsp (hle.globOK hG)
          (.pending (hle.contRel hK hz) (hle.locRel hE) (hle.stackRel hS (Nat.zero_le _))) (by simp),
          .ext hv hab hc⟩
      · exact Or.inl (silent_ub (.extUB fun vs hvs ⟨m₁, is, h⟩ => hex ⟨vs, m₁, is, hvs, h⟩))

end Sim

end VerifiedCC.Spike.Bridge
