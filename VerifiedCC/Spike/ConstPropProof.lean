/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.ConstProp

namespace VerifiedCC.Spike.ConstProp

open VerifiedCC.Sem

/-! ### Agreement of concrete and abstract environments -/

def Agree (env : Locals) (ae : AEnv) : Prop := ∀ x v, ae x = some v → env x = .int v

/-- `a` knows at least what `b` knows. -/
def AEnv.Le (a b : AEnv) : Prop := ∀ x v, b x = some v → a x = some v

theorem AEnv.Le.refl (a : AEnv) : a.Le a := fun _ _ h => h

theorem AEnv.Le.trans {a b c : AEnv} (h₁ : a.Le b) (h₂ : b.Le c) : a.Le c :=
  fun x v h => h₁ x v (h₂ x v h)

theorem Agree.mono {env : Locals} {a b : AEnv} (h : Agree env a) (hle : a.Le b) : Agree env b :=
  fun x v hx => h x v (hle x v hx)

theorem Agree.top (env : Locals) : Agree env AEnv.top := fun _ _ h => by cases h

theorem Agree.set_none {env : Locals} {ae : AEnv} (h : Agree env ae) (x : Var) (v : Val) :
    Agree (env.set x v) (ae.set x none) := by
  intro y w hy
  simp only [AEnv.set, Locals.set] at hy ⊢
  split at hy
  · cases hy
  · rename_i hne; simp only [hne, ↓reduceIte]; exact h _ _ hy

theorem Agree.set_some {env : Locals} {ae : AEnv} (h : Agree env ae) (x : Var) (v : BitVec 64) :
    Agree (env.set x (.int v)) (ae.set x (some v)) := by
  intro y w hy
  simp only [AEnv.set, Locals.set] at hy ⊢
  split at hy
  · cases hy; simp_all
  · rename_i hne; simp only [hne, ↓reduceIte]; exact h _ _ hy

theorem AEnv.le_kill (ae : AEnv) (xs : List Var) : ae.Le (ae.kill xs) := by
  intro x v h
  simp only [AEnv.kill] at h
  split at h
  · cases h
  · exact h

theorem AEnv.kill_kill (ae : AEnv) (xs : List Var) : (ae.kill xs).kill xs = ae.kill xs := by
  funext y
  simp only [AEnv.kill]
  split <;> simp_all

theorem AEnv.le_join_left (a b : AEnv) : a.Le (a.join b) := by
  intro x v h
  simp only [AEnv.join] at h
  split at h
  · exact h
  · cases h

theorem AEnv.le_join_right (a b : AEnv) : b.Le (a.join b) := by
  intro x v h
  simp only [AEnv.join] at h
  split at h
  · rename_i h'; rw [← h']; exact h
  · cases h

/-! ### Simplification preserves evaluation -/

theorem evalExpr_simp {env : Locals} {ae : AEnv} (h : Agree env ae) :
    ∀ e, evalExpr env (ConstProp.simp ae e) = evalExpr env e
  | .const _ => rfl
  | .var x => by
    simp only [ConstProp.simp]
    cases hx : ae x with
    | none => rfl
    | some v => simp [evalExpr, h x v hx]
  | .binop op a b => by
    have iha := evalExpr_simp h a
    have ihb := evalExpr_simp h b
    simp only [ConstProp.simp]
    cases ha : ConstProp.simp ae a <;> cases hb : ConstProp.simp ae b <;> rw [ha] at iha <;>
      rw [hb] at ihb <;> simp only [evalExpr] at iha ihb ⊢ <;> rw [← iha, ← ihb] <;> rfl

theorem evalInt_simp {env : Locals} {ae : AEnv} (h : Agree env ae) (e : Expr) :
    evalInt env (ConstProp.simp ae e) = evalInt env e := by
  simp only [evalInt, evalExpr_simp h]

theorem evalCond_simp {env : Locals} {ae : AEnv} (h : Agree env ae) (m : Mem) (e : Expr) :
    evalCond env m (ConstProp.simp ae e) = evalCond env m e := by
  simp only [evalCond, evalExpr_simp h]

theorem evalPtr_simp {env : Locals} {ae : AEnv} (h : Agree env ae) (e : Expr) :
    evalPtr env (ConstProp.simp ae e) = evalPtr env e := by
  simp only [evalPtr, evalExpr_simp h]

theorem mapM_simp {env : Locals} {ae : AEnv} (h : Agree env ae) :
    ∀ args : List Expr, (args.map (ConstProp.simp ae)).mapM (evalExpr env) = args.mapM (evalExpr env)
  | [] => rfl
  | e :: es => by simp [List.mapM_cons, evalExpr_simp h, mapM_simp h es]

/-! ### Shapes of `transf` -/

section Shapes
variable (fm : FloatModel) (ae : AEnv)

def assignOut (e : Expr) : Option (BitVec 64) :=
  match e with
  | .const v => some v
  | _ => none

theorem transf_assign (x : Var) (e : Expr) :
    transf fm ae (.assign x e) = (.assign x (ConstProp.simp ae e), ae.set x (assignOut (ConstProp.simp ae e))) := by
  cases h : ConstProp.simp ae e <;> simp [transf, h, assignOut]

theorem transf_fop (x : Var) (op : FOp) (a b : Expr) :
    (∃ u v, ConstProp.simp ae a = .const u ∧ ConstProp.simp ae b = .const v ∧
      transf fm ae (.fop x op a b) = (.assign x (.const (fm.eval op u v)), ae.set x (some (fm.eval op u v)))) ∨
    transf fm ae (.fop x op a b) = (.fop x op (ConstProp.simp ae a) (ConstProp.simp ae b), ae.set x none) := by
  cases ha : ConstProp.simp ae a <;> cases hb : ConstProp.simp ae b <;> simp [transf, ha, hb]

theorem transf_scope (x : Var) (n : Nat) (body : Stmt) :
    transf fm ae (.scope x n body) =
      (.scope x n (transf fm (ae.set x none) body).1, (transf fm (ae.set x none) body).2) := rfl

theorem transf_seq (s₁ s₂ : Stmt) :
    transf fm ae (.seq s₁ s₂) =
      (.seq (transf fm ae s₁).1 (transf fm (transf fm ae s₁).2 s₂).1, (transf fm (transf fm ae s₁).2 s₂).2) := rfl

theorem transf_ite (c : Expr) (s₁ s₂ : Stmt) :
    transf fm ae (.ite c s₁ s₂) =
      (.ite (ConstProp.simp ae c) (transf fm ae s₁).1 (transf fm ae s₂).1,
        (transf fm ae s₁).2.join (transf fm ae s₂).2) := rfl

theorem transf_loop (c : Expr) (body : Stmt) :
    transf fm ae (.loop c body) =
      (.loop (ConstProp.simp (ae.kill (assigned body)) c) (transf fm (ae.kill (assigned body)) body).1,
        ae.kill (assigned body)) := rfl

end Shapes

/-- The abstract environment is unchanged at variables a statement does not assign. -/
theorem transf_unassigned (fm : FloatModel) :
    ∀ (s : Stmt) (ae : AEnv) (x : Var), x ∉ assigned s → (transf fm ae s).2 x = ae x
  | .skip, _, _, _ => rfl
  | .assign y e, ae, x, hx => by
    rw [transf_assign]; simp_all [assigned, AEnv.set]
  | .load .., _, _, hx | .ptrAdd .., _, _, hx | .ptrToInt .., _, _, hx | .intToPtr .., _, _, hx
  | .ptrEq .., _, _, hx | .addrOf .., _, _, hx | .call .., _, _, hx | .ext .., _, _, hx => by
    simp_all [transf, assigned, AEnv.set]
  | .store .., _, _, _ | .ret _, _, _, _ => rfl
  | .fop y op a b, ae, x, hx => by
    rcases transf_fop fm ae y op a b with ⟨u, v, -, -, h⟩ | h <;> rw [h] <;>
      simp_all [assigned, AEnv.set]
  | .scope y n body, ae, x, hx => by
    simp only [assigned, List.mem_cons, not_or] at hx
    rw [transf_scope, transf_unassigned fm body _ x hx.2]
    simp [AEnv.set, hx.1]
  | .seq s₁ s₂, ae, x, hx => by
    simp only [assigned, List.mem_append, not_or] at hx
    rw [transf_seq, transf_unassigned fm s₂ _ x hx.2, transf_unassigned fm s₁ _ x hx.1]
  | .ite c s₁ s₂, ae, x, hx => by
    simp only [assigned, List.mem_append, not_or] at hx
    rw [transf_ite]
    simp only [AEnv.join, transf_unassigned fm s₁ _ x hx.1, transf_unassigned fm s₂ _ x hx.2]
    simp
  | .loop c body, ae, x, hx => by
    simp only [assigned] at hx
    rw [transf_loop]
    simp [AEnv.kill, hx]

theorem transf_loop_le (fm : FloatModel) (ae₀ : AEnv) (body : Stmt)
    (hk : ae₀.kill (assigned body) = ae₀) : (transf fm ae₀ body).2.Le ae₀ := by
  intro x v h
  have hx : x ∉ assigned body := by
    intro hm
    rw [← hk] at h
    simp [AEnv.kill, hm] at h
  rw [transf_unassigned fm body ae₀ x hx]
  exact h

theorem agree_assign {env : Locals} {ae : AEnv} (h : Agree env ae) {e : Expr} {v : Val} (x : Var)
    (hv : evalExpr env (ConstProp.simp ae e) = some v) :
    Agree (env.set x v) (ae.set x (assignOut (ConstProp.simp ae e))) := by
  cases he : ConstProp.simp ae e with
  | const c =>
    rw [he] at hv; cases hv; exact h.set_some x c
  | var _ => exact h.set_none x v
  | binop _ _ _ => exact h.set_none x v

/-! ### Relating target and source states -/

section Rel
variable (fm : FloatModel)

/-- A transformed continuation, to be resumed in an environment that agrees
with the abstract environment index. -/
inductive ContRel : AEnv → Cont → Cont → Prop
  | stop {ae} : ContRel ae .stop .stop
  | seq {ae ae₁ s k' k} : ae.Le ae₁ → ContRel (transf fm ae₁ s).2 k' k →
      ContRel ae (.seq (transf fm ae₁ s).1 k') (.seq s k)
  | loop {ae ae₀ c body k' k} : ae₀.kill (assigned body) = ae₀ → ae.Le ae₀ → ContRel ae₀ k' k →
      ContRel ae (.loop (ConstProp.simp ae₀ c) (transf fm ae₀ body).1 k') (.loop c body k)
  | endScope {ae b k' k} : ContRel ae k' k → ContRel ae (.endScope b k') (.endScope b k)

inductive FrameRel : Frame → Frame → Prop
  | internal {ae x k' k env} : Agree env ae → ContRel fm (ae.set x none) k' k →
      FrameRel (.internal x k' env) (.internal x k env)
  | pending {ae x k' k env} : Agree env ae → ContRel fm (ae.set x none) k' k →
      FrameRel (.pending x k' env) (.pending x k env)

inductive StackRel : List Frame → List Frame → Prop
  | nil : StackRel [] []
  | cons {f' f stk' stk} : FrameRel fm f' f → StackRel stk' stk → StackRel (f' :: stk') (f :: stk)

/-- Target state (transformed program) related to source state (original). -/
inductive StateRel : State → State → Prop
  | run {ae s k' k env stk' stk m} : Agree env ae → ContRel fm (transf fm ae s).2 k' k →
      StackRel fm stk' stk → StateRel (.run (transf fm ae s).1 k' env stk' m) (.run s k env stk m)
  | ret {v stk' stk m} : StackRel fm stk' stk → StateRel (.ret v stk' m) (.ret v stk m)
  | wait {stk' stk m} : StackRel fm stk' stk → StateRel (.wait stk' m) (.wait stk m)
  | wrong : StateRel .wrong .wrong
  | envWrong : StateRel .envWrong .envWrong

variable {fm}

theorem ContRel.mono {ae k' k} (h : ContRel fm ae k' k) : ∀ {ae'}, ae'.Le ae → ContRel fm ae' k' k := by
  induction h with
  | stop => intro _ _; exact .stop
  | seq hle hK _ => intro _ h; exact .seq (h.trans hle) hK
  | loop hk hle hK _ => intro _ h; exact .loop hk (h.trans hle) hK
  | endScope _ ih => intro _ h; exact .endScope (ih h)

theorem ContRel.scopes {ae k' k} (h : ContRel fm ae k' k) : k'.scopes = k.scopes := by
  induction h with
  | stop => rfl
  | seq _ _ ih | loop _ _ _ ih => exact ih
  | endScope _ ih => simp [Cont.scopes, ih]

theorem StackRel.noInt {stk' stk} (h : StackRel fm stk' stk) :
    (∀ x k env s, stk' ≠ .internal x k env :: s) → (∀ x k env s, stk ≠ .internal x k env :: s) := by
  cases h with
  | nil => intro _; simp
  | cons hf _ =>
    cases hf
    · intro h; exact (h _ _ _ _ rfl).elim
    · simp

theorem StackRel.noInt' {stk' stk} (h : StackRel fm stk' stk) :
    (∀ x k env s, stk ≠ .internal x k env :: s) → (∀ x k env s, stk' ≠ .internal x k env :: s) := by
  cases h with
  | nil => intro _; simp
  | cons hf _ =>
    cases hf
    · intro h; exact (h _ _ _ _ rfl).elim
    · simp

theorem StackRel.pend {stk' stk} (h : StackRel fm stk' stk) :
    (∃ x k env s, stk' = .pending x k env :: s) → (∃ x k env s, stk = .pending x k env :: s) := by
  rintro ⟨x, k, env, s, rfl⟩
  cases h with
  | cons hf _ => cases hf; exact ⟨_, _, _, _, rfl⟩

theorem StackRel.pend' {stk' stk} (h : StackRel fm stk' stk) :
    (∃ x k env s, stk = .pending x k env :: s) → (∃ x k env s, stk' = .pending x k env :: s) := by
  rintro ⟨x, k, env, s, rfl⟩
  cases h with
  | cons hf _ => cases hf; exact ⟨_, _, _, _, rfl⟩

theorem StackRel.isInt {stk' stk} (h : StackRel fm stk' stk) :
    (∃ x k env s, stk' = .internal x k env :: s) → (∃ x k env s, stk = .internal x k env :: s) := by
  rintro ⟨x, k, env, s, rfl⟩
  cases h with
  | cons hf _ => cases hf; exact ⟨_, _, _, _, rfl⟩

theorem StackRel.isInt' {stk' stk} (h : StackRel fm stk' stk) :
    (∃ x k env s, stk = .internal x k env :: s) → (∃ x k env s, stk' = .internal x k env :: s) := by
  rintro ⟨x, k, env, s, rfl⟩
  cases h with
  | cons hf _ => cases hf; exact ⟨_, _, _, _, rfl⟩

theorem rel_run {ae s s' ae' k' k env stk' stk m} (h : transf fm ae s = (s', ae')) (hA : Agree env ae)
    (hK : ContRel fm ae' k' k) (hS : StackRel fm stk' stk) :
    StateRel fm (.run s' k' env stk' m) (.run s k env stk m) := by
  have h1 : s' = (transf fm ae s).1 := by rw [h]
  have h2 : ae' = (transf fm ae s).2 := by rw [h]
  subst h1 h2
  exact .run hA hK hS

theorem rel_skip {ae k' k env stk' stk m} (hA : Agree env ae) (hK : ContRel fm ae k' k)
    (hS : StackRel fm stk' stk) : StateRel fm (.run .skip k' env stk' m) (.run .skip k env stk m) :=
  rel_run (ae := ae) rfl hA hK hS

end Rel

theorem findFunc_transf (fm : FloatModel) (P : Prog) (f : String) :
    findFunc (transfProg fm P) f = (findFunc P f).map (transfFunc fm) := by
  simp only [findFunc, transfProg]
  induction P.funcs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n, fn⟩ := p
    cases h : f == n <;> simp [List.lookup, h, ih]

theorem envViolation_transf {fm : FloatModel} {P : Prog} {stk' stk : List Frame} {m : Mem} {e : Event}
    (hS : StackRel fm stk' stk) (h : EnvViolation (transfProg fm P) stk' m e) : EnvViolation P stk m e := by
  cases e with
  | extCall | retOut => exact h.elim
  | extRet => exact ⟨hS.pend h.1, h.2⟩
  | callIn f args acc =>
    obtain ⟨hni, h⟩ := h
    refine ⟨hS.noInt hni, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr fun fn hfn => h (transfFunc fm fn) ?_
      rw [findFunc_transf, hfn]; rfl

theorem envViolation_transf' {fm : FloatModel} {P : Prog} {stk' stk : List Frame} {m : Mem} {e : Event}
    (hS : StackRel fm stk' stk) (h : EnvViolation P stk m e) : EnvViolation (transfProg fm P) stk' m e := by
  cases e with
  | extCall | retOut => exact h.elim
  | extRet => exact ⟨hS.pend' h.1, h.2⟩
  | callIn f args acc =>
    obtain ⟨hni, h⟩ := h
    refine ⟨hS.noInt' hni, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr fun fn hfn => ?_
      rw [findFunc_transf] at hfn
      obtain ⟨fn₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hfn
      exact h fn₀ h₀

/-! ### Lockstep simulation -/

/-- Closes the goals of UB rules that cannot apply to the statement at hand. -/
local macro "junk" : tactic =>
  `(tactic| first
    | (rename_i h; simp [MemOpUndefined] at h; done)
    | (rename_i h _; simp at h; done))

section Sim
variable {fm : FloatModel} {P : Prog} {genv : String → Option BlockId}

/-- Every target step is matched by a source step with the same label. -/
theorem step_sim {t s : State} {l : Option Event} {t' : State} (hR : StateRel fm t s)
    (hst : Step fm (transfProg fm P) genv t l t') :
    ∃ s', StateRel fm t' s' ∧ Step fm P genv s l s' := by
  cases hR with
  | wrong => cases hst
  | envWrong => cases hst
  | wait hS =>
    cases hst with
    | extRet hr =>
      cases hS with
      | cons hf hS => cases hf with
        | pending hA hK => exact ⟨_, rel_skip (hA.set_none _ _) hK hS, .extRet hr⟩
    | callIn hni hf hexp hlen hr =>
      rw [findFunc_transf] at hf
      obtain ⟨fn, hfn, rfl⟩ := Option.map_eq_some_iff.1 hf
      exact ⟨_, .run (ae := AEnv.top) (s := fn.body) (Agree.top _) .stop hS,
        .callIn (hS.noInt hni) hfn hexp hlen hr⟩
    | envBad hv => exact ⟨_, .envWrong, .envBad (envViolation_transf hS hv)⟩
  | ret hS =>
    cases hst with
    | retInternal =>
      cases hS with
      | cons hf hS => cases hf with
        | internal hA hK => exact ⟨_, rel_skip (hA.set_none _ _) hK hS, .retInternal⟩
    | retOut hni ha hc => exact ⟨_, .wait hS, .retOut (hS.noInt hni) ha hc⟩
    | retOutUB hni ha => exact ⟨_, .wrong, .retOutUB (hS.noInt hni) ha⟩
  | @run ae s k' k env stk' stk m hA hK hS =>
    cases s with
    | skip =>
      simp only [transf] at hst hK
      cases hK with
      | stop =>
        cases hst with
        | skipStop => exact ⟨_, .ret hS, .skipStop⟩
        | _ => junk
      | seq hle hK =>
        cases hst with
        | skipSeq => exact ⟨_, .run (hA.mono hle) hK hS, .skipSeq⟩
        | _ => junk
      | @loop _ ae₀ c body _ _ hk hle hK =>
        cases hst with
        | skipLoop =>
          exact ⟨_, rel_run (ae := ae₀) (by rw [transf_loop, hk]) (hA.mono hle) hK hS, .skipLoop⟩
        | _ => junk
      | endScope hK =>
        cases hst with
        | skipEnd => exact ⟨_, rel_skip hA hK hS, .skipEnd⟩
        | _ => junk
    | assign x e =>
      rw [transf_assign] at hst hK
      dsimp only at hst hK
      cases hst with
      | assign hv =>
        exact ⟨_, rel_skip (agree_assign hA x hv) hK hS, .assign (by rwa [evalExpr_simp hA] at hv)⟩
      | memUB h => exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalExpr_simp hA] using h)⟩
      | _ => junk
    | load x c p =>
      simp only [transf] at hst hK
      cases hst with
      | load hp hl =>
        exact ⟨_, rel_skip (hA.set_none _ _) hK hS, .load (by rwa [evalPtr_simp hA] at hp) hl⟩
      | memUB h => exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA] using h)⟩
      | _ => junk
    | store c p v =>
      simp only [transf] at hst hK
      cases hst with
      | store hp hv hs =>
        exact ⟨_, rel_skip hA hK hS,
          .store (by rwa [evalPtr_simp hA] at hp) (by rwa [evalExpr_simp hA] at hv) hs⟩
      | memUB h =>
        exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA, evalExpr_simp hA] using h)⟩
      | _ => junk
    | ptrAdd x p n =>
      simp only [transf] at hst hK
      cases hst with
      | ptrAdd hp hn ha =>
        exact ⟨_, rel_skip (hA.set_none _ _) hK hS,
          .ptrAdd (by rwa [evalPtr_simp hA] at hp) (by rwa [evalInt_simp hA] at hn) ha⟩
      | memUB h =>
        exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA, evalInt_simp hA] using h)⟩
      | _ => junk
    | ptrToInt x p =>
      simp only [transf] at hst hK
      cases hst with
      | ptrToInt hp hl hc =>
        exact ⟨_, rel_skip (hA.set_none _ _) hK hS, .ptrToInt (by rwa [evalPtr_simp hA] at hp) hl hc⟩
      | memUB h => exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA] using h)⟩
      | _ => junk
    | intToPtr x e =>
      simp only [transf] at hst hK
      cases hst with
      | intToPtr hv hp =>
        exact ⟨_, rel_skip (hA.set_none _ _) hK hS, .intToPtr (by rwa [evalInt_simp hA] at hv) hp⟩
      | memUB h => exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalInt_simp hA] using h)⟩
      | _ => junk
    | ptrEq x p q =>
      simp only [transf] at hst hK
      cases hst with
      | ptrEq hp hq hr =>
        exact ⟨_, rel_skip (hA.set_none _ _) hK hS,
          .ptrEq (by rwa [evalPtr_simp hA] at hp) (by rwa [evalPtr_simp hA] at hq) hr⟩
      | memUB h => exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA] using h)⟩
      | _ => junk
    | addrOf x g =>
      simp only [transf] at hst hK
      cases hst with
      | addrOf hg => exact ⟨_, rel_skip (hA.set_none _ _) hK hS, .addrOf hg⟩
      | memUB h => exact ⟨_, .wrong, .memUB h⟩
      | _ => junk
    | fop x op a b =>
      rcases transf_fop fm ae x op a b with ⟨u, v, ha, hb, heq⟩ | heq <;> rw [heq] at hst hK <;>
        dsimp only at hst hK
      · cases hst with
        | assign hv =>
          simp only [evalExpr] at hv
          cases hv
          exact ⟨_, rel_skip (hA.set_some _ _) hK hS,
            .fop (by rw [← evalInt_simp hA, ha]; rfl) (by rw [← evalInt_simp hA, hb]; rfl)
              (fm.eval_permitted _ _ _)⟩
        | memUB h => simp [MemOpUndefined, evalExpr] at h
        | _ => junk
      · cases hst with
        | fop ha hb hp =>
          exact ⟨_, rel_skip (hA.set_none _ _) hK hS,
            .fop (by rwa [evalInt_simp hA] at ha) (by rwa [evalInt_simp hA] at hb) hp⟩
        | memUB h => exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalInt_simp hA] using h)⟩
        | _ => junk
    | scope x n body =>
      rw [transf_scope] at hst hK
      dsimp only at hst hK
      cases hst with
      | scope hn hpl => exact ⟨_, .run (ae := ae.set x none) (hA.set_none _ _) (.endScope hK) hS, .scope hn hpl⟩
      | memUB h => exact ⟨_, .wrong, .memUB h⟩
      | _ => junk
    | call x f args =>
      simp only [transf] at hst hK
      cases hst with
      | call hf hargs hlen hdet =>
        rw [findFunc_transf] at hf
        obtain ⟨fn, hfn, rfl⟩ := Option.map_eq_some_iff.1 hf
        rw [mapM_simp hA] at hargs
        exact ⟨_, .run (ae := AEnv.top) (s := fn.body) (Agree.top _) .stop (.cons (.internal hA hK) hS),
          .call hfn hargs hlen hdet⟩
      | callUB h =>
        exact ⟨_, .wrong, .callUB fun fn hfn vs hvs =>
          h (transfFunc fm fn) (by rw [findFunc_transf, hfn]; rfl) vs (by rw [mapM_simp hA]; exact hvs)⟩
      | callArgUB hargs hind =>
        rw [mapM_simp hA] at hargs
        exact ⟨_, .wrong, .callArgUB hargs hind⟩
      | _ => junk
    | ext x f args =>
      simp only [transf] at hst hK
      cases hst with
      | ext hargs ha hc =>
        rw [mapM_simp hA] at hargs
        exact ⟨_, .wait (.cons (.pending hA hK) hS), .ext hargs ha hc⟩
      | extUB h =>
        exact ⟨_, .wrong, .extUB fun vs hvs => h vs (by rw [mapM_simp hA]; exact hvs)⟩
      | _ => junk
    | seq s₁ s₂ =>
      rw [transf_seq] at hst hK
      dsimp only at hst hK
      cases hst with
      | seq => exact ⟨_, .run hA (.seq (AEnv.Le.refl _) hK) hS, .seq⟩
      | _ => junk
    | ite c s₁ s₂ =>
      rw [transf_ite] at hst hK
      dsimp only at hst hK
      cases hst with
      | iteT hv =>
        exact ⟨_, .run hA (hK.mono (AEnv.le_join_left _ _)) hS,
          .iteT (by rwa [evalCond_simp hA] at hv)⟩
      | iteF hv =>
        exact ⟨_, .run hA (hK.mono (AEnv.le_join_right _ _)) hS,
          .iteF (by rwa [evalCond_simp hA] at hv)⟩
      | condUB hc hv =>
        rcases hc with hc | hc <;> cases hc
        exact ⟨_, .wrong, .condUB (body := .skip) (Or.inl rfl) (by rwa [evalCond_simp hA] at hv)⟩
      | _ => junk
    | loop c body =>
      have hA' := hA.mono (AEnv.le_kill ae (assigned body))
      rw [transf_loop] at hst hK
      dsimp only at hst hK
      cases hst with
      | loopT hv =>
        exact ⟨_, .run hA' (.loop (AEnv.kill_kill _ _)
            (transf_loop_le fm _ body (AEnv.kill_kill _ _)) hK) hS,
          .loopT (by rwa [evalCond_simp hA'] at hv)⟩
      | loopF hv => exact ⟨_, rel_skip hA' hK hS, .loopF (by rwa [evalCond_simp hA'] at hv)⟩
      | condUB hc hv =>
        rcases hc with hc | hc <;> cases hc
        exact ⟨_, .wrong, .condUB (s₁ := .skip) (s₂ := .skip) (Or.inr rfl) (by rwa [evalCond_simp hA'] at hv)⟩
      | _ => junk
    | ret e =>
      simp only [transf] at hst hK
      cases hst with
      | ret hv hint hdet =>
        refine ⟨_, .ret hS, ?_⟩
        rw [hK.scopes]
        exact .ret (by rwa [evalExpr_simp hA] at hv) (hS.isInt hint) hdet
      | retUB hv hint hind => exact ⟨_, .wrong, .retUB (by rwa [evalExpr_simp hA] at hv) (hS.isInt hint) hind⟩
      | retTop hv hni ha =>
        refine ⟨_, .ret hS, ?_⟩
        rw [hK.scopes]
        exact .retTop (by rwa [evalExpr_simp hA] at hv) (hS.noInt hni) ha
      | retTopUB hv hni ha => exact ⟨_, .wrong, .retTopUB (by rwa [evalExpr_simp hA] at hv) (hS.noInt hni) ha⟩
      | memUB h => exact ⟨_, .wrong, .memUB (by simpa [MemOpUndefined, evalExpr_simp hA] using h)⟩
      | _ => junk

/-- Whenever the source can step, so can the related target (used to show
that a stuck target is matched by a stuck source). -/
theorem fwd_step {t s : State} {l : Option Event} {s' : State} (hR : StateRel fm t s)
    (hst : Step fm P genv s l s') : ∃ l' t', Step fm (transfProg fm P) genv t l' t' := by
  cases hR with
  | wrong => cases hst
  | envWrong => cases hst
  | wait hS =>
    cases hst with
    | extRet hr =>
      cases hS with
      | cons hf hS => cases hf with
        | pending hA hK => exact ⟨_, _, .extRet (v := 0) hr⟩
    | @callIn _ _ f _ _ fn _ hni hf hexp hlen hr =>
      refine ⟨_, _, Step.callIn (f := f) (fn := transfFunc fm fn) (hS.noInt' hni) ?_ hexp hlen hr⟩
      rw [findFunc_transf, hf]; rfl
    | envBad hv => exact ⟨_, _, .envBad (envViolation_transf' hS hv)⟩
  | ret hS =>
    cases hst with
    | retInternal =>
      cases hS with
      | cons hf hS => cases hf with
        | internal hA hK => exact ⟨_, _, .retInternal⟩
    | retOut hni ha hc => exact ⟨_, _, .retOut (hS.noInt' hni) ha hc⟩
    | retOutUB hni ha => exact ⟨_, _, .retOutUB (hS.noInt' hni) ha⟩
  | @run ae s k' k env stk' stk m hA hK hS =>
    cases s with
    | skip =>
      simp only [transf] at hK ⊢
      cases hK with
      | stop => exact ⟨_, _, .skipStop⟩
      | seq => exact ⟨_, _, .skipSeq⟩
      | loop => exact ⟨_, _, .skipLoop⟩
      | endScope => exact ⟨_, _, .skipEnd⟩
    | assign x e =>
      rw [transf_assign]
      cases hst with
      | assign hv => exact ⟨_, _, .assign (by rwa [evalExpr_simp hA])⟩
      | memUB h => exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalExpr_simp hA] using h)⟩
      | _ => junk
    | load x c p =>
      simp only [transf]
      cases hst with
      | load hp hl => exact ⟨_, _, .load (by rwa [evalPtr_simp hA]) hl⟩
      | memUB h => exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA] using h)⟩
      | _ => junk
    | store c p v =>
      simp only [transf]
      cases hst with
      | store hp hv hs =>
        exact ⟨_, _, .store (by rwa [evalPtr_simp hA]) (by rwa [evalExpr_simp hA]) hs⟩
      | memUB h =>
        exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA, evalExpr_simp hA] using h)⟩
      | _ => junk
    | ptrAdd x p n =>
      simp only [transf]
      cases hst with
      | ptrAdd hp hn ha => exact ⟨_, _, .ptrAdd (by rwa [evalPtr_simp hA]) (by rwa [evalInt_simp hA]) ha⟩
      | memUB h =>
        exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA, evalInt_simp hA] using h)⟩
      | _ => junk
    | ptrToInt x p =>
      simp only [transf]
      cases hst with
      | ptrToInt hp hl hc => exact ⟨_, _, .ptrToInt (by rwa [evalPtr_simp hA]) hl hc⟩
      | memUB h => exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA] using h)⟩
      | _ => junk
    | intToPtr x e =>
      simp only [transf]
      cases hst with
      | intToPtr hv hp => exact ⟨_, _, .intToPtr (by rwa [evalInt_simp hA]) hp⟩
      | memUB h => exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalInt_simp hA] using h)⟩
      | _ => junk
    | ptrEq x p q =>
      simp only [transf]
      cases hst with
      | ptrEq hp hq hr => exact ⟨_, _, .ptrEq (by rwa [evalPtr_simp hA]) (by rwa [evalPtr_simp hA]) hr⟩
      | memUB h => exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalPtr_simp hA] using h)⟩
      | _ => junk
    | addrOf x g =>
      simp only [transf]
      cases hst with
      | addrOf hg => exact ⟨_, _, .addrOf hg⟩
      | memUB h => exact ⟨_, _, .memUB h⟩
      | _ => junk
    | fop x op a b =>
      rcases transf_fop fm ae x op a b with ⟨u, v, ha, hb, heq⟩ | heq <;> rw [heq]
      · exact ⟨_, _, .assign rfl⟩
      · cases hst with
        | fop ha hb hp => exact ⟨_, _, .fop (by rwa [evalInt_simp hA]) (by rwa [evalInt_simp hA]) hp⟩
        | memUB h => exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalInt_simp hA] using h)⟩
        | _ => junk
    | scope x n body =>
      rw [transf_scope]
      cases hst with
      | scope hn hpl => exact ⟨_, _, .scope hn hpl⟩
      | memUB h => exact ⟨_, _, .memUB h⟩
      | _ => junk
    | call x f args =>
      simp only [transf]
      cases hst with
      | call hf hargs hlen hdet =>
        exact ⟨_, _, .call (fn := transfFunc fm _) (by rw [findFunc_transf, hf]; rfl)
          (by rw [mapM_simp hA]; exact hargs) hlen hdet⟩
      | callArgUB hargs hind => exact ⟨_, _, .callArgUB (by rw [mapM_simp hA]; exact hargs) hind⟩
      | callUB h =>
        refine ⟨_, _, .callUB fun fn hfn vs hvs => ?_⟩
        rw [findFunc_transf] at hfn
        obtain ⟨fn₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hfn
        exact h fn₀ h₀ vs (by rwa [mapM_simp hA] at hvs)
      | _ => junk
    | ext x f args =>
      simp only [transf]
      cases hst with
      | ext hargs ha hc => exact ⟨_, _, .ext (by rw [mapM_simp hA]; exact hargs) ha hc⟩
      | extUB h => exact ⟨_, _, .extUB fun vs hvs => h vs (by rwa [mapM_simp hA] at hvs)⟩
      | _ => junk
    | seq s₁ s₂ =>
      rw [transf_seq]
      exact ⟨_, _, .seq⟩
    | ite c s₁ s₂ =>
      rw [transf_ite]
      cases hst with
      | iteT hv => exact ⟨_, _, .iteT (by rwa [evalCond_simp hA])⟩
      | iteF hv => exact ⟨_, _, .iteF (by rwa [evalCond_simp hA])⟩
      | condUB hc hv =>
        rcases hc with hc | hc <;> cases hc
        exact ⟨_, _, .condUB (body := .skip) (Or.inl rfl) (by rwa [evalCond_simp hA])⟩
      | _ => junk
    | loop c body =>
      have hA' := hA.mono (AEnv.le_kill ae (assigned body))
      rw [transf_loop]
      cases hst with
      | loopT hv => exact ⟨_, _, .loopT (by rwa [evalCond_simp hA'])⟩
      | loopF hv => exact ⟨_, _, .loopF (by rwa [evalCond_simp hA'])⟩
      | condUB hc hv =>
        rcases hc with hc | hc <;> cases hc
        exact ⟨_, _, .condUB (s₁ := .skip) (s₂ := .skip) (Or.inr rfl) (by rwa [evalCond_simp hA'])⟩
      | _ => junk
    | ret e =>
      simp only [transf]
      cases hst with
      | ret hv hint hdet => exact ⟨_, _, .ret (by rwa [evalExpr_simp hA]) (hS.isInt' hint) hdet⟩
      | retUB hv hint hind => exact ⟨_, _, .retUB (by rwa [evalExpr_simp hA]) (hS.isInt' hint) hind⟩
      | retTop hv hni ha => exact ⟨_, _, .retTop (by rwa [evalExpr_simp hA]) (hS.noInt' hni) ha⟩
      | retTopUB hv hni ha => exact ⟨_, _, .retTopUB (by rwa [evalExpr_simp hA]) (hS.noInt' hni) ha⟩
      | memUB h => exact ⟨_, _, .memUB (by simpa [MemOpUndefined, evalExpr_simp hA] using h)⟩
      | _ => junk

theorem plus_one {σ ε : Type} {L : LTS σ ε} {s s' : σ} {l : Option ε} (h : L.step s l s') :
    Plus L s l.toList s' := by
  have := Plus.step h (Star.refl s')
  rwa [List.append_nil] at this

variable (fm P genv) in
/-- The lockstep backward simulation of constant propagation. -/
def sim : BSim (lts fm (transfProg fm P) genv) (lts fm P genv) where
  R := fun _ t s => StateRel fm t s
  final := by
    intro _ t s h hf
    cases h with
    | wait hS =>
      cases hS with
      | nil => exact Or.inr ⟨_, Star.refl _, trivial⟩
      | cons => exact hf.elim
    | _ => exact hf.elim
  ub := by
    intro _ t s h hu
    cases h with
    | wrong => exact ⟨_, Star.refl _, Or.inl trivial⟩
    | _ => exact hu.elim
  envBad := by
    intro _ t s h hu
    cases h with
    | envWrong => exact ⟨_, Star.refl _, Or.inr trivial⟩
    | _ => exact hu.elim
  trap := fun _ ht => ht.elim
  progress := by
    intro _ t s h hnf
    by_cases hex : ∃ l t', Step fm (transfProg fm P) genv t l t'
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))
    have hstuck : ∀ l s', ¬ Step fm P genv s l s' := fun l s' hs => hex (fwd_step h hs)
    cases h with
    | wrong => exact Or.inl ⟨_, Star.refl _, Or.inl trivial⟩
    | envWrong => exact Or.inl ⟨_, Star.refl _, Or.inr trivial⟩
    | run hA hK hS => exact Or.inr (Or.inl ⟨_, Star.refl _, nofun, nofun, nofun, nofun, nofun, hstuck⟩)
    | ret hS => exact Or.inr (Or.inl ⟨_, Star.refl _, nofun, nofun, nofun, nofun, nofun, hstuck⟩)
    | wait hS =>
      cases hS with
      | nil => exact (hnf trivial).elim
      | cons => exact Or.inr (Or.inl ⟨_, Star.refl _, nofun, nofun, nofun, nofun, nofun, hstuck⟩)
  step := by
    intro _ t s l t' h hst
    obtain ⟨s', h', hs⟩ := step_sim h hst
    exact Or.inr ⟨0, s', h', Or.inl (plus_one hs)⟩

end Sim

/-- **Correctness of the spike's constant propagation.** From the same
initial memory and an environment-controlled initial state, every
behaviour of the transformed program is permitted by the original. -/
theorem transfProg_correct (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (m : Mem) :
    Refines (lts fm (transfProg fm P) genv) (.wait [] m) (lts fm P genv) (.wait [] m) :=
  (sim fm P genv).refines (i := 0) (StateRel.wait .nil)

end VerifiedCC.Spike.ConstProp
