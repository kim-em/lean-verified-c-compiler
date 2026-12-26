/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Ssa
import VerifiedCC.IR.Cfg.Lts

/-!
# Renaming temporaries, against the instruction rules

docs/design/SSA.md, section 3.3. An expression renamed by `r` evaluates,
in temporaries `ρ`, as the original does in `ρ ∘ r` (`eval_renE`), so
the two agree whenever `ρ` holds at each renamed operand what the
original temporaries hold (`eval_ren`). An instruction renamed in its
operands by `u` and in its destination by `d` steps exactly when the
original does, from temporaries that agree on its operands, with the
same memory effect, and writes the same value to the renamed destination
(`step_ren`, `step_ren'`). Versions of distinct temporaries below the
modulus are distinct (`verT_inj`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa

/-- A temporary renamed by `r`. -/
def rmap (r : ATemp → Nat) (x : ATemp) : ATemp := ⟨x.1, ⟨r x⟩⟩

theorem eval_renE (X : Ctx) (ρ : Temps) (r : ATemp → Nat) :
    ∀ {t : Sty} (e : Expr t), (renE r e).eval X ρ = e.eval X (fun x => ρ (rmap r x))
  | _, .temp _ => rfl
  | _, .const _ => rfl
  | _, .bin _ a b => by simp only [renE, Expr.eval, eval_renE X ρ r a, eval_renE X ρ r b]
  | _, .shift _ a b => by simp only [renE, Expr.eval, eval_renE X ρ r a, eval_renE X ρ r b]
  | _, .un _ a => by simp only [renE, Expr.eval, eval_renE X ρ r a]
  | _, .cmp _ a b => by simp only [renE, Expr.eval, eval_renE X ρ r a, eval_renE X ρ r b]
  | _, .lnot a => by simp only [renE, Expr.eval, eval_renE X ρ r a]
  | _, .conv a => by simp only [renE, Expr.eval, eval_renE X ρ r a]
  | _, .sym _ => rfl
  | _, .slot _ => rfl
  | _, .null => rfl
  | _, .fconst _ => rfl
  | _, .fneg a => by simp only [renE, Expr.eval, eval_renE X ρ r a]
  | _, .fcmp _ a b => by simp only [renE, Expr.eval, eval_renE X ρ r a, eval_renE X ρ r b]
  | _, .ftruth a => by simp only [renE, Expr.eval, eval_renE X ρ r a]
  | _, .itof a => by simp only [renE, Expr.eval, eval_renE X ρ r a]
  | _, .ftoi a => by simp only [renE, Expr.eval, eval_renE X ρ r a]

theorem eval_congr (X : Ctx) {ρ ρ' : Temps} :
    ∀ {t : Sty} (e : Expr t), (∀ x ∈ exprVars e, ρ x = ρ' x) → e.eval X ρ = e.eval X ρ'
  | _, .temp x, h => by simp only [Expr.eval]; rw [h ⟨_, x⟩ (by simp [exprVars])]
  | _, .const _, _ => rfl
  | _, .bin _ a b, h => by
    simp only [exprVars, List.mem_append] at h
    simp only [Expr.eval, eval_congr X a fun x hx => h x (.inl hx), eval_congr X b fun x hx => h x (.inr hx)]
  | _, .shift _ a b, h => by
    simp only [exprVars, List.mem_append] at h
    simp only [Expr.eval, eval_congr X a fun x hx => h x (.inl hx), eval_congr X b fun x hx => h x (.inr hx)]
  | _, .un _ a, h => by simp only [Expr.eval, eval_congr X a h]
  | _, .cmp _ a b, h => by
    simp only [exprVars, List.mem_append] at h
    simp only [Expr.eval, eval_congr X a fun x hx => h x (.inl hx), eval_congr X b fun x hx => h x (.inr hx)]
  | _, .lnot a, h => by simp only [Expr.eval, eval_congr X a h]
  | _, .conv a, h => by simp only [Expr.eval, eval_congr X a h]
  | _, .sym _, _ => rfl
  | _, .slot _, _ => rfl
  | _, .null, _ => rfl
  | _, .fconst _, _ => rfl
  | _, .fneg a, h => by simp only [Expr.eval, eval_congr X a h]
  | _, .fcmp _ a b, h => by
    simp only [exprVars, List.mem_append] at h
    simp only [Expr.eval, eval_congr X a fun x hx => h x (.inl hx), eval_congr X b fun x hx => h x (.inr hx)]
  | _, .ftruth a, h => by simp only [Expr.eval, eval_congr X a h]
  | _, .itof a, h => by simp only [Expr.eval, eval_congr X a h]
  | _, .ftoi a, h => by simp only [Expr.eval, eval_congr X a h]

/-- **A renamed expression evaluates as the original** in temporaries
that hold, at each renamed operand, the original operand's value. -/
theorem eval_ren {X : Ctx} {ρ ρs : Temps} {r : ATemp → Nat} {t : Sty} {e : Expr t}
    (h : ∀ x ∈ exprVars e, ρ (rmap r x) = ρs x) : (renE r e).eval X ρ = e.eval X ρs := by
  rw [eval_renE]; exact eval_congr X e h

theorem evalList_ren {X : Ctx} {ρ ρs : Temps} {r : ATemp → Nat} :
    ∀ {es : List AExpr}, (∀ x ∈ es.flatMap (fun a => exprVars a.2), ρ (rmap r x) = ρs x) →
      evalList instrSem X ρ (es.map (renA r)) = evalList instrSem X ρs es
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.flatMap_cons, List.mem_append] at h
    have h1 : (renE r e.2).eval X ρ = e.2.eval X ρs := eval_ren fun x hx => h x (.inl hx)
    have h2 := evalList_ren (X := X) (es := es) fun x hx => h x (.inr hx)
    simp only [evalList, instrSem, List.map_cons, List.mapM_cons] at h2 ⊢
    simp only [renA] at h2 ⊢
    rw [h1, h2]

theorem calleeVal_ren {X : Ctx} {ρ ρs : Temps} {r : ATemp → Nat} {f : Callee}
    (h : ∀ x ∈ calleeVars f, ρ (rmap r x) = ρs x) :
    calleeVal instrSem X ρ (renCallee r f) = calleeVal instrSem X ρs f := by
  cases f with
  | direct _ => rfl
  | indirect p => exact eval_ren (X := X) h

/-! ### Instructions -/

/-- How a step of the renamed instruction and one of the original relate
their temporaries: both write the same value to the destination (renamed
by `d` on the renamed side), or neither writes. -/
def WRel (d : ATemp → Nat) (i : Instr) (ρ ρ' ρs ρs' : Temps) : Prop :=
  match instrDef i with
  | some x => ∃ v, ρ' = ρ.set (rmap d x) v ∧ ρs' = ρs.set x v
  | none => ρ' = ρ ∧ ρs' = ρs

section
variable {X : Ctx} {ρ ρs : Temps} {u d : ATemp → Nat}

/-- **A step of the renamed instruction is a step of the original**, from
temporaries that agree on its operands. -/
theorem step_ren {i : Instr} {m ρ' m'} (hu : ∀ x ∈ instrUses i, ρ (rmap u x) = ρs x)
    (h : InstrStep X ρ (renI u d i) m ρ' m') : ∃ ρs', InstrStep X ρs i m ρs' m' ∧ WRel d i ρ ρ' ρs ρs' := by
  cases i with
  | set x e =>
    cases h with
    | set he => exact ⟨_, .set (by rw [← eval_ren hu]; exact he), _, rfl, rfl⟩
  | load x p al =>
    cases h with
    | load hp hl hnv => exact ⟨_, .load (by rw [← eval_ren hu]; exact hp) hl hnv, _, rfl, rfl⟩
  | store p v al =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | store hp hv hs hnv =>
      exact ⟨_, .store (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hnv, rfl, rfl⟩
  | init p v al =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | init hp hv hs hsl hnv =>
      exact ⟨_, .init (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hsl hnv, rfl, rfl⟩
  | ptrAdd x p k sc wh =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | ptrAdd hp hk hw ha =>
      exact ⟨_, .ptrAdd (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hk) hw ha, _, rfl, rfl⟩
  | ptrCmp x op p q =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | ptrEq hop hp hq he =>
      exact ⟨_, .ptrEq hop (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hq) he, _, rfl, rfl⟩
    | ptrRel hop hp hq he =>
      exact ⟨_, .ptrRel hop (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hq) he, _, rfl, rfl⟩
  | ptrDiff x p q sc =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | ptrDiff hp hq he h1 h2 h3 =>
      exact ⟨_, .ptrDiff (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hq) he h1 h2 h3, _, rfl, rfl⟩
  | ptrAddDyn x p k sub st =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | ptrAddDyn hp hk hs ha =>
      exact ⟨_, .ptrAddDyn (by rw [← eval_ren fun x hx => hu x (.inl (.inl hx))]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inl (.inr hx))]; exact hk)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hs) ha, _, rfl, rfl⟩
  | ptrDiffDyn x p q st =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | ptrDiffDyn hp hq hs he h1 h2 h3 =>
      exact ⟨_, .ptrDiffDyn (by rw [← eval_ren fun x hx => hu x (.inl (.inl hx))]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inl (.inr hx))]; exact hq)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hs) he h1 h2 h3, _, rfl, rfl⟩
  | ptrToInt x p =>
    cases h with
    | ptrToInt hp h1 h2 h3 => exact ⟨_, .ptrToInt (by rw [← eval_ren hu]; exact hp) h1 h2 h3, _, rfl, rfl⟩
  | intToPtr x e =>
    cases h with
    | intToPtr he h1 => exact ⟨_, .intToPtr (by rw [← eval_ren hu]; exact he) h1, _, rfl, rfl⟩
  | ptrTruth x p =>
    cases h with
    | ptrTruth hp h1 => exact ⟨_, .ptrTruth (by rw [← eval_ren hu]; exact hp) h1, _, rfl, rfl⟩
  | copy dd s n pad =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | copy hn hpad hd hs h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact ⟨_, .copy hn hpad (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hd)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hs) h1 h2 h3 h4 h5 h6 h7 h8, rfl, rfl⟩
    | copyZero hd hs h1 h2 =>
      exact ⟨_, .copyZero (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hd)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hs) h1 h2, rfl, rfl⟩
  | call => cases h
  | farith x op a b =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | farith ha hb hr =>
      exact ⟨_, .farith (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact ha)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hb) hr, _, rfl, rfl⟩
  | fconv x a =>
    cases h with
    | fconv ha hr => exact ⟨_, .fconv (by rw [← eval_ren hu]; exact ha) hr, _, rfl, rfl⟩
  | vload => cases h
  | vstore => cases h
  | aload x p al o fn =>
    cases h with
    | aload hp hl hnv => exact ⟨_, .aload (by rw [← eval_ren hu]; exact hp) hl hnv, _, rfl, rfl⟩
  | astore p v al o =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | astore hp hv hs hnv =>
      exact ⟨_, .astore (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hnv, rfl, rfl⟩
  | armw op x p v al o fn =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | armw hp hv hl ha hs hnv =>
      exact ⟨_, .armw (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) hl ha hs hnv, _, rfl, rfl⟩
  | afence o =>
    cases h with
    | afence => exact ⟨_, .afence, rfl, rfl⟩
  | asfence o =>
    cases h with
    | asfence => exact ⟨_, .asfence, rfl, rfl⟩
  | vaStart p =>
    cases h with
    | vaStart hva hp hr hb hw hnv => exact ⟨_, .vaStart hva (by rw [← eval_ren hu]; exact hp) hr hb hw hnv, rfl, rfl⟩
  | vaEnd p =>
    cases h with
    | vaEnd hp hr hb hw hl => exact ⟨_, .vaEnd (by rw [← eval_ren hu]; exact hp) hr hb hw hl, rfl, rfl⟩
  | vaCopy dd s =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | vaCopy hd hs h1 h2 h3 h4 h5 h6 h7 =>
      exact ⟨_, .vaCopy (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hd)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hs) h1 h2 h3 h4 h5 h6 h7, rfl, rfl⟩
  | vaArg x p fn =>
    cases h with
    | vaArgReg h0 hp h2 h3 h4 h5 h6 h7 h8 h9 => exact ⟨_, .vaArgReg h0 (by rw [← eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9, _, rfl, rfl⟩
    | vaArgOvf h0 hp h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact ⟨_, .vaArgOvf h0 (by rw [← eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9 h10, _, rfl, rfl⟩
    | vaArgSse h0 hp h2 h3 h4 h5 h6 h7 h8 h9 => exact ⟨_, .vaArgSse h0 (by rw [← eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9, _, rfl, rfl⟩
    | vaArgSseOvf h0 hp h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact ⟨_, .vaArgSseOvf h0 (by rw [← eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9 h10, _, rfl, rfl⟩
  | bfload x p bf sz =>
    cases h with
    | bfload h0 h1 hp h2 h3 h4 => exact ⟨_, .bfload h0 h1 (by rw [← eval_ren hu]; exact hp) h2 h3 h4, _, rfl, rfl⟩
  | bfstore p v bf sz ini =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | bfstore h0 hp hv h3 h4 h5 h6 h7 h8 =>
      exact ⟨_, .bfstore h0 (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) h3 h4 h5 h6 h7 h8, rfl, rfl⟩
    | bfinit h0 hp hv h3 h4 h5 h6 h7 =>
      exact ⟨_, .bfinit h0 (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) h3 h4 h5 h6 h7, rfl, rfl⟩

/-- **A step of the original instruction is a step of the renamed one.** -/
theorem step_ren' {i : Instr} {m ρs' m'} (hu : ∀ x ∈ instrUses i, ρ (rmap u x) = ρs x)
    (h : InstrStep X ρs i m ρs' m') : ∃ ρ', InstrStep X ρ (renI u d i) m ρ' m' ∧ WRel d i ρ ρ' ρs ρs' := by
  cases h with
  | set he => exact ⟨_, .set (by rw [eval_ren hu]; exact he), _, rfl, rfl⟩
  | load hp hl hnv => exact ⟨_, .load (by rw [eval_ren hu]; exact hp) hl hnv, _, rfl, rfl⟩
  | store hp hv hs hnv =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .store (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hnv, rfl, rfl⟩
  | init hp hv hs hsl hnv =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .init (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hsl hnv, rfl, rfl⟩
  | ptrAdd hp hk hw ha =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .ptrAdd (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hk) hw ha, _, rfl, rfl⟩
  | ptrEq hop hp hq he =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .ptrEq hop (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hq) he, _, rfl, rfl⟩
  | ptrRel hop hp hq he =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .ptrRel hop (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hq) he, _, rfl, rfl⟩
  | ptrDiff hp hq he h1 h2 h3 =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .ptrDiff (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hq) he h1 h2 h3, _, rfl, rfl⟩
  | ptrAddDyn hp hk hs ha =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .ptrAddDyn (by rw [eval_ren fun x hx => hu x (.inl (.inl hx))]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inl (.inr hx))]; exact hk)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hs) ha, _, rfl, rfl⟩
  | ptrDiffDyn hp hq hs he h1 h2 h3 =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .ptrDiffDyn (by rw [eval_ren fun x hx => hu x (.inl (.inl hx))]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inl (.inr hx))]; exact hq)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hs) he h1 h2 h3, _, rfl, rfl⟩
  | ptrToInt hp h1 h2 h3 => exact ⟨_, .ptrToInt (by rw [eval_ren hu]; exact hp) h1 h2 h3, _, rfl, rfl⟩
  | intToPtr he h1 => exact ⟨_, .intToPtr (by rw [eval_ren hu]; exact he) h1, _, rfl, rfl⟩
  | ptrTruth hp h1 => exact ⟨_, .ptrTruth (by rw [eval_ren hu]; exact hp) h1, _, rfl, rfl⟩
  | copy hn hpad hd hs h1 h2 h3 h4 h5 h6 h7 h8 =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .copy hn hpad (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hd)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hs) h1 h2 h3 h4 h5 h6 h7 h8, rfl, rfl⟩
  | copyZero hd hs h1 h2 =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .copyZero (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hd)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hs) h1 h2, rfl, rfl⟩
  | farith ha hb hr =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .farith (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact ha)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hb) hr, _, rfl, rfl⟩
  | fconv ha hr => exact ⟨_, .fconv (by rw [eval_ren hu]; exact ha) hr, _, rfl, rfl⟩
  | aload hp hl hnv => exact ⟨_, .aload (by rw [eval_ren hu]; exact hp) hl hnv, _, rfl, rfl⟩
  | astore hp hv hs hnv =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .astore (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hnv, rfl, rfl⟩
  | armw hp hv hl ha hs hnv =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .armw (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) hl ha hs hnv, _, rfl, rfl⟩
  | afence => exact ⟨_, .afence, rfl, rfl⟩
  | asfence => exact ⟨_, .asfence, rfl, rfl⟩
  | vaStart hva hp hr hb hw hnv => exact ⟨_, .vaStart hva (by rw [eval_ren hu]; exact hp) hr hb hw hnv, rfl, rfl⟩
  | vaEnd hp hr hb hw hl => exact ⟨_, .vaEnd (by rw [eval_ren hu]; exact hp) hr hb hw hl, rfl, rfl⟩
  | vaCopy hd hs h1 h2 h3 h4 h5 h6 h7 =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .vaCopy (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hd)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hs) h1 h2 h3 h4 h5 h6 h7, rfl, rfl⟩
  | vaArgReg h0 hp h2 h3 h4 h5 h6 h7 h8 h9 => exact ⟨_, .vaArgReg h0 (by rw [eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9, _, rfl, rfl⟩
  | vaArgOvf h0 hp h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact ⟨_, .vaArgOvf h0 (by rw [eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9 h10, _, rfl, rfl⟩
  | vaArgSse h0 hp h2 h3 h4 h5 h6 h7 h8 h9 => exact ⟨_, .vaArgSse h0 (by rw [eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9, _, rfl, rfl⟩
  | vaArgSseOvf h0 hp h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact ⟨_, .vaArgSseOvf h0 (by rw [eval_ren hu]; exact hp) h2 h3 h4 h5 h6 h7 h8 h9 h10, _, rfl, rfl⟩
  | bfload h0 h1 hp h2 h3 h4 => exact ⟨_, .bfload h0 h1 (by rw [eval_ren hu]; exact hp) h2 h3 h4, _, rfl, rfl⟩
  | bfstore h0 hp hv h3 h4 h5 h6 h7 h8 =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .bfstore h0 (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) h3 h4 h5 h6 h7 h8, rfl, rfl⟩
  | bfinit h0 hp hv h3 h4 h5 h6 h7 =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .bfinit h0 (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) h3 h4 h5 h6 h7, rfl, rfl⟩

/-- **A volatile access of the renamed instruction is one of the
original**, with the same event. -/
theorem vstep_ren {i : Instr} {m ev ρ' m'} (hu : ∀ x ∈ instrUses i, ρ (rmap u x) = ρs x)
    (h : VolInstrStep X ρ (renI u d i) m ev ρ' m') :
    ∃ ρs', VolInstrStep X ρs i m ev ρs' m' ∧ WRel d i ρ ρ' ρs ρs' := by
  cases i
  all_goals first | (cases h; done) | skip
  case vload x p al ch =>
    cases h with
    | load hk hp hl hr hv => exact ⟨_, .load hk (by rw [← eval_ren hu]; exact hp) hl hr hv, _, rfl, rfl⟩
  case vstore p v al =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | store hp hv hs hr hvv =>
      exact ⟨_, .store (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hr hvv, rfl, rfl⟩

/-- **A volatile access of the original instruction is one of the
renamed one**, with the same event. -/
theorem vstep_ren' {i : Instr} {m ev ρs' m'} (hu : ∀ x ∈ instrUses i, ρ (rmap u x) = ρs x)
    (h : VolInstrStep X ρs i m ev ρs' m') :
    ∃ ρ', VolInstrStep X ρ (renI u d i) m ev ρ' m' ∧ WRel d i ρ ρ' ρs ρs' := by
  cases h with
  | load hk hp hl hr hv => exact ⟨_, .load hk (by rw [eval_ren hu]; exact hp) hl hr hv, _, rfl, rfl⟩
  | store hp hv hs hr hvv =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .store (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hr hvv, rfl, rfl⟩

/-- **A hit of the renamed atomic instruction is one of the original**
(`AtomVolInstrStep`), with the same event. -/
theorem avstep_ren {i : Instr} {m ev ρ' m'} (hu : ∀ x ∈ instrUses i, ρ (rmap u x) = ρs x)
    (h : AtomVolInstrStep X ρ (renI u d i) m ev ρ' m') :
    ∃ ρs', AtomVolInstrStep X ρs i m ev ρs' m' ∧ WRel d i ρ ρ' ρs ρs' := by
  cases i
  all_goals first | (cases h; done) | skip
  case aload x p al o k =>
    cases h with
    | load hp hl hn hr hv => exact ⟨_, .load (by rw [← eval_ren hu]; exact hp) hl hn hr hv, _, rfl, rfl⟩
  case astore p v al o =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | store hp hv hs hn hr hvv =>
      exact ⟨_, .store (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hn hr hvv, rfl, rfl⟩
  case armw op x p v al o k =>
    simp only [instrUses, List.mem_append] at hu
    cases h with
    | rmw hp hv hl ha hs hn hr hv₁ hv₂ =>
      exact ⟨_, .rmw (by rw [← eval_ren fun x hx => hu x (.inl hx)]; exact hp)
        (by rw [← eval_ren fun x hx => hu x (.inr hx)]; exact hv) hl ha hs hn hr hv₁ hv₂, _, rfl, rfl⟩

/-- **A hit of the original atomic instruction is one of the renamed
one**, with the same event. -/
theorem avstep_ren' {i : Instr} {m ev ρs' m'} (hu : ∀ x ∈ instrUses i, ρ (rmap u x) = ρs x)
    (h : AtomVolInstrStep X ρs i m ev ρs' m') :
    ∃ ρ', AtomVolInstrStep X ρ (renI u d i) m ev ρ' m' ∧ WRel d i ρ ρ' ρs ρs' := by
  cases h with
  | load hp hl hn hr hv => exact ⟨_, .load (by rw [eval_ren hu]; exact hp) hl hn hr hv, _, rfl, rfl⟩
  | store hp hv hs hn hr hvv =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .store (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) hs hn hr hvv, rfl, rfl⟩
  | rmw hp hv hl ha hs hn hr hv₁ hv₂ =>
    simp only [instrUses, List.mem_append] at hu
    exact ⟨_, .rmw (by rw [eval_ren fun x hx => hu x (.inl hx)]; exact hp)
      (by rw [eval_ren fun x hx => hu x (.inr hx)]; exact hv) hl ha hs hn hr hv₁ hv₂, _, rfl, rfl⟩

end

/-! ### Versions -/

theorem rmap_uRen (N : Nat) (σ : Env) (x : ATemp) : rmap (uRen N σ) x = verT N x (σ.get x) := rfl

/-- **Versions of distinct temporaries below the modulus are distinct.** -/
theorem verT_inj {N : Nat} {x y : ATemp} {k k' : Nat} (hx : x.2.idx < N) (hy : y.2.idx < N)
    (h : verT N x k = verT N y k') : x = y ∧ k = k' := by
  obtain ⟨t, ⟨i⟩⟩ := x
  obtain ⟨t', ⟨i'⟩⟩ := y
  simp only [verT, ver] at h hx hy
  have ht : t = t' := congrArg Sigma.fst h
  have hi : i + N * k = i' + N * k' := congrArg (fun z : ATemp => z.2.idx) h
  subst ht
  have hm : i = i' := by
    have h1 : (i + N * k) % N = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have h2 : (i' + N * k') % N = i' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    rw [hi, h2] at h1; exact h1.symm
  subst hm
  refine ⟨rfl, ?_⟩
  have : N * k = N * k' := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem verT_ne {N : Nat} {x y : ATemp} {k k' : Nat} (hx : x.2.idx < N) (hy : y.2.idx < N) (h : x ≠ y) :
    verT N x k ≠ verT N y k' := fun e => h (verT_inj hx hy e).1

/-! ### Simultaneous assignment -/

theorem set_ne {ρ : Temps} {x y : ATemp} {v : C.Val} (h : y ≠ x) : ρ.set x v y = ρ y := by
  simp [Temps.set, h]

theorem set_eq {ρ : Temps} {x : ATemp} {v : C.Val} : ρ.set x v x = v := by simp [Temps.set]

/-- A temporary that is not assigned keeps its value. -/
theorem setAll_not_mem : ∀ {ρ : Temps} {ps : List (ATemp × C.Val)} {y : ATemp}, y ∉ ps.map (·.1) →
    ρ.setAll ps y = ρ y
  | _, [], _, _ => rfl
  | ρ, (x, v) :: ps, y, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [Temps.setAll]
    rw [setAll_not_mem h.2, set_ne h.1]

/-- With distinct temporaries, each gets its value. -/
theorem setAll_mem : ∀ {ρ : Temps} {ps : List (ATemp × C.Val)} {y : ATemp} {v : C.Val},
    (ps.map (·.1)).Nodup → (y, v) ∈ ps → ρ.setAll ps y = v
  | _, [], _, _, _, h => by cases h
  | ρ, (x, w) :: ps, y, v, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [Temps.setAll]
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [setAll_not_mem hn.1, set_eq]
    · exact setAll_mem hn.2 h

end VerifiedCC.Proof.Ssa
