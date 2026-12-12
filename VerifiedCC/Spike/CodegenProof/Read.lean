/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Grow

/-!
# Codegen proof: reading back the generated code

`Compiles c s code`: `stmt c s` succeeds with `code` from some label
counter. The lemmas below read the shape of the code of each statement,
of a function and of the whole unit back from a successful run of the
generator (`StateT Nat (Except String)`). The label counter never matters:
branch targets are resolved through the layout's unique labels.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} :
    x.bind f = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp [Except.bind]

/-- `stmt c s` succeeds with `code`. -/
def Compiles (c : Ctx) (s : Stmt) (code : Code) : Prop := ∃ n n', stmt c s n = .ok (code, n')

section
variable {c : Ctx} {code : Code}

macro "cg_simp" "at" h:ident : tactic => `(tactic|
      simp only [stmt, bind, StateT.bind, pure, StateT.pure, fresh, get, set, getThe, MonadStateOf.get,
        StateT.get, MonadStateOf.set, StateT.set, lift, StateT.lift, Except.pure, except_bind_ok,
        Except.ok.injEq, Prod.mk.injEq] at $h:ident)

theorem compiles_skip (h : Compiles c .skip code) : code = [] := by
  obtain ⟨n, n', h⟩ := h; cg_simp at h; exact h.1.symm

theorem assignLike_ok {e : Expr} {x : Var} {n : Nat} {r : Code × Nat}
    (h : (lift (do pure ((← expr c 0 e) ++ (← assignRax c x))) : CG Code) n = .ok r) :
    ∃ ce cx, expr c 0 e = .ok ce ∧ assignRax c x = .ok cx ∧ r.1 = ce ++ cx := by
  simp only [lift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  cases he : expr c 0 e with
  | error => rw [he] at h; cases h
  | ok ce =>
    rw [he] at h
    cases hx : assignRax c x with
    | error => rw [hx] at h; cases h
    | ok cx => rw [hx] at h; cases h; exact ⟨ce, cx, rfl, rfl, rfl⟩

theorem compiles_assign {x : Var} {e : Expr} (h : Compiles c (.assign x e) code) :
    ∃ ce cx, expr c 0 e = .ok ce ∧ assignRax c x = .ok cx ∧ code = ce ++ cx := by
  obtain ⟨n, n', h⟩ := h; exact assignLike_ok (r := (code, n')) h

theorem compiles_ptrToInt {x : Var} {e : Expr} (h : Compiles c (.ptrToInt x e) code) :
    ∃ ce cx, expr c 0 e = .ok ce ∧ assignRax c x = .ok cx ∧ code = ce ++ cx := by
  obtain ⟨n, n', h⟩ := h; exact assignLike_ok (r := (code, n')) h

theorem compiles_intToPtr {x : Var} {e : Expr} (h : Compiles c (.intToPtr x e) code) :
    ∃ ce cx, expr c 0 e = .ok ce ∧ assignRax c x = .ok cx ∧ code = ce ++ cx := by
  obtain ⟨n, n', h⟩ := h; exact assignLike_ok (r := (code, n')) h

theorem compiles_ptrAdd {x : Var} {p q : Expr} (h : Compiles c (.ptrAdd x p q) code) :
    ∃ ce cx, expr c 0 (.binop .add p q) = .ok ce ∧ assignRax c x = .ok cx ∧ code = ce ++ cx := by
  obtain ⟨n, n', h⟩ := h; exact assignLike_ok (r := (code, n')) h

theorem compiles_ptrEq {x : Var} {p q : Expr} (h : Compiles c (.ptrEq x p q) code) :
    ∃ ce cx, expr c 0 (.binop .eq p q) = .ok ce ∧ assignRax c x = .ok cx ∧ code = ce ++ cx := by
  obtain ⟨n, n', h⟩ := h; exact assignLike_ok (r := (code, n')) h

theorem compiles_load {x : Var} {ch : Mem.Chunk} {p : Expr} (h : Compiles c (.load x ch p) code) :
    ∃ ce cx, expr c 0 p = .ok ce ∧ assignRax c x = .ok cx ∧ code = ce ++ [loadInstr ch] ++ cx := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt, lift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  cases he : expr c 0 p with
  | error => rw [he] at h; cases h
  | ok ce =>
    rw [he] at h
    cases hx : assignRax c x with
    | error => rw [hx] at h; cases h
    | ok cx =>
      rw [hx] at h; cases h
      exact ⟨ce, cx, rfl, rfl, by cases ch <;> rfl⟩

theorem compiles_store {ch : Mem.Chunk} {p v : Expr} (h : Compiles c (.store ch p v) code) :
    ∃ ce cv, expr c 0 p = .ok ce ∧ expr c 1 v = .ok cv ∧
      code = ce ++ [storeRax (c.tempOff 0)] ++ cv ++
        [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch] := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt, lift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  cases he : expr c 0 p with
  | error => rw [he] at h; cases h
  | ok ce =>
    rw [he] at h
    cases hv : expr c 1 v with
    | error => rw [hv] at h; cases h
    | ok cv =>
      rw [hv] at h; cases h
      exact ⟨ce, cv, rfl, rfl, by cases ch <;> rfl⟩

theorem compiles_addrOf {x : Var} {g : String} (h : Compiles c (.addrOf x g) code) :
    ∃ a cx, c.globalAddr g = some a ∧ assignRax c x = .ok cx ∧ code = movRaxImm (BitVec.ofNat 64 a) :: cx := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt, lift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  cases hg : c.globalAddr g with
  | none => rw [hg] at h; cases h
  | some a =>
    rw [hg] at h
    simp only [Except.bind] at h
    cases hx : assignRax c x with
    | error => rw [hx] at h; cases h
    | ok cx => rw [hx] at h; cases h; exact ⟨a, cx, rfl, rfl, rfl⟩

theorem compiles_fop {x : Var} {op : FOp} {a b : Expr} (h : Compiles c (.fop x op a b) code) : False := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt, lift, StateT.lift, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, Except.map] at h
  cases h

theorem compiles_seq {s₁ s₂ : Stmt} (h : Compiles c (.seq s₁ s₂) code) :
    ∃ c₁ c₂, Compiles c s₁ c₁ ∧ Compiles c s₂ c₂ ∧ code = c₁ ++ c₂ := by
  obtain ⟨n, n', h⟩ := h
  cg_simp at h
  obtain ⟨⟨c₁, n₁⟩, h₁, ⟨c₂, n₂⟩, h₂, rfl, rfl⟩ := h
  exact ⟨c₁, c₂, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, rfl⟩

theorem compiles_ite {e : Expr} {s₁ s₂ : Stmt} (h : Compiles c (.ite e s₁ s₂) code) :
    ∃ l₁ l₂ ce c₁ c₂, expr c 0 e = .ok ce ∧ Compiles c s₁ c₁ ∧ Compiles c s₂ c₂ ∧
      code = ce ++ [i64 (.test (.reg Reg.rax) (.reg Reg.rax)), i64 (w := .W64) (.jcc .z l₁)] ++ c₁ ++
        [i64 (w := .W64) (.jmp (relTo l₂)), .label l₁] ++ c₂ ++ [.label l₂] := by
  obtain ⟨n, n', h⟩ := h
  cg_simp at h
  obtain ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨ce, hce, rfl⟩, ⟨c₁, n₁⟩, h₁,
    ⟨c₂, n₂⟩, h₂, rfl, rfl⟩ := h
  exact ⟨_, _, ce, c₁, c₂, hce, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, rfl⟩

theorem compiles_loop {e : Expr} {b : Stmt} (h : Compiles c (.loop e b) code) :
    ∃ l₁ l₂ ce cb, expr c 0 e = .ok ce ∧ Compiles c b cb ∧
      code = [.label l₁] ++ ce ++ [i64 (.test (.reg Reg.rax) (.reg Reg.rax)), i64 (w := .W64) (.jcc .z l₂)] ++
        cb ++ [i64 (w := .W64) (.jmp (relTo l₁)), .label l₂] := by
  obtain ⟨n, n', h⟩ := h
  cg_simp at h
  obtain ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨ce, hce, rfl⟩, ⟨cb, n₁⟩, h₁,
    rfl, rfl⟩ := h
  exact ⟨_, _, ce, cb, hce, ⟨_, _, h₁⟩, rfl⟩

theorem compiles_ret {e : Expr} (h : Compiles c (.ret e) code) :
    ∃ ce, expr c 0 e = .ok ce ∧ code = ce ++ retSeq c := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt, lift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  cases he : expr c 0 e with
  | error => rw [he] at h; cases h
  | ok ce => rw [he] at h; cases h; exact ⟨ce, rfl, rfl⟩

theorem compiles_scope {x : Var} {sz : Nat} {b : Stmt} (h : Compiles c (.scope x sz b) code) :
    sz ≠ 0 ∧ alignUp sz ≤ guardSize ∧ ∃ cx cb,
      assignRax { c with depth := c.depth + alignUp sz } x = .ok cx ∧
      Compiles { c with depth := c.depth + alignUp sz } b cb ∧
      code = grow (alignUp sz) ++ (i64 (.mov (.reg Reg.rax) (.reg Reg.rsp)) :: cx) ++ cb ++ shrink (alignUp sz) := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt] at h
  by_cases h0 : sz = 0
  · subst h0
    simp only [bind, StateT.bind, lift, StateT.lift, Except.bind, ite_true, throw, throwThe,
      MonadExceptOf.throw, Except.map] at h
    cases h
  · by_cases hg : alignUp sz > guardSize
    · simp only [bind, StateT.bind, lift, StateT.lift, Except.bind, h0, hg, ite_true, ite_false, throw,
        throwThe, MonadExceptOf.throw, Except.map, pure, StateT.pure, Except.pure] at h
      cases h
    · refine ⟨h0, by omega, ?_⟩
      simp only [bind, StateT.bind, lift, StateT.lift, Except.bind, h0, hg, ite_false, pure,
        StateT.pure, Except.pure] at h
      revert h
      cases hx : assignRax { c with depth := c.depth + alignUp sz } x with
      | error => intro h; cases h
      | ok cx =>
        intro h
        simp only [Except.bind] at h
        revert h
        cases h₁ : stmt { c with depth := c.depth + alignUp sz } b n with
        | error => intro h; cases h
        | ok v =>
          intro h; cases h
          exact ⟨cx, v.1, rfl, ⟨_, _, h₁⟩, by simp⟩

theorem callSeq_ok {x : Var} {tgt : Label} {args : List Expr} (h : callSeq c x tgt args = .ok code) :
    args.length ≤ 6 ∧ ∃ ca cx, argsCode c 0 args = .ok ca ∧ assignRax c x = .ok cx ∧
      code = ca ++ argLoads c args.length ++
        (if (c.fi.overhead + c.depth) % 16 = 0 then [] else
          [i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat ((c.fi.overhead + c.depth) % 16)))))]) ++
        [i64 (w := .W64) (.call (relTo tgt))] ++
        (if (c.fi.overhead + c.depth) % 16 = 0 then [] else shrink ((c.fi.overhead + c.depth) % 16)) ++ cx := by
  unfold callSeq at h
  by_cases h6 : args.length > 6
  · simp only [h6, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; cases h
  · refine ⟨by omega, ?_⟩
    simp only [h6, ite_false, bind, Except.bind, pure, Except.pure] at h
    revert h
    cases ha : argsCode c 0 args with
    | error => intro h; cases h
    | ok ca =>
      cases hx : assignRax c x with
      | error => intro h; cases h
      | ok cx => intro h; cases h; exact ⟨ca, cx, rfl, rfl, rfl⟩

theorem compiles_call {x : Var} {f : String} {args : List Expr} (h : Compiles c (.call x f args) code) :
    c.arity f = some args.length ∧ callSeq c x f args = .ok code := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt, lift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  by_cases ha : c.arity f = some args.length
  · simp only [ha, ne_eq, not_true_eq_false, ite_false] at h
    revert h
    cases hc : callSeq c x f args with
    | error => intro h; cases h
    | ok cs => intro h; simp only [Except.bind] at h; cases h; exact ⟨ha, rfl⟩
  · simp only [ha, ne_eq, not_false_eq_true, ite_true, throw, throwThe, MonadExceptOf.throw,
      Except.bind] at h
    cases h

theorem compiles_ext {x : Var} {f : String} {args : List Expr} (h : Compiles c (.ext x f args) code) :
    callSeq c x f args = .ok code := by
  obtain ⟨n, n', h⟩ := h
  simp only [stmt, lift, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  revert h
  cases hc : callSeq c x f args with
  | error => intro h; cases h
  | ok cs => intro h; simp only [Except.map] at h; cases h; rfl

end

/-! ### Functions and the unit -/

/-- The context of the body of `fn`. -/
def fctx (globalAddr : String → Option Nat) (arity : String → Option Nat) (fn : Func) : Ctx :=
  { fi := FrameInfo.of fn, depth := 0, globalAddr, arity }

theorem func_ok {ga : String → Option Nat} {ar : String → Option Nat} {name : String} {fn : Func}
    {n : Nat} {r : Code × Nat} (h : func ga ar name fn n = .ok r) :
    (FrameInfo.of fn).overhead ≤ guardSize ∧ fn.params.length ≤ 6 ∧ ∃ cp cb,
      paramStores (fctx ga ar fn) (fn.params.zip argRegs) = .ok cp ∧ Compiles (fctx ga ar fn) fn.body cb ∧
      r.1 = [.label name] ++ grow ((FrameInfo.of fn).overhead - 8) ++ zeroSlots (fctx ga ar fn) ++ cp ++ cb ++
        [movRaxImm 0] ++ retSeq (fctx ga ar fn) := by
  unfold func at h
  by_cases h1 : (FrameInfo.of fn).overhead > guardSize
  · simp only [h1, ite_true, bind, StateT.bind, lift, StateT.lift, Except.bind, throw, throwThe,
      MonadExceptOf.throw, Except.map] at h
    cases h
  · by_cases h2 : fn.params.length > 6
    · simp only [h1, h2, ite_true, ite_false, bind, StateT.bind, lift, StateT.lift, Except.bind, throw,
        throwThe, MonadExceptOf.throw, Except.map, pure, StateT.pure, Except.pure] at h
      cases h
    · refine ⟨by omega, by omega, ?_⟩
      simp only [h1, h2, ite_false, bind, StateT.bind, lift, StateT.lift, Except.bind, pure, StateT.pure,
        Except.pure] at h
      revert h
      cases hp : paramStores (fctx ga ar fn) (fn.params.zip argRegs) with
      | error => intro h; simp only [fctx] at hp; simp only [hp] at h; cases h
      | ok cp =>
        intro h
        simp only [fctx] at hp
        simp only [hp, Except.bind] at h
        revert h
        cases h₁ : stmt { fi := FrameInfo.of fn, depth := 0, globalAddr := ga, arity := ar } fn.body n with
        | error => intro h; cases h
        | ok v =>
          intro h; cases h
          exact ⟨cp, v.1, by first | rfl | exact hp, ⟨_, _, h₁⟩, rfl⟩

theorem mapM_ok {α β : Type} {f : α → CG β} : ∀ (as : List α) (n : Nat) (r : List β × Nat),
    as.mapM f n = .ok r → r.1.length = as.length ∧
      ∀ i (hi : i < as.length), ∃ n₁ n₂ b, r.1[i]? = some b ∧ f as[i] n₁ = .ok (b, n₂)
  | [], n, r, h => by
    simp only [List.mapM_nil, pure, StateT.pure, Except.pure] at h; cases h; simp
  | a :: as, n, r, h => by
    simp only [List.mapM_cons, bind, StateT.bind, pure, StateT.pure, Except.pure, except_bind_ok] at h
    obtain ⟨⟨b, n₁⟩, hb, ⟨bs, n₂⟩, hbs, h⟩ := h
    cases h
    obtain ⟨hl, hi⟩ := mapM_ok as n₁ (bs, n₂) hbs
    refine ⟨by simp [hl], fun i hi' => ?_⟩
    cases i with
    | zero => exact ⟨n, n₁, b, rfl, hb⟩
    | succ i =>
      obtain ⟨m₁, m₂, b', h1, h2⟩ := hi i (by simp at hi'; omega)
      exact ⟨m₁, m₂, b', by simpa using h1, by simpa using h2⟩

end VerifiedCC.Spike.CodegenProof
