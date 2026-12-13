/-
Copyright (c) 2026 Lean FRO, LLC.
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
        [i64 (w := .W64) (.jmp (relTo l₂) false), .label l₁] ++ c₂ ++ [.label l₂] := by
  obtain ⟨n, n', h⟩ := h
  cg_simp at h
  obtain ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨_, rfl, _, rfl, rfl⟩, _, ⟨ce, hce, rfl⟩, ⟨c₁, n₁⟩, h₁,
    ⟨c₂, n₂⟩, h₂, rfl, rfl⟩ := h
  exact ⟨_, _, ce, c₁, c₂, hce, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, rfl⟩

theorem compiles_loop {e : Expr} {b : Stmt} (h : Compiles c (.loop e b) code) :
    ∃ l₁ l₂ ce cb, expr c 0 e = .ok ce ∧ Compiles c b cb ∧
      code = [.label l₁] ++ ce ++ [i64 (.test (.reg Reg.rax) (.reg Reg.rax)), i64 (w := .W64) (.jcc .z l₂)] ++
        cb ++ [i64 (w := .W64) (.jmp (relTo l₁) false), .label l₂] := by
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
        [i64 (w := .W64) (.call (relTo tgt) false)] ++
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

/-!
# Codegen proof: where the code of statements and continuations sits

`SAt prog exts c s j j'`: the code of statement `s` in context `c` lies at
`[j, j')` of the laid-out program. `CodeK prog exts c k sp j`: from index
`j`, the code performs the flat continuation `k`, for a stack pointer
`sp` (through jumps and labels, then the code of the next statement, the
loop to re-enter, the scope to close, or the function epilogue).

Control transfers (`jmp`, `jcc`, `call`, `ret`) as `Reach` steps, with the
targets resolved through the layout's unique labels.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- The code of `s` in context `c` sits at `[j, j')`; its temporaries fit
the frame and its external calls are among `exts`. -/
def SAt (prog : Program) (exts : List (String × Nat)) (c : Ctx) (s : Stmt) (j j' : Nat) : Prop :=
  ∃ code, Compiles c s code ∧ At prog j code ∧ j' = j + code.length ∧ stmtTemps s < c.fi.temps ∧
    ∀ e ∈ stmtExts s, e ∈ exts

/-- A context with `sz` more bytes of scope objects. -/
def _root_.VerifiedCC.Spike.Codegen.Ctx.grow (c : Ctx) (sz : Nat) : Ctx := { c with depth := c.depth + sz }

/-- The code from index `j` performs the continuation `k` from stack
pointer `sp`. -/
inductive CodeK (prog : Program) (exts : List (String × Nat)) : Ctx → Flat.FCont → Nat → Nat → Prop
  | goto {c k sp j j' l} : prog[j]? = some (i64 (w := .W64) (.jmp (relTo l) false)) → prog[j']? = some (.label l) →
      CodeK prog exts c k sp j' → CodeK prog exts c k sp j
  | label {c k sp j l} : prog[j]? = some (.label l) → CodeK prog exts c k sp (j + 1) → CodeK prog exts c k sp j
  | seq {c s k sp j j'} : SAt prog exts c s j j' → CodeK prog exts c k sp j' → CodeK prog exts c (.seq s k) sp j
  | loop {c e b k sp j j'} : SAt prog exts c (.loop e b) j j' → CodeK prog exts c k sp j' →
      CodeK prog exts c (.loop e b k) sp j
  | endScope {c sz k sp j} : 0 < sz → sz % 8 = 0 → prog[j]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat sz))))) →
      CodeK prog exts c k (sp + sz) (j + 1) → CodeK prog exts (c.grow sz) (.endScope (sp + sz) k) sp j
  | stop {c sp' sp j} : c.depth = 0 → At prog j (movRaxImm 0 :: retSeq c) →
      CodeK prog exts c (.stop sp' sp (sp + c.fi.overhead)) sp j

theorem Ctx.grow_fi (c : Ctx) (sz : Nat) : (c.grow sz).fi = c.fi := rfl
theorem Ctx.grow_depth (c : Ctx) (sz : Nat) : (c.grow sz).depth = c.depth + sz := rfl

/-- The frame of the activation: `sp + depth` is its lowest byte, and it
spans the frame overhead. -/
theorem CodeK.frame {prog : Program} {exts : List (String × Nat)} {c : Ctx} {k : Flat.FCont} {sp j : Nat}
    (h : CodeK prog exts c k sp j) : k.frame.1 = sp + c.depth ∧ k.frame.2 = k.frame.1 + c.fi.overhead := by
  induction h with
  | goto _ _ _ ih | label _ _ ih => exact ih
  | seq _ _ ih | loop _ _ ih => exact ih
  | endScope _ _ _ _ ih =>
    simp only [Flat.FCont.frame, Ctx.grow_depth, Ctx.grow_fi] at ih ⊢; omega
  | stop h0 _ => simp [Flat.FCont.frame, h0]

/-! ### Control transfers -/

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]
  {Q : MachineState → Prop} {n k : Nat} {s : MachineState}

theorem label!_at {j : Nat} {lb : String} (hj : prog[j]? = some (.label lb)) :
    @Kraken.Labels.label! prog.toExecutable.labels lb = prog.toExecutable.addrOf j :=
  @Kraken.Labels.label!_of_label? prog.toExecutable.labels _ _ (label_at hj)

theorem reach_jmp {lb : String} {j : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.jmp (relTo lb) false))) (hj : prog[j]? = some (.label lb))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf j⟩) : Reach1 I ctl stk Q n s := by
  refine Reach.instr1 (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_jmp (hG.perm hk) (wpf_done (by rw [label!_at hj]; exact h))

theorem reach_jcc {lb : String} {j : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.jcc .z lb))) (hj : prog[j]? = some (.label lb))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (h1 : s.data.status.zf = true → Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf j⟩)
    (h2 : s.data.status.zf = false → Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  refine wp_jcc (hG.perm hk) ?_
  cases hz : s.data.status.zf with
  | true =>
    have : CondCode.interp .z s.data.status = true := by simp [CondCode.interp, hz]
    rw [this, if_pos (rfl : true = true)]; exact wpf_done (by rw [label!_at hj]; exact h1 hz)
  | false =>
    have : CondCode.interp .z s.data.status = false := by simp [CondCode.interp, hz]
    rw [this]; exact wpf_done (h2 hz)

theorem reach_call {lb : String} {j : Nat} {old : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.call (relTo lb) false))) (hj : prog[j]? = some (.label lb))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) (s.data.regs.get64 .rsp - 8).toNat 8 = some old)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 .rsp (s.data.regs.get64 .rsp - 8), dmem := Mem.storeInt s.data.dmem (BitVec.ofNat 64 (s.data.regs.get64 .rsp - 8).toNat) 8 (prog.toExecutable.addrOf (k + 1)).toBitVec.toInt }, prog.toExecutable.addrOf j⟩) :
    Reach1 I ctl stk Q n s := by
  refine Reach.instr1 (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_call hG.ro (hG.perm hk) hr (wpf_done (by rw [label!_at hj]; exact h))

/-- A direct `call` is a stack access. -/
theorem stackInstr_call (c : ConstExpr) : StackInstr (.regular .W64 .W64 (.call (.rel c) false) false) := by
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RelRegOrMem.addrs,
      RegOrMem.addrs, Operand.addrs]

/-- A `call` whose push hits the unmapped guard faults. -/
theorem reach_call_guard {lb : String} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.call (relTo lb) false)))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : byte s.data.dmem (s.data.regs.get64 .rsp - 8).toNat = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none)
    (hg : I.guardLo ≤ (s.data.regs.get64 .rsp - 8).toNat ∧ (s.data.regs.get64 .rsp - 8).toNat < I.stackLo) :
    Reach1 I ctl stk Q n s := by
  refine Reach.instr1 (F := GuardFault I s.data.dmem) hG hk hpc (Or.inl fun _ h => ⟨h, stackInstr_call _⟩) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  refine wp_call_none (hG.perm hk) (mapM_none_of (k := 0) (by decide) (by simpa using hr)) htop ?_
  simp only [GuardFault]
  exact ⟨firstUnmapped_base (by decide) hr hg, Image.spanWritable_of_nil hG.ro _⟩

theorem reach_ret {bs : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) .ret)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) (s.data.regs.get64 .rsp).toNat 8 = some bs)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 .rsp (s.data.regs.get64 .rsp + 8) },
        Int64.ofBitVec (Mem.ofBytes bs)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_ret (hG.perm hk) hr (wpf_done h)

/-- A label takes no step: the address after it is its own. -/
theorem reach_label {lb : String} (hk : prog[k]? = some (.label lb)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf (k + 1)⟩) : Reach I ctl stk Q n s := by
  rw [label_pc hk, ← hpc] at h; exact h

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: the relation between flat and machine states

* `ActOK`: static facts about an activation (its context, frame alignment,
  where its frame lies).
* `Chain hi base stk ctl m cs`: the suspended activations below the
  current one, whose frame ends at `hi` and which returns with stack
  pointer `base`: return addresses, slots, the code each resumes at, and
  the callee-saved registers each boundary crossing expects.
* `Wait stk sp ctl m`: the same for a waiting state.
* `Glob`: the mapping invariants (stack mapped, guard unmapped, no
  wrapping access).
* `Dyn`: the dynamic part of the relation at a statement boundary.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- Callee-saved registers. -/
structure CSave where
  rbx : UInt64
  rbp : UInt64
  r12 : UInt64
  r13 : UInt64
  r14 : UInt64
  r15 : UInt64

def CSave.of (r : Reg64s) : CSave := ⟨r.rbx, r.rbp, r.r12, r.r13, r.r14, r.r15⟩
def CSave.ofSaved (sv : Saved) : CSave := ⟨sv.rbx, sv.rbp, sv.r12, sv.r13, sv.r14, sv.r15⟩

/-- The eight bytes at `a` hold the address `v`. -/
def RetAddr (m : DataMem) (a : Nat) (v : Int64) : Prop :=
  Flat.readBytes (byte m) a 8 = some (Mem.bytesOf v.toBitVec)

/-- `Slots`, with an explicit stack pointer and memory. -/
structure SlotsAt (c : Ctx) (env : Flat.FLocals) (sp : Nat) (m : DataMem) : Prop where
  pos : 0 < c.fi.temps
  fit : sp + c.fi.overhead + c.depth ≤ 2 ^ 64
  var : ∀ i x, c.fi.slots.idxOf? x = some i →
    Flat.readBytes (byte m) (sp + c.slotOff i) 8 = some (Mem.bytesOf (env x))
  temp : ∀ j, j < c.fi.temps → (Flat.readBytes (byte m) (sp + c.tempOff j) 8).isSome

theorem slots_iff {c : Ctx} {env : Flat.FLocals} {d : MachineData} :
    Slots c env d ↔ SlotsAt c env (d.regs.get64 .rsp).toNat d.dmem :=
  ⟨fun h => ⟨h.pos, h.fit, h.var, h.temp⟩, fun h => ⟨h.pos, h.fit, h.var, h.temp⟩⟩

/-- The padding before a call: `rsp mod 16`. -/
def padOf (c : Ctx) : Nat := (c.fi.overhead + c.depth) % 16

/-- Undo the padding after a call. -/
def padAdd (c : Ctx) : Code := if padOf c = 0 then [] else shrink (padOf c)

/-- The mapping invariants: the stack is mapped, the guard is not, and
the last byte of the address space is not. -/
structure Glob (I : Image) (m : DataMem) : Prop where
  stack : ∀ a, I.stackLo ≤ a → a < I.top → (byte m a).isSome
  guard : ∀ a, I.guardLo ≤ a → a < I.stackLo → byte m a = none
  top : byte m (2 ^ 64 - 1) = none

theorem Glob.keep {I : Image} {m m' : DataMem} (h : Glob I m) (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome) :
    Glob I m' := by
  refine ⟨fun a h1 h2 => by rw [hm]; exact h.stack a h1 h2, fun a h1 h2 => ?_, ?_⟩
  · have := hm a; rw [h.guard a h1 h2] at this
    cases hb : byte m' a with
    | none => rfl
    | some => rw [hb] at this; cases this
  · have := hm (2 ^ 64 - 1); rw [h.top] at this
    cases hb : byte m' (2 ^ 64 - 1) with
    | none => rfl
    | some => rw [hb] at this; cases this

section
variable (P : Prog) (L : Flat.Layout) (I : Image) (prog : Program) [l : WellFormedLayout prog]
  (exts : List (String × Nat)) (eret : Int64)

/-- The number of parameters of each function of the unit (as `compile` computes it). -/
def arityOf (P : Prog) : String → Option Nat := fun f => (P.funcs.lookup f).map (·.params.length)

/-- Static facts about an activation of context `c` whose continuation is
`k`, at stack pointer `sp`. -/
structure ActOK (c : Ctx) (k : Flat.FCont) (sp : Nat) : Prop where
  ga : c.globalAddr = L.globalAddr
  ar : c.arity = arityOf P
  depth8 : c.depth % 8 = 0
  hi16 : k.frame.2 % 16 = 0
  lo : I.stackLo ≤ sp
  sp16 : 16 ≤ sp
  hi : k.frame.2 ≤ I.top

/-- The caller's code after a call to `x` returns: undo the padding, store
the result, then continue with `k`. -/
def Resume (c : Ctx) (x : Var) (k : Flat.FCont) (sp jr : Nat) : Prop :=
  ∃ cx, assignRax c x = .ok cx ∧ At prog jr (padAdd c ++ cx) ∧
    CodeK prog exts c k sp (jr + (padAdd c ++ cx).length) ∧ ActOK P L I c k sp

/-- An activation suspended in an external call made at stack pointer `sp`.
The call's return slot, at `sv.rsp`, need not hold the return address:
the pending `ext` frame saved it, and the callee may pop it and reuse the
slot (twenty-third review). -/
def Pend (c : Ctx) (x : Var) (k : Flat.FCont) (env : Flat.FLocals) (sp : Nat) (sv : Saved) (jr : Nat)
    (m : DataMem) : Prop :=
  sv.rsp.toNat = Flat.frameBase sp - 8 ∧
    Resume P L I prog exts c x k sp jr ∧ SlotsAt c env sp m

/-- The return slot of an external call made at stack pointer `sp`, in the
stack: the machine's bytes there are the return address it pushed, not
the flat machine's, until the environment has had control. -/
def RetSlot (sp a : Nat) : Prop := I.stackLo ≤ a ∧ Flat.frameBase sp - 8 ≤ a ∧ a < Flat.frameBase sp

/-- The return slot of a waiting call stack's pending call, if any. -/
def WaitSlot : List Flat.FFrame → Nat → Nat → Prop
  | .pending .. :: _, sp, a => RetSlot I sp a
  | _, _, _ => False

/-- The activations below one whose frame ends at `hi` and which returns
with stack pointer `base`. -/
inductive Chain : Nat → Nat → List Flat.FFrame → List Ctl → DataMem → CSave → Prop
  | internal {hi base x k env stk ctl m cs c jr} :
      RetAddr m (hi - 8) (prog.toExecutable.addrOf jr) → Resume P L I prog exts c x k base jr →
      SlotsAt c env base m → hi = Flat.frameBase base →
      Chain k.frame.2 k.base stk ctl m cs → Chain hi base (.internal x k env :: stk) ctl m cs
  | top {hi base m cs sv} : RetAddr m (hi - 8) eret → sv.rsp.toNat = hi → CSave.ofSaved sv = cs →
      base = I.top → Chain hi base [] [.env sv] m cs
  | pending {hi base x k env stk ctl m cs sv sv' c jr} :
      RetAddr m (hi - 8) eret → sv.rsp.toNat = hi → CSave.ofSaved sv = cs → hi ≤ Flat.frameBase base →
      Pend P L I prog exts c x k env base sv' jr m → Chain k.frame.2 k.base stk ctl m (CSave.ofSaved sv') →
      Chain hi base (.pending x k env :: stk) (.env sv :: .ext sv' (prog.toExecutable.addrOf jr).toBitVec :: ctl) m cs

/-- A waiting state's call stack. -/
def Wait : List Flat.FFrame → Nat → List Ctl → DataMem → Prop
  | [], sp, ctl, _ => sp = I.top ∧ ctl = []
  | .pending x k env :: stk, sp, ctl, m => ∃ c jr sv ctl', ctl = .ext sv (prog.toExecutable.addrOf jr).toBitVec :: ctl' ∧
      Pend P L I prog exts c x k env sp sv jr m ∧ Chain P L I prog exts eret k.frame.2 k.base stk ctl' m (CSave.ofSaved sv)
  | .internal .. :: _, _, _, _ => False

/-- The dynamic part of the relation at a statement boundary. -/
structure Dyn (c : Ctx) (k : Flat.FCont) (env : Flat.FLocals) (stk : List Flat.FFrame) (fmem : Flat.FMem)
    (sp : Nat) (d : MachineData) (ctl : List Ctl) : Prop where
  act : Act c env (Flat.RunReserved k stk) fmem d
  rsp : (d.regs.get64 .rsp).toNat = sp
  df : d.df = false
  glob : Glob I d.dmem
  chain : Chain P L I prog exts eret k.frame.2 k.base stk ctl d.dmem (CSave.of d.regs)

end

end VerifiedCC.Spike.CodegenProof

/-! ### Preservation -/

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem SlotsAt.congr {c : Ctx} {env : Flat.FLocals} {sp : Nat} {m m' : DataMem} (h : SlotsAt c env sp m)
    (heq : ∀ a, sp + c.depth ≤ a → a < sp + c.depth + c.fi.overhead - 8 → byte m' a = byte m a)
    (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome) : SlotsAt c env sp m' := by
  refine ⟨h.pos, h.fit, fun i x hx => ?_, fun j hj => ?_⟩
  · have hil := idxOf_lt hx
    have := slotOff_eq c (i := i) (by omega)
    rw [readBytes_congr fun k hk => heq _ (by omega) (by rw [overhead_eq]; omega)]
    exact h.var i x hx
  · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.temp j hj)
    exact readBytes_isSome fun i hi => by rw [hm]; exact readBytes_byte hbs hi

theorem RetAddr.congr {m m' : DataMem} {a : Nat} {v : Int64} (h : RetAddr m a v)
    (heq : ∀ b, a ≤ b → b < a + 8 → byte m' b = byte m b) : RetAddr m' a v := by
  unfold RetAddr at *
  rw [readBytes_congr fun k hk => heq _ (by omega) (by omega)]; exact h

theorem frameBase_le (sp : Nat) : Flat.frameBase sp ≤ sp := by
  unfold Flat.frameBase; exact Nat.div_mul_le_self sp 16

theorem frameBase_ge (sp : Nat) (h : sp % 8 = 0) : sp ≤ Flat.frameBase sp + 8 := by
  unfold Flat.frameBase; omega

section
variable {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem ActOK.sp8 {c : Ctx} {k : Flat.FCont} {sp j : Nat} (h : ActOK P L I c k sp)
    (hk : CodeK prog exts c k sp j) : sp % 8 = 0 := by
  have := hk.frame; have := h.hi16; have := h.depth8; rw [overhead_eq] at *; omega

theorem Resume.frame {c : Ctx} {x : Var} {k : Flat.FCont} {sp jr : Nat}
    (h : Resume P L I prog exts c x k sp jr) :
    k.frame.1 = sp + c.depth ∧ k.frame.2 = k.frame.1 + c.fi.overhead ∧ sp % 8 = 0 ∧ k.frame.2 % 16 = 0 ∧
      16 ≤ sp := by
  obtain ⟨cx, -, -, hk, ha⟩ := h
  exact ⟨hk.frame.1, hk.frame.2, ha.sp8 hk, ha.hi16, ha.sp16⟩

/-- Every reserved byte below an activation lies at or above its frame's end. -/
theorem Chain.above {hi base : Nat} {stk : List Flat.FFrame} {ctl : List Ctl} {m : DataMem} {cs : CSave}
    (h : Chain P L I prog exts eret hi base stk ctl m cs) : ∀ a, Flat.StackReserved stk base a → hi ≤ a := by
  induction h with
  | internal hra hres hsl hhi hch ih =>
    rename_i hi base x k env stk ctl m cs c jr
    intro a ha
    obtain ⟨h1, h2, -, -, -⟩ := hres.frame
    have := frameBase_le base
    simp only [Flat.StackReserved] at ha
    rcases ha with ha | ha
    · omega
    · have := ih a ha; rw [overhead_eq] at h2; omega
  | top => intro a ha; simp [Flat.StackReserved] at ha
  | pending hra hsv hcs hle hp hch ih =>
    rename_i hi base x k env stk ctl m cs sv sv' c jr
    intro a ha
    obtain ⟨-, hres, -⟩ := hp
    obtain ⟨h1, h2, -, -, -⟩ := hres.frame
    have := frameBase_le base
    simp only [Flat.StackReserved] at ha
    rcases ha with ha | ha | ha
    · omega
    · omega
    · have := ih a ha; rw [overhead_eq] at h2; omega

/-- The chain only depends on the bytes from `X` on that are reserved or
are the current activation's return address. -/
theorem Chain.congr {hi base : Nat} {stk : List Flat.FFrame} {ctl : List Ctl} {m : DataMem} {cs : CSave}
    (h : Chain P L I prog exts eret hi base stk ctl m cs) {m' : DataMem} {X : Nat} (hX : X + 8 ≤ hi)
    (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome)
    (heq : ∀ a, X ≤ a → (hi - 8 ≤ a ∧ a < hi ∨ Flat.StackReserved stk base a) → byte m' a = byte m a) :
    Chain P L I prog exts eret hi base stk ctl m' cs := by
  induction h generalizing X with
  | internal hra hres hsl hhi hch ih =>
    rename_i hi base x k env stk ctl m cs c jr
    obtain ⟨h1, h2, h8, h16, h16'⟩ := hres.frame
    have hfb := frameBase_le base
    have hov := overhead_eq c.fi
    refine .internal (hra.congr fun b h1 h2 => heq b (by omega) (Or.inl ⟨by omega, by omega⟩)) hres
      (hsl.congr (fun a ha1 ha2 => heq a (by omega) (Or.inr (by simp only [Flat.StackReserved]; omega))) hm)
      hhi (ih (X := X) (by omega) hm fun a ha1 ha2 => heq a ha1 (Or.inr ?_))
    simp only [Flat.StackReserved]
    rcases ha2 with ha2 | ha2
    · left; omega
    · right; exact ha2
  | top hra hsv hcs hb =>
    exact .top (hra.congr fun b h1 h2 => heq b (by omega) (Or.inl ⟨by omega, by omega⟩)) hsv hcs hb
  | pending hra hsv hcs hle hp hch ih =>
    rename_i hi base x k env stk ctl m cs sv sv' c jr
    obtain ⟨hsr, hres, hsl⟩ := hp
    obtain ⟨h1, h2, h8, h16, h16'⟩ := hres.frame
    have hfb := frameBase_le base
    have hfb' := frameBase_ge base h8
    have hov := overhead_eq c.fi
    refine .pending (hra.congr fun b h1 h2 => heq b (by omega) (Or.inl ⟨by omega, by omega⟩)) hsv hcs hle
      ⟨hsr, hres,
        hsl.congr (fun a ha1 ha2 => heq a (by omega) (Or.inr (by simp only [Flat.StackReserved]; omega))) hm⟩
      (ih (X := X) (by omega) hm fun a ha1 ha2 => heq a ha1 (Or.inr ?_))
    simp only [Flat.StackReserved]
    rcases ha2 with ha2 | ha2
    · right; left; omega
    · right; right; exact ha2

/-- A wait state's call stack only depends on the reserved bytes from `X` on. -/
theorem Wait.congr {stk : List Flat.FFrame} {sp : Nat} {ctl : List Ctl} {m m' : DataMem}
    (h : Wait P L I prog exts eret stk sp ctl m) {X : Nat} (hX : ∀ sv ra ctl', ctl = .ext sv ra :: ctl' → X ≤ sv.rsp.toNat + 8)
    (hm : ∀ a, (byte m' a).isSome = (byte m a).isSome)
    (heq : ∀ a, X ≤ a → Flat.StackReserved stk sp a → byte m' a = byte m a) :
    Wait P L I prog exts eret stk sp ctl m' := by
  cases stk with
  | nil => exact h
  | cons fr stk =>
    cases fr with
    | internal => exact h.elim
    | pending x k env =>
    obtain ⟨c, jr, sv, ctl', hctl, ⟨hsr, hres, hsl⟩, hch⟩ := h
    subst hctl
    have hXs := hX sv _ ctl' rfl
    obtain ⟨h1, h2, h8, h16, h16'⟩ := hres.frame
    have hfb := frameBase_le sp
    have hfb' := frameBase_ge sp h8
    have hov := overhead_eq c.fi
    have hB : ∀ a, sp + c.depth ≤ a → a < sp + c.depth + c.fi.overhead - 8 → byte m' a = byte m a := by
      intro a ha1 ha2
      refine heq a (by omega) ?_
      simp only [Flat.StackReserved]; right; left; constructor <;> omega
    refine ⟨c, jr, sv, ctl', rfl, ⟨hsr, hres, hsl.congr hB hm⟩,
      hch.congr (X := X) (by omega) hm fun a ha1 ha2 => heq a ha1 ?_⟩
    simp only [Flat.StackReserved]
    rcases ha2 with ha2 | ha2
    · right; left; omega
    · right; right; exact ha2

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: the simulation relation

The relation between x86 states and flat states:

* `RunRel`: at the start of a statement's code;
* `ExtRel`: at the stub of an external function, with the source still at
  the `ext` statement (the call's event is the next step);
* `RetRel`: at `envRet`, with the source returning to the environment;
* `WaitRel`: both waiting for the environment;
* `Mid i`: in the middle of some code, which runs (within `i` steps, or to
  a guard fault, or stuck where the source is stuck) to a state related by
  one of the first three after the source took its steps (`Next`).

`Setup` collects the static facts about the program, its layout and the
image the proof uses.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

section
variable (fm : FloatModel) (P : Prog) (L : Flat.Layout) (I : Image) (prog : Program) [l : WellFormedLayout prog]
  (exts : List (String × Nat)) (eret : Int64)

/-- Where the code of function `f` sits: its label at `j`, then the
prologue, the body and the epilogue. -/
def FuncAt (f : String) (fn : Func) (j : Nat) : Prop :=
  prog[j]? = some (.label f) ∧ (FrameInfo.of fn).overhead ≤ guardSize ∧ fn.params.length ≤ 6 ∧
  ∃ cp je, paramStores (fctx L.globalAddr (arityOf P) fn) (fn.params.zip argRegs) = .ok cp ∧
    At prog (j + 1) (grow ((FrameInfo.of fn).overhead - 8) ++ zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp) ∧
    SAt prog exts (fctx L.globalAddr (arityOf P) fn) fn.body
      (j + 1 + (grow ((FrameInfo.of fn).overhead - 8) ++ zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp).length) je ∧
    At prog je (movRaxImm 0 :: retSeq (fctx L.globalAddr (arityOf P) fn))

/-- The static facts the proof uses. -/
structure Setup : Prop where
  good : Good I prog
  stackLo : L.stackLo = I.stackLo
  guard : I.guardLo + guardSize ≤ I.stackLo
  top : I.top < 2 ^ 64
  overhead : ∀ f fn, P.funcs.lookup f = some fn → L.overhead f = (FrameInfo.of fn).overhead
  funcs : ∀ f fn, P.funcs.lookup f = some fn → ∃ j, FuncAt P L prog exts f fn j
  exts : ∀ g n, (g, n) ∈ exts → I.extArity g = some n
  stub : ∀ g n, I.extArity g = some n → ∃ j : Nat, prog[j]? = some (Kraken.Directive.label g)
  stub_inj : ∀ g g' n n', I.extArity g = some n → I.extArity g' = some n' → I.addr g = I.addr g' → g = g'
  envRet : I.addr I.envRet = some eret
  eret_ne : ∀ g n, I.extArity g = some n → I.addr g ≠ some eret
  exported : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true

/-- At the start of the code of statement `s` with continuation `k`. -/
def RunRel (s : Stmt) (k : Flat.FCont) (env : Flat.FLocals) (stk : List Flat.FFrame) (fmem : Flat.FMem)
    (sp : Nat) (m : MachineState) (ctl : List Ctl) : Prop :=
  ∃ c j j', m.pc = prog.toExecutable.addrOf j ∧ SAt prog exts c s j j' ∧ CodeK prog exts c k sp j' ∧
    ActOK P L I c k sp ∧ Dyn P L I prog exts eret c k env stk fmem sp m.data ctl

/-- At the stub of external `f`, about to call out. -/
def ExtRel (x : Var) (f : String) (args : List Expr) (k : Flat.FCont) (env : Flat.FLocals)
    (stk : List Flat.FFrame) (fmem : Flat.FMem) (sp : Nat) (m : MachineState) (ctl : List Ctl) : Prop :=
  ∃ c jr, I.addr f = some m.pc ∧ I.extArity f = some args.length ∧ args.length ≤ 6 ∧
    (argRegs m.data.regs).take args.length = args.map (Flat.evalExpr env) ∧
    (m.data.regs.get64 .rsp).toNat = Flat.frameBase sp - 8 ∧
    Pend P L I prog exts c x k env sp (Saved.of m.data.regs) jr m.data.dmem ∧
    RetAddr m.data.dmem (Flat.frameBase sp - 8) (prog.toExecutable.addrOf jr) ∧
    MemRel (fun a => Flat.StackReserved (.pending x k env :: stk) sp a ∨ RetSlot I sp a) fmem m.data.dmem ∧
    m.data.df = false ∧ Glob I m.data.dmem ∧
    Chain P L I prog exts eret k.frame.2 k.base stk ctl m.data.dmem (CSave.of m.data.regs)

/-- At `envRet`, returning `v` to the environment. -/
def RetRel (v : BitVec 64) (stk : List Flat.FFrame) (fmem : Flat.FMem) (sp : Nat) (m : MachineState)
    (ctl : List Ctl) : Prop :=
  ∃ sv ctl', ctl = .env sv :: ctl' ∧ m.pc = eret ∧ m.data.regs.get64 .rax = v ∧ sv.Holds m.data.regs ∧
    m.data.df = false ∧ Glob I m.data.dmem ∧ MemRel (Flat.StackReserved stk sp) fmem m.data.dmem ∧
    Wait P L I prog exts eret stk sp ctl' m.data.dmem

def Bnd : XState → Flat.FState → Prop
  | .run m ctl, .run s k env stk fmem sp => RunRel P L I prog exts eret s k env stk fmem sp m ctl
  | .run m ctl, .ret v stk fmem sp => RetRel P L I prog exts eret v stk fmem sp m ctl
  | _, _ => False

def ExtB : XState → Flat.FState → Prop
  | .run m ctl, .run (.ext x f args) k env stk fmem sp => ExtRel P L I prog exts eret x f args k env stk fmem sp m ctl
  | _, _ => False

/-- The source silently gets stuck. -/
def SilentStuck (s : Flat.FState) : Prop :=
  ∃ s', Star (Flat.lts fm P L) s [] s' ∧ (Flat.lts fm P L).Stuck s'

/-- The machine state `t` is related to a silent successor of `s`. -/
def Next (s : Flat.FState) (t : XState) : Prop :=
  ∃ s', (Plus (Flat.lts fm P L) s [] s' ∧ Bnd P L I prog exts eret t s') ∨
    (Star (Flat.lts fm P L) s [] s' ∧ ExtB P L I prog exts eret t s')

def WaitRel : XState → Flat.FState → Prop
  | .wait m ctl, .wait stk fmem sp => Wait P L I prog exts eret stk sp ctl m.data.dmem ∧
      MemRel (fun a => Flat.StackReserved stk sp a ∨ WaitSlot I stk sp a) fmem m.data.dmem ∧ Glob I m.data.dmem
  | _, _ => False

/-- In the middle of some code. -/
def Mid (i : Nat) (t : XState) (s : Flat.FState) : Prop :=
  ∃ m ctl, t = .run m ctl ∧ ∃ Q stk, Reach1 I ctl stk Q i m ∧ (stk → SilentStuck fm P L s) ∧
    ∀ m', Q m' → Next fm P L I prog exts eret s (.run m' ctl)

/-- What the boundary lemma provides for the source state `s` at code
index `j`: the source silently reaches undefined behaviour, or the code
runs, from every related machine state, to a `Next` state within a
bound that does not depend on the machine state. -/
def BndOut (s : Flat.FState) (j : Nat) (D : MachineData → List Ctl → Prop) : Prop :=
  SilentBad (Flat.lts fm P L) s ∨ ∃ n, ∀ d ctl, D d ctl →
    Reach1 I ctl (SilentStuck fm P L s) (fun m' => Next fm P L I prog exts eret s (.run m' ctl)) n
      ⟨d, prog.toExecutable.addrOf j⟩

end

/-! ### Basic facts -/

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem Next.of_star {s s' : Flat.FState} {t : XState} (h : Star (Flat.lts fm P L) s [] s')
    (hn : Next fm P L I prog exts eret s' t) : Next fm P L I prog exts eret s t := by
  obtain ⟨s'', h1 | h1⟩ := hn
  · exact ⟨s'', Or.inl ⟨by simpa using h.trans_plus h1.1, h1.2⟩⟩
  · exact ⟨s'', Or.inr ⟨by simpa using h.trans h1.1, h1.2⟩⟩

theorem SilentStuck.of_star {s s' : Flat.FState} (h : Star (Flat.lts fm P L) s [] s')
    (hn : SilentStuck fm P L s') : SilentStuck fm P L s := by
  obtain ⟨s'', h1, h2⟩ := hn
  exact ⟨s'', by simpa using h.trans h1, h2⟩

theorem SilentBad.of_star {s s' : Flat.FState} (h : Star (Flat.lts fm P L) s [] s')
    (hn : SilentBad (Flat.lts fm P L) s') : SilentBad (Flat.lts fm P L) s := by
  obtain ⟨s'', h1, h2⟩ := hn
  exact ⟨s'', by simpa using h.trans h1, h2⟩

theorem Reach.mono_stk {ctl : List Ctl} {stk stk' : Prop} {Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (hs : stk → stk') (h : Reach I ctl stk Q n s) : Reach I ctl stk' Q n s := by
  induction h with
  | done hq => exact .done hq
  | step h₁ _ h₃ ih =>
    exact .step (fun l t' ht => (h₁ l t' ht).imp id (Or.imp id (Or.imp (And.imp id hs) id))) ih (h₃.imp id hs)

/-- Moving the source state of a `BndOut` back along silent steps. -/
theorem BndOut.of_star {s s' : Flat.FState} {j : Nat} {D : MachineData → List Ctl → Prop}
    (h : Star (Flat.lts fm P L) s [] s') (hb : BndOut fm P L I prog exts eret s' j D) :
    BndOut fm P L I prog exts eret s j D := by
  rcases hb with hb | ⟨n, hb⟩
  · exact Or.inl (SilentBad.of_star h hb)
  · refine Or.inr ⟨n, fun d ctl hd => ?_⟩
    have h1 := (hb d ctl hd).mono (fun _ hq => hq.of_star h) (Nat.le_refl _)
    exact ⟨fun l t' ht => (h1.1 l t' ht).imp id (Or.imp id (Or.imp (And.imp id (SilentStuck.of_star h)) id)),
      fun s' ht => (h1.2.1 s' ht).mono_stk (SilentStuck.of_star h), h1.2.2.imp id (SilentStuck.of_star h)⟩

theorem star_one {s s' : Flat.FState} (h : Flat.Step fm P L s none s') : Star (Flat.lts fm P L) s [] s' :=
  Star.single (L := Flat.lts fm P L) h

theorem plus_one {s s' : Flat.FState} (h : Flat.Step fm P L s none s') : Plus (Flat.lts fm P L) s [] s' :=
  by simpa using Plus.step (L := Flat.lts fm P L) h (Star.refl _)

theorem silentUB_wrong {s : Flat.FState} (h : Flat.Step fm P L s none .wrong) : SilentBad (Flat.lts fm P L) s :=
  ⟨.wrong, star_one h, Or.inl trivial⟩

end

end VerifiedCC.Spike.CodegenProof
