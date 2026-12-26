/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SwitchSeek
import VerifiedCC.IR.Lc.Sem

/-!
# The match relation, statement continuations

The first part of the match relation of `Lower.correct`: what the
lowered code still has to run, against the C semantics' statement
continuation.

An `Lc` statement `S` run in the continuation `K` runs a list of
statements in sequence (`flatS S` then the `seq` parts of `K`), then
reaches the first continuation of `K` that is not a `seq` (its
*boundary*: `stop`, `block`, `loop` or `scope`). `cfg S K` is that list
and boundary. The steps `Lc.Step.seq` and `Lc.Step.skipSeq` do not change
it, and decrease the measure `stSize S + kSize K` (`seq_cfg`,
`skipSeq_cfg`): they are the target's stuttering steps.

`LowK X k L B` (`LowKAt fl`, at the flag `fl` of the lowering, of its
statement relations at that flag) says that the C continuation `k` of a
statement lowered in the context `X` is run by the lowered code as the statements `L` then
the boundary `B`: the rest of a compound statement (`seq`), the end of a
block (`scope`), the end of one iteration of a loop (`block` inside the
loop's `loop`), the end of a `switch` body (the `block` the lowered
`switch` runs it in). The remaining initialisation steps of an object
(`C.Cont.initRest`, only ever on top of a continuation) are related
where the slot of the object is known (`StR.init`, `FullR.init`). The
exit depths of `break` and `continue` (`SCtx.brk`, `SCtx.cont`) leave the
same blocks as `C.Cont.breakOut` and `C.Cont.continueAt`
(`lowK_break`, `lowK_continue`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### The statements the lowered code still runs -/

/-- The statements `S` runs in sequence: `seq` and `skip` flattened. -/
def flatS : St → List St
  | .skip => []
  | .seq a b => flatS a ++ flatS b
  | s => [s]

/-- The statements the `seq` parts of `K` run, and the first
continuation of `K` that is not a `seq`. -/
def kflat : Lc.Cont → List St × Lc.Cont
  | .seq s k => (flatS s ++ (kflat k).1, (kflat k).2)
  | k => ([], k)

/-- What `S` run in `K` runs: statements, then a boundary. -/
def cfg (S : St) (K : Lc.Cont) : List St × Lc.Cont := (flatS S ++ (kflat K).1, (kflat K).2)

/-- The size of a statement, for the target's stuttering steps. -/
def stSize : St → Nat
  | .skip => 1
  | .seq a b => stSize a + stSize b + 1
  | .ite _ a b => stSize a + stSize b + 1
  | .block b | .loop b | .scope _ b => stSize b + 2
  | _ => 2

/-- The size of a continuation. -/
def kSize : Lc.Cont → Nat
  | .stop => 0
  | .seq s k => stSize s + kSize k
  | .block k | .loop _ k | .scope _ k => kSize k + 1

/-- The target's measure. -/
def meas (S : St) (K : Lc.Cont) : Nat := stSize S + kSize K

/-- A boundary: a continuation that is not a `seq`. -/
def Boundary : Lc.Cont → Prop
  | .seq _ _ => False
  | _ => True

theorem flatS_seqList : ∀ l : List St, flatS (seqList l) = l.flatMap flatS
  | [] => rfl
  | [s] => by simp [seqList]
  | s :: t :: ss => by
    show flatS (.seq s (seqList (t :: ss))) = _
    rw [flatS, flatS_seqList (t :: ss)]; simp

theorem kflat_boundary : ∀ K : Lc.Cont, Boundary (kflat K).2
  | .seq _ k => kflat_boundary k
  | .stop | .block _ | .loop _ _ | .scope _ _ => trivial

theorem kflat_of_boundary {K : Lc.Cont} (h : Boundary K) : kflat K = ([], K) := by
  cases K <;> first | exact absurd h id | rfl

/-- `exit` passes over the `seq` parts. -/
theorem exitOut_kflat : ∀ (K : Lc.Cont) (n : Nat), K.exitOut n = (kflat K).2.exitOut n
  | .seq _ k, n => by rw [Lc.Cont.exitOut, exitOut_kflat k n]; rfl
  | .stop, _ | .block _, _ | .loop _ _, _ | .scope _ _, _ => rfl

/-- `return` frees the same blocks. -/
theorem scopes_kflat : ∀ K : Lc.Cont, K.scopes = (kflat K).2.scopes
  | .seq _ k => by rw [Lc.Cont.scopes, scopes_kflat k]; rfl
  | .stop | .block _ | .loop _ _ | .scope _ _ => rfl

theorem cfg_seq (a b : St) (K : Lc.Cont) : cfg a (.seq b K) = cfg (.seq a b) K := by
  simp [cfg, kflat, flatS]

theorem cfg_skipSeq (s : St) (K : Lc.Cont) : cfg .skip (.seq s K) = cfg s K := by
  simp [cfg, kflat, flatS]

theorem meas_seq (a b : St) (K : Lc.Cont) : meas a (.seq b K) < meas (.seq a b) K := by
  simp only [meas, stSize, kSize]; omega

theorem meas_skipSeq (s : St) (K : Lc.Cont) : meas s K < meas .skip (.seq s K) := by
  simp only [meas, stSize, kSize]; omega

theorem meas_skipBlock (K : Lc.Cont) : meas .skip K < meas .skip (.block K) := by
  simp only [meas, stSize, kSize]; omega

theorem meas_block (b : St) (K : Lc.Cont) : meas b (.block K) < meas (.block b) K := by
  simp only [meas, stSize, kSize]; omega

/-- The target's stuttering steps. -/
theorem stutter_cfg {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {S K a stk m l t}
    (h : Lc.Step us E log (.stmt S K a stk m) l t)
    (hs : (∃ a' b', S = .seq a' b') ∨ (S = .skip ∧ ∃ s k', K = .seq s k')) :
    l = none ∧ ∃ S' K', t = .stmt S' K' a stk m ∧ cfg S' K' = cfg S K ∧ meas S' K' < meas S K := by
  rcases hs with ⟨a', b', rfl⟩ | ⟨rfl, s, k', rfl⟩
  · cases h
    exact ⟨rfl, _, _, rfl, cfg_seq _ _ _, meas_seq _ _ _⟩
  · cases h
    exact ⟨rfl, _, _, rfl, cfg_skipSeq _ _, meas_skipSeq _ _⟩

/-! ### Statement continuations -/

/-- `LowK X k L B`: the C continuation `k`, of a statement lowered in the
context `X`, is run by the lowered code as the statements `L` then the
boundary `B`. -/
inductive LowKAt (fl : Bool) : SCtx → C.Cont → List St → Lc.Cont → Prop
  /-- The end of the function body: outside any loop. -/
  | stop {X} : X.brk = none → X.cont = none → LowKAt fl X .stop [] .stop
  /-- The rest of a compound statement. -/
  | seq {X rest k n sts n₁ L B} : LowSLAt fl X rest n sts n₁ → LowKAt fl X k L B →
      LowKAt fl X (.seq rest k) (sts.flatMap flatS ++ L) B
  /-- The end of a block: the `scope` of its objects. -/
  | endBlock {X bs k K} : LowKAt fl X k (kflat K).1 (kflat K).2 → LowKAt fl X (.endBlock bs k) [] (.scope bs K)
  /-- The end of the body of `while (c) body`: the `block` around it in
  the loop. -/
  | loopWhile {X c body k n test n₁ b n₂ K K₀} : LowKAt fl X k (kflat K).1 (kflat K).2 →
      TestSAt fl X c n test n₁ → LowSAt fl X.loopBody body n₁ b n₂ → kflat K₀ = ([], .loop (.seq test (.block b)) K) →
      LowKAt fl X.loopBody (.loopWhile c body k) [] (.block K₀)
  /-- The end of the body of `do body while (c)`: the `block` around it,
  then the test, in the loop. -/
  | loopDo {X body c k n b n₁ test n₂ K K₀} : LowKAt fl X k (kflat K).1 (kflat K).2 →
      LowSAt fl X.loopBody body n b n₁ → TestSAt fl X c n₁ test n₂ →
      kflat K₀ = (flatS test, .loop (.seq (.block b) test) K) →
      LowKAt fl X.loopBody (.loopDo body c k) [] (.block K₀)
  /-- The end of the body of `for (; c; step) body`: the `block` around
  it, then the step, in the loop. -/
  | loopForTest {X c step body k n test n₁ b n₂ st n₃ K K₀ fi} : LowKAt fl X k (kflat K).1 (kflat K).2 →
      TestSAt fl X c n test n₁ → LowSAt fl X.loopBody body n₁ b n₂ → LowStepAt fl X step n₂ st n₃ →
      kflat K₀ = (flatS st, .loop (.seq test (.seq (.block b) st)) K) →
      LowKAt fl X.loopBody (.loopFor (some c) step body fi k) [] (.block K₀)
  /-- The end of the body of `for (; ; step) body`. -/
  | loopForNone {X step body k n b n₂ st n₃ K K₀ fi} : LowKAt fl X k (kflat K).1 (kflat K).2 →
      LowSAt fl X.loopBody body n b n₂ → LowStepAt fl X step n₂ st n₃ →
      kflat K₀ = (flatS st, .loop (.seq .skip (.seq (.block b) st)) K) →
      LowKAt fl X.loopBody (.loopFor none step body fi k) [] (.block K₀)
  /-- The end of a `switch` body: the `block` the lowered `switch` runs
  its body in (`Lc.Step.switchV`), which `exit 0` leaves. -/
  | endSwitch {X k K} : LowKAt fl X k (kflat K).1 (kflat K).2 → LowKAt fl X.switchBody (.endSwitch k) [] (.block K)
  /-- The rest of a statement expression at statement position
  (`Frontend.Stmt.voidStmtExpr?`), after its statements: nothing of its
  own in the lowered code, whose statements are those of the
  continuation. C fills the hole with `.void`, converts or passes it on
  and discards it, silently (`C.Step.stmtExprVoid`). -/
  | stmtExpr {X body e k L B} : LowKAt fl X k L B → LowKAt fl X (.stmtExpr [] none body e .discard k) L B

/-- `LowKAt` without the floats slice. -/
abbrev LowK := LowKAt false
theorem LowK.seq {X rest k n sts n₁ L B} (h₁ : LowSL X rest n sts n₁) (h₂ : LowK X k L B) :
    LowK X (.seq rest k) (sts.flatMap flatS ++ L) B :=
  LowKAt.seq h₁ h₂
abbrev LowK.endBlock := @LowKAt.endBlock false
abbrev LowK.endSwitch := @LowKAt.endSwitch false

/-- A loop's continuation in the C semantics: the end of its body. -/
def LoopK : C.Cont → Prop
  | .loopWhile .. | .loopDo .. | .loopFor .. => True
  | _ => False

theorem LowKAt.boundary {fl X k L B} (h : LowKAt fl X k L B) : Boundary B := by
  induction h <;> first | trivial | assumption

/-- `break`, lowered to `exit d`, leaves the same blocks as the C
semantics' `break`, to the continuation after the loop. -/
theorem lowK_break {fl X k L B} (h : LowKAt fl X k L B) {d : Nat} (hd : X.brk = some d) :
    ∃ bs k' K' X', k.breakOut = some (bs, k') ∧ B.exitOut d = some (bs, K') ∧
      LowKAt fl X' k' (kflat K').1 (kflat K').2 ∧ X'.E = X.E ∧ X'.vars = X.vars := by
  induction h generalizing d with
  | stop hb _ => simp [hb] at hd
  | seq _ _ ih => exact ih hd
  | @endBlock _ bs₀ _ K _ ih =>
    obtain ⟨bs, k', K', X', h₁, h₂, h₃, h₄⟩ := ih hd
    refine ⟨bs₀ ++ bs, k', K', X', by simp [C.Cont.breakOut, h₁], ?_, h₃, h₄⟩
    have := exitOut_kflat K d
    rw [Lc.Cont.exitOut.eq_3, this, h₂]; rfl
  | @loopWhile _ _ _ _ _ _ _ _ _ K K₀ hk _ _ hK₀ =>
    simp only [SCtx.loopBody, Option.some.injEq] at hd; subst hd
    refine ⟨[], _, K, _, rfl, ?_, hk, rfl, rfl⟩
    show K₀.exitOut 0 = _
    rw [exitOut_kflat, hK₀]; rfl
  | @loopDo _ _ _ _ _ _ _ _ _ K K₀ hk _ _ hK₀ | @loopForTest _ _ _ _ _ _ _ _ _ _ _ _ K K₀ _ hk _ _ _ hK₀
  | @loopForNone _ _ _ _ _ _ _ _ _ K K₀ _ hk _ _ hK₀ =>
    simp only [SCtx.loopBody, Option.some.injEq] at hd; subst hd
    refine ⟨[], _, K, _, rfl, ?_, hk, rfl, rfl⟩
    show K₀.exitOut 0 = _
    rw [exitOut_kflat, hK₀]; rfl
  | @endSwitch _ _ K hk _ =>
    simp only [SCtx.switchBody, Option.some.injEq] at hd; subst hd
    exact ⟨[], _, K, _, rfl, rfl, hk, rfl, rfl⟩
  | stmtExpr _ ih =>
    obtain ⟨bs, k', K', X', h₁, h₂, h₃, h₄⟩ := ih hd
    exact ⟨bs, k', K', X', by simp [C.Cont.breakOut, h₁], h₂, h₃, h₄⟩

/-- `continue`, lowered to `exit d`, leaves the same blocks as the C
semantics' `continue`, to where the end of the loop's body continues: the
C continuation of the loop, which the lowered code runs from the end of
the `block` around the body (one `Lc.Step.skipBlock` before `K'`). -/
theorem lowK_continue {fl X k L B} (h : LowKAt fl X k L B) {d : Nat} (hd : X.cont = some d) :
    ∃ bs k' K' X', k.continueAt = some (bs, k') ∧ B.exitOut d = some (bs, K') ∧ LowKAt fl X' k' [] (.block K') ∧
      LoopK k' ∧ X'.E = X.E ∧ X'.vars = X.vars := by
  induction h generalizing d with
  | stop _ hc => simp [hc] at hd
  | seq _ _ ih => exact ih hd
  | @endBlock _ bs₀ _ K _ ih =>
    obtain ⟨bs, k', K', X', h₁, h₂, h₃, h₄⟩ := ih hd
    refine ⟨bs₀ ++ bs, k', K', X', by simp [C.Cont.continueAt, h₁], ?_, h₃, h₄⟩
    have := exitOut_kflat K d
    rw [Lc.Cont.exitOut.eq_3, this, h₂]; rfl
  | loopWhile hk ht hb hK₀ =>
    simp only [SCtx.loopBody, Option.some.injEq] at hd; subst hd
    exact ⟨[], _, _, _, rfl, rfl, .loopWhile hk ht hb hK₀, trivial, rfl, rfl⟩
  | loopDo hk hb ht hK₀ =>
    simp only [SCtx.loopBody, Option.some.injEq] at hd; subst hd
    exact ⟨[], _, _, _, rfl, rfl, .loopDo hk hb ht hK₀, trivial, rfl, rfl⟩
  | loopForTest hk ht hb hs hK₀ =>
    simp only [SCtx.loopBody, Option.some.injEq] at hd; subst hd
    exact ⟨[], _, _, _, rfl, rfl, .loopForTest hk ht hb hs hK₀, trivial, rfl, rfl⟩
  | loopForNone hk hb hs hK₀ =>
    simp only [SCtx.loopBody, Option.some.injEq] at hd; subst hd
    exact ⟨[], _, _, _, rfl, rfl, .loopForNone hk hb hs hK₀, trivial, rfl, rfl⟩
  | @endSwitch _ _ K _ ih =>
    simp only [SCtx.switchBody] at hd
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨bs, k', K', X', h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih hd'
    refine ⟨bs, k', K', X', h₁, ?_, h₃, h₄, h₅, h₆⟩
    show K.exitOut d' = _
    rw [exitOut_kflat]; exact h₂
  | stmtExpr _ ih =>
    obtain ⟨bs, k', K', X', h₁, h₂, h₃, h₄⟩ := ih hd
    exact ⟨bs, k', K', X', by simp [C.Cont.continueAt, h₁], h₂, h₃, h₄⟩

/-- The blocks the activation frees when it returns: those of the
enclosing blocks, the same in both. -/
theorem lowK_scopes {fl X k L B} (h : LowKAt fl X k L B) : k.scopes = B.scopes := by
  induction h with
  | stop => rfl
  | seq _ _ ih => exact ih
  | @endBlock _ bs _ K _ ih =>
    show bs ++ _ = bs ++ K.scopes
    rw [ih, ← scopes_kflat]
  | @loopWhile _ _ _ _ _ _ _ _ _ K K₀ _ _ _ hK₀ ih | @loopDo _ _ _ _ _ _ _ _ _ K K₀ _ _ _ hK₀ ih
  | @loopForTest _ _ _ _ _ _ _ _ _ _ _ _ K K₀ _ _ _ _ _ hK₀ ih
  | @loopForNone _ _ _ _ _ _ _ _ _ K K₀ _ _ _ _ hK₀ ih =>
    show _ = K₀.scopes
    rw [scopes_kflat K₀, hK₀, ← scopes_kflat] at *; exact ih
  | @endSwitch _ _ K _ ih =>
    show _ = K.scopes
    rw [scopes_kflat K]; exact ih
  | stmtExpr _ ih => simpa [C.Cont.scopes] using ih

/-- A continuation that only the end of the block around a loop's body
reaches, up to `kflat`. -/
theorem LowKAt.block_congr {fl X k K₀ K} (h : LowKAt fl X k [] (.block K₀)) (he : kflat K = kflat K₀) :
    LowKAt fl X k [] (.block K) := by
  generalize hL : ([] : List St) = L at h
  generalize hB : Lc.Cont.block K₀ = B at h
  induction h generalizing K₀ with
  | stop => cases hB
  | endBlock => cases hB
  | @seq _ _ _ _ sts _ L' _ hsl _ ih =>
    obtain ⟨h₁, rfl⟩ := List.append_eq_nil_iff.1 hL.symm
    have := LowKAt.seq hsl (ih he rfl hB)
    simpa [h₁] using this
  | loopWhile hk ht hb hK₀ => cases hB; exact .loopWhile hk ht hb (he.trans hK₀)
  | loopDo hk hb ht hK₀ => cases hB; exact .loopDo hk hb ht (he.trans hK₀)
  | loopForTest hk ht hb hs hK₀ => cases hB; exact .loopForTest hk ht hb hs (he.trans hK₀)
  | loopForNone hk hb hs hK₀ => cases hB; exact .loopForNone hk hb hs (he.trans hK₀)
  | endSwitch hk => cases hB; rw [← he] at hk; exact .endSwitch hk
  | stmtExpr _ ih => exact .stmtExpr (ih he hL hB)


/-! ### The code of an expression runs as a list of statements -/

/-- Statements the lowered code runs one by one: none is `skip` or a
`seq`, so the code's `cfg` lists them. -/
def Atoms (code : List St) : Prop := code.flatMap flatS = code

theorem Atoms.append {a b : List St} (ha : Atoms a) (hb : Atoms b) : Atoms (a ++ b) := by
  simp only [Atoms, List.flatMap_append] at *; rw [ha, hb]

theorem Atoms.nil : Atoms [] := rfl
theorem Atoms.instr (i : Instr) : Atoms [.instr i] := rfl
theorem Atoms.ite {w s} (c : Expr (.int w s)) (a b : St) : Atoms [.ite c a b] := rfl

theorem condR_atoms {fl v n cc cv n'} (h : CondRAt fl v n cc cv n') : Atoms cc := by
  cases h <;> rfl

theorem ptrAddR_atoms {p sc v sub n c x n'} (h : PtrAddR p sc v sub n c x n') : Atoms c := by
  cases h <;> rfl

theorem setsFrom_atoms : ∀ (n : Nat) (es : List AExpr), Atoms (Overflow.setsFrom n es)
  | _, [] => .nil
  | n, ⟨_, _⟩ :: es => (Atoms.instr _).append (setsFrom_atoms (n + 1) es)

theorem ovfCode_atoms (n : Nat) (es : List AExpr) (wk sk rk ep al) : Atoms (Overflow.code n es wk sk rk ep al) :=
  (setsFrom_atoms n es).append (.instr _)

mutual
theorem lowR_atoms {fl : Bool} {X : ECtx} {e n code r n'} : LowRAt X fl e n code r n' → Atoms code
  | .intConst _ | .sizeofType _ | .alignofType _ => .nil
  | .load h _ _ _ _ => (lowL_atoms h).append (.instr _)
  | .arrayDecay h | .funDecay h => lowL_atoms h
  | .toVoid h | .nullPtr h _ | .nullKeep h | .ptrPtr h => lowR_atoms h
  | .ptrToInt h _ => (lowR_atoms h).append (.instr _)
  | .intToPtr h => (lowR_atoms h).append (.instr _)
  | .convInt _ h _ => (lowR_atoms h).append (.instr _)
  | .convPtr _ h _ => lowR_atoms h
  | .unary h _ => (lowR_atoms h).append (.instr _)
  | .builtin h _ => (lowR_atoms h).append (.instr _)
  | .vaStart h | .vaEnd h => (lowR_atoms h).append (.instr _)
  | .vaArg _ _ h => (lowR_atoms h).append (.instr _)
  | .unreachable => .nil
  | .trap => rfl
  | .overflow _ ha _ _ _ => (lowArgs_atoms ha).append (ovfCode_atoms _ _ _ _ _ _ _)
  | .memcpyLen _ => .nil
  | .memcpy _ ha => (lowArgs_atoms ha).append (.instr _)
  | .vaCopy ha => (lowArgs_atoms ha).append (.instr _)
  | .logNot h hc => ((lowR_atoms h).append (condR_atoms hc)).append (.instr _)
  | .toBool h hc => ((lowR_atoms h).append (condR_atoms hc)).append (.instr _)
  | .arith ha hb _ _ => ((lowR_atoms ha).append (lowR_atoms hb)).append (.instr _)
  | .cmpPtr ha hb => ((lowR_atoms ha).append (lowR_atoms hb)).append (.instr _)
  | .cmpInt _ ha hb => ((lowR_atoms ha).append (lowR_atoms hb)).append (.instr _)
  | .ptrAdd ha hb hx => ((lowR_atoms ha).append (lowR_atoms hb)).append (ptrAddR_atoms hx)
  | .ptrDiff ha hb _ => ((lowR_atoms ha).append (lowR_atoms hb)).append (.instr _)
  | .logAnd ha hc _ _ => ((lowR_atoms ha).append (condR_atoms hc)).append (.ite _ _ _)
  | .logOr ha hc _ _ => ((lowR_atoms ha).append (condR_atoms hc)).append (.ite _ _ _)
  | .condVoid _ ha hc _ _ => ((lowR_atoms ha).append (condR_atoms hc)).append (.ite _ _ _)
  | .condVal _ ha hc _ _ _ => ((lowR_atoms ha).append (condR_atoms hc)).append (.ite _ _ _)
  | .comma ha hb => (lowR_atoms ha).append (lowR_atoms hb)
  | .addrOf h => lowL_atoms h
  | .assign hl _ hr _ _ => ((lowL_atoms hl).append (lowR_atoms hr)).append (.instr _)
  | .assignAgg _ _ hl he _ => ((lowL_atoms hl).append (lowL_atoms he)).append (.instr _)
  | .compound hl hr _ _ _ _ _ => ((lowL_atoms hl).append (lowR_atoms hr)).append (by rfl)
  | .ptrCompound hl hr _ hx =>
    ((((lowL_atoms hl).append (lowR_atoms hr)).append (.instr _)).append (ptrAddR_atoms hx)).append (.instr _)
  | .incDec hl _ _ _ _ => (lowL_atoms hl).append (by rfl)
  | .ptrIncDec hl _ => (lowL_atoms hl).append (by rfl)
  | .vload h _ _ _ _ => (lowL_atoms h).append (.instr _)
  | .vassign hl _ hr _ _ _ => ((lowL_atoms hl).append (lowR_atoms hr)).append (.instr _)
  | .vcompound hl hr _ _ _ _ _ _ => ((lowL_atoms hl).append (lowR_atoms hr)).append (by rfl)
  | .vptrCompound hl hr _ hx _ _ =>
    ((((lowL_atoms hl).append (lowR_atoms hr)).append (.instr _)).append (ptrAddR_atoms hx)).append (.instr _)
  | .vincDec hl _ _ _ _ _ => (lowL_atoms hl).append (by rfl)
  | .vptrIncDec hl _ _ _ => (lowL_atoms hl).append (by rfl)
  | .aload h _ _ => (lowL_atoms h).append (.instr _)
  | .astore hl _ _ hr | .axchg hl _ hr => ((lowL_atoms hl).append (lowR_atoms hr)).append (.instr _)
  | .armwOld _ _ _ _ _ _ hl hr | .armwNew _ _ _ _ _ _ hl hr _ => ((lowL_atoms hl).append (lowR_atoms hr)).append (by rfl)
  | .afence => .instr _
  | .asfence => .instr _
  | .bfload h _ => (lowL_atoms h).append (.instr _)
  | .bfassign hl _ hr => ((lowL_atoms hl).append (lowR_atoms hr)).append (by rfl)
  | .bfcompound hl _ hr _ _ _ => ((lowL_atoms hl).append (lowR_atoms hr)).append (by rfl)
  | .bfincDec hl _ _ _ => (lowL_atoms hl).append (by rfl)
  | .vlaSizeof h => lowR_atoms h
  | .vlaBoundExpr hs _ _ hr => ((lowR_atoms hs).append (.instr _)).append (lowR_atoms hr)
  | .vmPtrAdd hp hi hs => (((lowR_atoms hp).append (lowR_atoms hi)).append (lowR_atoms hs)).append (.instr _)
  | .vmPtrDiff ha hb hs _ => (((lowR_atoms ha).append (lowR_atoms hb)).append (lowR_atoms hs)).append (.instr _)
  | .vmPtrCompound _ hl hi hs _ => (((lowL_atoms hl).append (lowR_atoms hi)).append (lowR_atoms hs)).append (by rfl)
  | .vmPtrIncDec _ hl hs _ => ((lowL_atoms hl).append (lowR_atoms hs)).append (by rfl)
  | .callVoid hc ha _ _ => ((calleeR_atoms hc).append (lowArgs_atoms ha)).append (.instr _)
  | .callVal hc ha _ _ => ((calleeR_atoms hc).append (lowArgs_atoms ha)).append (.instr _)
  | .fconst32 _ | .fconst64 _ => .nil
  | .fltConv _ h _ _ hst => (lowR_atoms h).append (by cases hst <;> rfl)
  | .fneg h _ => (lowR_atoms h).append (.instr _)
  | .farith ha hb _ _ => ((lowR_atoms ha).append (lowR_atoms hb)).append (.instr _)
  | .fcmp _ ha hb _ => ((lowR_atoms ha).append (lowR_atoms hb)).append (.instr _)
  | .fcompound hl hr _ _ _ _ _ _ hy hz => by
    refine ((lowL_atoms hl).append (lowR_atoms hr)).append ?_
    cases hy <;> cases hz <;> rfl
  | .fincDec hl _ _ _ _ => (lowL_atoms hl).append rfl
theorem lowL_atoms {fl : Bool} {X : ECtx} {e n code a n'} : LowLAt X fl e n code a n' → Atoms code
  | .local _ | .global _ | .str _ _ => .nil
  | .deref h => lowR_atoms h
  | .member h _ => (lowL_atoms h).append (.instr _)
theorem calleeR_atoms {fl : Bool} {X : ECtx} {e n code c n'} : CalleeRAt X fl e n code c n' → Atoms code
  | .direct _ _ => .nil
  | .indirect _ h => lowR_atoms h
theorem lowArgs_atoms {fl : Bool} {X : ECtx} {es n code vs n'} : LowArgsAt X fl es n code vs n' → Atoms code
  | .nil => .nil
  | .cons h hs => (lowR_atoms h).append (lowArgs_atoms hs)
end

theorem Atoms.seqList {code : List St} (h : Atoms code) : flatS (seqList code) = code := by
  rw [flatS_seqList]; exact h

end VerifiedCC.Proof.Lower
