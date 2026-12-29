/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchExpr
import VerifiedCC.Proof.Lower.CodeStmt
import VerifiedCC.Proof.Lower.CallFree
import VerifiedCC.Proof.Lower.MemNoEff

/-!
# The match of a call returned in memory at statement position

`MemMRAt`: the call node whose result is returned in memory, in a
memory statement (`Typed.memStmt`, `Lower.memStmt`; Quake Q5 PR
C2-low-1b-iii), against the lowered code still to run for it (`MemCallAt`: the callee,
the arguments, then `Lc.Stmt.callMem`). Before C unfolds the call, its
lowering (`src`); while its callee and arguments evaluate, their matches
(`MCalleeAt`, `MArgsAt`, as for a scalar call, `MRAt.callVal`) and the
`callMem` last (`op`); once the call has returned, its value, with no
code left (`done`). Its enclosing use (the root of `f(args);`, or the
right operand of `x = f(args);` with the `copy` after the call,
`MemCtxAt`), `endFull` and the statement continuation are the match's
(`MSAt.memExpr`). The code has
no `Instr.call` (`CallFree`, from `memCall_cf` at the start): a state
of the match is at no ordinary call of the target (`MemMRAt.not_call`).
Once unfolded, the callee and the arguments are of no effect
(`NoEffR`, kept by C's reductions, `NoEffR.rstar`): the heads of their
decomposition are no combined redex, no `__builtin_trap()` and no
volatile access.

The expression match of the other full expressions (`MRAt`) has no node
for this call: the facts its step machinery uses of every node it
decomposes (`TRAt`) fail at it (`Typed.expr` refuses the call). Its
callee and arguments are of `TRAt` (`MemRAt.callOp`), and are matched
by `MRAt`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

section
variable (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem)

/-- **A call returned in memory at statement position**, against the
lowered code `code` still to run for it, from fresh temporary `n` to
`n'` (`MemCallAt`). -/
inductive MemMRAt (fl : Bool) : C.RExpr → Nat → List St → Nat → Prop
  /-- Not yet unfolded: its lowering. -/
  | src {fn args fty gen ty c l n code p n'} : MemCallAt X fl fn args fty n code p n' → CallFree code →
      C.retInMem X.T X.P.composites X.P.enums fty.ret.ty = true →
      MemMRAt fl (.src (.mk (.call fn args fty gen) ty c l)) n code n'
  /-- Unfolded (`C.Red.unfold`): the callee, then the arguments, left to
  right, then the `callMem`, whose result temporary is `n₂`. -/
  | op {fn args fty gen ty kf ks n cc callee n₁ ca vs n₂ sig sz al} :
      MCalleeAt X G ρ m fl kf n cc callee n₁ → MArgsAt X G ρ m fl ks n₁ ca vs n₂ → (cc = [] ∨ ∀ k ∈ ks, IsSrc k) →
      C.retInMem X.T X.P.composites X.P.enums fty.ret.ty = true →
      (∀ x ∈ args.toList, noEffect x = true) → noEffect fn = true → vaCallOf fty = false →
      sigOf? X.P.enums X.T (memCallType (Frontend.Slice.callType fty args)) fl = some sig →
      C.objSize X.T X.P.composites X.P.enums fty.ret.ty = some sz →
      C.objAlign X.T X.P.composites X.P.enums fty.ret.ty = some al →
      ArgsTy X.P.enums fl args.toList vs → CalleeOf X fn callee → CallFree (cc ++ ca) → (∀ k ∈ kf :: ks, NoEffR k) →
      (∃ f, directOf fn = some f) →
      MemMRAt fl (.op (.call fn args fty gen) ty (kf :: ks)) n (cc ++ ca ++ [.callMem ⟨n₂⟩ callee sig sz al vs]) (n₂ + 1)
  /-- Returned (`C.Step.retInternalMem`, `retInternalMemMissing`, or the
  external return): its value, with no code left. -/
  | done {v fp n n'} : n ≤ n' → MemMRAt fl (.val v fp) n [] n'

end

theorem MemMRAt.callFree {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {e n code n'}
    (h : MemMRAt X G ρ m fl e n code n') : CallFree code := by
  cases h with
  | src _ hcf _ => exact hcf
  | op _ _ _ _ _ _ _ _ _ _ _ _ hcf => exact hcf.append rfl
  | done _ => exact .nil

/-- **A state of the match is at no `Instr.call`**: the code still to
run for the call returned in memory, then any code `L` that does not
begin with one (`hL`), begins with none. -/
theorem MemMRAt.not_call {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {e n code n'}
    (h : MemMRAt X G ρ m fl e n code n') {L rest : List St} {dst f sig args}
    (hL : ∀ r, L ≠ .instr (.call dst f sig args) :: r)
    (he : code ++ L = .instr (.call dst f sig args) :: rest) : False := by
  cases code with
  | nil => exact hL _ he
  | cons s l =>
    simp only [List.cons_append, List.cons.injEq] at he
    have := h.callFree.head; rw [he.1] at this; cases this

/-- **A state of the destination of `x = f(args);` is at no
`Instr.call`** (`MSAt.memLv`): the destination's code, then the call's,
then its `copy`, begins with none. -/
theorem memLv_not_call {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {r : Ast.Expr} {cl n₁ code n'}
    {K : Lc.Cont} {aa src sz pad L B dst f sig args} (hcf : CallFree cl) (hm : MemMRAt X G ρ m fl (.src r) n₁ code n')
    (hcode : cfg (.instr (.call dst f sig args)) K = (cl ++ code ++ .instr (.copy aa src sz pad) :: L, B)) : False := by
  have he : cl ++ (code ++ .instr (.copy aa src sz pad) :: L) = .instr (.call dst f sig args) :: (kflat K).1 := by
    have := (congrArg Prod.fst hcode).symm
    simpa [cfg, flatS] using this
  cases cl with
  | cons s cl =>
    simp only [List.cons_append, List.cons.injEq] at he
    have := hcf.head; rw [he.1] at this; cases this
  | nil => exact hm.not_call (L := .instr (.copy aa src sz pad) :: L) (fun _ h => by cases h) (by simpa using he)

end VerifiedCC.Proof.Lower
