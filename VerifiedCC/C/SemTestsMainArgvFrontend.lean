/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Closed
import CFrontend.Frontend
import Lean.Elab.Tactic

/-!
# `int main(int argc, char *argv[])` at the frontend boundary

The closed semantics boots a `main` whose parameters are `ArgvParams`
(`VerifiedCCSpec/C/Args.lean`): `int` and `char **`, as the frontend
gives the parameters of `int main(int argc, char *argv[])` (the array
parameter adjusted to a pointer, C17 6.7.6.3p7). These tests run the
pinned frontend on C source and check, with `argvParamsB`, a decision of
`ArgvParams` (`argvParamsB_iff`), which forms of `main` it boots:

* booted: `char *argv[]`, `char **argv`, a typedef name for `int` and for
  `char *`, `const` and `restrict` parameters, and a K&R definition
  (`frontend_argv_forms`);
* refused: a third parameter `char **envp`, `const char **argv`,
  `char *const *argv`, `unsigned char **argv`, `long argc`, `volatile int
  argc`, and a single parameter (`frontend_argv_refused`);
* reaching the `}` of such a `main` returns 0: the frontend appends
  `return 0;` (5.1.2.2.3), with parameters as without
  (`frontend_main_returns_zero`).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsMainArgvFrontend

open Lean Elab Tactic
open CFrontend CFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : CFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- A decision of `ArgvParams`. -/
def argvParamsB (ps : Array Param) : Bool :=
  match ps.toList with
  | [pc, pv] =>
    (match pc.var.type.ty with
      | .int .int => true
      | _ => false) && !pc.var.type.quals.volatile && !pv.var.type.quals.volatile &&
    (match pv.var.type.ty with
      | .pointer (.mk (.pointer (.mk (.int .char) q' _)) q _) => decide (q = {}) && decide (q' = {})
      | _ => false)
  | _ => false

theorem argvParamsB_iff (ps : Array Param) : argvParamsB ps = true ↔ ArgvParams ps := by
  rcases ps with ⟨l⟩
  constructor
  · intro h
    unfold argvParamsB at h
    split at h
    next pc pv hl =>
      simp only at hl
      subst hl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hc, hvc⟩, hvv⟩, hv⟩ := h
      split at hc
      next hc' =>
        split at hv
        next q' w q w1 hv' =>
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hv
          exact ⟨pc, pv, .mk (.pointer (.mk (.int .char) q' w)) q w1, .mk (.int .char) q' w, rfl, hc', hvc, hv', hvv,
            rfl, hv.1, rfl, hv.2⟩
        next => cases hv
      next => cases hc
    next => cases h
  · rintro ⟨pc, pv, q, q', h, hc, hvc, hv, hvv, hq, hqq, hq', hqq'⟩
    simp only [Array.mk.injEq] at h
    subst h
    rcases q with ⟨qt, qq, qw⟩
    rcases q' with ⟨qt', qq', qw'⟩
    simp only [QualType.ty, QualType.quals] at hq hqq hq' hqq'
    subst hq hq' hqq hqq'
    unfold argvParamsB
    dsimp only
    rw [hc, hv]
    simp [hvc, hvv]

/-- `argvParamsB` of the parameters of `main` in a C source. -/
def mainArgv (src : String) : Except String Bool :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "main") with
    | some { body := some b, .. } => .ok (argvParamsB b.params)
    | _ => .error "no main"

def expect (src : String) (want : Bool) : TacticM Unit :=
  match mainArgv src with
  | .ok b => unless b == want do throwError m!"{src}: got {b}, want {want}"
  | .error e => throwError m!"{src}: {e}"

/-- The forms of `int main(int argc, char *argv[])` that are booted. -/
theorem frontend_argv_forms : True := by
  run_tac do
    expect "int main(int argc, char *argv[]) { return 0; }" true
    expect "int main(int argc, char **argv) { return 0; }" true
    expect "int main(int c, char *v[10]) { return 0; }" true
    expect "typedef int I; typedef char *S; int main(I c, S *v) { return 0; }" true
    expect "int main(const int argc, char **const argv) { return 0; }" true
    expect "int main(int argc, char **restrict argv) { return 0; }" true
    expect "int main(argc, argv) int argc; char **argv; { return 0; }" true
  trivial

/-- The forms that are refused. -/
theorem frontend_argv_refused : True := by
  run_tac do
    expect "int main(int argc, char **argv, char **envp) { return 0; }" false
    expect "int main(int argc, const char **argv) { return 0; }" false
    expect "int main(int argc, char *const *argv) { return 0; }" false
    expect "int main(int argc, unsigned char **argv) { return 0; }" false
    expect "int main(long argc, char **argv) { return 0; }" false
    expect "int main(volatile int argc, char **argv) { return 0; }" false
    expect "int main(int argc) { return 0; }" false
    expect "int main(void) { return 0; }" false
  trivial

/-- The last statement of the body of `main` in a C source. -/
def mainLast (src : String) : Except String Stmt :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "main") with
    | some { body := some { body := .block _ ss, .. }, .. } => match ss.back? with
      | some s => .ok s
      | none => .error "empty body"
    | _ => .error "no main with a block body"

/-- The statement is `return 0;`. -/
def isRet0 : Stmt → Bool
  | .ret (some (.mk (.intConst 0) _ _ _)) => true
  | _ => false

/-- Reaching the `}` of `main` returns 0 (C17 5.1.2.2.3): the frontend
appends `return 0;` to the body of `main` with parameters, as to
`int main(void)`. -/
theorem frontend_main_returns_zero : True := by
  run_tac do
    for src in ["int main(int argc, char **argv) { argc++; }", "int main(void) { int x = 1; }"] do
      match mainLast src with
      | .ok s => unless isRet0 s do throwError m!"{src}: the body does not end in return 0"
      | .error e => throwError m!"{src}: {e}"
  trivial

end VerifiedCC.C.SemTestsMainArgvFrontend
