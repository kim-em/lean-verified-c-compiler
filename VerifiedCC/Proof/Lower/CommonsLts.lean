/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CommonsLower

/-!
# The linked IR's semantics does not read the globals

`Lc.lts` reads the lowered units through their symbols, string literals,
functions and function declarations (`Lc.syms`, `Lc.resolve`,
`Lc.funcIn`, `Act.ctx`, `ExtSigOK`), not their globals: it starts from
the memory it is given, which the refinement statements constrain from
the linked C source (`C.InitMem`, `InitMemUpTo`), not from the lowered
globals (a common a foreign definition provides lives in the
environment's block). So the
commons' rewrite of the lowered units (`Lc.Unit.rewriteCommons`, which
changes only globals) leaves the semantics as it is
(`lts_rewriteCommons`), and `Lower.correct` of the rewritten units is a
refinement by the units the compiler emits.
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.IR VerifiedCC.IR.Lc VerifiedCC.Sem

section Lts

variable (N : List String) (us : List Lc.Unit)

theorem syms_rwc : Lc.syms (us.map (Unit.rewriteCommons N)) = Lc.syms us := syms_rewriteCommons N us

theorem resolve_rwc : Lc.resolve (us.map (Unit.rewriteCommons N)) = Lc.resolve us := by
  funext u g; unfold Lc.resolve; rw [syms_rwc]

theorem ctx_rwc : (fun a : Act => a.ctx (us.map (Unit.rewriteCommons N))) = fun a => a.ctx us := by
  funext a; unfold Act.ctx; rw [resolve_rwc]

theorem funcIn_rwc : Lc.funcIn (us.map (Unit.rewriteCommons N)) = Lc.funcIn us := by
  funext u s; unfold Lc.funcIn; rw [List.getElem?_map]; cases us[u]? <;> rfl

theorem decls_rwc : (us.map (Unit.rewriteCommons N)).map (·.decls) = us.map (·.decls) := by
  rw [List.map_map]; rfl

theorem callInTarget_rwc : CallInTarget (us.map (Unit.rewriteCommons N)) = CallInTarget us := by
  funext m fa u fn; unfold CallInTarget; rw [funcIn_rwc]

theorem envViolation_rwc (E : C.EnvSpec) :
    EnvViolation (us.map (Unit.rewriteCommons N)) E = EnvViolation us E := by
  funext log stk m ev
  cases ev <;> simp only [EnvViolation, CallInShape, callInTarget_rwc]

theorem callStep_rwc : CallStep (us.map (Unit.rewriteCommons N)) = CallStep us := by
  funext log a k stk m i l s
  apply propext
  constructor
  · intro h
    cases h with
    | internal h1 h2 h3 h4 h5 h6 h7 h8 =>
      have e1 := congrFun (ctx_rwc N us) a
      rw [e1] at h1 h2; rw [funcIn_rwc] at h4
      exact .internal h1 h2 h3 h4 h5 h6 h7 h8
    | external h1 h2 h3 h4 h5 h6 h7 h8 =>
      have e1 := congrFun (ctx_rwc N us) a
      rw [e1] at h1 h2; rw [decls_rwc] at h4
      exact .external h1 h2 h3 h4 h5 h6 h7 h8
    | placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      have e1 := congrFun (ctx_rwc N us) a
      rw [e1] at h1 h2; rw [decls_rwc] at h4
      exact .placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9
  · intro h
    have e1 := congrFun (ctx_rwc N us) a
    cases h with
    | internal h1 h2 h3 h4 h5 h6 h7 h8 =>
      rw [← e1] at h1 h2; rw [← funcIn_rwc N us] at h4
      exact .internal h1 h2 h3 h4 h5 h6 h7 h8
    | external h1 h2 h3 h4 h5 h6 h7 h8 =>
      rw [← e1] at h1 h2; rw [← decls_rwc N us] at h4
      exact .external h1 h2 h3 h4 h5 h6 h7 h8
    | placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [← e1] at h1 h2; rw [← decls_rwc N us] at h4
      exact .placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9

theorem callMemStep_rwc : CallMemStep (us.map (Unit.rewriteCommons N)) = CallMemStep us := by
  funext log a k stk m dst f sig n al args l s
  apply propext
  constructor
  · intro h
    have e1 := congrFun (ctx_rwc N us) a
    cases h with
    | internal h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [e1] at h1 h2; rw [funcIn_rwc] at h4
      exact .internal h1 h2 h3 h4 h5 h6 h7 h8 h9
    | external h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      rw [e1] at h1 h2; rw [decls_rwc] at h4
      exact .external h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    | placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [e1] at h1 h2; rw [decls_rwc] at h4
      exact .placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9
    | placeMemRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      rw [e1] at h1 h2; rw [decls_rwc] at h4
      exact .placeMemRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · intro h
    have e1 := congrFun (ctx_rwc N us) a
    cases h with
    | internal h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [← e1] at h1 h2; rw [← funcIn_rwc N us] at h4
      exact .internal h1 h2 h3 h4 h5 h6 h7 h8 h9
    | external h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      rw [← e1] at h1 h2; rw [← decls_rwc N us] at h4
      exact .external h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    | placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rw [← e1] at h1 h2; rw [← decls_rwc N us] at h4
      exact .placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9
    | placeMemRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      rw [← e1] at h1 h2; rw [← decls_rwc N us] at h4
      exact .placeMemRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

-- One rewriting set for every constructor: each uses some of the lemmas.
set_option linter.unusedSimpArgs false in
theorem step_rwc_of (E : C.EnvSpec) (log : List C.Event) {s : State} {l : Option C.Event} {s' : State}
    (h : Lc.Step us E log s l s') : Lc.Step (us.map (Unit.rewriteCommons N)) E log s l s' := by
  induction h with
  | skipSeq => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.skipSeq <;> assumption)
  | skipBlock => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.skipBlock <;> assumption)
  | skipLoop => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.skipLoop <;> assumption)
  | skipScope => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.skipScope <;> assumption)
  | skipStop => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.skipStop <;> assumption)
  | seq => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.seq <;> assumption)
  | instr => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.instr <;> assumption)
  | instrUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.instrUB <;> assumption)
  | exposeRefused => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.exposeRefused <;> assumption)
  | vol => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.vol <;> assumption)
  | atomVol => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.atomVol <;> assumption)
  | volUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.volUB <;> assumption)
  | vaArgPlacedUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.vaArgPlacedUB <;> assumption)
  | call => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.call <;> assumption)
  | callUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.callUB <;> assumption)
  | callMem => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.callMem <;> assumption)
  | callMemUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.callMemUB <;> assumption)
  | endFull => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.endFull <;> assumption)
  | ite => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.ite <;> assumption)
  | iteUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.iteUB <;> assumption)
  | block => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.block <;> assumption)
  | loop => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.loop <;> assumption)
  | exit => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.exit <;> assumption)
  | scope => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.scope <;> assumption)
  | scopeUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.scopeUB <;> assumption)
  | retNone => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retNone <;> assumption)
  | retSome => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retSome <;> assumption)
  | retSomeUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retSomeUB <;> assumption)
  | labelS => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.labelS <;> assumption)
  | caseS => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.caseS <;> assumption)
  | dfltS => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.dfltS <;> assumption)
  | switchV => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.switchV <;> assumption)
  | switchSkip => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.switchSkip <;> assumption)
  | switchEnterUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.switchEnterUB <;> assumption)
  | switchUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.switchUB <;> assumption)
  | gotoLeave => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.gotoLeave <;> assumption)
  | gotoS => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.gotoS <;> assumption)
  | gotoUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.gotoUB <;> assumption)
  | trap => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.trap <;> assumption)
  | dynAlloc => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.dynAlloc <;> assumption)
  | dynAllocUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.dynAllocUB <;> assumption)
  | dynFree => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.dynFree <;> assumption)
  | dynExit => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.dynExit <;> assumption)
  | alloca => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.alloca <;> assumption)
  | allocaUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.allocaUB <;> assumption)
  | retInternal => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retInternal <;> assumption)
  | retIndetUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retIndetUB <;> assumption)
  | retOut => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retOut <;> assumption)
  | retOutRefused => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retOutRefused <;> assumption)
  | retOutUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.retOutUB <;> assumption)
  | extRet => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.extRet <;> assumption)
  | callIn => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.callIn <;> assumption)
  | callInUB => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.callInUB <;> assumption)
  | exit_ => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.exit_ <;> assumption)
  | abort => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.abort <;> assumption)
  | envIdle => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.envIdle <;> assumption)
  | envStep => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.envStep <;> assumption)
  | envBad => (try simp only [← ctx_rwc N us, ← funcIn_rwc N us, ← callStep_rwc N us, ← callMemStep_rwc N us, ← envViolation_rwc N us, ← callInTarget_rwc N us, ← syms_rwc N us, ← resolve_rwc N us] at *); (apply Step.envBad <;> assumption)

set_option linter.unusedSimpArgs false in
theorem step_of_rwc (E : C.EnvSpec) (log : List C.Event) {s : State} {l : Option C.Event} {s' : State}
    (h : Lc.Step (us.map (Unit.rewriteCommons N)) E log s l s') : Lc.Step us E log s l s' := by
  induction h with
  | skipSeq => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.skipSeq <;> assumption)
  | skipBlock => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.skipBlock <;> assumption)
  | skipLoop => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.skipLoop <;> assumption)
  | skipScope => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.skipScope <;> assumption)
  | skipStop => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.skipStop <;> assumption)
  | seq => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.seq <;> assumption)
  | instr => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.instr <;> assumption)
  | instrUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.instrUB <;> assumption)
  | exposeRefused => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.exposeRefused <;> assumption)
  | vol => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.vol <;> assumption)
  | atomVol => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.atomVol <;> assumption)
  | volUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.volUB <;> assumption)
  | vaArgPlacedUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.vaArgPlacedUB <;> assumption)
  | call => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.call <;> assumption)
  | callUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.callUB <;> assumption)
  | callMem => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.callMem <;> assumption)
  | callMemUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.callMemUB <;> assumption)
  | endFull => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.endFull <;> assumption)
  | ite => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.ite <;> assumption)
  | iteUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.iteUB <;> assumption)
  | block => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.block <;> assumption)
  | loop => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.loop <;> assumption)
  | exit => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.exit <;> assumption)
  | scope => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.scope <;> assumption)
  | scopeUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.scopeUB <;> assumption)
  | retNone => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retNone <;> assumption)
  | retSome => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retSome <;> assumption)
  | retSomeUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retSomeUB <;> assumption)
  | labelS => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.labelS <;> assumption)
  | caseS => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.caseS <;> assumption)
  | dfltS => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.dfltS <;> assumption)
  | switchV => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.switchV <;> assumption)
  | switchSkip => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.switchSkip <;> assumption)
  | switchEnterUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.switchEnterUB <;> assumption)
  | switchUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.switchUB <;> assumption)
  | gotoLeave => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.gotoLeave <;> assumption)
  | gotoS => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.gotoS <;> assumption)
  | gotoUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.gotoUB <;> assumption)
  | trap => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.trap <;> assumption)
  | dynAlloc => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.dynAlloc <;> assumption)
  | dynAllocUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.dynAllocUB <;> assumption)
  | dynFree => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.dynFree <;> assumption)
  | dynExit => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.dynExit <;> assumption)
  | alloca => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.alloca <;> assumption)
  | allocaUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.allocaUB <;> assumption)
  | retInternal => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retInternal <;> assumption)
  | retIndetUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retIndetUB <;> assumption)
  | retOut => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retOut <;> assumption)
  | retOutRefused => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retOutRefused <;> assumption)
  | retOutUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.retOutUB <;> assumption)
  | extRet => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.extRet <;> assumption)
  | callIn => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.callIn <;> assumption)
  | callInUB => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.callInUB <;> assumption)
  | exit_ => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.exit_ <;> assumption)
  | abort => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.abort <;> assumption)
  | envIdle => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.envIdle <;> assumption)
  | envStep => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.envStep <;> assumption)
  | envBad => (try simp only [ctx_rwc N us, funcIn_rwc N us, callStep_rwc N us, callMemStep_rwc N us, envViolation_rwc N us, callInTarget_rwc N us, syms_rwc N us, resolve_rwc N us] at *); (apply Step.envBad <;> assumption)

/-- **The rewrite of the lowered units leaves their semantics as it
is.** -/
theorem lts_rewriteCommons (E : C.EnvSpec) : Lc.lts (us.map (Unit.rewriteCommons N)) E = Lc.lts us E := by
  unfold Lc.lts
  congr 1
  funext c l c'
  apply propext
  exact ⟨fun h => ⟨step_of_rwc N us E _ h.1, h.2⟩, fun h => ⟨step_rwc_of N us E _ h.1, h.2⟩⟩

end Lts

end VerifiedCC.Proof.Lower
