/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCallSpecBase

/-!
# Tactic macros of `VerifiedCC.C.SemTestsCallSpecCb`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too. Hygiene is off
for the macros, so that the test module's own definitions they name (`cbE`, `LPQ`)
resolve where they are used.
-/

namespace VerifiedCC.C.SemTestsCallSpecCb

open VerifiedCC.C in
/-- A response whose erased form (`Event.erase`, as the contracts see
it) is a call in is that call in, at some layout witness. -/
theorem erase_eq_callIn {e : Event} {fa args ops} (h : e.erase = .callIn fa args ops 0 0) :
    ∃ lo w, e = .callIn fa args ops lo w := by
  cases e <;> simp_all

open VerifiedCC.C in
/-- The erasure keeps an `asmRet`. -/
theorem erase_eq_asmRet {e : Event} {outs ops label} (h : e.erase = .asmRet outs ops label) :
    e = .asmRet outs ops label := by
  cases e <;> simp_all

open VerifiedCC.C in
/-- The erasure keeps an `exit`. -/
theorem erase_eq_exit {e : Event} {st ops} (h : e.erase = .exit st ops) : e = .exit st ops := by
  cases e <;> simp_all

set_option hygiene false in
/-- Inverts an equation `h : ev.erase = e'` the contract gives: `ev` is
`e'` (at some layout witnesses, the stack bottom and top, for a call in),
or `h` is impossible. -/
macro "erase_cases " h:ident : tactic => `(tactic| first
  | (obtain ⟨_, _, rfl⟩ := erase_eq_callIn $h)
  | (obtain rfl := erase_eq_asmRet $h)
  | (obtain rfl := erase_eq_exit $h)
  | cases $h:ident)

set_option hygiene false in
/-- Refutes a negated hypothesis, among the six most recent inaccessible
ones (`rename_i`), with `t`. -/
macro "neg_hyp " t:term : tactic => `(tactic| (exfalso; first
  | (rename_i h; exact h $t) | (rename_i h _; exact h $t) | (rename_i h _ _; exact h $t)
  | (rename_i h _ _ _; exact h $t) | (rename_i h _ _ _ _; exact h $t) | (rename_i h _ _ _ _ _; exact h $t)))

set_option hygiene false in
/-- A response `cbAsm` does not allow, at the hypothesis that says it does. -/
macro "not_allowed" : tactic => `(tactic| (
  first
    | (obtain ⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩ := ‹(cbE.asm _).allowed _ _ _ _› <;>
        first | (cases h1; done) | (erase_cases h2; done))
    | (obtain ⟨⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩, -⟩ := ‹ContractOK LPQ cbE _ _ _ _› <;>
        first | (cases h1; done) | (erase_cases h2; done))))

set_option hygiene false in
/-- An `envPlaceUB` step in `cbE` at a pending `asm` block (where
`cbAsm.allowed` applies): every response `cbAsm` allows has no
operations, which have an outcome. -/
macro "place_ok" : tactic => `(tactic| (
  obtain ⟨⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩, -⟩ := ‹ContractOK LPQ cbE _ _ _ _› <;>
    first | (cases h1; done) | (erase_cases h2; cases ‹envRespOps _ = some _›; all_goals neg_hyp ⟨_, .nil⟩)))

end VerifiedCC.C.SemTestsCallSpecCb
