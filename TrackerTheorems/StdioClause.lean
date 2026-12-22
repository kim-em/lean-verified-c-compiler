/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Statements
import TrackerTheorems.Logic.Fmt

/-!
# The stdio calls' clauses of `CallsOK`

Lemmas for proving a stdio call's part of `CallsOK` (`LibFn.callClause`,
docs/design/TRACKER-THEOREMS.md section 4.10) at a call site:

* the string at a pointer is unique (`StrIn.unique`);
* a `printf` of a format of literal bytes only, with no other argument,
  meets `PrintfOK` when the format is no volatile object and is at most
  `INT_MAX` bytes long (`printfOK_lits`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C

/-- **The string at a pointer is unique**: the bytes up to its first
null byte, from the one place `StrIn` reads it (the block and offset
`Mem.norm` resolves it to, or for an ambiguous pointer the start of its
second candidate). -/
theorem StrIn.unique {m : Mem} {p : Ptr}
    {s s' : List (BitVec 8)} {b b' : BlockId} {blk blk' : Block} {o o' : Nat}
    (h : StrIn m p s b blk o) (h' : StrIn m p s' b' blk' o') : s = s' := by
  obtain ⟨hp, hb, -, -, hs, ht⟩ := h
  obtain ⟨hp', hb', -, -, hs', ht'⟩ := h'
  have hbo : b' = b ∧ o' = o := by
    rcases hp with ⟨_, hp⟩ | ⟨b₁, i, _, hp, rfl⟩ <;> rcases hp' with ⟨_, hp'⟩ | ⟨b₁', i', _, hp', rfl⟩ <;>
      rw [hp] at hp' <;> cases hp' <;> exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hbo
  rw [hb] at hb'; cases hb'
  have hlen : s.length = s'.length := by
    rcases Nat.lt_trichotomy s.length s'.length with hlt | heq | hlt
    · have := (hs' s.length hlt)
      rw [ht] at this
      exact absurd (by simpa using this.2.symm) this.1
    · exact heq
    · have := (hs s'.length hlt)
      rw [ht'] at this
      exact absurd (by simpa using this.2.symm) this.1
  apply List.ext_getElem hlen
  intro i h₁ h₂
  have e₁ := (hs i h₁).2
  have e₂ := (hs' i h₂).2
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- **`printf` of a format of literal bytes meets `PrintfOK`**: with one
argument, a pointer at which the string is the format `f`, ASCII with
no `%`, no volatile object and at most `INT_MAX` bytes. -/
theorem printfOK_lits {S : C.Linked} {cs : CallSite} {p : Ptr} {f : List (BitVec 8)}
    (hargs : cs.args = [.ptr p]) (hf : ∃ b blk o, StrIn cs.mem p f b blk o)
    (hlit : ∀ x ∈ f, Libc.Fmt.LitByte x) (hnv : StrNonVol ⟨S, cs.act⟩ cs.mem p cs.exprs[0]?)
    (hlen : f.length ≤ 2 ^ 31 - 1) : PrintfOK S cs := by
  intro p' vs hpv
  rw [hargs] at hpv
  simp only [List.cons.injEq, Val.ptr.injEq] at hpv
  obtain ⟨rfl, rfl⟩ := hpv
  obtain ⟨b, blk, o, hf⟩ := hf
  refine ⟨hnv, fun f' b' blk' o' ps hs hp => ?_⟩
  obtain rfl := StrIn.unique hf hs
  rw [Libc.Fmt.parse_lits hlit] at hp; cases hp
  rw [Libc.Fmt.convs_lits]
  refine ⟨fun i k h => by simp at h, fun i q h => by simp at h, fun as text has hr => ?_⟩
  cases has
  rw [Libc.Fmt.render_lits] at hr; cases hr
  exact hlen

end TrackerTheorems.Common
