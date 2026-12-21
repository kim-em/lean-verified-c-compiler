/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common
import TrackerTheorems.Logic.Putchar

/-!
# Writing with `putchar`

A write of `s` is the calls of `putchar` for the characters of `s`,
each answered as the contract allows (`Writes`: the character
written, or `EOF`), so an attempt, not a guarantee that each character
went out. Writes compose (`Writes.append`), a call answered as the
contract allows is a write of its character (`Writes.single`), and
every string has a write (`Writes.exists_`). The traces of a write in
progress (`WritesPre`): a write of a prefix, and perhaps the call of the
next character, unanswered; a write before one in progress is one in
progress (`WritesPre.prepend`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Logic

/-- The `int` argument of `putchar` for the character `ch` (an ASCII
character: the programs pass digits, spaces and newlines). -/
def charArg (ch : Char) : BitVec 32 := BitVec.ofNat 32 ch.toNat

/-- **The events of the calls `putchar(c)` for each character of `s`**,
in order, each answered as `putchar`'s contract allows (it wrote the
byte and returned it, or returned `EOF`, having written it or not): the
calls attempt `s`. The byte a call writes is its argument converted to
`unsigned char` (C17 7.21.7.3p2), so the character itself for one below
256. A proof device of the programs' derivations: the statements' full
description is `Common.Outcome`, whose segment (`Common.Seg`) a write
gives (`Writes.seg`). -/
inductive Writes : List Char → List Event → Prop
  | nil : Writes [] []
  | cons {ch s r ops evs sp} :
      (∀ sv, Libc.putchar.allowed .c17 [] [.mk 32 (charArg ch)] [] sv (.extRet (some (.mk 32 r)) ops)) → Writes s evs →
      Writes (ch :: s) (.extCall "putchar" [.mk 32 (charArg ch)] sp :: .extRet (some (.mk 32 r)) ops :: evs)

theorem Writes.append {cs₁ cs₂ : List Char} {e₁ e₂ : List Event} (h₁ : Writes cs₁ e₁) (h₂ : Writes cs₂ e₂) :
    Writes (cs₁ ++ cs₂) (e₁ ++ e₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

theorem putcharRet_allowed {c r : BitVec 32} {ops : List EnvOp} (h : PutcharRet c r ops) :
    ∀ sv, Libc.putchar.allowed .c17 [] [.mk 32 c] [] sv (.extRet (some (.mk 32 r)) ops) :=
  fun _ => ⟨c, rfl, r, ops, rfl, h⟩

theorem Writes.single {ch : Char} {r : BitVec 32} {ops : List EnvOp} {sp : Nat} (h : PutcharRet (charArg ch) r ops) :
    Writes [ch] [.extCall "putchar" [.mk 32 (charArg ch)] sp, .extRet (some (.mk 32 r)) ops] :=
  .cons (putcharRet_allowed h) .nil

theorem Writes.exists_ : ∀ cs : List Char, ∃ evs, Writes cs evs
  | [] => ⟨[], .nil⟩
  | ch :: cs => by
    obtain ⟨evs, h⟩ := Writes.exists_ cs
    exact ⟨_, .cons (sp := 0) (putcharRet_allowed (c := charArg ch) (.inl ⟨rfl, rfl⟩)) h⟩

/-- **A write of `cs` in progress**: a write of a prefix of `cs`, and
perhaps the call writing the next character, not yet answered. -/
def WritesPre (cs : List Char) (p : List Event) : Prop :=
  ∃ cs₁ cs₂ evs, cs = cs₁ ++ cs₂ ∧ Writes cs₁ evs ∧
    (p = evs ∨ ∃ ch rest sp, cs₂ = ch :: rest ∧ p = evs ++ [.extCall "putchar" [.mk 32 (charArg ch)] sp])

theorem WritesPre.append {cs : List Char} {p : List Event} (h : WritesPre cs p) (ds : List Char) :
    WritesPre (cs ++ ds) p := by
  obtain ⟨cs₁, cs₂, evs, rfl, hw, hp⟩ := h
  refine ⟨cs₁, cs₂ ++ ds, evs, by simp, hw, ?_⟩
  rcases hp with rfl | ⟨ch, rest, sp, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨ch, rest ++ ds, sp, rfl, rfl⟩

theorem WritesPre.done {cs : List Char} {evs : List Event} (h : Writes cs evs) : WritesPre cs evs :=
  ⟨cs, [], evs, by simp, h, .inl rfl⟩

theorem WritesPre.call {cs : List Char} {ch : Char} {evs : List Event} {sp : Nat} (h : Writes cs evs) :
    WritesPre (cs ++ [ch]) (evs ++ [.extCall "putchar" [.mk 32 (charArg ch)] sp]) :=
  ⟨cs, [ch], evs, rfl, h, .inr ⟨ch, [], sp, rfl, rfl⟩⟩

theorem WritesPre.prepend {cs ds : List Char} {evs p : List Event} (hw : Writes cs evs) (h : WritesPre ds p) :
    WritesPre (cs ++ ds) (evs ++ p) := by
  obtain ⟨ds₁, ds₂, e₂, rfl, hw₂, hp⟩ := h
  refine ⟨cs ++ ds₁, ds₂, evs ++ e₂, by simp, hw.append hw₂, ?_⟩
  rcases hp with rfl | ⟨ch, rest, sp, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨ch, rest, sp, rfl, by simp⟩

/-- A write in progress extends to a whole write. -/
theorem WritesPre.extend {cs : List Char} {p : List Event} (h : WritesPre cs p) : ∃ evs, Writes cs evs ∧ p <+: evs := by
  obtain ⟨cs₁, cs₂, evs, rfl, hw, hp⟩ := h
  rcases hp with rfl | ⟨ch, rest, sp, rfl, rfl⟩
  · obtain ⟨e₂, h₂⟩ := Writes.exists_ cs₂
    exact ⟨_, hw.append h₂, List.prefix_append _ _⟩
  · obtain ⟨e₂, h₂⟩ := Writes.exists_ rest
    have h₃ : Writes (ch :: rest) _ := .cons (sp := sp) (putcharRet_allowed (c := charArg ch) (.inl ⟨rfl, rfl⟩)) h₂
    refine ⟨_, hw.append h₃, ?_⟩
    simp

end TrackerTheorems.Common
