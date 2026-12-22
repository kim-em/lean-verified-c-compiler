/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc.Stdio

/-!
# `printf`'s renderer, against Lean's `toString`

Lemmas tying `Libc.Fmt` (the contract's format subset and its rendering,
`VerifiedCCSpec/C/Libc/Stdio.lean`) to Lean's own text functions
(docs/design/TRACKER-THEOREMS.md, section 10.2, *The model*):

* the decimal conversions are `toString`'s digits (`dec_eq`,
  `decInt_eq`), so `%d`, `%ld`, `%u` and `%lu` of a value render as
  `toString` of it (`body_d`, `body_ld`, `body_u`, `body_lu`);
* the width pads on the left with spaces to at least the width
  (`pad_some`, `length_pad`);
* a supplied byte list of ASCII bytes with no `%` (zero included: the
  parser works on the bytes it is given, and at a call the bytes before
  the terminator come from `BytesAt` or `StrIn`) is its own literal
  pieces (`parse_lits`), and renders as itself (`render_lits`); with a `%s`,
  the string's bytes are written in its place (`render_s`).

The bytes of a Lean string of ASCII characters are `bytes`.
-/

namespace VerifiedCC.C.Libc.Fmt

/-- The low eight bits of each character's code point of `s`: the
string's bytes when `s` is ASCII (not its UTF-8 encoding otherwise). -/
def bytes (s : String) : List (BitVec 8) := s.toList.map b

/-! ### Decimal conversions -/

theorem dec_eq (n : Nat) : dec n = bytes (toString n) := by
  simp [dec, bytes, toString, Nat.repr]

theorem decInt_eq (i : Int) : decInt i = bytes (toString i) := by
  cases i with
  | ofNat n =>
    simp only [decInt, Int.ofNat_eq_natCast, Int.natCast_nonneg, Int.not_lt.2, ite_false, Int.natAbs_natCast,
      dec_eq]
    rfl
  | negSucc n =>
    have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp only [decInt, h, ite_true, dec_eq]
    simp [bytes, toString, Int.repr, Int.natAbs_negSucc, Nat.repr, b]

theorem body_d (v : BitVec 32) : body .d (.int (.mk 32 v)) = some (bytes (toString v.toInt)) := by
  simp [body, decInt_eq]

theorem body_ld (v : BitVec 64) : body .ld (.int (.mk 64 v)) = some (bytes (toString v.toInt)) := by
  simp [body, decInt_eq]

theorem body_u (v : BitVec 32) : body .u (.int (.mk 32 v)) = some (bytes (toString v.toNat)) := by
  simp [body, dec_eq]

theorem body_lu (v : BitVec 64) : body .lu (.int (.mk 64 v)) = some (bytes (toString v.toNat)) := by
  simp [body, dec_eq]

theorem body_c (v : BitVec 32) : body .c (.int (.mk 32 v)) = some [v.truncate 8] := rfl

theorem body_s (s : List (BitVec 8)) : body .s (.str s) = some s := rfl

/-! ### Width -/

theorem pad_none (t : List (BitVec 8)) : pad none t = t := rfl

theorem pad_some (w : Nat) (t : List (BitVec 8)) : pad (some w) t = List.replicate (w - t.length) (b ' ') ++ t := rfl

theorem length_pad (w : Nat) (t : List (BitVec 8)) : (pad (some w) t).length = max w t.length := by
  simp only [pad_some, List.length_append, List.length_replicate]; omega

/-- A text at least as long as the width is not padded. -/
theorem pad_of_le {w : Nat} {t : List (BitVec 8)} (h : w ≤ t.length) : pad (some w) t = t := by
  simp [pad_some, Nat.sub_eq_zero_of_le h]

/-! ### Literal formats -/

/-- A byte that is no `%` and is ASCII. -/
def LitByte (x : BitVec 8) : Prop := x ≠ b '%' ∧ x.toNat < 0x80

/-- **A supplied byte list of ASCII bytes with no `%` is its literal
pieces.** It may contain zero: the C format string is the bytes before
the terminator, which `BytesAt` or `StrIn` gives at a call. -/
theorem parse_lits {f : List (BitVec 8)} (h : ∀ x ∈ f, LitByte x) : parse f = some (f.map .lit) := by
  unfold parse
  induction f with
  | nil => rfl
  | cons x f ih =>
    obtain ⟨h₁, h₂⟩ := h x List.mem_cons_self
    simp only [go, h₁, ite_false, h₂, ite_true, ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.map_cons]
    rfl

theorem convs_lits (f : List (BitVec 8)) : convs (f.map .lit) = [] := by
  induction f with
  | nil => rfl
  | cons x f ih => simpa [convs] using ih

/-- **Literal pieces render as themselves**, whatever the arguments. -/
theorem render_lits (f : List (BitVec 8)) (as : List Arg) : render (f.map .lit) as = some f := by
  induction f with
  | nil => rfl
  | cons x f ih => simp [render, ih]

/-- Rendering literal pieces before others writes the literals first. -/
theorem render_lits_append (f : List (BitVec 8)) (ps : List Piece) (as : List Arg) :
    render (f.map .lit ++ ps) as = (f ++ ·) <$> render ps as := by
  induction f with
  | nil => simp
  | cons x f ih =>
    simp only [List.map_cons, List.cons_append, render, ih]
    cases render ps as <;> rfl

/-- **A `%s` conversion writes its string's bytes**, padded to the width. -/
theorem render_s (w : Option Nat) (s : List (BitVec 8)) (ps : List Piece) (as : List Arg) :
    render (.conv w .s :: ps) (.str s :: as) = (pad w s ++ ·) <$> render ps as := by
  simp only [render, body_s]
  cases render ps as <;> rfl

/-- A conversion whose body renders (an integer's text, or `%s`'s
string, `body_s`) writes it padded to the width. -/
theorem render_conv {w : Option Nat} {k : Conv} {a : Arg} {t : List (BitVec 8)} (hb : body k a = some t)
    (ps : List Piece) (as : List Arg) :
    render (.conv w k :: ps) (a :: as) = (pad w t ++ ·) <$> render ps as := by
  simp only [render, hb]
  cases render ps as <;> rfl

end VerifiedCC.C.Libc.Fmt
