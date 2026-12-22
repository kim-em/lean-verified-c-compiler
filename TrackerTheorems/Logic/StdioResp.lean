/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.OutCall
import TrackerTheorems.Logic.Fmt

/-!
# The responses of the stdio contracts, as output calls of one text

For a call whose strings are determined by the view at the call (the
`huniq` premises: given a `BytesAt` witness, usually from the call's
precondition, `TrackerTheorems.Stdio.bytesAt_unique` gives them in a
well-formed memory), each stdio contract's responses are those of an
output call of one text (`Libc.OutResp`, the premise `hresp` of
`reach_outResp`):

* `printf` of a format of literal bytes only, with no further argument:
  the format itself (`printf_lits_resp`), the success result its length
  encoded as a 32-bit word (`BitVec.ofNat 32`), whose sign bit is set
  from length 2^31; it is a non-negative `int` (`printf_ok`) given the
  bound below 2^31 that the caller takes from `PrintfOK`;
* `puts` of a string: the string and a newline (`puts_resp`);
* `fputs` of a string to `stdout`: the string, with the stream argument
  `stdout`'s value (`fputs_resp`).

The results' signs are those `Common.reportsError` reads: `printf_ok`
for `printf`'s count, `eof_msb` and `eof_bad` for `EOF`. The `puts` and
`fputs` response predicates already give the signs of their results.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

theorem OutOps.mono {R R' : Nat → Prop} {ops : List EnvOp} (h : Libc.OutOps R ops) (hR : ∀ x, R x → R' x) :
    Libc.OutOps R' ops := fun op hop => (h op hop).imp id fun ⟨a, v, he, ha⟩ => ⟨a, v, he, hR a ha⟩

theorem OutResp.mono {R R' : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)} {hist : List Event}
    {ev : Event} (h : Libc.OutResp R ok bad text hist ev) (hR : ∀ x, R x → R' x) :
    Libc.OutResp R' ok bad text hist ev := by
  unfold Libc.OutResp at h ⊢
  split at h
  · exact ⟨OutOps.mono h.1 hR, h.2⟩
  · exact ⟨OutOps.mono h.1 hR, h.2⟩
  · exact h.elim

/-- **`printf` of a format of literal bytes** (no `%`, ASCII), with no
other argument: an output call of the format, with reads of it and, in a
world with `fputs`, of `stdout`; the result the format's length encoded
as a 32-bit word (`printf_ok` needs the bound from `PrintfOK` to read it
as non-negative), or negative after a prefix. -/
theorem printf_lits_resp {so : Option Nat} {std hl hist} {V₀ V : SharedView} {ev : Event} {fp : BitVec 64}
    {f : List (BitVec 8)} (huniq : ∀ f', Libc.BytesAt V₀ fp.toNat f' → f' = f) (hlit : ∀ x ∈ f, Libc.Fmt.LitByte x)
    (h : (Libc.printf so).allowed std hl [.mk 64 fp] hist V₀ V ev) :
    Libc.OutResp (fun x => Libc.StrRange fp.toNat f x ∨ Libc.StdoutReads so x) (· = BitVec.ofNat 32 f.length)
      (·.msb = true) f hist ev := by
  obtain ⟨fp', vs, hargs, f', ps, as, text, hb, hp, has, hr, ho⟩ := h
  simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  obtain rfl := huniq _ hb
  rw [Libc.Fmt.parse_lits hlit] at hp; cases hp
  rw [Libc.Fmt.convs_lits] at has
  cases has
  rw [Libc.Fmt.render_lits] at hr; cases hr
  refine OutResp.mono ho fun x hx => ?_
  rcases hx with hx | ⟨cv, hcv, -⟩ | hx
  · exact .inl hx
  · simp [Libc.Fmt.convs_lits] at hcv
  · exact .inr hx

/-- **`puts` of a string**: an output call of the string and a newline,
with reads of it and, in a world with `fputs`, of `stdout`. -/
theorem puts_resp {so : Option Nat} {std hl hist} {V₀ V : SharedView} {ev : Event} {sp : BitVec 64}
    {s : List (BitVec 8)} (huniq : ∀ s', Libc.BytesAt V₀ sp.toNat s' → s' = s)
    (h : (Libc.puts so).allowed std hl [.mk 64 sp] hist V₀ V ev) :
    Libc.OutResp (fun x => Libc.StrRange sp.toNat s x ∨ Libc.StdoutReads so x) (·.msb = false) (· = Libc.eof)
      (s ++ [Libc.Fmt.b '\n']) hist ev := by
  obtain ⟨sp', hargs, s', hb, ho⟩ := h
  simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at hargs
  subst hargs
  obtain rfl := huniq _ hb
  exact ho

/-- **`fputs` of a string to `stdout`**: an output call of the string
(no newline), with reads of it and of `stdout`, the stream argument
`stdout`'s value in the view. -/
theorem fputs_resp {so : Nat} {std hl hist} {V₀ V : SharedView} {ev : Event} {sp fp : BitVec 64}
    {s : List (BitVec 8)} (huniq : ∀ s', Libc.BytesAt V₀ sp.toNat s' → s' = s)
    (h : (Libc.fputs so).allowed std hl [.mk 64 sp, .mk 64 fp] hist V₀ V ev) :
    Libc.WordAt V₀ so fp ∧
      Libc.OutResp (fun x => Libc.StrRange sp.toNat s x ∨ Libc.StdoutRange so x) (·.msb = false) (· = Libc.eof)
        s hist ev := by
  obtain ⟨sp', fp', hargs, hw, s', hb, ho⟩ := h
  simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  obtain rfl := huniq _ hb
  exact ⟨hw, ho⟩

/-! ### The results' signs -/

theorem printf_ok {n : Nat} (hn : n < 2 ^ 31) {r : BitVec 32} (h : r = BitVec.ofNat 32 n) : r.msb = false := by
  subst h
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
  omega

theorem eof_msb : Libc.eof.msb = true := by decide

theorem eof_bad {r : BitVec 32} (h : r = Libc.eof) : r.msb = true := h ▸ eof_msb

end VerifiedCC.Logic
