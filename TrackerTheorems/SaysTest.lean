/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common

/-!
# The written text on small traces

Direct checks of `Common.scan`'s cut-offs (docs/design/TRACKER-THEOREMS.md,
section 5): a failed `putchar` that wrote its byte counts that byte, and
nothing after it counts; a successful call's byte counts; an `envStep`
of a pending output call counts; the events of a function outside the
output functions do not; a response is paired with its own pending call
across a call in; `Says`' `envBad` arm leaves the breaching event's
operations out; and its `diverge` arm keeps the bytes a pending call
wrote.
-/

namespace TrackerTheorems.SaysTest

open VerifiedCC VerifiedCC.C TrackerTheorems.Common

/-- `putchar(c)`'s call. -/
def call (c : Nat) : Event := .extCall "putchar" [.mk 32 (BitVec.ofNat 32 c)] 0
/-- Its answer, writing `c`, with the result `r`. -/
def ret (c r : Nat) : Event := .extRet (some (.mk 32 (BitVec.ofNat 32 r))) [.output 1 (BitVec.ofNat 8 c)]
/-- `EOF`. -/
def eof : Nat := 2 ^ 32 - 1

/-- Two successful calls: both bytes. -/
example : scan [] [call 65, ret 65 65, call 66, ret 66 66] = (['A', 'B'], false) := by decide

/-- A failed call that wrote its byte, then a successful one: the failed
call's byte counts, the later one's does not, and the scan reports the
failure. -/
example : scan [] [call 65, ret 65 eof, call 66, ret 66 66] = (['A'], true) := by decide

/-- A failure before any byte is written. -/
example : scan [] [call 65, .extRet (some (.mk 32 (BitVec.ofNat 32 eof))) [], call 66, ret 66 66] = ([], true) := by
  decide

/-- A pending output call's `envStep` writes its byte. -/
example : scan [] [call 65, .envStep [.output 1 (BitVec.ofNat 8 65)]] = (['A'], false) := by decide

/-- Output by a function that is not an output function is not text,
and its negative result is no output error. -/
example : scan [] [.extCall "rand" [] 0, .extRet (some (.mk 32 (BitVec.ofNat 32 eof))) [.output 1 (BitVec.ofNat 8 90)],
    call 65, ret 65 65] = (['A'], false) := by decide

/-- Bytes to another stream are not text. -/
example : scan [] [call 65, .extRet (some (.mk 32 (BitVec.ofNat 32 65))) [.output 2 (BitVec.ofNat 8 65)]] =
    ([], false) := by decide

/-- **The breaching event's operations are not counted**: an `envBad`
trace whose breaching answer writes `Z` says "the text is a prefix of
`A`" through its earlier byte alone. -/
example : Says {} (· = ['A']) (.envBad [call 65, ret 65 65, call 90, ret 90 90]) :=
  ⟨[call 65, ret 65 65, call 90], ret 90 90, ['A'], rfl, rfl, by simp [Bytes], by decide⟩

/-- A `printf` that reports an error with any negative result, here
`-2` (C17 7.21.6.1p14): its bytes count, and nothing after it does. -/
example : scan [] [.extCall "printf" [] 0, .extRet (some (.mk 32 (BitVec.ofNat 32 (2 ^ 32 - 2))))
    [.output 1 (BitVec.ofNat 8 65)], call 66, ret 66 66] = (['A'], true) := by decide

/-- `getchar`'s `EOF` is no output error: the bytes after it count. -/
example : scan [] [.extCall "getchar" [] 0, .extRet (some (.mk 32 (BitVec.ofNat 32 eof))) [], call 65, ret 65 65] =
    (['A'], false) := by decide

/-- After `getchar`'s `EOF`, the right output says its text (`Says`,
not only `scan`): the input `EOF` is no output error (C17 7.21.7.6p2,
7.21.7.1p3). -/
example : Says {} (· = ['A'])
    (.term [.extCall "getchar" [] 0, .extRet (some (.mk 32 (BitVec.ofNat 32 eof))) [], call 65, ret 65 65]) :=
  .inr (.inl ⟨by unfold OutFailed; decide, by decide⟩)

/-- **Nested responses are paired with their own call**: inside a
pending `putchar`, the environment calls the program in, which makes and
returns from a call of `rand` (whose byte and negative result are not
text, nor an output error); after the call in returns, the outer call is
still pending, so its `envStep` and answer count. -/
example : scan [] [call 65, .callIn 0 [] [] 0 0, .extCall "rand" [] 0,
    .extRet (some (.mk 32 (BitVec.ofNat 32 eof))) [.output 1 (BitVec.ofNat 8 90)], .retOut none default,
    .envStep [.output 1 (BitVec.ofNat 8 65)], ret 66 66, call 67, ret 67 67] = (['A', 'B', 'C'], false) := by decide

/-- The same inner call made of `putchar` writes its own byte, between
the outer call's. -/
example : scan [] [call 65, .envStep [.output 1 (BitVec.ofNat 8 65)], .callIn 0 [] [] 0 0, call 66, ret 66 66,
    .retOut none default, ret 67 67] = (['A', 'B', 'C'], false) := by decide

/-- After `getchar`'s `EOF`, output of the wrong byte does not say the
right one. -/
example : ¬ Says {} (· = ['A'])
    (.term [.extCall "getchar" [] 0, .extRet (some (.mk 32 (BitVec.ofNat 32 eof))) [], call 66, ret 66 66]) := by
  rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
  · cases h
  · revert h; decide
  · revert h; unfold OutFailed; decide

/-- **The breach keeps the earlier byte**: the same `envBad` trace does
not say "the text is a prefix of `B`". -/
example : ¬ Says {} (· = ['B']) (.envBad [call 65, ret 65 65, call 90, ret 90 90]) := by
  rintro ⟨p, e, T, h, rfl, -, hp⟩
  have hp' : p = [call 65, ret 65 65, call 90] := by
    have := congrArg List.dropLast h
    simpa using this.symm
  subst hp'
  revert hp; decide

/-- **A divergence inside a pending `putchar`** that has written `A`
says "a prefix of `AB`". -/
example : Says {} (· = ['A', 'B']) (.diverge [call 65, .envStep [.output 1 (BitVec.ofNat 8 65)]]) :=
  ⟨⟨[], "putchar", _, 0, [.envStep [.output 1 (BitVec.ofNat 8 65)]], rfl, ⟨.putchar, by simp, rfl⟩,
      by simp⟩, ['A', 'B'], rfl, by simp [Bytes], by decide⟩

/-- **The same divergence keeps its written `A`**: it does not say "a
prefix of `B`". -/
example : ¬ Says {} (· = ['B']) (.diverge [call 65, .envStep [.output 1 (BitVec.ofNat 8 65)]]) := by
  rintro ⟨-, T, rfl, -, hp⟩
  revert hp; decide

/-- An empty terminating trace is admitted, whatever the property. -/
example : Says {} (fun _ => False) (.term []) := .inl rfl

/-- A divergent trace outside a pending call is refused. -/
example : ¬ Says {} (fun _ => True) (.diverge [call 65, ret 65 65]) := by
  rintro ⟨⟨p, f, args, sp, steps, h, -, hs⟩, -⟩
  match p, h with
  | [], h =>
    simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨ops, he⟩ := hs _ (List.mem_singleton_self _)
    cases he
  | [_], h =>
    simp only [List.singleton_append, List.cons.injEq] at h
    obtain ⟨-, h, -⟩ := h
    cases h
  | _ :: _ :: _, h =>
    have := congrArg List.length h
    simp at this

end TrackerTheorems.SaysTest
