/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc.Glibc
import TrackerTheorems.Stdio
import TrackerTheorems.Statements
import TrackerTheorems.Top.Transfer

/-!
# Tests of the stdio contracts (docs/design/TRACKER-THEOREMS.md sections 4.1 to 4.5)

`VerifiedCCSpec/C/Libc/Stdio.lean`. Fixtures:
* `StrAt` through a block's provenance: a pointer into `b` (accepted),
  an ambiguous pointer at `b`'s start (accepted through `b`), and the
  pointer one past the end of `a`, at `b`'s start (refused); an interior
  pointer and a terminator at a block's last byte (accepted); a pointer
  below its candidate's base whose address has readable bytes, a pointer
  with no candidate, a candidate that is no block of the view, a pointer
  with no address, and a string whose terminator is only in the next
  block (refused);
* `BytesAt`: an object with two terminators and data between them
  (`A, 0, B, 0`: only `A`), and a hand-built view relating one address to
  both 0 and 65, which admits two strings (so uniqueness needs the
  shared view of a well-formed memory, `Stdio.bytesAt_unique`);
* `Fmt.parse`'s refusals, and `Fmt.render` on the conversions (the
  rendering is also checked byte for byte against gcc and glibc by the
  `libc` area of `tests/run.sh`, through `StdioRender.lean`);
* the responses: a reported read one byte past the terminator (refused),
  an `envStep` with reads and no output (refused), a partial output in
  an `envStep` (accepted) and a wrong byte in one (refused), a negative
  result after a prefix (accepted), a width that does not fit its
  conversion (refused); `putchar`'s reads of `stdout` (refused by
  `Libc.putchar`, accepted by `putcharS`); `fputs` with another stream
  (refused); and `hostedTopS`'s refusal of a write to `stdout`;
* `printf.pre` (a valid `%s` accepted; an unsupported format, a missing
  operand, the wrong operand kind, a null or unterminated format or `%s`
  pointer, and a `%s` pointer one past its block's end: refused) and `puts.pre` (an empty string accepted, a null pointer
  refused);
* the history: after one partial response, a continuing step and an
  `EOF` return after a prefix (accepted) and a repeated byte (refused);
  after two, a completion (accepted) and continuations that would fit if
  one or both were dropped (refused);
* `printf.allowed` with `%s` at an address apart from the format's:
  reads at both terminators and of `stdout`'s first and last bytes
  (accepted), reads one past either terminator, of `stdout` in a world
  without it, and of its ninth byte (refused);
* `fputs.allowed`: the empty string, `"hi"` with no newline (accepted),
  `"hi\n"` and a read of `stdout`'s ninth byte (refused), `EOF` after one
  or two partial responses (accepted), and a stream differing from
  `stdout`'s value in byte 1 or only in byte 5 (refused, in `pre` too);
* `hostedTopS` at `stdout`'s edges (`so - 1`, `so + 8` accepted; `so`,
  `so + 7` refused), at startup and at the exit after `main`'s return;
* a read-only `envStep` of pending `puts`: with the byte memory holds, the
  environment's violation (`EnvViolation`); with a disagreeing byte, no
  violation and no result of its operations, so no step;
* the library: the types of `printf`, `puts` and `fputs` checked against
  glibc's header unit;
* the world (`TrackerTheorems/Common.lean`): `putcharS` exactly when
  `fputs` is listed, `"stdout"` a name then, and `hostedTopS` the caller;
* `StepClause`'s `stdout` check (`StdoutKept`): a step whose memory after
  is the memory before is accepted (reflexivity, no assignment step), and
  so is `stdout = stdout;`'s store of fragments over integer bytes of
  the same address; a store of another address, and a step that changes
  a byte of `stdout`, are refused;
* `CallsOK` judges every external call, a call whose result is returned
  in memory (`CallStep.externalMem`) too: from a state that makes one,
  the call's function must be listed, so with no library function listed
  `CallsOK` fails (`not_callsOK_unlisted`);
* `getcharFrom` (section 4.6): `doneCalls` counts completed calls of
  `getchar` only (not another function's, not the pending one, a call
  completed inside a callback included, of a pending call or of a
  pending `asm` block, an `envStep` and an `asm` block inside an outer
  call's callback, and two nested pending calls of one name each
  counted once it returns); with the input `a`, `0xff`, the
  first byte, `0xff` as 255, and `EOF` with no operation at the end and
  after it (accepted), `EOF` at the first call of an empty file
  (accepted); a wrong byte, `EOF` before the end with or without the
  byte, `0xff` sign-extended, the byte without its input operation, as
  output, as input on descriptor 1, the right return with another
  byte's input, or with an extra read, a byte after the end, an
  `envStep`, and an argument (refused); the world's selector and
  `StdinFits` (a `stdin` exactly with `getchar`, not beside `fputs`),
  and `LibOK` of a world with `getchar` (`StdinFits`'s link clause is
  tested in StdioWorldTests.lean);
* (the startup of a link with an object no unit defines, as glibc's
  `stdout`, is `TrackerTheorems/Top/StartupClassTest.lean`'s).
-/

namespace VerifiedCC.StdioTests

open VerifiedCC.C VerifiedCC.C.Libc Libc.Fmt

/-- The bytes of an ASCII string. -/
def bs (s : String) : List (BitVec 8) := s.toList.map (Fmt.b ·)

/-- A view whose bytes are the function `f`'s, single-valued. -/
def viewOf (blocks : ShBlock → Prop) (f : Nat → Option (BitVec 8)) : SharedView where
  blocks := blocks
  byte x v := f x = some v
  vaSlot _ _ := False
  vaLive _ := False

theorem viewOf_uniq {bl : ShBlock → Prop} {f : Nat → Option (BitVec 8)} :
    ∀ a v w, (viewOf bl f).byte a v → (viewOf bl f).byte a w → v = w :=
  fun _ _ _ hv hw => Option.some.inj (hv.symm.trans hw)

/-- The string at `a` in a view of `f`, by evaluation. -/
theorem bytesAt_viewOf {bl : ShBlock → Prop} {f : Nat → Option (BitVec 8)} :
    ∀ {a : Nat} {s : List (BitVec 8)}, (s.all (· != 0) && (List.range s.length).all (fun i => f (a + i) == s[i]?) &&
      f (a + s.length) == some 0) = true → BytesAt (viewOf bl f) a s
  | a, [], h => TrackerTheorems.Stdio.BytesAt.nil (by simpa [viewOf] using h)
  | a, x :: s, h => by
    simp only [List.all_cons, List.length_cons, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hx, hs⟩, hr⟩, he⟩ := h
    refine TrackerTheorems.Stdio.BytesAt.cons hx ?_ (bytesAt_viewOf ?_)
    · have := List.all_eq_true.mp hr 0 (by simp)
      simpa [viewOf] using this
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq]
      refine ⟨⟨fun y hy => by simpa using List.all_eq_true.mp hs y hy, fun i hi => ?_⟩, ?_⟩
      · have := List.all_eq_true.mp hr (i + 1) (by simp at hi ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      · simpa [Nat.add_assoc, Nat.add_comm 1] using he

/-! ### `StrAt`: provenance -/

/-- Block `a` at 100, 4 bytes; block `b` right after it, at 104, 4 bytes. -/
def blkA : ShBlock := { base := 100, size := 4, kind := .object true .unit }
def blkB : ShBlock := { base := 104, size := 4, kind := .object true .unit }

/-- `a` holds non-zero bytes; `b` holds `"hi"` and terminators from 104. -/
def bytesAB (x : Nat) : Option (BitVec 8) :=
  if 100 ≤ x ∧ x < 104 then some 1 else if x = 104 then some (Fmt.b 'h') else if x = 105 then some (Fmt.b 'i')
  else if 106 ≤ x ∧ x < 108 then some 0 else none

def viewAB : SharedView := viewOf (fun B => B = blkA ∨ B = blkB) bytesAB

theorem viewAB_hi : BytesAt viewAB 104 (bs "hi") := bytesAt_viewOf (by decide)

theorem viewAB_unique {s : List (BitVec 8)} (h : BytesAt viewAB 104 s) : s = bs "hi" :=
  TrackerTheorems.Stdio.bytesAt_unique_of viewOf_uniq h viewAB_hi

-- A pointer into `b` designates the string.
example : StrAt viewAB { addr := some 104, blocks := [blkB] } (bs "hi") :=
  ⟨104, blkB, rfl, by simp, Or.inr rfl, by decide, by decide, viewAB_hi⟩

-- An ambiguous pointer at `b`'s start, with candidates `a` and `b`, designates it through `b`.
example : StrAt viewAB { addr := some 104, blocks := [blkA, blkB] } (bs "hi") :=
  ⟨104, blkB, rfl, by simp, Or.inr rfl, by decide, by decide, viewAB_hi⟩

-- The pointer one past the end of `a` designates no byte: no string at all, though its address is `b`'s start.
example (s : List (BitVec 8)) : ¬ StrAt viewAB { addr := some 104, blocks := [blkA] } s := by
  rintro ⟨x, B, hx, hB, -, -, hend, -⟩
  simp at hx hB
  subst hx hB
  simp [blkA] at hend
  omega

-- `allowed`'s read by address, the implication's target, sees the same bytes.
example : ∃ a, ({ addr := some 104, blocks := [blkB] } : PtrView).addr = some a ∧ BytesAt viewAB a (bs "hi") :=
  strAt_bytesAt ⟨104, blkB, rfl, by simp, Or.inr rfl, by decide, by decide, viewAB_hi⟩

/-! ### `BytesAt`: the first terminator, and a relation that is not single-valued -/

/-- `A, 0, B, 0` at 0. -/
def viewTwo : SharedView := viewOf (fun _ => True) fun x =>
  if x = 0 then some (Fmt.b 'A') else if x = 1 then some 0 else if x = 2 then some (Fmt.b 'B')
  else if x = 3 then some 0 else none

example : BytesAt viewTwo 0 (bs "A") := bytesAt_viewOf (by decide)
-- The bytes after the first terminator are not part of the string; the string is unique.
example : ¬ BytesAt viewTwo 0 [Fmt.b 'A', 0, Fmt.b 'B'] := fun h => (h.1 1 (by simp)).1 rfl
example (s : List (BitVec 8)) (h : BytesAt viewTwo 0 s) : s = bs "A" :=
  TrackerTheorems.Stdio.bytesAt_unique_of viewOf_uniq h (bytesAt_viewOf (by decide))

/-- A hand-built view relating 0 to both 0 and 65, and 1 to 0. -/
def viewTwoValued : SharedView where
  blocks _ := True
  byte x v := (x = 0 ∧ (v = 0 ∨ v = 65)) ∨ (x = 1 ∧ v = 0)
  vaSlot _ _ := False
  vaLive _ := False

-- It admits both the empty string and `"A"`.
example : BytesAt viewTwoValued 0 [] := TrackerTheorems.Stdio.BytesAt.nil (Or.inl ⟨rfl, Or.inl rfl⟩)
example : BytesAt viewTwoValued 0 [65] :=
  TrackerTheorems.Stdio.BytesAt.cons (by decide) (Or.inl ⟨rfl, Or.inr rfl⟩)
    (TrackerTheorems.Stdio.BytesAt.nil (Or.inr ⟨rfl, rfl⟩))

/-! ### Formats -/

-- In the subset.
example : (parse (bs "%d %ld %u %lu %s %c %% %2d %10lu\n")).isSome = true := by decide
-- Outside it: a flag (a leading 0 is one), a precision, `*`, another length modifier or conversion,
-- `%%` with a width, a `%` at the end, a byte of 0x80 or above.
example : parse (bs "%05d") = none := by decide
example : parse (bs "%-3d") = none := by decide
example : parse (bs "%.2d") = none := by decide
example : parse (bs "%*d") = none := by decide
example : parse (bs "%lld") = none := by decide
example : parse (bs "%hd") = none := by decide
example : parse (bs "%x") = none := by decide
example : parse (bs "%ls") = none := by decide
example : parse (bs "%5%") = none := by decide
example : parse (bs "100%") = none := by decide
example : parse [0xc3, 0xa9] = none := by decide

/-- The rendering of `f` with `as`. -/
def rend (f : String) (as : List Arg) : Option (List (BitVec 8)) := do render (← parse (bs f)) as

example : rend "%d|%4d|%-1d" [.int (.mk 32 (-7)), .int (.mk 32 42)] = none := by decide
example : rend "[%d|%4d|%2d]" [.int (.mk 32 (-7)), .int (.mk 32 42), .int (.mk 32 12345)] = some (bs "[-7|  42|12345]") := by
  decide
example : rend "%u %lu %ld" [.int (.mk 32 (-1)), .int (.mk 64 (-1)), .int (.mk 64 (-1))] =
    some (bs "4294967295 18446744073709551615 -1") := by decide
example : rend "%c%c" [.int (.mk 32 0x141), .int (.mk 32 0)] = some [Fmt.b 'A', 0] := by decide
example : rend "%s!%3s" [.str (bs "hi"), .str (bs "x")] = some (bs "hi!  x") := by decide
-- Arguments beyond the conversions are ignored; a missing one, or a width that does not fit, renders nothing.
example : rend "%d" [.int (.mk 32 1), .int (.mk 32 2)] = some (bs "1") := by decide
example : rend "%d %d" [.int (.mk 32 1)] = none := by decide
example : rend "%ld" [.int (.mk 32 7)] = none := by decide
example : rend "%d" [.str (bs "7")] = none := by decide

/-! ### Responses -/

/-- `puts`'s argument: `"hi"` at 104 (`viewAB`). -/
def putsArgs : List AbiVal := [.mk 64 104]

/-- Every operation of an explicit list meets `OutOps`. -/
theorem outOps_of {R : Nat → Prop} {ops : List EnvOp}
    (h : ∀ op ∈ ops, (∃ v, op = .output 1 v) ∨ ∃ a v, op = .read a v ∧ R a) : OutOps R ops := h

-- The whole text, with reads of the string, returned with a non-negative result.
example : (Libc.puts none).allowed .c17 [] putsArgs [] viewAB viewAB
    (.extRet (some (.mk 32 3)) [.read 104 (Fmt.b 'h'), .output 1 (Fmt.b 'h'), .read 106 0, .output 1 (Fmt.b 'i'),
      .output 1 (Fmt.b '\n')]) := by
  refine ⟨104, rfl, bs "hi", viewAB_hi, ?_, Or.inl ⟨by decide, by decide⟩⟩
  intro op hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨104, _, rfl, Or.inl ⟨by decide, by decide⟩⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨106, _, rfl, Or.inl ⟨by decide, by decide⟩⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

-- A read one byte past the terminator is refused.
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs [] viewAB viewAB
    (.extRet (some (.mk 32 3)) [.read 107 0, .output 1 (Fmt.b 'h'), .output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]) := by
  rintro ⟨_, h, s, hs, hops, -⟩
  simp only [putsArgs, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at h
  subst h
  rw [viewAB_unique hs] at hops
  rcases hops (.read 107 0) (by simp) with ⟨v, hv⟩ | ⟨a, v, hav, hR⟩
  · cases hv
  · simp only [EnvOp.read.injEq] at hav
    obtain ⟨rfl, rfl⟩ := hav
    rcases hR with ⟨-, hR⟩ | ⟨_, hso, -⟩
    · revert hR; decide
    · cases hso

-- A response with reads and no output, before the return, is refused (rule 8).
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs [] viewAB viewAB (.envStep [.read 104 (Fmt.b 'h')]) := by
  rintro ⟨_, -, s, -, -, hne, -⟩
  exact hne rfl

-- A partial output in an `envStep` is accepted, and the return completes it.
example : (Libc.puts none).allowed .c17 [] putsArgs [] viewAB viewAB (.envStep [.output 1 (Fmt.b 'h')]) :=
  ⟨104, rfl, bs "hi", viewAB_hi, outOps_of (by simp), by simp [outs], by decide⟩
example : (Libc.puts none).allowed .c17 [] putsArgs [.envStep [.output 1 (Fmt.b 'h')]] viewAB viewAB
    (.extRet (some (.mk 32 0)) [.output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]) :=
  ⟨104, rfl, bs "hi", viewAB_hi, outOps_of (by simp), Or.inl ⟨by decide, by decide⟩⟩

-- A wrong byte in an `envStep` is refused, even if the call never returns.
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs [] viewAB viewAB (.envStep [.output 1 (Fmt.b 'x')]) := by
  rintro ⟨_, h, s, hs, -, -, hpre⟩
  simp only [putsArgs, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at h
  subst h
  rw [viewAB_unique hs] at hpre
  revert hpre; decide

-- `EOF` after a prefix is accepted; a non-negative result after a prefix is not.
example : (Libc.puts none).allowed .c17 [] putsArgs [] viewAB viewAB
    (.extRet (some (.mk 32 eof)) [.output 1 (Fmt.b 'h')]) :=
  ⟨104, rfl, bs "hi", viewAB_hi, outOps_of (by simp), Or.inr ⟨by decide, rfl⟩⟩
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs [] viewAB viewAB
    (.extRet (some (.mk 32 1)) [.output 1 (Fmt.b 'h')]) := by
  rintro ⟨_, h, s, hs, -, hr⟩
  simp only [putsArgs, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at h
  subst h
  rw [viewAB_unique hs] at hr
  revert hr; decide

/-! ### `printf` -/

/-- `"%ld\n"` and its terminator at 0. -/
def viewFmt : SharedView := viewOf (fun _ => True) fun x =>
  if x = 0 then some (Fmt.b '%') else if x = 1 then some (Fmt.b 'l') else if x = 2 then some (Fmt.b 'd')
  else if x = 3 then some (Fmt.b '\n') else if x = 4 then some 0 else none

theorem viewFmt_at : BytesAt viewFmt 0 (bs "%ld\n") := bytesAt_viewOf (by decide)

theorem viewFmt_unique {s : List (BitVec 8)} (h : BytesAt viewFmt 0 s) : s = bs "%ld\n" :=
  TrackerTheorems.Stdio.bytesAt_unique_of viewOf_uniq h viewFmt_at

-- `printf("%ld\n", 42L)`: `42\n`, returning 3.
example : (Libc.printf none).allowed .c17 [] [.mk 64 0, .mk 64 42] [] viewFmt viewFmt
    (.extRet (some (.mk 32 3)) [.output 1 (Fmt.b '4'), .output 1 (Fmt.b '2'), .output 1 (Fmt.b '\n')]) :=
  ⟨0, [.mk 64 42], rfl, bs "%ld\n", [.conv none .ld, .lit (Fmt.b '\n')], [.int (.mk 64 42)], bs "42\n",
    viewFmt_at, by decide, ⟨rfl, rfl⟩, by decide, outOps_of (by simp), Or.inl ⟨by decide, by decide⟩⟩

-- `printf("%ld\n", (int)7)`: a width that does not fit its conversion admits no response.
example (ev : Event) : ¬ (Libc.printf none).allowed .c17 [] [.mk 64 0, .mk 32 7] [] viewFmt viewFmt ev := by
  rintro ⟨_, vs, h, f, ps, as, text, hf, hp, ha, hr, -⟩
  simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [viewFmt_unique hf] at hp
  have hps : ps = [.conv none .ld, .lit (Fmt.b '\n')] := by
    have := hp.symm.trans (by decide : parse (bs "%ld\n") = some [.conv none .ld, .lit (Fmt.b '\n')])
    exact Option.some.inj this
  subst hps
  match as, ha with
  | [a], ⟨h1, rfl⟩ =>
    simp only [ArgAt] at h1
    subst h1
    have : render [.conv none .ld, .lit (Fmt.b '\n')] [.int (.mk 32 7)] = none := by decide
    rw [this] at hr
    cases hr

/-! ### `stdout` -/

-- `Libc.putchar` refuses a read of `stdout`'s bytes; `putcharS` admits it.
example : ¬ Libc.putchar.allowed .c17 [] [.mk 32 65] [] viewAB viewAB
    (.extRet (some (.mk 32 65)) [.read 200 0, .output 1 65]) := by
  rintro ⟨c, h, r, ops, he, hc⟩
  simp at h he; obtain ⟨rfl, rfl⟩ := he
  subst h
  rcases hc with ⟨-, h⟩ | ⟨-, h | h⟩ <;> simp at h
example : (Libc.putcharS 200).allowed .c17 [] [.mk 32 65] [] viewAB viewAB
    (.extRet (some (.mk 32 65)) [.read 200 0, .output 1 65]) :=
  ⟨65, rfl, 65, _, rfl, fun op hop => by simp at hop; rcases hop with rfl | rfl <;> simp [StdoutRange],
    Or.inl ⟨by decide, by decide⟩⟩

/-- `stdout`'s value 0x1000 at 200 (little-endian), a byte of other storage at 208, `"hi"` at 104. -/
def viewOut : SharedView := viewOf (fun B => B = blkB) fun x =>
  if x = 201 then some 0x10 else if 200 ≤ x ∧ x < 208 then some 0 else if x = 208 then some 9 else bytesAB x

-- `fputs` to `stdout`'s value passes `pre`'s stream check; with another stream it fails `pre`.
example : (Libc.fputs 200).pre .c17 [] [.ptr { addr := some 104, blocks := [blkB] }, .ptr { addr := some 0x1000, blocks := [] }]
    viewOut :=
  ⟨_, _, rfl, ⟨bs "hi", 104, blkB, rfl, by simp, rfl, by decide, by decide, bytesAt_viewOf (by decide)⟩, 0x1000, 0x1000,
    rfl, fun i hi => by
      simp only [viewOut, viewOf]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide, rfl⟩
example : ¬ (Libc.fputs 200).pre .c17 [] [.ptr { addr := some 104, blocks := [blkB] }, .ptr { addr := some 0x2000, blocks := [] }]
    viewOut := by
  rintro ⟨p, q, h, -, a, x, hq, hx, ha⟩
  simp only [List.cons.injEq, ArgView.ptr.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Option.some.injEq] at hq
  subst hq
  have hx' : x = 0x2000 := by
    apply BitVec.eq_of_toNat_eq
    rw [← ha]; rfl
  subst hx'
  have := hx 1 (by decide)
  simp only [viewOut, viewOf] at this
  revert this; decide

-- `hostedTopS` refuses a startup that writes a byte of `stdout`, and accepts one that writes elsewhere.
example : ¬ hostedTopS 5 200 [] viewAB viewAB (.callIn 5 [] [.write 203 0] 0 0) :=
  fun h => h.2 203 0 (by simp) ⟨by decide, by decide⟩
example : hostedTopS 5 200 [] viewAB viewAB (.callIn 5 [] [.write 300 0] 0 0) :=
  ⟨⟨rfl, rfl, rfl, fun op hop a v => by simp at hop; subst hop; simp⟩,
    fun a v h => by simp at h; obtain ⟨rfl, -⟩ := h; simp [StdoutRange]⟩

/-! ### More `StrAt` fixtures (#1260): interior and lower-bound addresses, no candidate, the next block -/

/-- The string of a view of `f` at `a` is unique. -/
theorem uniqOf {bl : ShBlock → Prop} {f : Nat → Option (BitVec 8)} {a : Nat} {s t : List (BitVec 8)}
    (hs : BytesAt (viewOf bl f) a s) (ht : BytesAt (viewOf bl f) a t) : s = t :=
  TrackerTheorems.Stdio.bytesAt_unique_of viewOf_uniq hs ht

-- An interior pointer, at 105 in `b`, designates `"i"`.
example : StrAt viewAB { addr := some 105, blocks := [blkB] } [Fmt.b 'i'] :=
  ⟨105, blkB, rfl, by simp, Or.inr rfl, by decide, by decide, bytesAt_viewOf (by decide)⟩

-- A terminator at the block's last byte (107): the empty string there.
example : StrAt viewAB { addr := some 107, blocks := [blkB] } [] :=
  ⟨107, blkB, rfl, by simp, Or.inr rfl, by decide, by decide, bytesAt_viewOf (by decide)⟩

-- A pointer below its candidate's base, at 103 with candidate `b`: the bytes there are readable by
-- address (`1, h, i, 0`), but the pointer designates no string through `b`.
example : BytesAt viewAB 103 [1, Fmt.b 'h', Fmt.b 'i'] := bytesAt_viewOf (by decide)
example (s : List (BitVec 8)) : ¬ StrAt viewAB { addr := some 103, blocks := [blkB] } s := by
  rintro ⟨x, B, hx, hB, -, hlo, -, -⟩
  simp at hx hB
  subst hx hB
  simp [blkB] at hlo

-- A candidate that fits the bytes but is no block of the view, and a candidate with no address,
-- designate nothing.
example (s : List (BitVec 8)) :
    ¬ StrAt viewAB { addr := some 104, blocks := [{ blkB with kind := .object false .unit }] } s := by
  rintro ⟨x, B, -, hB, hV, -⟩
  simp at hB; subst hB
  rcases hV with h | h <;> simp [blkA, blkB] at h
example (s : List (BitVec 8)) : ¬ StrAt viewAB { addr := none, blocks := [blkB] } s := by
  rintro ⟨x, B, hx, -⟩
  cases hx
-- A pointer with no candidate block designates nothing, though its address holds `"hi"`.
example (s : List (BitVec 8)) : ¬ StrAt viewAB { addr := some 104, blocks := [] } s := by
  rintro ⟨x, B, -, hB, -⟩
  simp at hB

/-- Block `c` at 300, 2 bytes (`a b`), and block `d` right after it, at 302 (`0 0`); block `e` at
310, 3 bytes (`a b 0`). -/
def blkC : ShBlock := { base := 300, size := 2, kind := .object true .unit }
def blkD : ShBlock := { base := 302, size := 2, kind := .object true .unit }
def blkE : ShBlock := { base := 310, size := 3, kind := .object true .unit }

def viewCDE : SharedView := viewOf (fun B => B = blkC ∨ B = blkD ∨ B = blkE) fun x =>
  if x = 300 ∨ x = 310 then some (Fmt.b 'a') else if x = 301 ∨ x = 311 then some (Fmt.b 'b')
  else if (302 ≤ x ∧ x < 304) ∨ x = 312 then some 0 else none

-- `"ab"` with its terminator at `e`'s last byte is designated.
example : StrAt viewCDE { addr := some 310, blocks := [blkE] } (bs "ab") :=
  ⟨310, blkE, rfl, by simp, Or.inr (Or.inr rfl), by decide, by decide, bytesAt_viewOf (by decide)⟩

-- At 300 the bytes read by address are `"ab"`, but its terminator is only in the next block `d`:
-- no string through `c`.
example : BytesAt viewCDE 300 (bs "ab") := bytesAt_viewOf (by decide)
example (s : List (BitVec 8)) : ¬ StrAt viewCDE { addr := some 300, blocks := [blkC] } s := by
  rintro ⟨x, B, hx, hB, -, -, hend, hs⟩
  simp at hx hB
  subst hx hB
  rw [uniqOf hs (bytesAt_viewOf (by decide) : BytesAt viewCDE 300 (bs "ab"))] at hend
  revert hend; decide

/-! ### `printf.pre` and `puts.pre` (#1260) -/

/-- The format block at 0, of `n` bytes and a terminator; `"hi"` at 10 (block `s`, 3 bytes); and
`h i` at 20 (block `u`, 2 bytes) with a 0 at 22, outside it: an unterminated string; and block `t`
(8 and 9, no bytes) ending where `s` starts. The byte just past the format's terminator, the one at
13 just past `s`'s, and those of 200 to 208 read as 1, so a read refused there is refused by its
address, not for having no byte. The fixtures' formats are shorter than 10 bytes, so the format's bytes do not reach `s`'s. -/
def blkF (n : Nat) : ShBlock := { base := 0, size := n + 1, kind := .object true .unit }
def blkS : ShBlock := { base := 10, size := 3, kind := .object true .unit }
def blkU : ShBlock := { base := 20, size := 2, kind := .object true .unit }
/-- Block `t` at 8, 2 bytes, ending where `s` starts. -/
def blkT8 : ShBlock := { base := 8, size := 2, kind := .object true .unit }

def bytesP (fmt : List (BitVec 8)) (x : Nat) : Option (BitVec 8) :=
  if x < fmt.length then fmt[x]? else if x = fmt.length then some 0
  else if x = fmt.length + 1 ∨ x = 13 ∨ (200 ≤ x ∧ x ≤ 208) then some 1
  else if x = 10 ∨ x = 20 then some (Fmt.b 'h') else if x = 11 ∨ x = 21 then some (Fmt.b 'i')
  else if x = 12 ∨ x = 22 then some 0 else none

/-- The view of `bytesP fmt`, with the blocks `F`, `s` and `u`. -/
def viewP (fmt : List (BitVec 8)) : SharedView :=
  viewOf (fun B => B = blkF fmt.length ∨ B = blkS ∨ B = blkU ∨ B = blkT8) (bytesP fmt)

def pF (fmt : List (BitVec 8)) : PtrView := { addr := some 0, blocks := [blkF fmt.length] }
def pS : PtrView := { addr := some 10, blocks := [blkS] }
def pU : PtrView := { addr := some 20, blocks := [blkU] }
/-- A null pointer: address 0, no block. -/
def pNull : PtrView := { addr := some 0, blocks := [] }

theorem strAt_pS (fmt : List (BitVec 8)) (h : BytesAt (viewP fmt) 10 (bs "hi")) : StrAt (viewP fmt) pS (bs "hi") :=
  ⟨10, blkS, rfl, by simp [pS], Or.inr (Or.inl rfl), by decide, by decide, h⟩

/-- `u`'s bytes have no terminator in `u`: no string through it. -/
theorem not_strAt_pU (fmt : List (BitVec 8)) (hu : BytesAt (viewP fmt) 20 (bs "hi")) (s : List (BitVec 8)) :
    ¬ StrAt (viewP fmt) pU s := by
  rintro ⟨x, B, hx, hB, -, -, hend, hs⟩
  simp [pU] at hx hB
  subst hx hB
  rw [uniqOf hs hu] at hend
  revert hend; decide

theorem not_strAt_null (V : SharedView) (s : List (BitVec 8)) : ¬ StrAt V pNull s := by
  rintro ⟨x, B, -, hB, -⟩
  simp [pNull] at hB

/-- The format `pre` finds at `pF fmt` is `fmt`. -/
theorem fmt_of {fmt f : List (BitVec 8)} (hfmt : BytesAt (viewP fmt) 0 fmt)
    (h : StrAt (viewP fmt) (pF fmt) f) : f = fmt := by
  obtain ⟨a, ha, hb⟩ := strAt_bytesAt h
  simp [pF] at ha
  subst ha
  exact uniqOf hb hfmt

/-- `printf.pre` for the format `fmt` and the arguments `rest`, by the format's pieces. -/
theorem printf_pre_iff {fmt : List (BitVec 8)} (hfmt : BytesAt (viewP fmt) 0 fmt) (hlen : StrAt (viewP fmt) (pF fmt) fmt)
    (so : Option Nat) (rest : List ArgView) :
    (Libc.printf so).pre .c17 [] (.ptr (pF fmt) :: rest) (viewP fmt) ↔
      ∃ ps, Fmt.parse fmt = some ps ∧ Fmt.PreArgs (viewP fmt) (Fmt.convs ps) rest := by
  constructor
  · rintro ⟨p, vs, h, f, ps, hf, hp, ha⟩
    simp only [List.cons.injEq, ArgView.ptr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fmt_of hfmt hf] at hp
    exact ⟨ps, hp, ha⟩
  · rintro ⟨ps, hp, ha⟩
    exact ⟨_, _, rfl, fmt, ps, hlen, hp, ha⟩

theorem strAt_pF {fmt : List (BitVec 8)} (hfmt : BytesAt (viewP fmt) 0 fmt) : StrAt (viewP fmt) (pF fmt) fmt :=
  ⟨0, blkF fmt.length, rfl, by simp [pF], Or.inl rfl, Nat.le_refl _, by simp [blkF], hfmt⟩

theorem fmtS : BytesAt (viewP (bs "%s\n")) 0 (bs "%s\n") := bytesAt_viewOf (by decide)
theorem fmtX : BytesAt (viewP (bs "%x")) 0 (bs "%x") := bytesAt_viewOf (by decide)
theorem fmtD : BytesAt (viewP (bs "%d")) 0 (bs "%d") := bytesAt_viewOf (by decide)

-- A valid `%s`: the format, and `"hi"` at 10.
example : (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%s\n")), .ptr pS] (viewP (bs "%s\n")) :=
  (printf_pre_iff fmtS (strAt_pF fmtS) none _).2
    ⟨[.conv none .s, .lit (Fmt.b '\n')], by decide, ⟨⟨bs "hi", strAt_pS _ (bytesAt_viewOf (by decide))⟩, trivial⟩⟩
-- An unsupported format (`%x`) fails `pre`.
example : ¬ (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%x")), .int 1] (viewP (bs "%x")) := by
  rw [printf_pre_iff fmtX (strAt_pF fmtX)]
  rintro ⟨ps, hp, -⟩
  rw [show parse (bs "%x") = none by decide] at hp
  cases hp
-- A missing conversion operand fails it.
example : ¬ (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%s\n"))] (viewP (bs "%s\n")) := by
  rw [printf_pre_iff fmtS (strAt_pF fmtS)]
  rintro ⟨ps, hp, ha⟩
  rw [show ps = [.conv none .s, .lit (Fmt.b '\n')] from Option.some.inj (hp.symm.trans (by decide))] at ha
  exact ha
-- The wrong operand kind: an integer for `%s`, a pointer for `%d`.
example : ¬ (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%s\n")), .int 5] (viewP (bs "%s\n")) := by
  rw [printf_pre_iff fmtS (strAt_pF fmtS)]
  rintro ⟨ps, hp, ha⟩
  rw [show ps = [.conv none .s, .lit (Fmt.b '\n')] from Option.some.inj (hp.symm.trans (by decide))] at ha
  exact ha.1
example : ¬ (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%d")), .ptr pS] (viewP (bs "%d")) := by
  rw [printf_pre_iff fmtD (strAt_pF fmtD)]
  rintro ⟨ps, hp, ha⟩
  rw [show ps = [.conv none .d] from Option.some.inj (hp.symm.trans (by decide))] at ha
  exact ha.1
-- A null or unterminated `%s` pointer fails it.
example : ¬ (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%s\n")), .ptr pNull] (viewP (bs "%s\n")) := by
  rw [printf_pre_iff fmtS (strAt_pF fmtS)]
  rintro ⟨ps, hp, ha⟩
  rw [show ps = [.conv none .s, .lit (Fmt.b '\n')] from Option.some.inj (hp.symm.trans (by decide))] at ha
  obtain ⟨⟨s, hs⟩, -⟩ := ha
  exact not_strAt_null _ s hs
example : ¬ (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%s\n")), .ptr pU] (viewP (bs "%s\n")) := by
  rw [printf_pre_iff fmtS (strAt_pF fmtS)]
  rintro ⟨ps, hp, ha⟩
  rw [show ps = [.conv none .s, .lit (Fmt.b '\n')] from Option.some.inj (hp.symm.trans (by decide))] at ha
  obtain ⟨⟨s, hs⟩, -⟩ := ha
  exact not_strAt_pU _ (bytesAt_viewOf (by decide)) s hs
-- A `%s` pointer one past the end of its only candidate (`t`, a block of the view ending at `s`'s
-- start) fails it, though `"hi"` is at its address (C17 6.5.6p8).
example : ¬ (Libc.printf none).pre .c17 [] [.ptr (pF (bs "%s\n")), .ptr { addr := some 10, blocks := [blkT8] }]
    (viewP (bs "%s\n")) := by
  rw [printf_pre_iff fmtS (strAt_pF fmtS)]
  rintro ⟨ps, hp, ha⟩
  rw [show ps = [.conv none .s, .lit (Fmt.b '\n')] from Option.some.inj (hp.symm.trans (by decide))] at ha
  obtain ⟨⟨s, x, B, hx, hB, -, -, hend, -⟩, -⟩ := ha
  simp at hx hB
  subst hx hB
  simp [blkT8] at hend
  omega
-- A null or unterminated format pointer fails it.
example (rest : List ArgView) : ¬ (Libc.printf none).pre .c17 [] (.ptr pNull :: rest) (viewP (bs "%s\n")) := by
  rintro ⟨p, vs, h, f, ps, hf, -⟩
  simp only [List.cons.injEq, ArgView.ptr.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact not_strAt_null _ f hf
example (rest : List ArgView) : ¬ (Libc.printf none).pre .c17 [] (.ptr pU :: rest) (viewP (bs "%s\n")) := by
  rintro ⟨p, vs, h, f, ps, hf, -⟩
  simp only [List.cons.injEq, ArgView.ptr.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact not_strAt_pU _ (bytesAt_viewOf (by decide)) f hf

-- `puts.pre`: a valid empty string (the terminator at 12, `s`'s last byte) is accepted; a null
-- pointer is refused.
example : (Libc.puts none).pre .c17 [] [.ptr { addr := some 12, blocks := [blkS] }] (viewP (bs "%s\n")) :=
  ⟨_, rfl, [], 12, blkS, rfl, by simp, Or.inr (Or.inl rfl), by decide, by decide, bytesAt_viewOf (by decide)⟩
example : ¬ (Libc.puts none).pre .c17 [] [.ptr pNull] (viewP (bs "%s\n")) := by
  rintro ⟨p, h, s, hs⟩
  simp only [List.cons.injEq, ArgView.ptr.injEq, and_true] at h
  subst h
  exact not_strAt_null _ s hs

/-! ### History-sensitive responses (#1260): `puts("hi")`, text `"hi\n"` -/

/-- `puts`'s refusals in `viewAB`, by the text `"hi\n"`: `allowed` is `OutResp` of it. -/
theorem puts_allowed_iff (hist : List Event) (ev : Event) :
    (Libc.puts none).allowed .c17 [] putsArgs hist viewAB viewAB ev ↔
      OutResp (fun x => StrRange 104 (bs "hi") x ∨ StdoutReads none x) (fun r => r.msb = false) (fun r => r = eof)
        (bs "hi" ++ [Fmt.b '\n']) hist ev := by
  constructor
  · rintro ⟨_, h, s, hs, hr⟩
    simp only [putsArgs, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at h
    subst h
    rw [viewAB_unique hs] at hr
    exact hr
  · intro hr
    exact ⟨104, rfl, bs "hi", viewAB_hi, hr⟩

-- After a partial `h`: a second step writing `i` is accepted, one writing `h` again is refused.
example : (Libc.puts none).allowed .c17 [] putsArgs [.envStep [.output 1 (Fmt.b 'h')]] viewAB viewAB
    (.envStep [.output 1 (Fmt.b 'i')]) :=
  (puts_allowed_iff _ _).2 ⟨outOps_of (by simp), by simp [outs], by decide⟩
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs [.envStep [.output 1 (Fmt.b 'h')]] viewAB viewAB
    (.envStep [.output 1 (Fmt.b 'h')]) := by
  rw [puts_allowed_iff]
  rintro ⟨-, -, h⟩
  revert h; decide
-- After a partial `h`: `EOF` with the combined output a prefix (`hi`) is accepted, and with
-- `hh`, not a prefix, refused.
example : (Libc.puts none).allowed .c17 [] putsArgs [.envStep [.output 1 (Fmt.b 'h')]] viewAB viewAB
    (.extRet (some (.mk 32 eof)) [.output 1 (Fmt.b 'i')]) :=
  (puts_allowed_iff _ _).2 ⟨outOps_of (by simp), Or.inr ⟨by decide, rfl⟩⟩
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs [.envStep [.output 1 (Fmt.b 'h')]] viewAB viewAB
    (.extRet (some (.mk 32 eof)) [.output 1 (Fmt.b 'h')]) := by
  rw [puts_allowed_iff]
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> revert h <;> decide

/-- Two earlier partial responses, `h` and then `i`. -/
def hist2 : List Event := [.envStep [.output 1 (Fmt.b 'h')], .envStep [.output 1 (Fmt.b 'i')]]

-- After both, the newline completes the text, as a step or as the return.
example : (Libc.puts none).allowed .c17 [] putsArgs hist2 viewAB viewAB (.envStep [.output 1 (Fmt.b '\n')]) :=
  (puts_allowed_iff _ _).2 ⟨outOps_of (by simp), by simp [outs], by decide⟩
example : (Libc.puts none).allowed .c17 [] putsArgs hist2 viewAB viewAB
    (.extRet (some (.mk 32 3)) [.output 1 (Fmt.b '\n')]) :=
  (puts_allowed_iff _ _).2 ⟨outOps_of (by simp), Or.inl ⟨by decide, by decide⟩⟩
-- A continuation `i\n`, which would fit if the second response were dropped, is refused as a
-- return and as a step; so is `hi\n`, which would fit if both were.
example (r : BitVec 32) : ¬ (Libc.puts none).allowed .c17 [] putsArgs hist2 viewAB viewAB
    (.extRet (some (.mk 32 r)) [.output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]) := by
  rw [puts_allowed_iff]
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> revert h <;> decide
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs hist2 viewAB viewAB
    (.envStep [.output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]) := by
  rw [puts_allowed_iff]
  rintro ⟨-, -, h⟩
  revert h; decide
example (r : BitVec 32) : ¬ (Libc.puts none).allowed .c17 [] putsArgs hist2 viewAB viewAB
    (.extRet (some (.mk 32 r)) [.output 1 (Fmt.b 'h'), .output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]) := by
  rw [puts_allowed_iff]
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> revert h <;> decide
example : ¬ (Libc.puts none).allowed .c17 [] putsArgs hist2 viewAB viewAB
    (.envStep [.output 1 (Fmt.b 'h'), .output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]) := by
  rw [puts_allowed_iff]
  rintro ⟨-, -, h⟩
  revert h; decide

/-! ### `printf.allowed` with `%s` (#1260): the format at 0, the string at 10 -/

/-- `printf("%s\n", "hi")`'s ABI arguments: the format at 0, the string at 10. -/
def argsS : List AbiVal := [.mk 64 0, .mk 64 10]

theorem viewPS_hi : BytesAt (viewP (bs "%s\n")) 10 (bs "hi") := bytesAt_viewOf (by decide)

/-- The reads a `printf("%s\n", "hi")` response admits: the format with its terminator (0 to 3),
the string with its (10 to 12), and `stdout`'s bytes when `so` is given. -/
theorem printfS_reads {so : Option Nat} {hist : List Event} {r : BitVec 32} {ops : List EnvOp}
    (h : (Libc.printf so).allowed .c17 [] argsS hist (viewP (bs "%s\n")) (viewP (bs "%s\n"))
      (.extRet (some (.mk 32 r)) ops)) :
    ∀ a v, .read a v ∈ ops → a ≤ 3 ∨ (10 ≤ a ∧ a ≤ 12) ∨ StdoutReads so a := by
  obtain ⟨fp, vs, hargs, f, ps, as, text, hf, hp, -, -, hresp⟩ := h
  simp only [argsS, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  have hf' : f = bs "%s\n" := uniqOf hf fmtS
  subst hf'
  have hps : ps = [.conv none .s, .lit (Fmt.b '\n')] := Option.some.inj (hp.symm.trans (by decide))
  subst hps
  intro a v hop
  rcases hresp.1 _ hop with ⟨_, h⟩ | ⟨a', v', h, hR⟩
  · cases h
  · simp only [EnvOp.read.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hR with ⟨-, hR⟩ | ⟨cv, hcv, hR⟩ | hR
    · left; simpa [bs] using hR
    · simp [convs] at hcv
      subst hcv
      obtain ⟨p, s, hpv, hs, hr⟩ := hR
      simp only [AbiVal.mk.injEq, heq_eq_eq, true_and] at hpv
      subst hpv
      have := uniqOf hs viewPS_hi
      subst this
      right; left
      simpa [StrRange, bs] using hr
    · exact Or.inr (Or.inr hR)

/-- `printf("%s\n", "hi")`: `hi\n` with reads of both strings at both terminators, and, with
`stdout` at 200, of its first and last bytes. -/
def opsS (so : List EnvOp) : List EnvOp :=
  [.read 0 (Fmt.b '%'), .read 3 0, .read 10 (Fmt.b 'h'), .read 12 0] ++ so ++
    [.output 1 (Fmt.b 'h'), .output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]

theorem printfS_ok (so : Option Nat) (rs : List EnvOp) (hrs : ∀ op ∈ rs, ∃ a v, op = .read a v ∧ StdoutReads so a) :
    (Libc.printf so).allowed .c17 [] argsS [] (viewP (bs "%s\n")) (viewP (bs "%s\n"))
      (.extRet (some (.mk 32 3)) (opsS rs)) := by
  refine ⟨0, [.mk 64 10], rfl, bs "%s\n", [.conv none .s, .lit (Fmt.b '\n')], [.str (bs "hi")], bs "hi\n",
    fmtS, by decide, ⟨⟨10, bs "hi", rfl, viewPS_hi, rfl⟩, rfl⟩, by decide, ?_, Or.inl ⟨?_, by decide⟩⟩
  rotate_left
  · have hout : outs rs = [] := by
      unfold outs; rw [List.filterMap_eq_nil_iff]
      intro op hop; obtain ⟨a, v, rfl, -⟩ := hrs op hop; rfl
    unfold outs at hout
    simp only [histOuts, List.flatMap_nil, List.nil_append, opsS, outs, List.filterMap_append, hout]
    decide
  intro op hop
  simp only [opsS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
  have hstr : ∀ x, 10 ≤ x → x ≤ 12 → ∃ cv ∈ (convs [.conv none .s, .lit (Fmt.b '\n')]).zip [AbiVal.mk 64 10],
      ArgRange (viewP (bs "%s\n")) cv.1 cv.2 x :=
    fun x h1 h2 => ⟨(.s, .mk 64 10), by simp [convs], 10, bs "hi", rfl, viewPS_hi, h1, by simpa [bs] using h2⟩
  rcases hop with ((rfl | rfl | rfl | rfl) | hop) | (rfl | rfl | rfl)
  · exact Or.inr ⟨0, _, rfl, Or.inl ⟨by decide, by decide⟩⟩
  · exact Or.inr ⟨3, _, rfl, Or.inl ⟨by decide, by decide⟩⟩
  · exact Or.inr ⟨10, _, rfl, Or.inr (Or.inl (hstr 10 (by decide) (by decide)))⟩
  · exact Or.inr ⟨12, _, rfl, Or.inr (Or.inl (hstr 12 (by decide) (by decide)))⟩
  · obtain ⟨a, v, rfl, ha⟩ := hrs op hop
    exact Or.inr ⟨a, v, rfl, Or.inr (Or.inr ha)⟩
  all_goals exact Or.inl ⟨_, rfl⟩

-- Reads at both terminators are accepted, with or without `stdout`.
example : (Libc.printf none).allowed .c17 [] argsS [] (viewP (bs "%s\n")) (viewP (bs "%s\n"))
    (.extRet (some (.mk 32 3)) (opsS [])) := printfS_ok none [] (by simp)
-- With `stdout` at 200, reads of its first and last bytes are accepted too.
example : (Libc.printf (some 200)).allowed .c17 [] argsS [] (viewP (bs "%s\n")) (viewP (bs "%s\n"))
    (.extRet (some (.mk 32 3)) (opsS [.read 200 0, .read 207 0])) :=
  printfS_ok (some 200) _ (by
    intro op hop; simp at hop
    rcases hop with rfl | rfl
    · exact ⟨200, 0, rfl, 200, rfl, by decide, by decide⟩
    · exact ⟨207, 0, rfl, 200, rfl, by decide, by decide⟩)
-- A read just past either terminator (4, 13) is refused, and one of `stdout`'s bytes without `stdout`,
-- or past its eighth byte with it.
example (x : Nat) (hx : x = 4 ∨ x = 13) : ¬ (Libc.printf (some 200)).allowed .c17 [] argsS [] (viewP (bs "%s\n"))
    (viewP (bs "%s\n")) (.extRet (some (.mk 32 3)) (opsS [.read x 0])) := fun h => by
  rcases printfS_reads h x 0 (by simp [opsS]) with h | h | ⟨s, hs, h⟩
  · omega
  · omega
  · simp at hs; subst hs; simp [StdoutRange] at h; omega
example : ¬ (Libc.printf none).allowed .c17 [] argsS [] (viewP (bs "%s\n"))
    (viewP (bs "%s\n")) (.extRet (some (.mk 32 3)) (opsS [.read 200 0])) := fun h => by
  rcases printfS_reads h 200 0 (by simp [opsS]) with h | h | ⟨s, hs, -⟩
  · omega
  · omega
  · cases hs
example : ¬ (Libc.printf (some 200)).allowed .c17 [] argsS [] (viewP (bs "%s\n"))
    (viewP (bs "%s\n")) (.extRet (some (.mk 32 3)) (opsS [.read 208 0])) := fun h => by
  rcases printfS_reads h 208 0 (by simp [opsS]) with h | h | ⟨s, hs, h⟩
  · omega
  · omega
  · simp at hs; subst hs; simp [StdoutRange] at h

/-! ### `fputs.allowed` (#1260): `stdout` at 200 holding `0x1000`, `"hi"` at 104 -/

theorem viewOut_word : WordAt viewOut 200 0x1000 := fun i hi => by
  simp only [viewOut, viewOf]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

theorem viewOut_hi : BytesAt viewOut 104 (bs "hi") := bytesAt_viewOf (by decide)

/-- `fputs`'s responses for `"hi"` to `stdout` are `OutResp` of `"hi"`, no newline added. -/
theorem fputs_allowed_iff (hist : List Event) (ev : Event) :
    (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] hist viewOut viewOut ev ↔
      OutResp (fun x => StrRange 104 (bs "hi") x ∨ StdoutRange 200 x) (fun r => r.msb = false) (fun r => r = eof)
        (bs "hi") hist ev := by
  constructor
  · rintro ⟨sp, fp, h, -, s, hs, hr⟩
    simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [uniqOf hs viewOut_hi] at hr
    exact hr
  · intro hr
    exact ⟨104, 0x1000, rfl, viewOut_word, bs "hi", viewOut_hi, hr⟩

-- The empty string (at 106): no output, a non-negative result.
example : (Libc.fputs 200).allowed .c17 [] [.mk 64 106, .mk 64 0x1000] [] viewOut viewOut (.extRet (some (.mk 32 0)) []) :=
  ⟨106, 0x1000, rfl, viewOut_word, [], bytesAt_viewOf (by decide), outOps_of (by simp), Or.inl ⟨rfl, by decide⟩⟩
-- `"hi"` with no newline is the whole text; `"hi\n"` is refused, whatever the result.
example : (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] [] viewOut viewOut
    (.extRet (some (.mk 32 2)) [.read 104 (Fmt.b 'h'), .output 1 (Fmt.b 'h'), .read 207 0, .output 1 (Fmt.b 'i')]) := by
  refine (fputs_allowed_iff _ _).2 ⟨?_, Or.inl ⟨by decide, by decide⟩⟩
  intro op hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨104, _, rfl, Or.inl ⟨by decide, by decide⟩⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨207, _, rfl, Or.inr ⟨by decide, by decide⟩⟩
  · exact Or.inl ⟨_, rfl⟩
example (r : BitVec 32) : ¬ (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] [] viewOut viewOut
    (.extRet (some (.mk 32 r)) [.output 1 (Fmt.b 'h'), .output 1 (Fmt.b 'i'), .output 1 (Fmt.b '\n')]) := by
  rw [fputs_allowed_iff]
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> revert h <;> decide
-- A read of `stdout`'s ninth byte (208) is refused.
example : ¬ (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] [] viewOut viewOut
    (.extRet (some (.mk 32 2)) [.read 208 0, .output 1 (Fmt.b 'h'), .output 1 (Fmt.b 'i')]) := by
  rw [fputs_allowed_iff]
  rintro ⟨hops, -⟩
  rcases hops (.read 208 0) (by simp) with ⟨_, h⟩ | ⟨a, v, h, hR⟩
  · cases h
  · simp only [EnvOp.read.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hR with ⟨-, h⟩ | ⟨-, h⟩ <;> revert h <;> decide
-- An error after partial output: one step, or two, then `EOF`; and a later step that repeats a byte
-- is refused.
example : (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] [.envStep [.output 1 (Fmt.b 'h')]] viewOut viewOut
    (.extRet (some (.mk 32 eof)) []) :=
  (fputs_allowed_iff _ _).2 ⟨outOps_of (by simp), Or.inr ⟨by decide, rfl⟩⟩
example : (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] hist2 viewOut viewOut
    (.extRet (some (.mk 32 eof)) []) :=
  (fputs_allowed_iff _ _).2 ⟨outOps_of (by simp), Or.inr ⟨by decide, rfl⟩⟩
example : ¬ (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] hist2 viewOut viewOut
    (.envStep [.output 1 (Fmt.b 'i')]) := by
  rw [fputs_allowed_iff]
  rintro ⟨-, -, h⟩
  revert h; decide
-- After `h`: a step writing `i` is accepted; `EOF` with `h` written again is refused (it would
-- fit were the earlier output dropped).
example : (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] [.envStep [.output 1 (Fmt.b 'h')]] viewOut viewOut
    (.envStep [.output 1 (Fmt.b 'i')]) :=
  (fputs_allowed_iff _ _).2 ⟨outOps_of (by simp), by simp [outs], by decide⟩
example : ¬ (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 0x1000] [.envStep [.output 1 (Fmt.b 'h')]] viewOut viewOut
    (.extRet (some (.mk 32 eof)) [.output 1 (Fmt.b 'h')]) := by
  rw [fputs_allowed_iff]
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> revert h <;> decide

/-- A stream value other than `stdout`'s fails `WordAt` at a byte where it differs. -/
theorem not_word (x : BitVec 64) (i : Nat) (hi : i < 8) (h : viewOut.byte (200 + i) (x.extractLsb' (8 * i) 8) → False) :
    ¬ WordAt viewOut 200 x := fun hw => h (hw i hi)

-- A wrong stream, in byte 1 (`0x2000`) or only in byte 5 (`0x1000 + 2^40`), admits no response.
example (ev : Event) (x : BitVec 64) (hx : x = 0x2000 ∨ x = 0x10000001000) :
    ¬ (Libc.fputs 200).allowed .c17 [] [.mk 64 104, .mk 64 x] [] viewOut viewOut ev := by
  rintro ⟨sp, fp, h, hw, -⟩
  simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases hx with rfl | rfl
  · exact not_word _ 1 (by decide) (by simp only [viewOut, viewOf]; decide) hw
  · exact not_word _ 5 (by decide) (by simp only [viewOut, viewOf]; decide) hw
-- And `pre` refuses the stream that differs only in byte 5.
example : ¬ (Libc.fputs 200).pre .c17 [] [.ptr { addr := some 104, blocks := [blkB] },
    .ptr { addr := some 0x10000001000, blocks := [] }] viewOut := by
  rintro ⟨p, q, h, -, a, x, hq, hx, ha⟩
  simp only [List.cons.injEq, ArgView.ptr.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Option.some.injEq] at hq
  subst hq
  have hx' : x = 0x10000001000 := by
    apply BitVec.eq_of_toNat_eq
    rw [← ha]; rfl
  subst hx'
  exact not_word _ 5 (by decide) (by simp only [viewOut, viewOf]; decide) hx

/-! ### `stdout`'s interval and `hostedTopS`'s exit (#1260) -/

-- A startup write at `so - 1` or `so + 8` is accepted; at `so` or `so + 7`, refused.
example (x : Nat) (hx : x = 199 ∨ x = 208) : hostedTopS 5 200 [] viewAB viewAB (.callIn 5 [] [.write x 0] 0 0) :=
  ⟨⟨rfl, rfl, rfl, fun op hop a v => by simp at hop; subst hop; simp⟩,
    fun a v h => by simp at h; obtain ⟨rfl, -⟩ := h; simp [StdoutRange]; omega⟩
example (x : Nat) (hx : x = 200 ∨ x = 207) : ¬ hostedTopS 5 200 [] viewAB viewAB (.callIn 5 [] [.write x 0] 0 0) :=
  fun h => h.2 x 0 (by simp) ⟨by omega, by omega⟩

/-- A history whose last event is `main`'s return of 0. -/
def retLog : List Event := [.callIn 5 [] [] 0 0, .retOut (some (.mk 32 0)) fun _ => none]

-- At the exit after `main` returned: a write at `so + 8` (or `so - 1`) is accepted, at `so + 7` (or `so`) refused.
example (x : Nat) (hx : x = 199 ∨ x = 208) : hostedTopS 5 200 retLog viewAB viewAB (.exit 0 [.write x 0]) :=
  ⟨⟨⟨[.callIn 5 [] [] 0 0], _, rfl⟩, fun op hop a v => by simp at hop; subst hop; simp⟩,
    fun a v h => by simp at h; obtain ⟨rfl, -⟩ := h; simp [StdoutRange]; omega⟩
example (x : Nat) (hx : x = 200 ∨ x = 207) : ¬ hostedTopS 5 200 retLog viewAB viewAB (.exit 0 [.write x 0]) :=
  fun h => h.2 x 0 (by simp) ⟨by omega, by omega⟩
-- The exit's other conditions still hold: with no return before it, it is refused.
example : ¬ hostedTopS 5 200 [] viewAB viewAB (.exit 0 [.write 208 0]) := by
  rintro ⟨⟨⟨pre, sn, h⟩, -⟩, -⟩
  simpa using congrArg List.length h

/-! ### A read-only response through `EnvViolation` (#1260) -/

/-- `"hi"` and its terminator at 104, shared with the environment: block 0 of `memHi`. -/
def blkHi : Block where
  size := 3
  align := 1
  contents i := if i = 0 then .int (Fmt.b 'h') else if i = 1 then .int (Fmt.b 'i') else .int 0
  alive := true
  addr := some 104
  exposed := true
  born := 0
  died := none
  shared := true
  kind := .object true
  owner := .unit
  ty := .unknown

def memHi0 : Mem where
  blocks b := if b = 0 then some blkHi else none
  next := 1
  clock := 0
  ambRep := id
  vaSlots _ _ := none
  vaLive _ _ := false
  retMasks := []
  handoffViews := []

/-- `memHi0` with the view of the call's handoff recorded: its own shared view, as `pushView`
records it when the call to `puts` hands control over. -/
def memHi : Mem := { memHi0 with handoffViews := [memHi0.sharedView] }

/-- The handoff view holds `"hi"` and its terminator at 104. -/
theorem memHi_lastView : BytesAt memHi.lastView 104 (bs "hi") := by
  have hsh : ∀ a, 104 ≤ a → a < 107 → memHi0.SharedAt a 0 blkHi 104 := fun a h1 h2 =>
    ⟨rfl, rfl, rfl, rfl, rfl, h1, by simpa [blkHi] using h2⟩
  show BytesAt memHi0.sharedView 104 [Fmt.b 'h', Fmt.b 'i']
  exact TrackerTheorems.Stdio.BytesAt.cons (by decide) ⟨0, blkHi, 104, hsh 104 (by decide) (by decide), rfl⟩
    (TrackerTheorems.Stdio.BytesAt.cons (by decide) ⟨0, blkHi, 104, hsh 105 (by decide) (by decide), rfl⟩
      (TrackerTheorems.Stdio.BytesAt.nil ⟨0, blkHi, 104, hsh 106 (by decide) (by decide), rfl⟩))

theorem memHi_sharedAt : memHi.SharedAt 104 0 blkHi 104 :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩

/-- A read the environment may make at 104 of `memHi` sees `h`, the byte there. -/
theorem memHi_readOK (v : BitVec 8) (m' : Mem) : memHi.ReadOK 104 v m' → v = Fmt.b 'h' := by
  rintro ⟨b, blk, base, m₁, ⟨hb, -, -, -, ha, -⟩, -, hv, -⟩
  have h0 : b = 0 := by
    by_cases hne : b = 0
    · exact hne
    · simp [memHi, memHi0, hne] at hb
  subst h0
  simp [memHi, memHi0] at hb; subst hb
  simp [blkHi] at ha; subst ha
  simp [blkHi, Mem.intByte] at hv
  exact hv.symm

/-- It may read `h` there, leaving the memory as it was. -/
theorem memHi_read : memHi.ReadOK 104 (Fmt.b 'h') memHi :=
  ⟨0, blkHi, 104, memHi, memHi_sharedAt, .other (fun p i h => by simp [blkHi] at h) .nil,
    Or.inl (by simp [blkHi, Mem.intByte]),
    .done fun b blk _ hb => by
      by_cases h0 : b = 0
      · subst h0; simp [memHi, memHi0] at hb; subst hb; rfl
      · simp [memHi, memHi0, h0] at hb⟩

-- Pending `puts("hi")` (the contract `Libc.puts none`): an `envStep` that reads `h` and writes
-- nothing has admissible operations and breaks the contract (rule 8), so it is the environment's
-- violation (`Beh.envBad`).
example (L : Linked) (E : EnvSpec) (hE : E.contract "puts" = Libc.puts none) (log hist : List Event)
    (rt : LeanCFrontend.Ast.QualType) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    EnvViolation L E log (.pending "puts" putsArgs hist rt e c k a :: stk) memHi (.envStep [.read 104 (Fmt.b 'h')]) := by
  refine Or.inr ⟨memHi, .read memHi_read .nil, Or.inr fun hok => ?_⟩
  simp only [ContractOK, hE, Event.erase] at hok
  obtain ⟨_, -, s, -, -, hne, -⟩ := hok
  exact hne rfl
-- With the first output too, at an empty history, the same read is allowed: the handoff view holds
-- the string, so the read-only response above is refused for having no output alone.
example (L : Linked) (E : EnvSpec) (hE : E.contract "puts" = Libc.puts none) (log : List Event)
    (rt : LeanCFrontend.Ast.QualType) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    ContractOK L E log memHi (.pending "puts" putsArgs [] rt e c k a :: stk)
      (.envStep [.read 104 (Fmt.b 'h'), .output 1 (Fmt.b 'h')]) := by
  simp only [ContractOK, hE, Event.erase, Event.eraseLog_nil]
  refine ⟨104, rfl, bs "hi", memHi_lastView, ?_, by simp [outs], by decide⟩
  intro op hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · exact Or.inr ⟨104, _, rfl, Or.inl ⟨by decide, by decide⟩⟩
  · exact Or.inl ⟨_, rfl⟩
-- The same response reading a byte that disagrees with memory (`x`) is no violation, and its
-- operations have no result (`EnvOps`), which the semantics' environment steps need.
example (L : Linked) (E : EnvSpec) (log hist : List Event)
    (rt : LeanCFrontend.Ast.QualType) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) :
    ¬ EnvViolation L E log (.pending "puts" putsArgs hist rt e c k a :: stk) memHi (.envStep [.read 104 (Fmt.b 'x')]) ∧
      ¬ ∃ m₁, memHi.EnvOps (E.area log) [.read 104 (Fmt.b 'x')] m₁ := by
  have hno : ∀ m₁, ¬ memHi.ReadOK 104 (Fmt.b 'x') m₁ := fun m₁ h => by
    have := memHi_readOK _ _ h
    revert this; decide
  have hops : ¬ ∃ m₁, memHi.EnvOps (E.area log) [.read 104 (Fmt.b 'x')] m₁ := by
    rintro ⟨m₁, h⟩
    cases h with
    | read hr _ => exact hno _ hr
  refine ⟨?_, hops⟩
  rintro (hbad | ⟨m₁, h, -⟩)
  · cases hbad with
    | readBad h => exact h 0 blkHi 104 memHi_sharedAt
    | read hr _ => exact hno _ hr
  · exact hops ⟨m₁, h⟩
-- In a world listing `puts`, the environment's contract for it is `Libc.puts none`.
example (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) :
    (TrackerTheorems.Common.envOf { libc := [.puts] } S syms A).contract "puts" = Libc.puts none := by
  simp [TrackerTheorems.Common.envOf, TrackerTheorems.Common.LibFn.ofName?, TrackerTheorems.Common.LibFn.all,
    TrackerTheorems.Common.LibFn.name, TrackerTheorems.Common.LibFn.contract?, TrackerTheorems.Common.World.so?]

/-! ### The library -/

example : Glibc.lib.check = true := by decide
example : ({ Glibc.lib with entries := [Glibc.printfEntry, Glibc.putsEntry, Glibc.fputsEntry] } : Library).check = true := by
  decide
-- The stdio functions are not entries of `Glibc.lib`, so `Libc.build` installs no contract for them.
example : Glibc.lib.entries.map (·.sym) = ["putchar", "malloc", "free"] := rfl
example : (Glibc.header.globals.toList.find? (·.name == "stdout")).map (·.type.ty) = some Glibc.stdoutTy := by decide

/-! ### The world -/

section World
open TrackerTheorems.Common

def wOut : World := { libc := [.putchar, .fputs] }

example (S : C.Linked) (syms : String → Nat) :
    LibFn.putchar.contract? wOut S syms = some (Libc.putcharS (syms "stdout")) := by
  simp [LibFn.contract?, wOut]
example (S : C.Linked) (syms : String → Nat) : LibFn.putchar.contract? {} S syms = some Libc.putchar := by
  simp [LibFn.contract?]
example (S : C.Linked) (syms : String → Nat) :
    LibFn.printf.contract? { libc := [.printf] } S syms = some (Libc.printf none) := by
  simp [LibFn.contract?, World.so?]
example (S : C.Linked) (syms : String → Nat) :
    LibFn.puts.contract? { libc := [.puts, .fputs] } S syms = some (Libc.puts (some (syms "stdout"))) := by
  simp [LibFn.contract?, World.so?]
-- An unlisted function has no contract (`Contract.any` in `envOf`).
example (S : C.Linked) (syms : String → Nat) : LibFn.printf.contract? {} S syms = none := by
  simp [LibFn.contract?]
example : wOut.names = ["main", "stdout"] := by decide
example : ({} : World).names = ["main"] := by decide
example (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) (h : Exposes S = false) :
    (envOf wOut S syms A).topLevel = Libc.hostedTopS (syms "main") (syms "stdout") := by
  simp [envOf, wOut, h]

-- A step that leaves `stdout`'s bytes as they were is accepted (reflexivity: the abstract bytes kept).
example (so : Nat) (m : Mem) : StdoutKept so m m := by
  intro b blk h _ blk' h' i _
  rw [h] at h'; cases h'; exact .inl rfl

/-- The startup bytes of a `stdout` holding the address `0x1000` as integers (`C.EnvBytes`). -/
def intWord (i : Nat) : AByte := .int ((bytesOfInt 8 0x1000).getD i 0)

-- `stdout = stdout;` from integer bytes: the load gives a pointer to the block at `0x1000`, and
-- the store writes its eight fragments. The same byte values, so the step is accepted.
example (m m' : Mem) (blk blk' tgt : Block) (hm : ∀ b x, m.blocks b = some x → b = 0 ∧ x = blk)
    (hm' : m'.blocks 0 = some blk') (ht : m'.blocks 1 = some tgt) (hta : tgt.addr = some 0x1000)
    (hc : ∀ i, blk.contents i = intWord i) (hc' : ∀ i, blk'.contents i = .frag (.blk 1 0 .whole) i) :
    StdoutKept 200 m m' := by
  intro b x hb _ y hy i _
  obtain ⟨rfl, rfl⟩ := hm b x hb
  rw [hm'] at hy; cases hy
  refine .inr ⟨_, by rw [hc]; rfl, ?_⟩
  rw [hc']
  simp [Mem.intByte, Mem.norm, Mem.fragAddr, ht, hta]
-- A store of a pointer to another address (`0x2000`) over the same integer bytes is refused.
example (m m' : Mem) (blk blk' tgt : Block) (hm : m.blocks 0 = some blk) (ha : blk.addr = some 200)
    (hm' : m'.blocks 0 = some blk') (ht : m'.blocks 1 = some tgt) (hta : tgt.addr = some 0x2000)
    (hc : ∀ i, blk.contents i = intWord i) (hc' : ∀ i, blk'.contents i = .frag (.blk 1 0 .whole) i) :
    ¬ StdoutKept 200 m m' := fun hk => by
  rcases hk 0 blk hm ha blk' hm' 1 (by decide) with h | ⟨v, h, h'⟩
  · rw [hc, hc'] at h; cases h
  · rw [hc] at h
    rw [hc'] at h'
    simp [intWord, Mem.intByte, Mem.norm, Mem.fragAddr, ht, hta] at h h'
    subst h
    revert h'; decide
-- A step that changes a byte of `stdout` is refused.
example (m m' : Mem) (blk blk' : Block) (h : m.blocks 0 = some blk) (ha : blk.addr = some 200)
    (h' : m'.blocks 0 = some blk') (hc : blk.contents 3 = .int 1) (hc' : blk'.contents 3 = .int 2) :
    ¬ StdoutKept 200 m m' := fun hk => by
  rcases hk 0 blk h ha blk' h' 3 (by decide) with h | ⟨v, h, h'⟩
  · rw [hc, hc'] at h; cases h
  · rw [hc] at h; rw [hc'] at h'
    simp only [Mem.intByte, Option.some.injEq] at h h'
    subst h; revert h'; decide

-- The check reaches through `emit`: a step into an `emit` state whose memory changes a byte of
-- `stdout` is refused by `StepClause` (in a world with `fputs`).
example (syms : String → Nat) (hso : syms "stdout" = 200) (m m' : Mem) (blk blk' : Block) (k : Cont) (a : Act)
    (evs : List Event) (h : m.blocks 0 = some blk) (ha : blk.addr = some 200) (h' : m'.blocks 0 = some blk')
    (hc : blk.contents 3 = .int 1) (hc' : blk'.contents 3 = .int 2) (S : C.Linked) :
    ¬ StepClause wOut S syms (.wait [] m, []) none (.emit evs (.ret .void k a [] m'), []) := fun hk => by
  rcases hk (by decide) m m' rfl rfl 0 blk h (by rw [hso]; exact ha) blk' h' 3 (by decide) with h | ⟨v, h, h'⟩
  · rw [hc, hc'] at h; cases h
  · rw [hc] at h; rw [hc'] at h'
    simp only [Mem.intByte, Option.some.injEq] at h h'
    subst h; revert h'; decide

-- With no argument expression naming an object, the strings' volatility is judged by the bytes.
example (X : Ctx) (m : Mem) (p : Ptr) :
    StrNonVol X m p none ↔ ∀ s b blk o, StrIn m p s b blk o → ¬ blk.VolBits o (s.length + 1) (fun _ => 255) := by
  simp [StrNonVol, VolTouch]

end World

/-! ### `CallsOK` and the external calls -/

section CallsOK

open TrackerTheorems.Common

/-- **With no library function listed, an external call breaks
`CallsOK`**, its result in registers (`CallStep.external`) or returned
in memory (`CallStep.externalMem`): every such step is an `ExtCallAt`
(`ExtCallAt.of_step`), whose function `CallsOK` asks to be listed. -/
theorem not_callsOK_unlisted {S : Linked} {W : World} {syms : String → Nat} {A : Nat → Prop} {e : RExpr}
    {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {log : List Event} {sym : String}
    {abis : List AbiVal} {sp : Nat} {s : State} (hW : W.libc = []) (hc : ¬ ExprConflict e) (hrmw : e.rmwOpen = false)
    (hcs : CallStep S (envOf W S syms A) log e c k a stk m (some (.extCall sym abis sp)) s) :
    ¬ CallsOK S W syms A (.expr e c k a stk m, log) := by
  intro h
  obtain ⟨cs, hcs', -⟩ := TrackerTheorems.Top.ExtCallAt.of_step (c' := (s, log ++ [.extCall sym abis sp]))
    ⟨.call hc hcs hrmw, rfl⟩
  obtain ⟨fn, hfn, -⟩ := (h [] _ (.refl _)).1 cs hcs'
  rw [hW] at hfn; cases hfn

/-- **In particular a call whose result is returned in memory**: with no
library function listed, a `CallStep.externalMem` step breaks
`CallsOK`. -/
theorem not_callsOK_unlisted_mem {S : Linked} {W : World} {syms : String → Nat} {A : Nat → Prop} {e : RExpr}
    {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {log : List Event}
    {fn args fty gen ty kids e' p vs fps b sb blk sym h t knr m₁ abis m₂ m₃ n al m₃' bt m₄ r₀ m₅}
    (hW : W.libc = []) (hc : ¬ ExprConflict e) (hrmw : e.rmwOpen = false)
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 sb) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK S (envOf W S syms A) m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr)
    (hna : noAbiTy S.target fty.ret.ty = false) (hva : ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)))
    (hpre : ((envOf W S syms A).contract sym).pre (S.profile a.unit).std (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt S.target (S.comps a.unit) (S.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView)
    (hta : ToAbiList S.target (S.comps a.unit) (S.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis)
    (hl : abis.length = vs.length) (hcl : m₁.ExposeClosure vs m₂) (hrs : m₂.RevealShared m₃)
    (hrm : retInMem S.target (S.comps a.unit) (S.enums a.unit) fty.ret.ty = true)
    (hsz : objSize S.target (S.comps a.unit) (S.enums a.unit) fty.ret.ty = some n) (hag : objAlign S.target (S.comps a.unit) (S.enums a.unit) fty.ret.ty = some al)
    (hal' : m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt))
    (hto : ToAbi S.target (S.comps a.unit) (S.enums a.unit) m₃' (.pointer fty.ret) (.ptr (.blk bt 0 .whole)) m₄ r₀)
    (hcl' : m₄.ExposeClosure [.ptr (.blk bt 0 .whole)] m₅) :
    ¬ CallsOK S W syms A (.expr e c k a stk m, log) :=
  not_callsOK_unlisted (sp := 0) hW hc hrmw
    (.externalMem hp hv hnc hn hb hal hk hx hna hva hpre hta hl hcl hrs hrm hsz hag hal' hto hcl')

end CallsOK


/-! ### `getchar` with a fixed stdin (section 4.6) -/

section Getchar
open TrackerTheorems.Common

/-- The input `a`, `0xff`. -/
def inp2 : List (BitVec 8) := [0x61, 0xff]

/-- A completed `getchar` call that returned `v` (`EOF` included: an
`extRet` with no operation). -/
def gcDone (v : BitVec 32) (ops : List EnvOp) : List Event := [.extCall "getchar" [] 0, .extRet (some (.mk 32 v)) ops]

/-- The pending call's own `extCall`, which ends the trace `allowed` gets. -/
def gcCall : Event := .extCall "getchar" [] 0

/-- Traces before the `k`-th call: the startup's call in, then `k`
completed calls, then the pending one. -/
def log0 : List Event := [.callIn 0 [] [] 0 0, gcCall]
def log1 : List Event := [.callIn 0 [] [] 0 0] ++ gcDone 0x61 [.input 0 0x61] ++ [gcCall]
def log2 : List Event := [.callIn 0 [] [] 0 0] ++ gcDone 0x61 [.input 0 0x61] ++ gcDone 0xff [.input 0 0xff] ++ [gcCall]
def log3 : List Event := log2.dropLast ++ gcDone eof [] ++ [gcCall]

-- The count: completed calls only, of `getchar` only.
example : doneCalls "getchar" log0 = 0 := by decide
example : doneCalls "getchar" log1 = 1 := by decide
example : doneCalls "getchar" log2 = 2 := by decide
example : doneCalls "getchar" log3 = 3 := by decide
-- Another function's completed call is not counted.
example : doneCalls "getchar" ([.callIn 0 [] [] 0 0, .extCall "putchar" [.mk 32 65] 0,
    .extRet (some (.mk 32 65)) [.output 1 65], gcCall]) = 0 := by decide
-- A `getchar` call completed inside a callback of a pending call counts;
-- the pending outer call does not, nor does the callback's own return.
example : doneCalls "getchar" ([.callIn 0 [] [] 0 0, .extCall "qsort" [] 0, .callIn 8 [] [] 0 0] ++
    gcDone 0x61 [.input 0 0x61] ++ [.retOut (some (.mk 32 0)) (fun _ => none), gcCall]) = 1 := by decide
-- Each `extRet` answers the innermost pending call: after the callback
-- returns, the outer call's own `extRet` is the outer call's, not counted.
example : doneCalls "getchar" ([.callIn 0 [] [] 0 0, .extCall "qsort" [] 0, .callIn 8 [] [] 0 0,
    gcCall, .extRet (some (.mk 32 0x61)) [.input 0 0x61], .retOut (some (.mk 32 0)) (fun _ => none),
    .extRet none [], gcCall]) = 1 := by decide
-- A pending call alone is not completed.
example : doneCalls "getchar" [gcCall] = 0 := by decide

/-- An `asm` block with a `"memory"` clobber, which may call back into the units. -/
def asmMem : LeanCFrontend.Ast.AsmInfo := { template := "", volatile := true, clobbers := #["memory"] }

-- A `getchar` call completed inside a callback from a pending `asm` block
-- counts: the block's own events neither open nor answer a pending call,
-- while the block is pending and after it ends (`asmRet`).
example : doneCalls "getchar" ([.callIn 0 [] [] 0 0, .asm asmMem [], .callIn 8 [] [] 0 0] ++
    gcDone 0x61 [.input 0 0x61] ++ [gcCall]) = 1 := by decide
example : doneCalls "getchar" ([.callIn 0 [] [] 0 0, .asm asmMem [], .callIn 8 [] [] 0 0] ++
    gcDone 0x61 [.input 0 0x61] ++ [.retOut (some (.mk 32 0)) (fun _ => none), .asmRet [] [] none, gcCall]) = 1 := by
  decide
-- An outer external call pending, an `envStep` of it, then an `asm` block
-- inside its callback, and a `getchar` inside the block's callback: the
-- `envStep` neither opens nor answers a call; the `getchar` counts at its
-- own return only, and the outer call at its own.
def deep0 : List Event := [.callIn 0 [] [] 0 0, .extCall "qsort" [] 0, .envStep [], .callIn 8 [] [] 0 0,
  .asm asmMem [], .callIn 16 [] [] 0 0, gcCall]
def deep1 : List Event := deep0 ++ [.extRet (some (.mk 32 0x61)) [.input 0 0x61],
  .retOut (some (.mk 32 0)) (fun _ => none), .asmRet [] [] none, .retOut (some (.mk 32 0)) (fun _ => none)]
example : doneCalls "getchar" deep0 = 0 ∧ doneCalls "qsort" deep0 = 0 := by decide
example : doneCalls "getchar" deep1 = 1 ∧ doneCalls "qsort" deep1 = 0 := by decide
example : doneCalls "getchar" (deep1 ++ [.extRet none []]) = 1 ∧ doneCalls "qsort" (deep1 ++ [.extRet none []]) = 1 := by
  decide
-- Two pending calls of the same name, the inner made inside a callback of
-- the outer (the generic count, here of `qsort`): neither counts while both
-- are pending; the inner counts once it returns, the outer still pending;
-- and both once the outer returns.
def nest0 : List Event := [.callIn 0 [] [] 0 0, .extCall "qsort" [] 0, .callIn 8 [] [] 0 0, .extCall "qsort" [] 0]
example : doneCalls "qsort" nest0 = 0 := by decide
example : doneCalls "qsort" (nest0 ++ [.extRet none []]) = 1 := by decide
example : doneCalls "qsort" (nest0 ++ [.extRet none [], .retOut (some (.mk 32 0)) (fun _ => none)]) = 1 := by decide
example : doneCalls "qsort" (nest0 ++ [.extRet none [], .retOut (some (.mk 32 0)) (fun _ => none), .extRet none []]) = 2 := by
  decide

theorem getcharFrom_allowed {inp : List (BitVec 8)} {std log args hist V₀ V ev} :
    (getcharFrom inp).allowed std log args hist V₀ V ev ↔ args = [] ∧
      ev = match inp[doneCalls "getchar" log]? with
        | some c => .extRet (some (.mk 32 (c.zeroExtend 32))) [.input 0 c]
        | none => .extRet (some (.mk 32 eof)) [] := Iff.rfl

-- Accepted: the `k`-th byte with its input operation, `0xff` as 255,
-- and `EOF` with no operation at the end and after it.
example : (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 0x61)) [.input 0 0x61]) := by
  rw [getcharFrom_allowed, show doneCalls "getchar" log0 = 0 by decide]; exact ⟨rfl, rfl⟩
example : (getcharFrom inp2).allowed .c17 log1 [] [] viewAB viewAB (.extRet (some (.mk 32 255)) [.input 0 0xff]) := by
  rw [getcharFrom_allowed, show doneCalls "getchar" log1 = 1 by decide]; exact ⟨rfl, rfl⟩
example : (getcharFrom inp2).allowed .c17 log2 [] [] viewAB viewAB (.extRet (some (.mk 32 eof)) []) := by
  rw [getcharFrom_allowed, show doneCalls "getchar" log2 = 2 by decide]; exact ⟨rfl, rfl⟩
example : (getcharFrom inp2).allowed .c17 log3 [] [] viewAB viewAB (.extRet (some (.mk 32 eof)) []) := by
  rw [getcharFrom_allowed, show doneCalls "getchar" log3 = 3 by decide]; exact ⟨rfl, rfl⟩
-- An empty file (`some []`): `EOF` at the first call.
example : (getcharFrom []).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 eof)) []) :=
  ⟨rfl, rfl⟩

/-- The response of a call refused: by the byte, the result or the
operations differing from the one allowed. -/
theorem getcharFrom_refuses {inp : List (BitVec 8)} {log ev} (h : ev ≠ match inp[doneCalls "getchar" log]? with
    | some c => .extRet (some (.mk 32 (c.zeroExtend 32))) [.input 0 c]
    | none => .extRet (some (.mk 32 eof)) []) :
    ¬ (getcharFrom inp).allowed .c17 log [] [] viewAB viewAB ev := fun h' => h h'.2

-- Refused: a wrong byte; `EOF` before the end (with or without the byte
-- read); `0xff` sign-extended (`EOF`'s bits); the byte with no input
-- operation, written as output instead, input on another descriptor, the
-- right return with another byte's input, or with an extra operation;
-- a byte after the end; and a response that is not a return.
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 0x62)) [.input 0 0x62]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 eof)) []) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2, eof])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 eof)) [.input 0 0x61]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2, eof])
example : ¬ (getcharFrom inp2).allowed .c17 log1 [] [] viewAB viewAB (.extRet (some (.mk 32 eof)) [.input 0 0xff]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log1 = 1 by decide]; simp [inp2, eof])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 0x61)) []) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 0x61)) [.output 1 0x61]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 0x61)) [.input 1 0x61]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.extRet (some (.mk 32 0x61)) [.input 0 0x62]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB
    (.extRet (some (.mk 32 0x61)) [.input 0 0x61, .read 104 0x68]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2])
example : ¬ (getcharFrom inp2).allowed .c17 log2 [] [] viewAB viewAB (.extRet (some (.mk 32 0x61)) [.input 0 0x61]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log2 = 2 by decide]; simp [inp2, eof])
example : ¬ (getcharFrom inp2).allowed .c17 log0 [] [] viewAB viewAB (.envStep [.input 0 0x61]) :=
  getcharFrom_refuses (by rw [show doneCalls "getchar" log0 = 0 by decide]; simp [inp2])
-- The call passes no argument; and it returns (`diverge` is `False`).
example : ¬ (getcharFrom inp2).allowed .c17 log0 [.mk 32 0] [] viewAB viewAB
    (.extRet (some (.mk 32 0x61)) [.input 0 0x61]) := fun h => by cases h.1
example : ¬ (getcharFrom inp2).diverge .c17 log0 [] [] := id
example : (getcharFrom inp2).type = some (0, getcharTy) := rfl
-- `int getchar(void)`, written out: an `int` result, unqualified, no
-- parameters, not variadic, prototyped.
example : getcharTy = .mk (.mk (.int .int) {} none) [] false true := rfl

-- The world: `getchar` gets `getcharFrom` of the world's `stdin`.
def wIn : World := { libc := [.getchar, .printf], stdin := some inp2 }

example (S : C.Linked) (syms : String → Nat) : LibFn.getchar.contract? wIn S syms = some (getcharFrom inp2) := by
  simp [LibFn.contract?, wIn]
example (S : C.Linked) (syms : String → Nat) : LibFn.getchar.contract? {} S syms = none := by
  simp [LibFn.contract?]
-- `StdinFits` asks nothing of the link in a world without `getchar`.
-- With `getchar` it asks the link too (StdioWorldTests.lean's fixtures);
-- refused over every link: `getchar` with no `stdin`, a `stdin` with no
-- `getchar`, and `getchar` beside `fputs`.
example (S : C.Linked) : StdinFits S {} = true := rfl
example (S : C.Linked) : StdinFits S { libc := [.getchar] } = false := rfl
example (S : C.Linked) : StdinFits S { libc := [.putchar], stdin := some inp2 } = false := rfl
example (S : C.Linked) : StdinFits S { libc := [.getchar, .fputs, .putchar], stdin := some inp2 } = false := rfl
-- `LibOK` admits `getchar` (no `fputs`, so `LibFits` is vacuous).
example (S : C.Linked) : LibOK S wIn :=
  ⟨by intro fn h; simp [wIn] at h; rcases h with rfl | rfl <;> rfl, fun h => by simp [wIn] at h, fun h => by simp [wIn] at h⟩

end Getchar

end VerifiedCC.StdioTests
