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
  pointer one past the end of `a`, at `b`'s start (refused);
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

/-- `stdout`'s value 0x1000 at 200 (little-endian), `"hi"` at 104. -/
def viewOut : SharedView := viewOf (fun B => B = blkB) fun x =>
  if x = 201 then some 0x10 else if 200 ≤ x ∧ x < 208 then some 0 else bytesAB x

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

/-! ### The library -/

example : Glibc.lib.check = true := by decide
example : ({ Glibc.lib with entries := [Glibc.printfEntry, Glibc.putsEntry, Glibc.fputsEntry] } : Library).check = true := by
  decide
-- The stdio functions are not entries of `Glibc.lib`, so `Libc.build` installs no contract for them.
example : Glibc.lib.entries.map (·.sym) = ["putchar"] := rfl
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
      (m₃.argViewsAt S.target (S.comps a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView)
    (hta : ToAbiList S.target (S.comps a.unit) (S.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis)
    (hl : abis.length = vs.length) (hcl : m₁.ExposeClosure vs m₂) (hrs : m₂.RevealShared m₃)
    (hrm : retInMem S.target (S.comps a.unit) fty.ret.ty = true)
    (hsz : objSize S.target (S.comps a.unit) fty.ret.ty = some n) (hag : objAlign S.target (S.comps a.unit) fty.ret.ty = some al)
    (hal' : m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt))
    (hto : ToAbi S.target (S.comps a.unit) (S.enums a.unit) m₃' (.pointer fty.ret) (.ptr (.blk bt 0 .whole)) m₄ r₀)
    (hcl' : m₄.ExposeClosure [.ptr (.blk bt 0 .whole)] m₅) :
    ¬ CallsOK S W syms A (.expr e c k a stk m, log) :=
  not_callsOK_unlisted (sp := 0) hW hc hrmw
    (.externalMem hp hv hnc hn hb hal hk hx hna hva hpre hta hl hcl hrs hrm hsz hag hal' hto hcl')

end CallsOK

end VerifiedCC.StdioTests
