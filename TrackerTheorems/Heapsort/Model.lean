/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Decimal

/-!
# heapsort: the model

The output `heapsort.c` is meant to write, in Lean, with no reference to
how the C code computes it and no C semantics
(docs/design/TRACKER-THEOREMS.md, section 10.1). A record is a pair `(key, serial)` of natural
numbers (`Rec`), and an array of records a function `Arr := Nat → Rec`,
of which only the indices below the array's length matter.

* `swapA a i j`: `a` with the records at `i` and `j` exchanged.
* `siftL a i n`: the sift-down of the record at `i` in the heap of the
  first `n` records: while `i` has a child below `n`, take the child
  with the larger key (`child`, the right one only if its key is
  strictly larger), and stop if the record at `i` has a key at least the
  child's; otherwise exchange them and go on from the child. It recurs
  on `n - i`, which each exchange decreases.
* `buildL n a k`: the sift-downs of `k - 1`, `k - 2`, ..., `0` in the
  heap of `n` records; `downL a n`: for `n, n - 1, ..., 1`, exchange the
  records at `0` and `n`, then sift `0` down in the heap of the first
  `n`; `heapsortL n a` is `downL (buildL n a (n / 2)) (n - 1)`.
* `lcgNext`, `seedAt`, `initL`: the records the program sorts. The
  generator's state goes from `2463534242` by `x * 1103515245 + 12345`
  modulo `2 ^ 31`; record `i` has the key `(seedAt i / 65536) % 1000` of
  the state after `i + 1` steps, and the serial `i`.
* `sorted`: `heapsortL 5000 initL`.

`output` is what `main` passes to `putchar`: line 0 (`line0`), the keys
of `sorted` at `0, 500, ..., 4500` in decimal (`Common.decimal`, what
`print_uint` passes), separated by spaces, and a newline; and line 1
(`line1`), the sum of the serials of `sorted` (`serialSum`), a space,
the fingerprint of its keys (`fingerprint`: from 0, `s * 31 + key`
modulo `2 ^ 32` for each key in turn), and a newline. The keys and the
fingerprint are named here, not computed: the facts the statements use
are proved from general properties of `heapsortL` (`Math.lean`), not by
evaluating the 5000 records. `outputS` is `output` as a string, the form
the statements' full description takes.
-/

namespace TrackerTheorems.Heapsort

open TrackerTheorems.Common

/-- A record: its key and its serial. -/
abbrev Rec := Nat × Nat

/-- An array of records, by index; only the indices below its length
matter. -/
abbrev Arr := Nat → Rec

/-- **`a` with the records at `i` and `j` exchanged.** -/
def swapA (a : Arr) (i j : Nat) : Arr := fun k => if k = i then a j else if k = j then a i else a k

/-- `a` with the record at `c` replaced by `r`. -/
def updA (a : Arr) (c : Nat) (r : Rec) : Arr := fun j => if j = c then r else a j

/-- **An exchange is two replacements.** -/
theorem swapA_eq_updA (a : Arr) {i c : Nat} (h : i ≠ c) : swapA a i c = updA (updA a i (a c)) c (a i) := by
  funext k
  simp only [swapA, updA]
  by_cases h1 : k = i
  · subst h1; simp [h]
  · by_cases h2 : k = c
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **The child of `i` that the sift-down compares with**, in the heap of
the first `n` records, when `2 * i + 1 < n`: the right child `2 * i + 2`
if it is below `n` and its key is strictly larger than the left one's,
otherwise the left child `2 * i + 1`. -/
def child (a : Arr) (i n : Nat) : Nat :=
  if 2 * i + 2 < n ∧ (a (2 * i + 1)).1 < (a (2 * i + 2)).1 then 2 * i + 2 else 2 * i + 1

theorem lt_child (a : Arr) (i n : Nat) : i < child a i n := by
  unfold child; split <;> omega

/-- **The sift-down of the record at `i`** in the heap of the first `n`
records (module documentation). -/
def siftL (a : Arr) (i n : Nat) : Arr :=
  if 2 * i + 1 < n then
    if (a (child a i n)).1 ≤ (a i).1 then a else siftL (swapA a i (child a i n)) (child a i n) n
  else a
termination_by n - i
decreasing_by
  have := lt_child a i n
  have : child a i n < n := by unfold child; split <;> omega
  omega

/-- **The heap build**: the sift-downs of `k - 1`, `k - 2`, ..., `0`, in
the heap of `n` records. -/
def buildL (n : Nat) (a : Arr) : Nat → Arr
  | 0 => a
  | k + 1 => buildL n (siftL a k n) k

/-- **The sort-down**: for `n, n - 1, ..., 1`, the records at `0` and
`n` exchanged, then `0` sifted down in the heap of the first `n`. -/
def downL (a : Arr) : Nat → Arr
  | 0 => a
  | n + 1 => downL (siftL (swapA a 0 (n + 1)) 0 (n + 1)) n

/-- **The heap sort of the first `n` records of `a`**, by key. -/
def heapsortL (n : Nat) (a : Arr) : Arr := downL (buildL n a (n / 2)) (n - 1)

/-! ### The records -/

/-- **One step of the generator**: `x * 1103515245 + 12345`, modulo
`2 ^ 31`. -/
def lcgNext (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 31

/-- The generator's state after `i + 1` steps from `2463534242`. -/
def seedAt : Nat → Nat
  | 0 => lcgNext 2463534242
  | i + 1 => lcgNext (seedAt i)

/-- **The records the program sorts**: record `i` has the key
`(seedAt i / 65536) % 1000` and the serial `i`. -/
def initL : Arr := fun i => ((seedAt i / 65536) % 1000, i)

/-- The number of records. -/
abbrev nRec : Nat := 5000

/-- **The sorted records.** -/
def sorted : Arr := heapsortL nRec initL

/-! ### The output -/

/-- The sum of the serials of the first `i` records of `a`. -/
def serialsUpTo (a : Arr) : Nat → Nat
  | 0 => 0
  | i + 1 => serialsUpTo a i + (a i).2

/-- One step of the fingerprint: `s * 31 + k`, modulo `2 ^ 32`. -/
def fpStep (s k : Nat) : Nat := (s * 31 + k) % 2 ^ 32

/-- The fingerprint of the keys of the first `i` records of `a`. -/
def fpUpTo (a : Arr) : Nat → Nat
  | 0 => 0
  | i + 1 => fpStep (fpUpTo a i) (a i).1

/-- **The sum of the serials of the sorted records.** -/
def serialSum : Nat := serialsUpTo sorted nRec

/-- **The fingerprint of the sorted keys.** -/
def fingerprint : Nat := fpUpTo sorted nRec

/-- The text of the print loop's pass `k`: the key of the sorted record
`500 k` in decimal, then a space, or a newline after the last
(`k = 9`). -/
def piece (k : Nat) : List Char := decimal (sorted (k * 500)).1 ++ [if k = 9 then '\n' else ' ']

/-- The text of the first `k` passes of the print loop. -/
def pieces (k : Nat) : List Char := ((List.range k).map piece).flatten

/-- **Line 0**, with its newline: every 500th sorted key. -/
def line0 : List Char := pieces 10

/-- **Line 1**, with its newline: the serial sum and the fingerprint. -/
def line1 : List Char := decimal serialSum ++ [' '] ++ decimal fingerprint ++ ['\n']

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := line0 ++ line1

theorem pieces_succ (k : Nat) : pieces (k + 1) = pieces k ++ piece k := by
  simp [pieces, List.range_succ]

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

end TrackerTheorems.Heapsort
