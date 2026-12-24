/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Regression tests of the C semantics: an object pointer holding an indeterminate byte (c17-155)

`int *q = 0; unsigned char byte; __builtin_memcpy(&q, &byte, 1); return
q == 0;`: `byte`'s address is taken, so C17 6.3.2.1p2 does not apply, and
the copy may leave `q`'s null representation (3.19.2-3, 6.2.6.1p4-5),
where 6.5.9p6 defines the comparison (docs/C-SEMANTICS.md, `c17-155`,
#839).

* `qBytes_encode`: `q`'s bytes after the copy are its initialiser's
  encoding (`Mem.encode .ptr` of the null pointer) with the first byte
  indeterminate;
* `indet_load`, `indet_load_only`: the raw decode of them at `Chunk.ptr`
  is `mixed` (`Mem.Decode.ptrIndet`), and only so, in any memory;
* since #839 the lvalue read picks (`Mem.LoadV.wide`: `Chunk.ptr` and
  `Chunk.fnPtr` are wide, the model's policy that every 64-bit pattern
  is a pointer value): `loadV_not_mixed`, at either pointer chunk, no
  read gives `mixed`; `loadV_addr`, every completion reads a bare
  address (no object has one in this fixture); `loadV_null`,
  `fn_loadV_null` and `loadV_one`, the completions
  that read the null pointer and the address 1 (the kept bytes keeping
  their value whatever is picked for them). `regLike_loadV_mixed` is
  the control, with `regLike_loadV_only_mixed`: in a block marked
  `register`-like the read does not pick and gives `mixed` only;
* `ambA_read`, `ambA_reread`, `ambA_copy`: where the completion spells an
  address two exposed objects share, the read converts it to an
  ambiguous pointer with a fresh id; a reread converts again with
  another, and a typed copy keeps the id;
* the uses C17 defines then have what they need: `addr_eq_null_steps`
  (`q == 0` steps for every completion, to `1` for the null pointer's and
  `0` for any other; `q != 0` to the opposite), `addr_truth` (the truth
  value `if (q)` and `!q` use) and `addr_passable` (`Passable`, which an
  internal call's argument and a return into the units need);
* the uses of a `mixed` value still have no step, now controls for a
  read that does not pick: `indet_eq_no_step`, `indet_truth`,
  `indet_toBool`, `indet_addr_deref_no_step`, `indet_ptr_conv_no_step`,
  `indet_not_passable`, `indet_ret_wrong`, `indet_no_toAbi`,
  `indet_no_toAbiList`, `indet_no_toAbiRet`;
* `ptrCompound_no_step`, `ptrIncDec_no_step`: since #839's third stage
  the read inside `q += n` and `q++` picks too (`Mem.LoadV`), but every
  completion here is a bare address (`loadV_addr`), into no object, so
  the arithmetic has no step (6.5.6p8). The witnesses of a completion
  into an array, where the update steps, are `SemTestsPtrRMWIndet`'s.
-/

namespace VerifiedCC.C.SemTestsPtrIndet

open LeanCFrontend LeanCFrontend.Ast

/-- `q`'s bytes after the copy: the indeterminate byte, then fragments 1
to 7 of the null pointer its initialiser stored. -/
def qBytes : List AByte := .undef :: (List.range 7).map (fun i => (.frag (.addr 0) (i + 1) : AByte))

/-- **They are the initialiser's encoding with its first byte replaced**
(`Mem.encode .ptr` of the null pointer). -/
theorem qBytes_encode : (Mem.encode .ptr (.ptr (.addr 0))).map (fun bs => .undef :: bs.tail) = some qBytes := by
  decide

/-- They are no whole pointer's: the first byte is not a fragment. -/
theorem qBytes_not_whole : Mem.wholePtr qBytes = none := by decide

/-- And they have no integer value, in any memory: the indeterminate
byte has none. -/
theorem qBytes_no_ints (m : Mem) : Mem.intBytes m qBytes = none := by
  simp [qBytes, Mem.intBytes, Mem.intByte]

/-- **They decode as `mixed`** (`Mem.Decode.ptrIndet`): the null
pointer's fragments revealed (an address, nothing to reveal), and no
integer for the indeterminate byte. -/
theorem indet_load (m : Mem) : Mem.Decode m .ptr qBytes m (.mixed (qBytes.map m.intAByte)) := by
  refine Mem.Decode.ptrIndet qBytes_not_whole ?_ (qBytes_no_ints m)
  have hl : Mem.LivePtr m (m.norm (.addr 0)) := trivial
  have hr : Mem.RevealPtr m (m.norm (.addr 0)) m := .addr
  simp only [qBytes, List.range, List.range.loop, List.map]
  exact .other (by intro p i h; cases h) <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
    .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr .nil

/-- **And only as `mixed`**, in any memory: no decode of these bytes
gives a pointer (the null pointer among them). -/
theorem indet_load_only {m m' : Mem} {v : Val} (h : Mem.Decode m .ptr qBytes m' v) :
    ∃ bs, v = .mixed bs := by
  cases h with
  | ptrWhole h => rw [qBytes_not_whole] at h; cases h
  | ptrInts _ _ hi _ => rw [qBytes_no_ints] at hi; cases hi
  | ptrIndet => exact ⟨_, rfl⟩
  | indet h => exact absurd rfl h

/-- The same bytes at `Chunk.fnPtr` decode only as `mixed`
(`Mem.Decode.fnIndet`), in any memory. -/
theorem fn_load_only {m m' : Mem} {v : Val} (h : Mem.Decode m .fnPtr qBytes m' v) :
    ∃ bs, v = .mixed bs := by
  cases h with
  | fnWhole h => rw [qBytes_not_whole] at h; cases h
  | fnInts _ _ hi _ => rw [qBytes_no_ints] at hi; cases hi
  | fnIndet => exact ⟨_, rfl⟩
  | indet _ h => exact absurd rfl h

/-- `p` designates these bytes: every object an eight-byte access through
`p` resolves to holds them where it is read. -/
def HoldsQ (m : Mem) (p : Ptr) : Prop :=
  ∀ al b off blk, m.Resolve (m.norm p) 8 al b off → m.blocks b = some blk → Mem.getBytes blk off 8 = qBytes

/-- A `Load` at a pointer chunk through a pointer that designates these
bytes gives `mixed` only. -/
theorem load_only_mixed {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (hc : c = .ptr ∨ c = .fnPtr) (hq : HoldsQ m p)
    (h : m.Load c al p b off m' v) : ∃ bs, v = .mixed bs := by
  cases h with
  | mk hr hb hd =>
    rcases hc with rfl | rfl
    · rw [show Chunk.size .ptr = 8 from rfl, hq _ _ _ _ hr hb] at hd; exact indet_load_only hd
    · rw [show Chunk.size .fnPtr = 8 from rfl, hq _ _ _ _ hr hb] at hd; exact fn_load_only hd

/-- A synthetic block standing for `q`'s object (an automatic `int *`
whose address is taken): eight bytes holding `qBytes`, not
`register`-like (the field's default). It is not made by the
semantics' allocation of a local (`ty` is `.untyped`). -/
def qBlk : Block :=
  { size := 8, align := 8, contents := fun i => qBytes.getD i .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := .untyped }

/-- The memory of the witness: `q`'s block alone. -/
def qMem : Mem :=
  { blocks := fun b => if b = 0 then some qBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [],
    ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **The hypothesis is met**: `&q` designates `qBytes` in `qMem`, so
`ptrCompound_no_step` and `ptrIncDec_no_step` apply to the witness. -/
theorem qMem_holds : HoldsQ qMem (.blk 0 0 .whole) := by
  intro al b off blk hr hb
  cases hr with
  | blk hb' _ _ _ _ =>
    simp only [qMem] at hb; cases hb
    simp [Mem.getBytes, qBlk, qBytes, List.range, List.range.loop]

/-- **And `q`'s block is not `register`-like**, so the read picks there
(`Mem.LoadV.wide`, since #839). -/
theorem qBlk_not_regLike : qBlk.regLike = false := rfl

/-- The value read, in memory `m`. -/
abbrev qVal (m : Mem) : Val := .mixed (qBytes.map m.intAByte)

theorem qBlk_bytes : Mem.getBytes qBlk 0 8 = qBytes := by
  simp [Mem.getBytes, qBlk, qBytes, List.range, List.range.loop]

/-- The bytes after a pick of `xs`: the picked byte, then the null
pointer's fragments 1 to 7, kept. -/
theorem fill_qBytes {x : BitVec 8} {xs : List (BitVec 8)} (hx : xs.length = 7) :
    Mem.fillUndef qBytes (x :: xs) = .int x :: (List.range 7).map (fun i => (.frag (.addr 0) (i + 1) : AByte)) := by
  match xs, hx with
  | [_, _, _, _, _, _, _], _ => rfl

/-- **They have an integer value**, in any memory: the null pointer's
fragments resolve (an address), and the picked byte is an integer. -/
theorem fill_qBytes_ints (m : Mem) {x : BitVec 8} {xs : List (BitVec 8)} (hx : xs.length = 7) :
    (Mem.intBytes m (Mem.fillUndef qBytes (x :: xs))).isSome := by
  rw [fill_qBytes hx]
  simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.ptrAddr, List.range, List.range.loop]

theorem qBlk_set_bytes (bs : List AByte) (hb : bs.length = 8) : Mem.getBytes (Mem.setBytes qBlk 0 bs) 0 8 = bs := by
  apply List.ext_getElem
  · simp [Mem.getBytes, hb]
  · intro i h1 h2
    simp only [Mem.getBytes, List.length_map, List.length_range] at h1
    simp only [Mem.getBytes, List.getElem_map, List.getElem_range, Mem.setBytes, hb, Nat.zero_add,
      Nat.sub_zero, Nat.zero_le, true_and, h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

/-- **Since #839 no read of them gives `mixed`** (`Mem.LoadV`, the lvalue
conversion's), at either pointer chunk: `q`'s block is not
`register`-like and holds a `.undef` byte, so the read picks it
(`Mem.LoadV.wide`), and the completed bytes, the picked byte and the null
pointer's fragments, all have integer values, so they decode as a pointer
(`Mem.Decode.ptrInts`, `Mem.Decode.fnInts`), not `mixed`. -/
theorem loadV_not_mixed {c : Chunk} (hc : c = .ptr ∨ c = .fnPtr) {al : Nat} {b off : Nat} {m' : Mem} {v : Val}
    (h : qMem.LoadV c al (.blk 0 0 .whole) b off m' v) : ∀ bs, v ≠ .mixed bs := by
  intro bs hv
  subst hv
  have hc1 : ∀ s, c ≠ .int 1 s := by rcases hc with rfl | rfl <;> (intro s h; cases h)
  cases h with
  | char => exact hc1 _ rfl
  | wide _ _ hx hpk hl =>
    cases hpk with
    | mk hb _ _ _ =>
      simp only [qMem] at hb
      split at hb
      · rename_i e; subst e; cases hb
        cases hl with
        | mk hr hb' hd =>
          cases hr
          simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
          subst hb'
          have hsz : c.size = 8 := by rcases hc with rfl | rfl <;> rfl
          rw [hsz] at hd hx
          rw [hx, qBlk_bytes] at hd
          obtain ⟨x, xs, rfl⟩ : ∃ x xs, _ = x :: xs := List.exists_cons_of_length_eq_add_one hx
          replace hx : xs.length = 7 := by simpa using hx
          rw [qBlk_set_bytes _ (by rw [fill_qBytes hx]; rfl)] at hd
          rcases hc with rfl | rfl
          · cases hd with
            | ptrIndet _ _ hi => have := fill_qBytes_ints m' (x := x) hx; rw [hi] at this; cases this
            | indet h => exact h rfl
          · cases hd with
            | fnIndet _ _ hi => have := fill_qBytes_ints m' (x := x) hx; rw [hi] at this; cases this
            | indet _ h => exact h rfl
      · cases hb
  | other _ hl hw =>
    have hcw : c.wide = true := by rcases hc with rfl | rfl <;> rfl
    obtain ⟨blk, hb, hr | hu⟩ := hw hcw trivial
    · cases hl with
      | mk hres _ _ =>
        cases hres
        simp only [qMem, ↓reduceIte, Option.some.injEq] at hb; subst hb; cases hr
    · cases hl with
      | mk hres _ _ =>
        cases hres
        simp only [qMem, ↓reduceIte, Option.some.injEq] at hb; subst hb
        have hsz : 0 < c.size := by rcases hc with rfl | rfl <;> decide
        exact hu 0 hsz rfl

/-- The memory after the pick of the byte 0: `q`'s bytes are the null
pointer's eight bytes, the first an integer. -/
def qMem0 : Mem :=
  qMem.update 0 (Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (List.replicate 8 0)))

theorem qMem0_reveal : Mem.RevealFrags qMem0 (Mem.fillUndef qBytes (List.replicate 8 0)) qMem0 := by
  have hl : Mem.LivePtr qMem0 (qMem0.norm (.addr 0)) := trivial
  have hr : Mem.RevealPtr qMem0 (qMem0.norm (.addr 0)) qMem0 := .addr
  rw [show List.replicate 8 (0 : BitVec 8) = 0 :: List.replicate 7 0 from rfl, fill_qBytes rfl]
  simp only [List.range, List.range.loop, List.map]
  exact .other (by intro p i h; cases h) <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
    .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr .nil

/-- No object is a candidate at address 0 in `qMem0`: its one block has
no address. -/
theorem qMem0_noCand : ∀ b blk a, ¬ Mem.Cand qMem0 (0 : BitVec 64).toNat b blk a := by
  rintro b blk a ⟨hb, -, -, -, ha, -⟩
  simp only [qMem0, Mem.update] at hb
  split at hb
  · cases hb; simp [Mem.setBytes, qBlk] at ha
  · simp_all [qMem]

/-- **The pick of the byte 0 reads the null pointer** (`Mem.LoadV.wide`,
`Mem.Decode.ptrInts`, `Mem.IntToPtr.none`), the value the copy may have
left, so `q == 0` can then compare equal (6.5.9p6). -/
theorem loadV_null : qMem.LoadV .ptr 1 (.blk 0 0 .whole) 0 0 qMem0.bumpAmb (.ptr (.addr 0)) := by
  refine .wide (m₁ := qMem) (v₁ := qVal qMem) (xs := List.replicate 8 0) rfl
    (.mk (.blk (blk := qBlk) rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _) rfl ?_) rfl
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ?_
  · show Mem.Decode qMem .ptr (Mem.getBytes qBlk 0 8) qMem (qVal qMem)
    rw [qBlk_bytes]; exact indet_load qMem
  · refine .mk (blk := Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (List.replicate 8 0)))
      (.blk (blk := Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (List.replicate 8 0)))
      (by simp [Mem.update]) rfl rfl (by simp [Mem.setBytes, qBlk, Chunk.size]) fun _ _ => Nat.mod_one _)
      (by simp [Mem.update]) ?_
    show Mem.Decode qMem0 .ptr (Mem.getBytes (Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (List.replicate 8 0))) 0 8) qMem0.bumpAmb (.ptr (.addr 0))
    rw [qBlk_bytes, qBlk_set_bytes _ (by rw [show List.replicate 8 (0 : BitVec 8) = 0 :: List.replicate 7 0 from rfl, fill_qBytes rfl]; rfl)]
    refine Mem.Decode.ptrInts (ints := List.replicate 8 0) (by decide) qMem0_reveal ?_ ?_
    · rw [show List.replicate 8 (0 : BitVec 8) = 0 :: List.replicate 7 0 from rfl, fill_qBytes rfl]
      simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.ptrAddr, List.range, List.range.loop, bytesOfInt]
    · have : BitVec.ofNat 64 (natOfBytes (List.replicate 8 (0 : BitVec 8))) = 0 := by decide
      rw [this]; exact .none qMem0_noCand

/-- **And at the function pointer chunk** (`Mem.Decode.fnInts`,
`Mem.IntToFunPtr.none`: no function is at address 0): `F p = 0;` with
the same bytes reads the null pointer, so `p == 0` can compare equal
(6.3.2.3p3-4, 6.5.9p6). -/
theorem fn_loadV_null : qMem.LoadV .fnPtr 1 (.blk 0 0 .whole) 0 0 qMem0 (.ptr (.addr 0)) := by
  refine .wide (m₁ := qMem) (v₁ := qVal qMem) (xs := List.replicate 8 0) rfl
    (.mk (.blk (blk := qBlk) rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _) rfl ?_) rfl
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ?_
  · show Mem.Decode qMem .fnPtr (Mem.getBytes qBlk 0 8) qMem (qVal qMem)
    rw [qBlk_bytes]
    refine Mem.Decode.fnIndet qBytes_not_whole ?_ (qBytes_no_ints qMem)
    have hl : Mem.LivePtr qMem (qMem.norm (.addr 0)) := trivial
    have hr : Mem.RevealPtr qMem (qMem.norm (.addr 0)) qMem := .addr
    simp only [qBytes, List.range, List.range.loop, List.map]
    exact .other (by intro p i h; cases h) <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
      .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr .nil
  · refine .mk (blk := Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (List.replicate 8 0)))
      (.blk (blk := Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (List.replicate 8 0)))
      (by simp [Mem.update]) rfl rfl (by simp [Mem.setBytes, qBlk, Chunk.size]) fun _ _ => Nat.mod_one _)
      (by simp [Mem.update]) ?_
    show Mem.Decode qMem0 .fnPtr (Mem.getBytes (Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (List.replicate 8 0))) 0 8) qMem0 (.ptr (.addr 0))
    rw [qBlk_bytes, qBlk_set_bytes _ (by rw [show List.replicate 8 (0 : BitVec 8) = 0 :: List.replicate 7 0 from rfl, fill_qBytes rfl]; rfl)]
    refine Mem.Decode.fnInts (ints := List.replicate 8 0) (by decide) qMem0_reveal ?_ ?_
    · rw [show List.replicate 8 (0 : BitVec 8) = 0 :: List.replicate 7 0 from rfl, fill_qBytes rfl]
      simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.ptrAddr, List.range, List.range.loop, bytesOfInt]
    · have : BitVec.ofNat 64 (natOfBytes (List.replicate 8 (0 : BitVec 8))) = 0 := by decide
      rw [this]
      refine .none fun b ⟨blk, hb, _, ho, _⟩ => ?_
      simp only [qMem0, Mem.update] at hb
      split at hb
      · cases hb; simp [Mem.setBytes, qBlk, Block.isObject] at ho
      · simp_all [qMem]

/-- A reveal of bytes whose fragments are all of bare addresses changes
nothing (`Mem.RevealPtr.addr`; such a fragment is always live). -/
theorem revealFrags_addrs {m m' : Mem} {bs : List AByte}
    (hb : ∀ b ∈ bs, (∃ a i, b = .frag (.addr a) i) ∨ ∀ p i, b ≠ .frag p i)
    (h : Mem.RevealFrags m bs m') : m' = m := by
  revert hb
  induction h with
  | nil => intro _; rfl
  | @fragLive m m₁ m₂ p i bs _ hr _ ih =>
    intro hb
    rcases hb (.frag p i) (by simp) with ⟨a, i', e⟩ | hn
    · injection e with e; subst e
      cases hr
      exact ih fun b hm => hb b (by simp [hm])
    · exact absurd rfl (hn p i)
  | @fragDead m m₁ m₂ p i bs hl _ _ ih =>
    intro hb
    rcases hb (.frag p i) (by simp) with ⟨a, i', e⟩ | hn
    · injection e with e; subst e; exact absurd trivial hl
    · exact absurd rfl (hn p i)
  | other _ _ ih => intro hb; exact ih fun b hm => hb b (by simp [hm])

/-- No object is a candidate at any address once a read has completed
`q`'s bytes, whatever they are: its one block has no address. -/
theorem qSet_noCand (bs : List AByte) (v : Nat) :
    ∀ b blk a, ¬ Mem.Cand (qMem.update 0 (Mem.setBytes qBlk 0 bs)) v b blk a := by
  rintro b blk a ⟨hb, -, -, -, ha, -⟩
  simp only [Mem.update] at hb
  split at hb
  · cases hb; simp [Mem.setBytes, qBlk] at ha
  · simp_all [qMem]

/-- **Every completion reads a pointer**: whichever byte the read picks,
the lvalue conversion of `q` (`Mem.LoadV` at `Chunk.ptr`) gives a bare
address (`Mem.Decode.ptrInts`, `Mem.IntToPtr.none`: no object has an
address in `qMem`), never `mixed` or `.undef`. With `loadV_null` and `loadV_one` below, the address
depends on the completion, as the unspecified value does in C17
(3.19.3). -/
theorem loadV_addr {al b off : Nat} {m' : Mem} {v : Val}
    (h : qMem.LoadV .ptr al (.blk 0 0 .whole) b off m' v) : ∃ a, v = .ptr (.addr a) := by
  have hnm := loadV_not_mixed (.inl rfl) h
  cases h with
  | other _ hl _ =>
    obtain ⟨bs, rfl⟩ := load_only_mixed (.inl rfl) qMem_holds hl
    exact absurd rfl (hnm bs)
  | wide _ _ hx hpk hl =>
    cases hpk with
    | mk hb _ _ _ =>
      simp only [qMem] at hb
      split at hb
      · rename_i e; subst e; cases hb
        cases hl with
        | mk hr hb' hd =>
          cases hr
          simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
          subst hb'
          have hsz : Chunk.ptr.size = 8 := rfl
          rw [hsz] at hd hx
          rw [hx, qBlk_bytes] at hd
          obtain ⟨x, xs, rfl⟩ : ∃ x xs, _ = x :: xs := List.exists_cons_of_length_eq_add_one hx
          replace hx : xs.length = 7 := by simpa using hx
          rw [qBlk_set_bytes _ (by rw [fill_qBytes hx]; rfl)] at hd
          cases hd with
          | ptrWhole hw => rw [fill_qBytes hx] at hw; simp [Mem.wholePtr] at hw
          | ptrInts _ hrv _ hi =>
            have hfr : ∀ b ∈ Mem.fillUndef qBytes (x :: xs), (∃ a i, b = .frag (.addr a) i) ∨ ∀ p i, b ≠ .frag p i := by
              rw [fill_qBytes hx]
              intro b hm
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hm
              rcases hm with rfl | ⟨i, _, rfl⟩
              · exact .inr (fun p i h => by cases h)
              · exact .inl ⟨_, _, rfl⟩
            have := revealFrags_addrs hfr hrv
            subst this
            cases hi with
            | none => exact ⟨_, rfl⟩
            | one hc => exact absurd hc (qSet_noCand _ _ _ _ _)
            | two _ hc => exact absurd hc (qSet_noCand _ _ _ _ _)
          | ptrIndet _ _ hi => exact absurd (hnm _) (fun h => h rfl)
          | indet h => exact absurd rfl h
      · cases hb

/-- The bytes a pick of `x :: xs` leaves, for seven bytes `xs`: `x` at
the indeterminate byte, the null pointer's fragments kept. -/
abbrev qFilled (x : BitVec 8) : List AByte := .int x :: (List.range 7).map (fun i => (.frag (.addr 0) (i + 1) : AByte))

/-- The memory after a pick of `x :: xs` in `m`'s block 0. -/
abbrev pickMem (m : Mem) (x : BitVec 8) (xs : List (BitVec 8)) : Mem :=
  m.update 0 (Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (x :: xs)))

/-- **A completion other than the null pointer's**: the pick of `1`
then `5`s reads the bare address 1. The kept bytes, the null pointer's
fragments, keep their value (0); only the indeterminate byte takes the
picked one. -/
theorem loadV_one : qMem.LoadV .ptr 1 (.blk 0 0 .whole) 0 0 (pickMem qMem 1 (List.replicate 7 5)).bumpAmb
    (.ptr (.addr 1)) := by
  have hf : Mem.fillUndef (Mem.getBytes qBlk 0 8) (1 :: List.replicate 7 5) = qFilled 1 := by
    simp [Mem.getBytes, qBlk, qBytes, List.range, List.range.loop, Mem.fillUndef]
  refine .wide (m₁ := qMem) (v₁ := qVal qMem) (xs := 1 :: List.replicate 7 5) rfl
    (.mk (.blk (blk := qBlk) rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _) rfl ?_) rfl
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ?_
  · show Mem.Decode qMem .ptr (Mem.getBytes qBlk 0 8) qMem (qVal qMem)
    rw [qBlk_bytes]; exact indet_load qMem
  · refine .mk (blk := Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (1 :: List.replicate 7 5)))
      (.blk (blk := Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (1 :: List.replicate 7 5)))
      (by simp [Mem.update]) rfl rfl (by simp [Mem.setBytes, qBlk, Chunk.size]) fun _ _ => Nat.mod_one _)
      (by simp [Mem.update]) ?_
    show Mem.Decode _ .ptr (Mem.getBytes (Mem.setBytes qBlk 0 (Mem.fillUndef (Mem.getBytes qBlk 0 8) (1 :: List.replicate 7 5))) 0 8) _ _
    rw [hf, qBlk_set_bytes _ rfl]
    have hl : ∀ m : Mem, Mem.LivePtr m (m.norm (.addr 0)) := fun _ => trivial
    have hr : ∀ m : Mem, Mem.RevealPtr m (m.norm (.addr 0)) m := fun _ => .addr
    refine Mem.Decode.ptrInts (ints := 1 :: List.replicate 7 0) rfl ?_ ?_ ?_
    · simp only [qFilled, List.range, List.range.loop, List.map]
      exact .other (by intro p i h; cases h) <| .fragLive (hl _) (hr _) <| .fragLive (hl _) (hr _) <|
        .fragLive (hl _) (hr _) <| .fragLive (hl _) (hr _) <| .fragLive (hl _) (hr _) <|
        .fragLive (hl _) (hr _) <| .fragLive (hl _) (hr _) .nil
    · simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.ptrAddr, List.range, List.range.loop, bytesOfInt]
    · have : BitVec.ofNat 64 (natOfBytes (1 :: List.replicate 7 (0 : BitVec 8))) = 1 := by decide
      rw [this]; exact .none (qSet_noCand _ _)

/-! #### Ambiguous completions: a reread, and a copy

`qMemA` adds two exposed objects, `int a[2]` at address 16 and `int
b[2]` at address 24, beside `q`'s block: the completion `24` spells both
`a`'s one-past address and `b`'s start, so the read converts it to an
ambiguous pointer (`Mem.IntToPtr.two`, TS 6010's two candidates) with a
fresh id (`ambNext`). The read bumps `ambNext` whatever the conversion
gives, so a reread of the same bytes, now all determinate, is a second
conversion with a fresh id, while a typed copy (`Mem.encode`, then
`Mem.Decode.ptrWhole`) keeps the id. -/

def blkA : Block := { qBlk with contents := fun _ => .int 0, addr := some 16, exposed := true }
def blkB : Block := { qBlk with contents := fun _ => .int 0, addr := some 24, exposed := true }

def qMemA : Mem :=
  { qMem with
    blocks := (fun b => if b = 0 then some qBlk else if b = 1 then some blkA else if b = 2 then some blkB else none)
    next := 3 }

theorem qMemA_fill : Mem.fillUndef (Mem.getBytes qBlk 0 8) (24 :: List.replicate 7 0) = qFilled 24 := by
  simp [Mem.getBytes, qBlk, qBytes, List.range, List.range.loop, Mem.fillUndef]

theorem qFilled_reveal (m : Mem) (x : BitVec 8) : Mem.RevealFrags m (qFilled x) m := by
  have hl : Mem.LivePtr m (m.norm (.addr 0)) := trivial
  have hr : Mem.RevealPtr m (m.norm (.addr 0)) m := .addr
  simp only [qFilled, List.range, List.range.loop, List.map]
  exact .other (by intro p i h; cases h) <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <|
    .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr <| .fragLive hl hr .nil

/-- The completion `24` converts to `a`'s one-past and `b`'s start, an
ambiguous pointer with id `m.ambNext`, in any memory whose blocks 1 and
2 are `a` and `b`. -/
theorem qMemA_two (m : Mem) (h1 : m.blocks 1 = some blkA) (h2 : m.blocks 2 = some blkB) :
    Mem.IntToPtr m (BitVec.ofNat 64 (natOfBytes (24 :: List.replicate 7 (0 : BitVec 8)))) (.amb 1 2 m.ambNext .whole) :=
  .two (by decide) ⟨h1, rfl, rfl, rfl, rfl, by decide, by decide⟩ ⟨h2, rfl, rfl, rfl, rfl, by decide, by decide⟩
    (by decide) (by decide)

theorem qFilled_ints (m : Mem) : Mem.intBytes m (qFilled 24) = some (24 :: List.replicate 7 0) := by
  simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.ptrAddr, List.range, List.range.loop, bytesOfInt]

/-- **The first read**: the pick of `24` reads the ambiguous pointer with
id `qMemA.ambNext`, and bumps `ambNext`. -/
theorem ambA_read : qMemA.LoadV .ptr 1 (.blk 0 0 .whole) 0 0 (pickMem qMemA 24 (List.replicate 7 0)).bumpAmb
    (.ptr (.amb 1 2 qMemA.ambNext .whole)) := by
  have hb : qMemA.blocks 0 = some qBlk := rfl
  refine .wide (m₁ := qMemA) (v₁ := qVal qMemA) (xs := 24 :: List.replicate 7 0) rfl
    (.mk (.blk (blk := qBlk) hb rfl rfl (by decide) fun _ _ => Nat.mod_one _) hb ?_) rfl
    (.mk hb rfl rfl ⟨0, by decide, rfl⟩) ?_
  · show Mem.Decode qMemA .ptr (Mem.getBytes qBlk 0 8) qMemA (qVal qMemA)
    rw [qBlk_bytes]; exact indet_load qMemA
  · refine .mk (blk := Mem.setBytes qBlk 0 (qFilled 24))
      (.blk (blk := Mem.setBytes qBlk 0 (qFilled 24))
      (by simp [Mem.update]; exact congrArg _ qMemA_fill) rfl rfl (by simp [Mem.setBytes, qBlk, Chunk.size]) fun _ _ => Nat.mod_one _)
      (by simp [Mem.update]; exact congrArg _ qMemA_fill) ?_
    rw [show Chunk.ptr.size = 8 from rfl, qBlk_set_bytes _ rfl]
    exact Mem.Decode.ptrInts rfl (qFilled_reveal _ _) (qFilled_ints _) (qMemA_two _ rfl rfl)

/-- **A reread gets a fresh id**: the bytes are now all determinate, so
the second read does not pick (`Mem.LoadV.ofLoad`), and its conversion
gives the ambiguous pointer with id `qMemA.ambNext + 1`, not the first
read's. -/
theorem ambA_reread :
    let m₁ := (pickMem qMemA 24 (List.replicate 7 0)).bumpAmb
    m₁.LoadV .ptr 1 (.blk 0 0 .whole) 0 0 m₁.bumpAmb (.ptr (.amb 1 2 (qMemA.ambNext + 1) .whole)) := by
  intro m₁
  have hb : m₁.blocks 0 = some (Mem.setBytes qBlk 0 (qFilled 24)) := by
    simp [m₁, pickMem, Mem.bumpAmb, Mem.update]; exact congrArg _ qMemA_fill
  refine .ofLoad (.mk (.blk hb rfl rfl (by simp [Mem.setBytes, qBlk, Chunk.size]) fun _ _ => Nat.mod_one _) hb ?_)
    (by simp) (by simp)
  show Mem.Decode m₁ .ptr (Mem.getBytes (Mem.setBytes qBlk 0 (qFilled 24)) 0 8) m₁.bumpAmb _
  rw [qBlk_set_bytes _ rfl]
  exact Mem.Decode.ptrInts rfl (qFilled_reveal _ _) (qFilled_ints _) (qMemA_two m₁ rfl rfl)

/-- **A typed copy keeps the id**: the stored pointer's bytes are one
whole pointer's, which decodes as that pointer (`Mem.Decode.ptrWhole`). -/
theorem ambA_copy (m : Mem) (i : Nat) :
    ∃ bs, Mem.encode .ptr (.ptr (.amb 1 2 i .whole)) = some bs ∧ Mem.Decode m .ptr bs m (.ptr (.amb 1 2 i .whole)) :=
  ⟨_, rfl, .ptrWhole (by simp [Mem.wholePtr, List.range, List.range.loop])⟩

/-- **`q == 0` then steps, for every completion** (`Red.ptrEq`,
`Mem.PtrEq.known`: two bare addresses), to `1` for the null pointer's
and `0` for any other (6.5.9p6): `q != 0` alike. -/
theorem addr_eq_null_steps {X : Ctx} {o : CmpOp} {a' b' : Ast.Expr} {fe : Bool} {ty : QualType} {f₁ f₂ : Footprint}
    {m : Mem} (a : BitVec 64) (ho : o = .eq ∨ o = .ne) (hnc : NoConflict [f₁, f₂]) :
    Red X (.op (.cmp o .pointer a' b' fe) ty [.val (.ptr (.addr a)) f₁, .val (.ptr (.addr 0)) f₂]) m
      (.val (.int (if (a.toNat == (0 : BitVec 64).toNat) = (o == .eq) then 1 else 0)) (f₁ ++ f₂))
      (m.observe (.addr a) (.addr 0) (a.toNat == (0 : BitVec 64).toNat)) :=
  .ptrEq ho hnc (.known trivial trivial (by intro _ _ _ _ _ ⟨h, _⟩; cases h) rfl rfl)

/-- **A truth test has a value too** (`if (q)`, `!q`, `&&`, `||`, `?:`,
`(_Bool)q`): whether the address is not 0. -/
theorem addr_truth (m : Mem) (a : BitVec 64) : truth m (.ptr (.addr a)) = some (a != 0) := rfl

/-- **And the value is passable** (`Passable`): an internal call's
argument, a return into the units. -/
theorem addr_passable (m : Mem) (a : BitVec 64) : Passable m (.ptr (.addr a)) := trivial

/-- **The `register` control**: in a block marked `register`-like
(`Block.regLike`, which the source classification `regLikeIn` sets; C17
6.3.2.1p2) the read does not pick, and gives `mixed`, as before #839. -/
def qBlkR : Block := { qBlk with regLike := true }

def qMemR : Mem := { qMem with blocks := fun b => if b = 0 then some qBlkR else none }

theorem regLike_loadV_mixed : qMemR.LoadV .ptr 1 (.blk 0 0 .whole) 0 0 qMemR (.mixed (qBytes.map qMemR.intAByte)) := by
  have hb : qMemR.blocks 0 = some qBlkR := rfl
  refine .other (fun _ h => by cases h) (.mk (.blk hb rfl rfl (by decide) fun _ _ => Nat.mod_one _) hb ?_)
    (fun _ _ => ⟨_, hb, .inl rfl⟩)
  show Mem.Decode qMemR .ptr (Mem.getBytes qBlkR 0 8) qMemR _
  have : Mem.getBytes qBlkR 0 8 = qBytes := qBlk_bytes
  rw [this]; exact indet_load qMemR

theorem qMemR_holds : HoldsQ qMemR (.blk 0 0 .whole) := by
  intro al b off blk hr hb
  cases hr with
  | blk hb' _ _ _ _ =>
    simp only [qMemR] at hb; cases hb
    simp [Mem.getBytes, qBlkR, qBlk, qBytes, List.range, List.range.loop]

/-- **And it gives `mixed` only**, at either pointer chunk: no read of the
`register`-like block picks (`Mem.PickAt` needs `regLike = false`) or
gives a determinate value. -/
theorem regLike_loadV_only_mixed {c : Chunk} (hc : c = .ptr ∨ c = .fnPtr) {al b off : Nat} {m' : Mem} {v : Val}
    (h : qMemR.LoadV c al (.blk 0 0 .whole) b off m' v) : ∃ bs, v = .mixed bs := by
  cases h with
  | char => rcases hc with h | h <;> cases h
  | wide _ _ _ hpk _ =>
    cases hpk with
    | mk hb _ hr _ =>
      simp only [qMemR] at hb
      split at hb
      · cases hb; cases hr
      · cases hb
  | other _ hl _ => exact load_only_mixed hc qMemR_holds hl

/-- **`q == 0` on it has no step** (nor `q != 0`), where C17 compares the
null pointer the copy may have left (6.5.9p6). -/
theorem indet_eq_no_step {X : Ctx} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {f₁ f₂ : Footprint}
    {m m₀ : Mem} :
    ¬ ∃ r m', Red X (.op (.cmp o .pointer a b fe) ty [.val (qVal m₀) f₁, .val (.ptr (.addr 0)) f₂]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Nor has a truth test** (`if (q)`, `!q`, `&&`, `||`, `?:`): the
mixed value has no truth value. -/
theorem indet_truth (m m₀ : Mem) : truth m (qVal m₀) = none := rfl

/-- **Nor a conversion to `_Bool`** (`_Bool t = q`). -/
theorem indet_toBool {T : Target} {P : Ast.Program} {src dst : CType} {m m₀ m' : Mem} {v' : Val} :
    ¬ Conv T P m .toBool src dst (qVal m₀) m' v' := by
  intro h
  cases h <;> simp_all [indet_truth]

/-- **Nor `*q` in `(void)&*q`**: the dereference needs a pointer
(`Red.deref`), where C17 6.5.3.2p3 cancels `&` and `*`, so that
`(void)&*q` is `(void)q`, which discards the value. -/
theorem indet_addr_deref_no_step {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {f : Footprint}
    {m m₀ : Mem} :
    ¬ ∃ r m', Red X (.op (.deref e sb) ty [.val (qVal m₀) f]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Nor its conversion to another pointer type** (`(void)(void *)q`,
`(void)(long *)q`, or an implicit one that only adds qualifiers): every
pointer conversion needs a pointer, where C17 converts the null pointer
the copy may have left to the null pointer (6.3.2.3p4). -/
theorem indet_ptr_conv_no_step {X : Ctx} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {f : Footprint} {m m₀ : Mem} :
    ¬ ∃ r m', Red X (.op (.conv .pointerToPointer e cst fe rp) ty [.val (qVal m₀) f]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | conv hc => cases hc <;> simp_all
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | contradiction | simp_all

/-- **Not passable** (`Passable`: an indeterminate value): an internal
call's argument (`ignore(q)`) or a return into the units, where C17
passes the unspecified value (6.5.2.2p4, 6.8.6.4p3). -/
theorem indet_not_passable {m m₀ : Mem} : ¬ Passable m (qVal m₀) := by
  simp [Passable, Val.Indet]

/-- **So a return of it into the units goes `wrong`** (`Step.retIndetUB`). -/
theorem indet_ret_wrong {L : Linked} {E : EnvSpec} {log : List Event} {k : Cont} {a : Act} {e : RExpr}
    {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m m₀ : Mem} :
    Step L E log (.ret (qVal m₀) k a (.internal e c k' a' :: stk) m) none .wrong :=
  Step.retIndetUB indet_not_passable

/-- **No ABI form at a pointer type** (`ToAbi.ptr` needs a pointer): a
foreign call's argument. -/
theorem indet_no_toAbi {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m₀ m' : Mem} {q : QualType}
    {a : AbiVal} : ¬ ToAbi T cs es m (.pointer q) (qVal m₀) m' a := by
  intro h
  cases h

/-- **So no ABI argument list holding it** (a fixed or a variadic
argument of a foreign call). -/
theorem indet_no_toAbiList {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m₀ m' : Mem}
    {q : QualType} {vs : List (CType × Val)} {as : List AbiVal} :
    ¬ ToAbiList T cs es m ((.pointer q, qVal m₀) :: vs) m' as := by
  intro h
  cases h with
  | cons ha _ => exact indet_no_toAbi ha

/-- **Nor a return of it to the environment** (`ToAbiRet`). -/
theorem indet_no_toAbiRet {L : Linked} {cs : Array Composite} {es : Array EnumInfo} {m m₀ m' : Mem}
    {q : QualType} {r : Option AbiVal} : ¬ ToAbiRet L cs es m (.pointer q) (qVal m₀) m' r := by
  intro h
  cases h with
  | val ha => exact indet_no_toAbi ha

/-- **`q += n` reads by a pick too, since #839** (`Red.ptrCompound`,
`Mem.LoadV`), but in `qMem` every completion is a bare address
(`loadV_addr`), which points into no object, so no arithmetic on it
steps (`Mem.PtrAdd`, C17 6.5.6p8): no step, for every completion. The
positive witnesses, a completion into an array, are in
`SemTestsPtrRMWIndet`. -/
theorem ptrCompound_no_step {X : Ctx} {l : Ast.Expr} {i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType}
    {n : Int} {f₁ f₂ : Footprint} :
    ¬ ∃ r m', Red X (.op (.ptrCompoundAssign l i sz sub) ty [.loc (.blk 0 0 .whole) f₁, .val (.int n) f₂]) qMem r m' := by
  rintro ⟨r, m', h⟩
  generalize he : RExpr.op (.ptrCompoundAssign l i sz sub) ty [.loc (.blk 0 0 .whole) f₁, .val (.int n) f₂] = e at h
  generalize hm : qMem = m at h
  induction h with
  | ptrCompound _ _ _ hl hpa =>
    cases he; subst hm
    obtain ⟨a, ha⟩ := loadV_addr hl
    cases ha
    cases hpa
  | defer _ _ _ _ _ _ _ _ ih => exact ih he hm
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all; done)

/-- **Nor `q++`, `++q`, `q--`, `--q`** (`Red.ptrIncDec`), likewise
(6.5.2.4, 6.5.3.1, 6.5.6p8). -/
theorem ptrIncDec_no_step {X : Ctx} {pre inc : Bool} {l : Ast.Expr} {sz : Nat} {ty : QualType}
    {fp : Footprint} :
    ¬ ∃ r m', Red X (.op (.ptrIncDec pre inc l sz) ty [.loc (.blk 0 0 .whole) fp]) qMem r m' := by
  rintro ⟨r, m', h⟩
  generalize he : RExpr.op (.ptrIncDec pre inc l sz) ty [.loc (.blk 0 0 .whole) fp] = e at h
  generalize hm : qMem = m at h
  induction h with
  | ptrIncDec _ _ hl hpa =>
    cases he; subst hm
    obtain ⟨a, ha⟩ := loadV_addr hl
    cases ha
    cases hpa
  | defer _ _ _ _ _ _ _ _ ih => exact ih he hm
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all; done)

end VerifiedCC.C.SemTestsPtrIndet
