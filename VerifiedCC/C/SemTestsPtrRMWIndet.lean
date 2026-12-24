/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsVolatile

/-!
# Regression tests of the C semantics: a pointer read-modify-write of a pointer holding an indeterminate byte (c17-155)

`unsigned char a[512]; unsigned char *p = &a[0]; unsigned char byte;
__builtin_memcpy(&p, &byte, 1); p++;`, with `a` exposed (its address is
known: `a` lives at 4096, `0x1000`, here) and `byte`'s address taken, so
C17 6.3.2.1p2 does not apply. The copy leaves `p`'s low byte
indeterminate, and its other seven bytes those of `&a[0]` (3.19.2-3,
6.2.6.1p4-5). Since #839's third stage the read inside `p++`, `p += n`
and the other pointer read-modify-writes picks the byte (`Mem.LoadV`, in
`Red.ptrCompound`, `Red.ptrIncDec` and their volatile forms, `VolRMW`),
as the lvalue read does since the second stage, and every completion
reads the integer-to-pointer conversion of the address it spells: `&a[x]`
for the picked byte `x`, an element of the first 256 (docs/C-SEMANTICS.md,
`c17-155`).

* `qm_loadV`, `qm_loadV_only`: the read picks, gives `&a[x]` for each
  completion `x`, and only so;
* `inc_steps`, `add_steps`: `p++`, `++p` and `p += 1` step for every
  completion, `p` then pointing to `a[x + 1]` (6.5.6p8: in the array or
  one past it, 6.5.2.4p2, 6.5.3.1p2, 6.5.16.2p3), which a reload reads
  (`stored_load`); `inc_picked_steps`, `add_picked_steps`: in the memory
  of any pick, where `RedUB.picked` judges them, a step exists;
* `dec_ub`: `p--` is undefined (`RedUB.picked`): the completion `0`
  reads `&a[0]`, and `p - 1` then points before `a` (6.5.6p8,
  `dec_pick0_no_step`); every other completion steps (`dec_steps`), so
  the update is undefined for some choice the implementation may make,
  and C17 leaves the choice to it;
* `inc_defers`: `p++`'s store may be left pending (`Red.defer`), with
  its value the completion read, and `p` holds `&a[x + 1]` once it is
  made;
* of a `volatile` `p`: `vol_read_picks`, a read picks and its event has
  the completion's address; `vol_inc_events`, `p++` makes its read
  event, with the completion's address, then its write event, and `p`
  then holds `&a[x + 1]` (`vol_add_events`, `vol_vm_inc_events`,
  `vol_vm_add_events` likewise, and `vol_dec_events`, `vol_sub_events`
  for a completion but `0`); `vol_dec_wrong`, `p--` with the completion
  `0` makes the read event, with `a`'s address, then goes `wrong`, with
  no write (`Step.volRMWUB`, `RevealPick.pick`, `vol_dec_pick0_no_step`;
  `vol_sub_wrong`, `vol_vm_dec_wrong`, `vol_vm_sub_wrong` likewise).
-/

namespace VerifiedCC.C.SemTestsPtrRMWIndet

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem
open VerifiedCC.C.SemTestsVolatile

variable {P : LeanCFrontend.Ast.Program}

/-! ### Helpers

Copies of `SemTestsVolRMW`'s and `SemTestsCompoundCall`'s, so that this
file imports neither (their tests use the pointer read-modify-write
rules, so a mutation of those rules would be rejected there first).
`SemTestsVolatile`, which it imports, exercises pointer
read-modify-writes only through `RedUB.volObj`, which the mutations
here leave alone. -/

theorem noClash_nil (t : Touch) : ¬ WriteClash [] t := by rintro ⟨x, hx, -⟩; simp at hx

/-- Footprints of reads only do not conflict. -/
theorem noConflict_reads (fs : List Footprint) (h : ∀ f ∈ fs, ∀ t ∈ f, t.write = false) : NoConflict fs := by
  rintro i j f g - hf hg ⟨x, hx, y, hy, -, hw⟩
  have h₁ := h f (List.mem_of_getElem? hf) x hx
  have h₂ := h g (List.mem_of_getElem? hg) y hy
  rcases hw with hw | hw <;> simp_all

/-- The conflict check of a compound assignment holds when its read,
taken as part of the left operand, conflicts with nothing in the right
one. -/
theorem compoundNC_of {f₁ f₂ : Footprint} {t : Touch} (h : NoConflict [f₁ ++ [t], f₂]) :
    CompoundNoConflict f₁ t f₂ := by
  refine ⟨fun i j f g hij hf hg ⟨x, hx, y, hy, hs⟩ => ?_, ?_⟩
  · match i, j, hf, hg with
    | 0, 1, hf, hg =>
      cases hf; cases hg; exact h 0 1 _ _ (by decide) rfl rfl ⟨x, List.mem_append_left _ hx, y, hy, hs⟩
    | 1, 0, hf, hg =>
      cases hf; cases hg; exact h 1 0 _ _ (by decide) rfl rfl ⟨x, hx, y, List.mem_append_left _ hy, hs⟩
    | 0, 0, _, _ => exact hij rfl
    | 1, 1, _, _ => exact hij rfl
    | _ + 2, _, hf, _ => cases hf
    | _, _ + 2, _, hg => cases hg
  · rintro ⟨x, hx, y, hy, hs⟩
    simp only [List.mem_singleton] at hx; subst hx
    exact h 0 1 _ _ (by decide) rfl rfl ⟨_, by simp, y, (List.mem_filter.1 hy).1, hs⟩

/-- A pointer `LoadV` through `.blk b₀ off₀` of bytes none of which is
`.undef` makes no pick: it is the `Load`. -/
theorem loadV_ptr_noPick {m m' : Mem} {al : Nat} {b₀ off₀ : Nat} {s : PtrSub} {b off : Nat} {v : Val}
    (h : m.LoadV .ptr al (.blk b₀ off₀ s) b off m' v)
    (hw : ∀ blk, m.blocks b₀ = some blk → ∀ i < 8, blk.contents (off₀ + i) ≠ .undef) :
    m.Load .ptr al (.blk b₀ off₀ s) b off m' v := by
  cases h with
  | wide _ hl₁ hx hp _ =>
    cases hl₁ with
    | mk hr _ _ =>
      cases hr
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        exact absurd hu (hw _ hb i (by rw [hx] at hi; exact hi))
  | other _ hl => exact hl

theorem touched_get_le : ∀ (kids : List RExpr) (i : Nat) (k : RExpr), kids[i]? = some k →
    k.touched.length ≤ (touchedList kids).length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; subst h; simp [touchedList]
  | _ :: ks, i + 1, k, h => by
    simp at h; have := touched_get_le ks i k h; simp [touchedList]; omega

theorem touched_two_le : ∀ (kids : List RExpr) (i j : Nat) (ki kj : RExpr), i ≠ j → kids[i]? = some ki →
    kids[j]? = some kj → ki.touched.length + kj.touched.length ≤ (touchedList kids).length
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, 0, 0, _, _, h, _, _ => absurd rfl h
  | _ :: ks, 0, j + 1, _, kj, _, hi, hj => by
    simp at hi hj; subst hi; have := touched_get_le ks j kj hj; simp [touchedList]; omega
  | _ :: ks, i + 1, 0, ki, _, _, hi, hj => by
    simp at hi hj; subst hj; have := touched_get_le ks i ki hi; simp [touchedList]; omega
  | _ :: ks, i + 1, j + 1, ki, kj, h, hi, hj => by
    simp at hi hj
    have := touched_two_le ks i j ki kj (fun e => h (by rw [e])) hi hj
    simp [touchedList]; omega

theorem plug_touched_le {e n ty kids r' e'} (h : Plug e (.op n ty kids) r' e') :
    (touchedList kids).length ≤ e.touched.length := by
  generalize hr : RExpr.op n ty kids = r at h
  induction h with
  | here => subst hr; simp [RExpr.touched]
  | kid hk _ ih => have := touched_get_le _ _ _ hk; have := ih hr; simp [RExpr.touched]; omega
  | seqd _ ih => have := ih hr; simp [RExpr.touched]; omega
  | pend _ ih => have := ih hr; simp [RExpr.touched]; omega

/-- An expression that has made at most one access has no unsequenced
conflict. -/
theorem noConflict_le1 (e : RExpr) (h : e.touched.length ≤ 1) : ¬ ExprConflict e := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩
  have h1 := touched_two_le kids i j ki kj hij (unseqKids_getElem? hi) (unseqKids_getElem? hj)
  have h2 := plug_touched_le hp
  have := List.length_pos_of_mem hx
  have := List.length_pos_of_mem hy
  omega

/-! ### The fixture -/

def ucTy : QualType := SemTests.fxQ .uchar
/-- `unsigned char *`. -/
def ucPtrTy : QualType := .mk (.pointer ucTy) {} none
/-- `unsigned char * volatile`. -/
def vucPtrTy : QualType := .mk (.pointer ucTy) { volatile := true } none

/-- `&a[0]`. -/
def pA : Ptr := .blk 1 0 .whole

/-- `p`'s bytes after the copy: the indeterminate byte, then fragments 1
to 7 of `&a[0]`. -/
def pBytes : Nat → AByte := fun i => if i = 0 then .undef else .frag pA i

/-- `p`'s object, an `unsigned char *`, revealed at 16, not exposed. -/
def blkQ : Block :=
  { size := 8, align := 8, contents := pBytes, alive := true, addr := some 16, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := SemTests.fixTy ucPtrTy }

/-- `unsigned char a[512]`, exposed, at 4096. -/
def blkA : Block :=
  { size := 512, align := 16, contents := zeros, alive := true, addr := some 4096, exposed := true, born := 0,
    died := none, kind := .object true, owner := .unit, ty := SemTests.fixTy (SemTests.fxArr ucTy 512) }

def qm : Mem :=
  { blocks := fun b => if b = 0 then some blkQ else if b = 1 then some blkA else none, next := 2, clock := 1,
    retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The bytes a pick of `x` leaves: `x`, then `&a[0]`'s fragments 1 to 7,
kept. -/
abbrev qFill (x : BitVec 8) : List AByte := .int x :: (List.range 7).map (fun i => (.frag pA (i + 1) : AByte))

/-- The memory after the pick of `x`. -/
abbrev pickM (x : BitVec 8) : Mem := qm.update 0 (Mem.setBytes blkQ 0 (qFill x))

theorem blkQ_bytes :
    Mem.getBytes blkQ 0 8 = .undef :: (List.range 7).map (fun i => (.frag pA (i + 1) : AByte)) := by
  simp [Mem.getBytes, blkQ, pBytes, List.range, List.range.loop]

theorem fill_q {x : BitVec 8} {ys : List (BitVec 8)} (hy : ys.length = 7) :
    Mem.fillUndef (Mem.getBytes blkQ 0 (x :: ys).length) (x :: ys) = qFill x := by
  match ys, hy with
  | [_, _, _, _, _, _, _], _ => rw [show (_ :: [_, _, _, _, _, _, _] : List (BitVec 8)).length = 8 from rfl, blkQ_bytes]; rfl

theorem set_q (x : BitVec 8) : Mem.getBytes (Mem.setBytes blkQ 0 (qFill x)) 0 8 = qFill x := by
  simp [Mem.getBytes, Mem.setBytes, List.range, List.range.loop]

theorem pickM_b0 (x : BitVec 8) : (pickM x).blocks 0 = some (Mem.setBytes blkQ 0 (qFill x)) := by
  simp [Mem.update]

theorem pickM_b1 (x : BitVec 8) : (pickM x).blocks 1 = some blkA := by
  simp [Mem.update, qm]

/-- The pick of `x :: ys` in `p`'s object (`Mem.PickAt`). -/
theorem pickAt_q (x : BitVec 8) {ys : List (BitVec 8)} (hy : ys.length = 7) :
    qm.PickAt 0 0 (x :: ys) (pickM x) := by
  have := Mem.PickAt.mk (m := qm) (b := 0) (off := 0) (xs := x :: ys) (blk := blkQ) rfl rfl rfl
    ⟨0, by simp, rfl⟩
  rwa [fill_q hy] at this

/-- **A pick leaves the memory of one of the completions**: the picked
byte, then the kept fragments. -/
theorem pickAt_q_inv {xs : List (BitVec 8)} {m₁ : Mem} (hx : xs.length = 8)
    (h : qm.PickAt 0 0 xs m₁) : ∃ x, m₁ = pickM x := by
  obtain ⟨x, ys, rfl⟩ : ∃ x ys, xs = x :: ys := List.exists_cons_of_length_eq_add_one hx
  cases h with
  | mk hb _ _ _ =>
    simp only [qm, ↓reduceIte, Option.some.injEq] at hb; subst hb
    exact ⟨x, by rw [fill_q (by simpa using hx)]⟩

/-! ### The completed bytes read as `&a[x]` -/

/-- A reveal of bytes whose fragments are all of `&a[0]`, in a memory
where `a` is live with its address, changes nothing. -/
theorem revealFrags_pA {m m' : Mem} {bs : List AByte} (hA : m.blocks 1 = some blkA)
    (hb : ∀ b ∈ bs, b = .frag pA 0 ∨ (∃ i, b = .frag pA i) ∨ ∀ p i, b ≠ .frag p i)
    (h : Mem.RevealFrags m bs m') : m' = m := by
  revert hb hA
  induction h with
  | nil => intros; rfl
  | @fragLive m m₁ m₂ p i bs hl hr _ ih =>
    intro hA hb
    have hp : p = pA := by
      rcases hb (.frag p i) (by simp) with e | ⟨_, e⟩ | hn
      · injection e
      · injection e
      · exact absurd rfl (hn p i)
    subst hp
    cases hr with
    | blk hr =>
      cases hr with
      | known => exact ih hA fun b hm => hb b (by simp [hm])
      | fresh hb' _ ha => rw [hA] at hb'; cases hb'; cases ha
  | @fragDead m m₁ m₂ p i bs hl _ _ ih =>
    intro hA hb
    have hp : p = pA := by
      rcases hb (.frag p i) (by simp) with e | ⟨_, e⟩ | hn
      · injection e
      · injection e
      · exact absurd rfl (hn p i)
    subst hp
    exact absurd (show m.isAlive 1 by simp [Mem.isAlive, hA, blkA]) hl
  | other _ _ ih => intro hA hb; exact ih hA fun b hm => hb b (by simp [hm])

theorem qFill_frags (x : BitVec 8) : ∀ b ∈ qFill x, b = .frag pA 0 ∨ (∃ i, b = .frag pA i) ∨ ∀ p i, b ≠ .frag p i := by
  intro b hm
  simp only [qFill, List.mem_cons, List.mem_map, List.mem_range] at hm
  rcases hm with rfl | ⟨i, _, rfl⟩
  · exact .inr (.inr fun p i h => by cases h)
  · exact .inr (.inl ⟨_, rfl⟩)

theorem qFill_ints (m : Mem) (hA : m.blocks 1 = some blkA) (x : BitVec 8) :
    Mem.intBytes m (qFill x) = some [x, 16, 0, 0, 0, 0, 0, 0] := by
  simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, pA, hA, blkA, List.range, List.range.loop, bytesOfInt]

theorem qFill_nat (x : BitVec 8) : (BitVec.ofNat 64 (natOfBytes [x, 16, 0, 0, 0, 0, 0, 0])).toNat = 4096 + x.toNat := by
  have := x.isLt
  simp [natOfBytes]
  omega

/-- The only exposed live object at an address is `a`. -/
theorem cand_a {x : BitVec 8} {v b : Nat} {blk : Block} {a : Nat} :
    Mem.Cand (pickM x) v b blk a → b = 1 ∧ blk = blkA ∧ a = 4096 := by
  rintro ⟨hb, -, -, he, ha, -⟩
  simp only [Mem.update, qm] at hb
  split at hb
  · cases hb; simp [Mem.setBytes, blkQ] at he
  · split at hb
    · rename_i e; subst e; cases hb; simp [blkA] at ha; exact ⟨rfl, rfl, ha.symm⟩
    · cases hb

/-- **The completion `x` reads `&a[x]`** (`Mem.Decode.ptrInts`,
`Mem.IntToPtr.one`), and only it: the bytes are now all determinate, so
there is no pick left. -/
theorem pick_load {x : BitVec 8} :
    (pickM x).Load .ptr 8 (.blk 0 0 .whole) 0 0 (pickM x).bumpAmb (.ptr (.blk 1 x.toNat .whole)) := by
  refine .mk (.blk (pickM_b0 x) rfl rfl (by simp [Mem.setBytes, blkQ, Chunk.size]) (aligned0 (pickM_b0 x) rfl (by decide)))
    (pickM_b0 x) ?_
  show Mem.Decode (pickM x) .ptr (Mem.getBytes (Mem.setBytes blkQ 0 (qFill x)) 0 8) _ _
  rw [set_q]
  have hc : Mem.Cand (pickM x) (BitVec.ofNat 64 (natOfBytes [x, 16, 0, 0, 0, 0, 0, 0])).toNat 1 blkA 4096 := by
    have := x.isLt
    refine ⟨pickM_b1 x, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> rw [qFill_nat] <;> simp [blkA] <;> omega
  have hp := Mem.IntToPtr.one hc (fun b' blk' a' h => (cand_a h).1)
  rw [qFill_nat, show 4096 + x.toNat - 4096 = x.toNat by omega] at hp
  have hr : Mem.RevealFrags (pickM x) (qFill x) (pickM x) := by
    have hl : Mem.LivePtr (pickM x) ((pickM x).norm pA) := by simp [Mem.LivePtr, Mem.norm, pA, Mem.isAlive, pickM_b1, blkA]
    have hv : Mem.RevealPtr (pickM x) ((pickM x).norm pA) (pickM x) := .blk (.known (pickM_b1 x) rfl rfl)
    simp only [qFill, List.range, List.range.loop, List.map]
    exact .other (by intro p i h; cases h) <| .fragLive hl hv <| .fragLive hl hv <| .fragLive hl hv <|
      .fragLive hl hv <| .fragLive hl hv <| .fragLive hl hv <| .fragLive hl hv .nil
  exact Mem.Decode.ptrInts rfl hr (qFill_ints _ (pickM_b1 x) x) hp

theorem pick_load_inv {x : BitVec 8} {al b off : Nat} {m' : Mem} {v : Val}
    (h : (pickM x).Load .ptr al (.blk 0 0 .whole) b off m' v) :
    b = 0 ∧ off = 0 ∧ m' = (pickM x).bumpAmb ∧ v = .ptr (.blk 1 x.toNat .whole) := by
  cases h with
  | mk hr hb hd =>
    cases hr
    rw [pickM_b0] at hb; cases hb
    simp only [Mem.commit, Chunk.size] at hd
    rw [set_q] at hd
    refine ⟨rfl, rfl, ?_⟩
    cases hd with
    | ptrWhole hw => simp [Mem.wholePtr] at hw
    | ptrInts _ hrv hi hp =>
      have := revealFrags_pA (pickM_b1 x) (qFill_frags x) hrv
      subst this
      rw [qFill_ints _ (pickM_b1 x)] at hi; cases hi
      refine ⟨rfl, ?_⟩
      cases hp with
      | none hn =>
        have := x.isLt
        exact absurd ⟨pickM_b1 x, rfl, rfl, rfl, rfl, by rw [qFill_nat]; omega, by rw [qFill_nat]; simp [blkA]; omega⟩ (hn 1 blkA 4096)
      | one hc _ =>
        obtain ⟨rfl, rfl, rfl⟩ := cand_a hc
        rw [qFill_nat, show 4096 + x.toNat - 4096 = x.toNat by omega]
      | two hne h₁ h₂ => exact absurd ((cand_a h₁).1.trans (cand_a h₂).1.symm) hne
    | ptrIndet _ hrv hi =>
      have := revealFrags_pA (pickM_b1 x) (qFill_frags x) hrv
      subst this
      rw [qFill_ints _ (pickM_b1 x)] at hi; cases hi
    | indet h => exact absurd rfl h

/-- No byte of `p` is indeterminate once picked, so a read of the picked
memory picks nothing (`Mem.LoadV`, `Mem.PickAt` needs an `.undef`
byte). -/
theorem pick_loadV_inv {x : BitVec 8} {al b off : Nat} {m' : Mem} {v : Val}
    (h : (pickM x).LoadV .ptr al (.blk 0 0 .whole) b off m' v) :
    b = 0 ∧ off = 0 ∧ m' = (pickM x).bumpAmb ∧ v = .ptr (.blk 1 x.toNat .whole) := by
  refine pick_load_inv (loadV_ptr_noPick h fun blk hb i hi => ?_)
  rw [pickM_b0] at hb; cases hb
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Mem.setBytes, List.range, List.range.loop]

theorem pick_loadV {x : BitVec 8} :
    (pickM x).LoadV .ptr 8 (.blk 0 0 .whole) 0 0 (pickM x).bumpAmb (.ptr (.blk 1 x.toNat .whole)) :=
  .ofLoad pick_load (by simp)

/-- The read of `p` before the pick: `mixed`, the raw decode
(`Mem.Decode.ptrIndet`). -/
theorem qm_load :
    qm.Load .ptr 8 (.blk 0 0 .whole) 0 0 qm (.mixed ((Mem.getBytes blkQ 0 8).map qm.intAByte)) := by
  refine .mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl ?_
  have hl : Mem.LivePtr qm (qm.norm pA) := by simp [Mem.LivePtr, Mem.norm, pA, Mem.isAlive, qm, blkA]
  have hv : Mem.RevealPtr qm (qm.norm pA) qm := .blk (.known rfl rfl rfl)
  show Mem.Decode qm .ptr (Mem.getBytes blkQ 0 8) qm _
  refine Mem.Decode.ptrIndet (by rw [blkQ_bytes]; rfl) ?_ (by rw [blkQ_bytes]; simp [Mem.intBytes, Mem.intByte])
  rw [blkQ_bytes]
  simp only [List.range, List.range.loop, List.map]
  exact .other (by intro p i h; cases h) <| .fragLive hl hv <| .fragLive hl hv <| .fragLive hl hv <|
    .fragLive hl hv <| .fragLive hl hv <| .fragLive hl hv <| .fragLive hl hv .nil

/-- **The read of `p` picks, and the completion `x` reads `&a[x]`**
(`Mem.LoadV.wide`). -/
theorem qm_loadV (x : BitVec 8) :
    qm.LoadV .ptr 8 (.blk 0 0 .whole) 0 0 (pickM x).bumpAmb (.ptr (.blk 1 x.toNat .whole)) :=
  .wide (xs := x :: List.replicate 7 0) rfl (qm_load) rfl (pickAt_q x rfl) pick_load

/-- **And only so**: every read of `p` picks some `x` and reads `&a[x]`,
a pointer into `a`'s first 256 bytes. -/
theorem qm_loadV_only {al b off : Nat} {m' : Mem} {v : Val}
    (h : qm.LoadV .ptr al (.blk 0 0 .whole) b off m' v) :
    ∃ x : BitVec 8, b = 0 ∧ off = 0 ∧ m' = (pickM x).bumpAmb ∧ v = .ptr (.blk 1 x.toNat .whole) := by
  cases h with
  | wide _ hl₁ hx hp hl =>
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ off = 0 := by
      cases hl₁ with
      | mk hr _ _ => cases hr; exact ⟨rfl, rfl⟩
    obtain ⟨x, rfl⟩ := pickAt_q_inv hx hp
    exact ⟨x, pick_load_inv hl⟩
  | other _ hl hw =>
    obtain ⟨blk, hb, hr | hu⟩ := hw rfl (by
      cases hl with
      | mk hr hb hd =>
        cases hr
        simp only [qm, ↓reduceIte, Option.some.injEq] at hb; subst hb
        simp only [Mem.commit, Chunk.size] at hd
        rw [blkQ_bytes] at hd
        cases hd with
        | ptrWhole hw' => simp [Mem.wholePtr] at hw'
        | ptrInts _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi
        | ptrIndet => trivial
        | indet h => exact absurd rfl h)
    · cases hl with
      | mk hres _ _ =>
        cases hres
        simp only [qm, ↓reduceIte, Option.some.injEq] at hb; subst hb; cases hr
    · cases hl with
      | mk hres _ _ =>
        cases hres
        simp only [qm, ↓reduceIte, Option.some.injEq] at hb; subst hb
        exact absurd rfl (hu 0 (by decide))

/-! ### `p++`, `++p`, `p += 1`: defined for every completion -/

def incR (pre inc : Bool) (t : QualType) : RExpr :=
  .op (.ptrIncDec pre inc (lv t) 1) ucPtrTy [.loc (.blk 0 0 .whole) []]
def addR (sub : Bool) (n : Int) (t : QualType) : RExpr :=
  .op (.ptrCompoundAssign (lv t) (rv intTy) 1 sub) ucPtrTy [.loc (.blk 0 0 .whole) [], .val (.int n) []]

theorem ptrAdd_a {m : Mem} (hA : m.blocks 1 = some blkA) {k : Nat} {d : Int} (h0 : 0 ≤ (k : Int) + d)
    (h1 : (k : Int) + d ≤ 512) (hk : k ≤ 512) :
    m.PtrAdd (m.norm (.blk 1 k .whole)) d (.blk 1 ((k : Int) + d).toNat .whole) :=
  .blk hA rfl rfl hk h0 h1

/-- The memory after the store of `q` into `p`, following the pick of
`x`. -/
abbrev storedM (x : BitVec 8) (q : Ptr) : Mem :=
  (pickM x).bumpAmb.update 0 (Mem.setBytes (Mem.setBytes blkQ 0 (qFill x)) 0 ((List.range 8).map (fun i => (.frag q i : AByte))))

theorem store_q (x : BitVec 8) (q : Ptr) :
    (pickM x).bumpAmb.Store .ptr 8 (.blk 0 0 .whole) (.ptr q) 0 0 (storedM x q) := by
  have hb : (pickM x).bumpAmb.blocks 0 = some (Mem.setBytes blkQ 0 (qFill x)) := by simp [Mem.bumpAmb, Mem.update]
  exact .mk (.blk hb rfl rfl (by simp [Mem.setBytes, blkQ, Chunk.size]) (aligned0 hb rfl (by decide))) hb
    (VerifiedCC.C.Block.writableBytes_of_constFree (by exact (by decide : blkQ.isWritable = true))
      (by exact (by decide +kernel : blkQ.constFree = true)) _ _) rfl

/-- **`p` then holds `q`**: a reload reads it whole. -/
theorem stored_load (x : BitVec 8) (q : Ptr) :
    (storedM x q).Load .ptr 8 (.blk 0 0 .whole) 0 0 (storedM x q) (.ptr q) := by
  have hb : (storedM x q).blocks 0 = some (Mem.setBytes (Mem.setBytes blkQ 0 (qFill x)) 0 ((List.range 8).map (fun i => (.frag q i : AByte)))) := by
    simp [Mem.update]
  refine .mk (.blk hb rfl rfl (by simp [Mem.setBytes, blkQ, Chunk.size]) (aligned0 hb rfl (by decide))) hb (.ptrWhole ?_)
  simp [Mem.getBytes, Mem.setBytes, Mem.wholePtr, Chunk.size, List.range, List.range.loop]

/-- The footprint of `p`'s read and write. -/
abbrev rmwFp (m : Mem) : Footprint :=
  [⟨false, 0, 0, 8, false, false, MemberRepr m 0 0 (lv ucPtrTy), touchKindAt m 0 0 .ptr (lv ucPtrTy)⟩,
    ⟨true, 0, 0, 8, false, false, MemberRepr m 0 0 (lv ucPtrTy), touchKindAt m 0 0 .ptr (lv ucPtrTy)⟩]

/-- **`p++` and `++p` step for every completion `x`**: the value is
`&a[x]` (postfix) or `&a[x + 1]` (prefix), and `p` then holds `&a[x +
1]`, in `a` or one past it (C17 6.5.6p8, 6.5.2.4p2, 6.5.3.1p2). -/
theorem inc_steps (a : Act) (pre : Bool) (x : BitVec 8) :
    Red ⟨L, a⟩ (incR pre true ucPtrTy) qm
      (.val (.ptr (if pre then .blk 1 (x.toNat + 1) .whole else .blk 1 x.toNat .whole)) (rmwFp qm))
      (storedM x (.blk 1 (x.toNat + 1) .whole)) := by
  have := x.isLt
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := 1) (by simp [Mem.bumpAmb, Mem.update, qm])
    (by omega) (by omega) (by omega)
  rw [show ((x.toNat : Int) + 1).toNat = x.toNat + 1 by omega] at hpa
  exact .ptrIncDec (al := 8) (b := 0) (off := 0) rfl rfl (qm_loadV x) hpa (store_q x _) (noClash_nil _)

/-- **`p += 1` likewise**: its value is `&a[x + 1]`, which `p` then
holds (6.5.16.2p3). -/
theorem add_steps (a : Act) (x : BitVec 8) :
    ∃ fp, Red ⟨L, a⟩ (addR false 1 ucPtrTy) qm (.val (.ptr (.blk 1 (x.toNat + 1) .whole)) fp)
      (storedM x (.blk 1 (x.toNat + 1) .whole)) := by
  have := x.isLt
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := 1) (by simp [Mem.bumpAmb, Mem.update, qm])
    (by omega) (by omega) (by omega)
  rw [show ((x.toNat : Int) + 1).toNat = x.toNat + 1 by omega] at hpa
  exact ⟨_, .ptrCompound (al := 8) (b := 0) (off := 0) rfl rfl (compoundNC_of (noConflict_reads _ (by decide)))
    (qm_loadV x) hpa (store_q x _) (noClash_nil _)⟩

/-- **In the memory of any pick, `p++` steps** (`RedUB.picked` judges the
redex there): the read then picks nothing and reads the completion. -/
theorem inc_picked_steps (a : Act) (pre : Bool) {xs : List (BitVec 8)} {m₁ : Mem} (hx : xs.length = 8)
    (hp : qm.PickAt 0 0 xs m₁) : ∃ r m', Red ⟨L, a⟩ (incR pre true ucPtrTy) m₁ r m' := by
  obtain ⟨x, rfl⟩ := pickAt_q_inv hx hp
  have := x.isLt
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := 1) (by simp [Mem.bumpAmb, Mem.update, qm])
    (by omega) (by omega) (by omega)
  exact ⟨_, _, .ptrIncDec (al := 8) (b := 0) (off := 0) rfl rfl pick_loadV hpa (store_q x _) (noClash_nil _)⟩

/-- `p += 1` likewise. -/
theorem add_picked_steps (a : Act) {xs : List (BitVec 8)} {m₁ : Mem} (hx : xs.length = 8)
    (hp : qm.PickAt 0 0 xs m₁) : ∃ r m', Red ⟨L, a⟩ (addR false 1 ucPtrTy) m₁ r m' := by
  obtain ⟨x, rfl⟩ := pickAt_q_inv hx hp
  have := x.isLt
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := 1) (by simp [Mem.bumpAmb, Mem.update, qm])
    (by omega) (by omega) (by omega)
  exact ⟨_, _, .ptrCompound (al := 8) (b := 0) (off := 0) rfl rfl (compoundNC_of (noConflict_reads _ (by simp)))
    pick_loadV hpa (store_q x _) (noClash_nil _)⟩

/-! ### `p--`: undefined, for the completion `0` -/

/-- **`p--` steps for every completion but `0`**: `p` then holds `&a[x -
1]`. -/
theorem dec_steps (a : Act) (x : BitVec 8) (hx : x ≠ 0) :
    ∃ fp, Red ⟨L, a⟩ (incR false false ucPtrTy) qm (.val (.ptr (.blk 1 x.toNat .whole)) fp)
      (storedM x (.blk 1 (x.toNat - 1) .whole)) := by
  have := x.isLt
  have h0 : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hx
    · exact h
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := -1) (by simp [Mem.bumpAmb, Mem.update, qm])
    (by omega) (by omega) (by omega)
  rw [show ((x.toNat : Int) + -1).toNat = x.toNat - 1 by omega] at hpa
  exact ⟨_, .ptrIncDec (al := 8) (b := 0) (off := 0) rfl rfl (qm_loadV x) hpa (store_q x _) (noClash_nil _)⟩

/-- In the memory of the pick of `0`, `p--` has no step: the read gives
`&a[0]`, and `&a[0] - 1` points before `a` (`Mem.PtrAdd`, 6.5.6p8). -/
theorem dec_pick0_no_step (a : Act) : ¬ ∃ r m', Red ⟨L, a⟩ (incR false false ucPtrTy) (pickM 0) r m' := by
  rintro ⟨r, m', h⟩
  generalize he : incR false false ucPtrTy = e at h
  generalize hm : pickM 0 = m at h
  induction h with
  | ptrIncDec _ _ hl hpa =>
    cases he; subst hm
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0
  | defer _ _ _ _ _ _ _ _ ih => exact ih he hm
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all [incR]; done)

/-- **So `p--` is undefined** (`RedUB.picked`): the read's bytes are the
implementation's choice, and the choice `0` leaves the update with no
step, though every other one steps (`dec_steps`). -/
theorem dec_ub (a : Act) : RedUB ⟨L, a⟩ (incR false false ucPtrTy) qm :=
  .picked (xs := 0 :: List.replicate 7 0) .refl
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by exact (rfl : (16 + 0) % 8 = 0)))⟩
    (pickAt_q 0 rfl) ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; rfl, rfl, rfl⟩
    (dec_pick0_no_step a)

theorem ptrAdd_prev (x : BitVec 8) (hx : x ≠ 0) :
    (pickM x).bumpAmb.PtrAdd ((pickM x).bumpAmb.norm (.blk 1 x.toNat .whole)) (-1) (.blk 1 (x.toNat - 1) .whole) := by
  have := x.isLt
  have h0 : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hx
    · exact h
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := -1) (by simp [Mem.bumpAmb, Mem.update, qm])
    (by omega) (by omega) (by omega)
  rwa [show ((x.toNat : Int) + -1).toNat = x.toNat - 1 by omega] at hpa

/-- **`p -= 1` steps for every completion but `0`**: its value is `&a[x -
1]`, which `p` then holds. -/
theorem sub_steps (a : Act) (x : BitVec 8) (hx : x ≠ 0) :
    ∃ fp, Red ⟨L, a⟩ (addR true 1 ucPtrTy) qm (.val (.ptr (.blk 1 (x.toNat - 1) .whole)) fp)
      (storedM x (.blk 1 (x.toNat - 1) .whole)) :=
  ⟨_, .ptrCompound (al := 8) (b := 0) (off := 0) rfl rfl (compoundNC_of (noConflict_reads _ (by decide)))
    (qm_loadV x) (ptrAdd_prev x hx) (store_q x _) (noClash_nil _)⟩

/-! ### Deferred: `p++`'s store left pending -/

/-- `p`'s object holds the pointer `q` whole. -/
def HoldsP (m : Mem) (q : Ptr) : Prop :=
  ∃ blk, m.blocks 0 = some blk ∧ Mem.getBytes blk 0 8 = (List.range 8).map fun i => .frag q i

/-- **`p++`'s store may be left pending** (`Red.defer`): the value is the
completion read, `&a[x]`, the store a read-modify-write's
(`rmwNode`), and once it is made (`Red.pendFire`) `p` holds `&a[x +
1]`. Until then `p`'s object holds its bytes from before the
read-modify-write, the indeterminate one included, not the new pointer. -/
theorem inc_defers (a : Act) (x : BitVec 8) :
    ∃ st fp m₁, Red ⟨L, a⟩ (incR false true ucPtrTy) qm (.pend st (.val (.ptr (.blk 1 x.toNat .whole)) fp)) m₁ ∧
      st.rmw = true ∧ st.blk = 0 ∧
      (∃ blk, m₁.blocks 0 = some blk ∧ Mem.getBytes blk 0 8 = Mem.getBytes blkQ 0 8) ∧
      ∃ m₂, Red ⟨L, a⟩ (.pend st (.val (.ptr (.blk 1 x.toNat .whole)) fp)) m₁ (.val (.ptr (.blk 1 x.toNat .whole)) fp) m₂ ∧
        HoldsP m₂ (.blk 1 (x.toNat + 1) .whole) := by
  have h := inc_steps a false x
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨_, _, _, .defer (blk := blkQ)
    (blk₂ := Mem.setBytes (Mem.setBytes blkQ 0 (qFill x)) 0 ((List.range 8).map (fun i => (.frag (.blk 1 (x.toNat + 1) .whole) i : AByte))))
    rfl (fun _ h => by cases h) h rfl rfl rfl (by simp [Mem.update]) rfl, rfl, rfl, ?_, _,
    .pendFire (blk := Mem.setBytes (Mem.setBytes (Mem.setBytes blkQ 0 (qFill x)) 0
      ((List.range 8).map (fun i => (.frag (.blk 1 (x.toNat + 1) .whole) i : AByte)))) 0 (Mem.getBytes blkQ 0 8))
      (by simp [Mem.update]) rfl, ?_⟩
  · refine ⟨_, by simp [Mem.update]; rfl, ?_⟩
    simp [Mem.getBytes, Mem.setBytes, List.range, List.range.loop]
  · refine ⟨_, rfl, ?_⟩
    simp [Mem.getBytes, Mem.setBytes, List.range, List.range.loop]

/-! ### Volatile: `p` accessed through a volatile-qualified lvalue

`p`'s object is the same (declared `unsigned char *`); the redexes reach
it through an lvalue of type `unsigned char * volatile` (`vucPtrTy`), as
`*(unsigned char * volatile *)&p` would. -/

theorem reveal_pick (x : BitVec 8) : (pickM x).bumpAmb.Reveal 0 (pickM x).bumpAmb 16 :=
  .known (blk := Mem.setBytes blkQ 0 (qFill x)) (by simp [Mem.bumpAmb, Mem.update]) rfl rfl

theorem volAbi_a {es : Array LeanCFrontend.Ast.EnumInfo} {m : Mem} (hA : m.blocks 1 = some blkA) (k : Nat) :
    VolAbi T es m vucPtrTy.ty (.ptr (.blk 1 k .whole)) m (.mk 64 (BitVec.ofNat 64 (4096 + k))) :=
  .ptr (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, hA, blkA]) (.blk (.known hA rfl rfl))
    (by simp [Mem.ptrAddr, Mem.norm, hA, blkA])

/-- **Of a `volatile` `p`, `p++` makes its read event with the
completion's address, `4096 + x`, then its write event with the next
one**, for every completion `x` (`VolRMW.ptrIncDec`). -/
theorem vol_inc_events (x : BitVec 8) :
    ∃ fp, VolRMW T #[] P (incR false true vucPtrTy) qm
      [.vol false 16 (.mk 64 (BitVec.ofNat 64 (4096 + x.toNat))), .vol true 16 (.mk 64 (BitVec.ofNat 64 (4096 + (x.toNat + 1))))]
      (.val (.ptr (.blk 1 x.toNat .whole)) fp)
      (storedM x (.blk 1 (x.toNat + 1) .whole)) := by
  have := x.isLt
  have hA : (pickM x).bumpAmb.blocks 1 = some blkA := by simp [Mem.bumpAmb, Mem.update, qm]
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := 1) hA (by omega) (by omega) (by omega)
  rw [show ((x.toNat : Int) + 1).toNat = x.toNat + 1 by omega] at hpa
  exact ⟨_, .ptrIncDec (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl (qm_loadV x) (reveal_pick x)
    (volAbi_a hA _) hpa (store_q x _) (noClash_nil _) (volAbi_a (by simp [Mem.update, Mem.bumpAmb, qm]) _)⟩

/-- **A volatile read of `p` picks too** (`VolStep.load`, since #839's
second stage): it gives `&a[x]`, keeps the pick (`p`'s object holds the
completed bytes after it), and its event has the completion's address. -/
theorem vol_read_picks (a : Act) (x : BitVec 8) :
    ∃ fp, VolStep L a (.op (.conv .lvalue (lv vucPtrTy) false false []) ucPtrTy [.loc (.blk 0 0 .whole) []]) qm
      (.vol false 16 (.mk 64 (BitVec.ofNat 64 (4096 + x.toNat)))) (.val (.ptr (.blk 1 x.toNat .whole)) fp)
      (pickM x).bumpAmb :=
  ⟨_, .load (c := .ptr) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl (qm_loadV x) (noClash_nil _)
    (reveal_pick x) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _)⟩

/-- In the memory of the pick of `0`, a volatile `p--` has no step. -/
theorem vol_dec_pick0_no_step : ¬ ∃ evs r m', VolRMW T #[] P (incR false false vucPtrTy) (pickM 0) evs r m' := by
  rintro ⟨evs, r, m', h⟩
  cases h with
  | ptrIncDec _ _ hl _ _ hpa =>
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0

/-- **A volatile `p--` with the completion `0` makes its read event, with
`a`'s address, then goes `wrong`, with no write** (`Step.volRMWUB`,
`RevealPick.pick`: the pick is the implementation's choice). -/
theorem vol_dec_wrong (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (incR false false vucPtrTy) .discard k a [] qm) none
      (.emit [.vol false 16 (.mk 64 (BitVec.ofNat 64 4096))] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here ⟨rfl, rfl⟩
    (.pick (xs := 0 :: List.replicate 7 0) .refl
      ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))⟩ (pickAt_q 0 rfl))
    (.inl ⟨_, .mk rfl rfl pick_loadV (reveal_pick 0) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _), rfl⟩)
    vol_dec_pick0_no_step

/-! ### The other forms: `p -= 1`, the variably modified forms, the volatile `p += 1`

Each form of the read-modify-write reads through `Mem.LoadV`: it steps
for a completion whose pointer and result are both in the array or one
past it, and is undefined when a completion's result leaves it (C17
6.5.6p8).
The variably modified forms (`Red.vmPtrIncDec`, `Red.vmPtrCompound`)
take the element size, 1 here, as an operand. -/

def vmIncR (pre inc : Bool) (t : QualType) : RExpr :=
  .op (.vmPtrIncDec pre inc (lv t) (rv intTy)) ucPtrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]
def vmAddR (sub : Bool) (n : Int) (t : QualType) : RExpr :=
  .op (.vmPtrCompoundAssign (lv t) (rv intTy) (rv intTy) sub) ucPtrTy [.loc (.blk 0 0 .whole) [], .val (.int n) [], .val (.int 1) []]

theorem ptrAdd_next (x : BitVec 8) :
    (pickM x).bumpAmb.PtrAdd ((pickM x).bumpAmb.norm (.blk 1 x.toNat .whole)) 1 (.blk 1 (x.toNat + 1) .whole) := by
  have := x.isLt
  have hpa := ptrAdd_a (m := (pickM x).bumpAmb) (k := x.toNat) (d := 1) (by simp [Mem.bumpAmb, Mem.update, qm])
    (by omega) (by omega) (by omega)
  rwa [show ((x.toNat : Int) + 1).toNat = x.toNat + 1 by omega] at hpa

/-- **`p++` of the variably modified form steps for every completion.** -/
theorem vm_inc_steps (a : Act) (x : BitVec 8) :
    ∃ fp, Red ⟨L, a⟩ (vmIncR false true ucPtrTy) qm (.val (.ptr (.blk 1 x.toNat .whole)) fp)
      (storedM x (.blk 1 (x.toNat + 1) .whole)) :=
  ⟨_, .vmPtrIncDec (al := 8) (b := 0) (off := 0) rfl rfl (qm_loadV x) (ptrAdd_next x) (store_q x _) (noClash_nil _)⟩

/-- **`p += 1` of the variably modified form likewise.** -/
theorem vm_add_steps (a : Act) (x : BitVec 8) :
    ∃ fp, Red ⟨L, a⟩ (vmAddR false 1 ucPtrTy) qm (.val (.ptr (.blk 1 (x.toNat + 1) .whole)) fp)
      (storedM x (.blk 1 (x.toNat + 1) .whole)) :=
  ⟨_, .vmPtrCompound (al := 8) (b := 0) (off := 0) rfl rfl (compoundNC_of (noConflict_reads _ (by decide)))
    (qm_loadV x) (ptrAdd_next x) (store_q x _) (noClash_nil _)⟩

/-- **Of a `volatile` `p`, `p += 1` makes its read and write events**, for
every completion (`VolRMW.ptrCompound`). -/
theorem vol_add_events (x : BitVec 8) :
    ∃ fp, VolRMW T #[] P (addR false 1 vucPtrTy) qm
      [.vol false 16 (.mk 64 (BitVec.ofNat 64 (4096 + x.toNat))), .vol true 16 (.mk 64 (BitVec.ofNat 64 (4096 + (x.toNat + 1))))]
      (.val (.ptr (.blk 1 (x.toNat + 1) .whole)) fp)
      (storedM x (.blk 1 (x.toNat + 1) .whole)) :=
  ⟨_, .ptrCompound (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl (compoundNC_of (noConflict_reads _ (by decide)))
    (qm_loadV x) (reveal_pick x) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _) (ptrAdd_next x) (store_q x _)
    (noClash_nil _) (volAbi_a (by simp [Mem.update, Mem.bumpAmb, qm]) _)⟩

/-- **And the variably modified `p++`** (`VolRMW.vmPtrIncDec`). -/
theorem vol_vm_inc_events (x : BitVec 8) :
    ∃ fp, VolRMW T #[] P (vmIncR false true vucPtrTy) qm
      [.vol false 16 (.mk 64 (BitVec.ofNat 64 (4096 + x.toNat))), .vol true 16 (.mk 64 (BitVec.ofNat 64 (4096 + (x.toNat + 1))))]
      (.val (.ptr (.blk 1 x.toNat .whole)) fp)
      (storedM x (.blk 1 (x.toNat + 1) .whole)) :=
  ⟨_, .vmPtrIncDec (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl
    (qm_loadV x) (reveal_pick x) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _) (ptrAdd_next x) (store_q x _)
    (noClash_nil _) (volAbi_a (by simp [Mem.update, Mem.bumpAmb, qm]) _)⟩

/-- **And the variably modified `p += 1`** (`VolRMW.vmPtrCompound`). -/
theorem vol_vm_add_events (x : BitVec 8) :
    ∃ fp, VolRMW T #[] P (vmAddR false 1 vucPtrTy) qm
      [.vol false 16 (.mk 64 (BitVec.ofNat 64 (4096 + x.toNat))), .vol true 16 (.mk 64 (BitVec.ofNat 64 (4096 + (x.toNat + 1))))]
      (.val (.ptr (.blk 1 (x.toNat + 1) .whole)) fp)
      (storedM x (.blk 1 (x.toNat + 1) .whole)) :=
  ⟨_, .vmPtrCompound (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl (compoundNC_of (noConflict_reads _ (by decide)))
    (qm_loadV x) (reveal_pick x) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _) (ptrAdd_next x) (store_q x _)
    (noClash_nil _) (volAbi_a (by simp [Mem.update, Mem.bumpAmb, qm]) _)⟩

/-- **The variably modified `p--` steps for every completion but `0`.** -/
theorem vm_dec_steps (a : Act) (x : BitVec 8) (hx : x ≠ 0) :
    ∃ fp, Red ⟨L, a⟩ (vmIncR false false ucPtrTy) qm (.val (.ptr (.blk 1 x.toNat .whole)) fp)
      (storedM x (.blk 1 (x.toNat - 1) .whole)) :=
  ⟨_, .vmPtrIncDec (al := 8) (b := 0) (off := 0) rfl rfl (qm_loadV x) (ptrAdd_prev x hx) (store_q x _) (noClash_nil _)⟩

/-- **The variably modified `p -= 1` likewise.** -/
theorem vm_sub_steps (a : Act) (x : BitVec 8) (hx : x ≠ 0) :
    ∃ fp, Red ⟨L, a⟩ (vmAddR true 1 ucPtrTy) qm (.val (.ptr (.blk 1 (x.toNat - 1) .whole)) fp)
      (storedM x (.blk 1 (x.toNat - 1) .whole)) :=
  ⟨_, .vmPtrCompound (al := 8) (b := 0) (off := 0) rfl rfl (compoundNC_of (noConflict_reads _ (by decide)))
    (qm_loadV x) (ptrAdd_prev x hx) (store_q x _) (noClash_nil _)⟩

/-- **Of a volatile `p`, `p--` makes its read and write events for every
completion but `0`**: the read with `4096 + x`, the write with `4096 +
(x - 1)` (`VolRMW.ptrIncDec`). -/
theorem vol_dec_events (x : BitVec 8) (hx : x ≠ 0) :
    ∃ fp, VolRMW T #[] P (incR false false vucPtrTy) qm
      [.vol false 16 (.mk 64 (BitVec.ofNat 64 (4096 + x.toNat))), .vol true 16 (.mk 64 (BitVec.ofNat 64 (4096 + (x.toNat - 1))))]
      (.val (.ptr (.blk 1 x.toNat .whole)) fp)
      (storedM x (.blk 1 (x.toNat - 1) .whole)) :=
  ⟨_, .ptrIncDec (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl (qm_loadV x) (reveal_pick x)
    (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _) (ptrAdd_prev x hx) (store_q x _) (noClash_nil _)
    (volAbi_a (by simp [Mem.update, Mem.bumpAmb, qm]) _)⟩

/-- **And a volatile `p -= 1`** (`VolRMW.ptrCompound`). -/
theorem vol_sub_events (x : BitVec 8) (hx : x ≠ 0) :
    ∃ fp, VolRMW T #[] P (addR true 1 vucPtrTy) qm
      [.vol false 16 (.mk 64 (BitVec.ofNat 64 (4096 + x.toNat))), .vol true 16 (.mk 64 (BitVec.ofNat 64 (4096 + (x.toNat - 1))))]
      (.val (.ptr (.blk 1 (x.toNat - 1) .whole)) fp)
      (storedM x (.blk 1 (x.toNat - 1) .whole)) :=
  ⟨_, .ptrCompound (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl (compoundNC_of (noConflict_reads _ (by decide)))
    (qm_loadV x) (reveal_pick x) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _) (ptrAdd_prev x hx) (store_q x _)
    (noClash_nil _) (volAbi_a (by simp [Mem.update, Mem.bumpAmb, qm]) _)⟩

theorem sub_pick0_no_step (a : Act) : ¬ ∃ r m', Red ⟨L, a⟩ (addR true 1 ucPtrTy) (pickM 0) r m' := by
  rintro ⟨r, m', h⟩
  generalize he : addR true 1 ucPtrTy = e at h
  generalize hm : pickM 0 = m at h
  induction h with
  | ptrCompound _ _ _ hl hpa =>
    cases he; subst hm
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0
  | defer _ _ _ _ _ _ _ _ ih => exact ih he hm
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all [addR]; done)

/-- **`p -= 1` is undefined**, as `p--` (`RedUB.picked`). -/
theorem sub_ub (a : Act) : RedUB ⟨L, a⟩ (addR true 1 ucPtrTy) qm :=
  .picked (xs := 0 :: List.replicate 7 0) .refl
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by exact (rfl : (16 + 0) % 8 = 0)))⟩
    (pickAt_q 0 rfl) ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl, rfl, rfl⟩
    (sub_pick0_no_step a)

theorem vm_dec_pick0_no_step (a : Act) : ¬ ∃ r m', Red ⟨L, a⟩ (vmIncR false false ucPtrTy) (pickM 0) r m' := by
  rintro ⟨r, m', h⟩
  generalize he : vmIncR false false ucPtrTy = e at h
  generalize hm : pickM 0 = m at h
  induction h with
  | vmPtrIncDec _ _ hl hpa =>
    cases he; subst hm
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0
  | defer _ _ _ _ _ _ _ _ ih => exact ih he hm
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all [vmIncR]; done)

/-- **The variably modified `p--` is undefined** likewise. -/
theorem vm_dec_ub (a : Act) : RedUB ⟨L, a⟩ (vmIncR false false ucPtrTy) qm :=
  .picked (xs := 0 :: List.replicate 7 0) .refl
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by exact (rfl : (16 + 0) % 8 = 0)))⟩
    (pickAt_q 0 rfl) ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl, rfl, rfl⟩
    (vm_dec_pick0_no_step a)

theorem vm_sub_pick0_no_step (a : Act) : ¬ ∃ r m', Red ⟨L, a⟩ (vmAddR true 1 ucPtrTy) (pickM 0) r m' := by
  rintro ⟨r, m', h⟩
  generalize he : vmAddR true 1 ucPtrTy = e at h
  generalize hm : pickM 0 = m at h
  induction h with
  | vmPtrCompound _ _ _ hl hpa =>
    cases he; subst hm
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0
  | defer _ _ _ _ _ _ _ _ ih => exact ih he hm
  | pendLift _ hi => cases he; exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done]; done) | (simp_all [vmAddR]; done)

/-- **The variably modified `p -= 1` is undefined** likewise. -/
theorem vm_sub_ub (a : Act) : RedUB ⟨L, a⟩ (vmAddR true 1 ucPtrTy) qm :=
  .picked (xs := 0 :: List.replicate 7 0) .refl
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by exact (rfl : (16 + 0) % 8 = 0)))⟩
    (pickAt_q 0 rfl) ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> rfl, rfl, rfl⟩
    (vm_sub_pick0_no_step a)

/-! ### Volatile failures at the completion `0`: `p -= 1`, the variably modified `p--` and `p -= 1` -/

theorem vol_sub_pick0_no_step : ¬ ∃ evs r m', VolRMW T #[] P (addR true 1 vucPtrTy) (pickM 0) evs r m' := by
  rintro ⟨evs, r, m', h⟩
  cases h with
  | ptrCompound _ _ _ hl _ _ hpa =>
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0

/-- **A volatile `p -= 1` with the completion `0` makes its read event,
then goes `wrong`, with no write.** -/
theorem vol_sub_wrong (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (addR true 1 vucPtrTy) .discard k a [] qm) none
      (.emit [.vol false 16 (.mk 64 (BitVec.ofNat 64 4096))] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here ⟨rfl, rfl⟩
    (.pick (xs := 0 :: List.replicate 7 0) .refl
      ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))⟩ (pickAt_q 0 rfl))
    (.inl ⟨_, .mk rfl rfl pick_loadV (reveal_pick 0) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _), rfl⟩)
    vol_sub_pick0_no_step

theorem vol_vm_dec_pick0_no_step : ¬ ∃ evs r m', VolRMW T #[] P (vmIncR false false vucPtrTy) (pickM 0) evs r m' := by
  rintro ⟨evs, r, m', h⟩
  cases h with
  | vmPtrIncDec _ _ hl _ _ hpa =>
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0

/-- **A volatile variably modified `p--` with the completion `0` makes its
read event, then goes `wrong`, with no write.** -/
theorem vol_vm_dec_wrong (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (vmIncR false false vucPtrTy) .discard k a [] qm) none
      (.emit [.vol false 16 (.mk 64 (BitVec.ofNat 64 4096))] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here ⟨rfl, rfl⟩
    (.pick (xs := 0 :: List.replicate 7 0) .refl
      ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))⟩ (pickAt_q 0 rfl))
    (.inl ⟨_, .mk rfl rfl pick_loadV (reveal_pick 0) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _), rfl⟩)
    vol_vm_dec_pick0_no_step

theorem vol_vm_sub_pick0_no_step : ¬ ∃ evs r m', VolRMW T #[] P (vmAddR true 1 vucPtrTy) (pickM 0) evs r m' := by
  rintro ⟨evs, r, m', h⟩
  cases h with
  | vmPtrCompound _ _ _ hl _ _ hpa =>
    obtain ⟨-, -, rfl, he'⟩ := pick_loadV_inv hl
    cases he'
    cases hpa with
    | blk _ _ _ _ h0 => simp at h0

/-- **A volatile variably modified `p -= 1` with the completion `0` makes
its read event, then goes `wrong`, with no write.** -/
theorem vol_vm_sub_wrong (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (vmAddR true 1 vucPtrTy) .discard k a [] qm) none
      (.emit [.vol false 16 (.mk 64 (BitVec.ofNat 64 4096))] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here ⟨rfl, rfl⟩
    (.pick (xs := 0 :: List.replicate 7 0) .refl
      ⟨_, _, _, _, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))⟩ (pickAt_q 0 rfl))
    (.inl ⟨_, .mk rfl rfl pick_loadV (reveal_pick 0) (volAbi_a (by simp [Mem.bumpAmb, Mem.update, qm]) _), rfl⟩)
    vol_vm_sub_pick0_no_step

end VerifiedCC.C.SemTestsPtrRMWIndet
