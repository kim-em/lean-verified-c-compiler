/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsRetMem
import VerifiedCC.C.SemTestsR1Base
import VerifiedCCSpec.C.CallSpec

/-!
# Tests: the entry of a definition returning its result in memory, with a parameter (Quake Q5 R1)

`SemTestsRetMem.good_callIn` enters a definition with no parameter. The
fixture here is the same definition `s`, returning `struct t` in memory,
with one parameter `x`, called in with the result object's address and
one more argument. The address is call metadata (`Act.resDest`), so the
parameters' blocks are the scope, and nothing else is allocated
(docs/C-SEMANTICS.md, the result pointer of a call in returning in
memory):

* **`volatile int x`** (`vol_callInVol`): `Step.callInVol` enters the
  volatile parameter's entry write (`volEntry`), with the object as the
  result destination, scope exactly the parameter's block (2, the next
  block of the decoded memory), and the memory the binding gives.
* **`int x`, placeable** (`int_callIn`): `Step.callIn`, with the same
  facts.
* **`int x`, unplaceable** (`int_callInUB`, `int_not_admits`): a
  recorded comparison puts the next block at 65, where no `int` object
  can be; the destination decodes and resolves as before, the binding
  fails, so the call in is undefined (`Step.callInUB`) and not admitted
  (`CallAdmits`).
* **The raw-memory exception** (`cSlot_minv`, `i128_callInUB`, `i128_slotFirst_binds`):
  a recorded comparison on a block not yet allocated (here, the next
  block at `0x10008`) can make a call in that a model with a hidden
  8-byte, 8-aligned result slot admits undefined. A slot would take the
  constrained block, and the `__int128` parameter (alignment 16) the one
  after it; without the slot, the parameter takes the constrained block,
  where it cannot be placed. Such a memory is `MInv`, but names a block
  no execution has allocated, so it is no reachable state of a C
  execution; the specification interface accepts it. The test records
  this.
-/

namespace VerifiedCC.C.SemTestsRetMemEntry

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTestsRetMem

variable (log : List Event)

/-! ### The fixture -/

def intTy : QualType := .mk (.int .int) {} none
def vIntTy : QualType := .mk (.int .int) { volatile := true } none
def i128Ty : QualType := .mk (.int .int128) {} none

/-- The parameter `x` of type `t`, alignment `al`. -/
def prm (t : QualType) (al : Nat) : Param := ⟨{ name := "x", type := t, align := al, loc := default }, t, false, none⟩
def bodyOf (t : QualType) (al : Nat) : FunctionBody := { params := #[prm t al], locals := #[], body := .ret none }
/-- `struct t s(t x)`, internal, as `SemTestsRetMem.sF`. -/
def fOf (t : QualType) (al : Nat) : FunctionDecl := { sF with type := .mk tTy [t] false true, body := some (bodyOf t al) }
def LOf (t : QualType) (al : Nat) : Linked := { LS with units := [{ unitS with functions := #[fOf t al] }] }

theorem target_of (t : QualType) (al : Nat) (m : Mem) (hb : m.blocks 0 = some sBlk) :
    CallInTarget (LOf t al) m 64 0 (fOf t al) (bodyOf t al) := ⟨0, _, "s", hb, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `mGood` (`s` at 64, the result object at 4096, next block 2) with the
recorded comparisons `cs`. -/
def mC (cs : List PlaceCon) : Mem := { mGood with constraints := cs }

/-- The address argument decodes to the object (`InArgs.mem`). -/
theorem inArgs_of (t : QualType) (al : Nat) (cs : List PlaceCon) {a : AbiVal} {v : Val}
    (hv : OfAbiList (LOf t al).target ((LOf t al).comps 0) ((LOf t al).enums 0) (mC cs).bumpAmb
      [t.ty.nonAtomic] [a] (mC cs).bumpAmb [v]) :
    InArgs (LOf t al) (mC cs) 0 (fOf t al) (bodyOf t al) [.mk 64 4096, a] (mC cs).bumpAmb [v] (some (.blk 1 0 .whole)) :=
  .mem rfl
    (.ptr (fun _ h => nomatch h) (.one (m := mC cs) (v := 4096) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      (fun b blk a h => buf_only_cand b blk a h)))
    rfl rfl (.blk rfl rfl rfl (show 0 + 24 ≤ 24 by decide) (SemTestsVarargs.aligned_of rfl (show 8 ∣ 8 by decide) (Nat.dvd_zero 8))) rfl
    (by writable_bytes) (by rintro ⟨_, _, -, -, -, h⟩; simp [Block.VolatileAt, bufBlk] at h) hv

/-- The placement of the fixture's blocks: `s` at 64, the result object at
4096, and any other block at 128. -/
def pl₀ (b : BlockId) : Nat := if b = 0 then 64 else if b = 1 then 4096 else 128

/-- A block of at most 16 bytes, of an alignment dividing 128, allocated
in `mC []` (as block 2) can be placed at 128. -/
theorem alloc_consistent {n al : Nat} {dt : DeclTy} {k : BlockKind} {o : Owner} {r : Bool} (hal : 128 % al = 0)
    (hn : n ≤ 16) : Mem.Consistent ((mC []).bumpAmb.alloc n al dt k o r).1 pl₀ := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [Mem.alloc, Mem.update, Mem.bumpAmb, mC]⟩
  · simp only [Mem.alloc, Mem.update, Mem.bumpAmb, mC, mGood, mem] at hb
    by_cases h2 : b = 2
    · subst h2; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb
      exact Block.placed_of_le (by simpa [pl₀] using hal) (by decide) (by simp [pl₀, Mem.addrBound]; omega) (fun _ h => nomatch h)
    · by_cases h0 : b = 0
      · subst h0; simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte, Option.some.injEq] at hb; subst hb
        exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
      · by_cases h1 : b = 1
        · subst h1; simp only [show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
            Option.some.injEq] at hb; subst hb
          exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
        · simp [h2, h0, h1] at hb
  · have key : ∀ x blk, ((mC []).bumpAmb.alloc n al dt k o r).1.blocks x = some blk →
        (x = 0 ∧ blk.size = 1) ∨ (x = 1 ∧ blk.size = 24) ∨ (x = 2 ∧ blk.size = n) := by
      intro x blk hx
      simp only [Mem.alloc, Mem.update, Mem.bumpAmb, mC, mGood, mem] at hx
      by_cases h2 : x = 2
      · subst h2; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; exact .inr (.inr ⟨rfl, rfl⟩)
      · by_cases h0 : x = 0
        · subst h0; simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte, Option.some.injEq] at hx; subst hx
          exact .inl ⟨rfl, rfl⟩
        · by_cases h1 : x = 1
          · subst h1; simp only [show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
              Option.some.injEq] at hx; subst hx; exact .inr (.inl ⟨rfl, rfl⟩)
          · simp [h2, h0, h1] at hx
    rcases key b blk hb with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases key b' blk' hb' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first | exact absurd rfl hne | (simp [pl₀, h, h'] <;> omega)

/-- The binding of `x : t` (4 bytes, alignment 4) to 7 in `mC []`: block
2, holding 7, and nothing else. -/
def mX (t : QualType) : Mem :=
  ((mC []).bumpAmb.alloc 4 4 ((LOf t 4).declTy 0 t) (.object true) .unit false).1.update 2
    (Mem.setBytes (SemTestsR1.parBlk 1 ((LOf t 4).declTy 0 t)) 0 ((bytesOfInt 4 7).map .int))

def aX (t : QualType) : Act := (Act.startIn 0 (fOf t 4) (bodyOf t 4) (some (.blk 1 0 .whole))).bind "x" 2

theorem bind_x (t : QualType) (hs : sizeOf Target.x86_64_linux ((LOf t 4).enums 0) t.ty = some 4)
    (hacc : accessOf Target.x86_64_linux ((LOf t 4).enums 0) t = some (.int 4 true, 4)) (he : entryVal Target.x86_64_linux ((LOf t 4).enums 0) t.ty t.ty (.int 7) = .int 7) :
    BindParams (LOf t 4) (Act.startIn 0 (fOf t 4) (bodyOf t 4) (some (.blk 1 0 .whole))) (mC []).bumpAmb
      (bodyOf t 4).params.toList [.int 7] (aX t) (mX t) [2] := by
  refine .cons (n := 4) (c := .int 4 true) (al := 4) hs hacc ⟨_, alloc_consistent (show 128 % 4 = 0 by decide) (show 4 ≤ 16 by decide)⟩ ?_ .nil
  show Mem.Initialise _ _ _ _ (entryVal Target.x86_64_linux ((LOf t 4).enums 0) t.ty t.ty (.int 7)) _ _ _
  rw [he]
  exact .mk (.blk rfl rfl rfl (show 0 + 4 ≤ 4 by decide) (SemTestsVarargs.aligned_of rfl (show 4 ∣ 4 by decide) (Nat.dvd_zero 4))) rfl rfl

theorem dec_int (t : QualType) (cs : List PlaceCon) (ht : t.ty.nonAtomic = .int .int) :
    OfAbiList (LOf t 4).target ((LOf t 4).comps 0) ((LOf t 4).enums 0) (mC cs).bumpAmb [t.ty.nonAtomic] [.mk 32 7]
      (mC cs).bumpAmb [.int 7] := by
  rw [ht]; exact .cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil

def evX : Event := .callIn 64 [.mk 64 4096, .mk 32 7] [] 0 0

/-! ### `volatile int x` -/

/-- **A call in to `struct t s(volatile int x)`** with the object's
address and 7: `Step.callInVol` enters the volatile parameter's entry
write (`volEntry`), with the object as the result destination, the
parameter's block (2, the decoded memory's next block) as the whole
scope, and the memory the parameter's binding gives (`mX`): no other
block is allocated. -/
theorem vol_callInVol :
    Step (LOf vIntTy 4) EnvSpec.any log (.wait [] (mC [])) (some evX)
      (.stmt (volEntry (bodyOf vIntTy 4)) (.endBlock [2] .stop) (aX vIntTy) (recordEv [] evX) (mX vIntTy)) ∧
    (aX vIntTy).resDest = some (.blk 1 0 .whole) ∧ (aX vIntTy).locals "x" = some 2 ∧ (mX vIntTy).next = 3 :=
  ⟨.callInVol trivial (target_of _ _ _ rfl) (by decide) .nil (inArgs_of _ _ _ (dec_int _ _ rfl)) (by decide)
    (bind_x _ rfl rfl rfl) (Mem.not_envMeets_zero _ _), rfl, rfl, rfl⟩

/-! ### `int x` -/

/-- **A call in to `struct t s(int x)`**, placeable: `Step.callIn`, with
the same destination, scope and memory. -/
theorem int_callIn :
    Step (LOf intTy 4) EnvSpec.any log (.wait [] (mC [])) (some evX)
      (.stmt (bodyOf intTy 4).body (.endBlock [2] .stop) (aX intTy) (recordEv [] evX) (mX intTy)) ∧
    (aX intTy).resDest = some (.blk 1 0 .whole) ∧ (aX intTy).locals "x" = some 2 ∧ (mX intTy).next = 3 :=
  ⟨.callIn trivial (target_of _ _ _ rfl) (by decide) .nil (inArgs_of _ _ _ (dec_int _ _ rfl)) (by decide)
    (bind_x _ rfl rfl rfl) (Mem.not_envMeets_zero _ _), rfl, rfl, rfl⟩

/-! ### `int x`, unplaceable -/

/-- The fixture's memory with a recorded comparison that puts its next
block (2, not yet allocated) at 65. -/
def c65 : List PlaceCon := [⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩]

/-- A block allocated next in `mC cs`, where `cs` puts block 2 at `a`,
cannot be placed at an alignment that does not divide `a`. -/
theorem no_place {cs : List PlaceCon} {a : Nat} (hc : cs = [⟨.blk 2 0, .addr (BitVec.ofNat 64 a), true⟩])
    (ha : a < 2 ^ 64) {n al : Nat} (hal : a % al ≠ 0) {dt : DeclTy} {k : BlockKind} {o : Owner} {r : Bool} (pl : BlockId → Nat) :
    ¬ Mem.Consistent ((mC cs).bumpAmb.alloc n al dt k o r).1 pl := by
  subst hc
  intro ⟨hb, _, hk⟩
  have h1 := (hb 2 _ (by simp [Mem.alloc, Mem.update, Mem.bumpAmb, mC, mGood, mem]; rfl)).1
  have h2 := hk ⟨.blk 2 0, .addr (BitVec.ofNat 64 a), true⟩ (by simp [Mem.alloc, Mem.update, Mem.bumpAmb, mC])
  simp only [Mem.locOf, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.add_zero] at h1 h2
  rw [Nat.mod_eq_of_lt ha] at h2
  rw [h2] at h1
  exact hal h1

/-- No binding of `x : t` exists in `mC cs` if `cs` puts the next block at
an address its alignment does not divide. -/
theorem no_bind {t : QualType} {al : Nat} {cs : List PlaceCon} {a : Nat}
    (hc : cs = [⟨.blk 2 0, .addr (BitVec.ofNat 64 a), true⟩]) (ha : a < 2 ^ 64) (hal : a % al ≠ 0) {vs} :
    ¬ ∃ a' m₃ bs, BindParams (LOf t al) (Act.startIn 0 (fOf t al) (bodyOf t al) (some (.blk 1 0 .whole))) (mC cs).bumpAmb
      (bodyOf t al).params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  cases hb with
  | cons _ _ hpl _ _ => obtain ⟨pl, hc'⟩ := hpl; exact no_place hc ha hal pl hc'
  | consFlt _ _ hpl _ _ _ => obtain ⟨pl, hc'⟩ := hpl; exact no_place hc ha hal pl hc'
  | consAgg _ _ _ _ hpl _ _ _ => obtain ⟨pl, hc'⟩ := hpl; exact no_place hc ha hal pl hc'

/-- **A call in to `struct t s(int x)` whose parameter cannot be placed
is undefined** (`Step.callInUB`), though its result object's address
decodes and resolves (`InArgs.mem`). -/
theorem int_callInUB : Step (LOf intTy 4) EnvSpec.any log (.wait [] (mC c65)) (some evX) .wrong :=
  .callInUB trivial (target_of _ _ _ rfl) (by decide) .nil (inArgs_of _ _ _ (dec_int _ _ rfl))
    (no_bind rfl (by decide) (by decide)) (Mem.not_envMeets_zero _ _)

/-- **Nor is it admitted** (`CallAdmits`). -/
theorem int_not_admits : ¬ CallAdmits (LOf intTy 4) EnvSpec.any (mC c65) 64 [.mk 64 4096, .mk 32 7] [] := fun h =>
  no_bind rfl (by decide) (by decide)
    (h 0 _ _ _ _ _ _ (target_of _ _ _ rfl) (by decide) .nil (inArgs_of _ _ _ (dec_int _ _ rfl)))

/-! ### The raw-memory exception -/

/-- A recorded comparison that puts the next block (2, not yet allocated)
at `0x10008`: 8-aligned, not 16-aligned. -/
def cSlot : List PlaceCon := [⟨.blk 2 0, .addr (BitVec.ofNat 64 0x10008), true⟩]

theorem dec_i128 :
    OfAbiList (LOf i128Ty 16).target ((LOf i128Ty 16).comps 0) ((LOf i128Ty 16).enums 0) (mC cSlot).bumpAmb
      [i128Ty.ty.nonAtomic] [.mk 128 7] (mC cSlot).bumpAmb [.int 7] :=
  .cons (OfAbi.int (k := .int128) (n := 16) (v := 7) (by decide) rfl rfl) .nil

/-- **Without a result slot, `struct t s(__int128 x)` called in at
`mC cSlot` is undefined**: the parameter (alignment 16) takes the next
block, which the comparison puts at `0x10008`. The memory is raw: its
comparison names a block no execution has allocated. -/
theorem i128_callInUB :
    Step (LOf i128Ty 16) EnvSpec.any log (.wait [] (mC cSlot)) (some (.callIn 64 [.mk 64 4096, .mk 128 7] [] 0 0)) .wrong :=
  .callInUB trivial (target_of _ _ _ rfl) (by decide) .nil (inArgs_of _ _ _ dec_i128)
    (no_bind rfl (by decide) (by decide)) (Mem.not_envMeets_zero _ _)

/-- The placement of `i128_slotFirst_binds`: the hidden slot (block 2) at
`0x10008`, the parameter (block 3) at 128. -/
def pl₁ (b : BlockId) : Nat := if b = 0 then 64 else if b = 1 then 4096 else if b = 2 then 0x10008 else 128

/-- `mC cSlot` is well formed: the comparison holds of the placement that
puts block 2 at `0x10008`. -/
theorem cSlot_minv : MInv (mC cSlot) := by
  have key : ∀ x blk, (mC cSlot).blocks x = some blk → (x = 0 ∧ blk = sBlk) ∨ (x = 1 ∧ blk = bufBlk) := by
    intro x blk hx
    simp only [mC, mGood, mem] at hx
    by_cases h0 : x = 0
    · subst h0; simp only [↓reduceIte, Option.some.injEq] at hx; exact .inl ⟨rfl, hx.symm⟩
    · by_cases h1 : x = 1
      · subst h1; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Option.some.injEq] at hx
        exact .inr ⟨rfl, hx.symm⟩
      · simp [h0, h1] at hx
  refine ⟨fun b hb => ?_, fun b blk hb _ => ?_, ⟨pl₁, fun b blk hb => ?_,
    fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩⟩
  · have h0 : b ≠ 0 := by rintro rfl; simp [mC, mGood, mem] at hb
    have h1 : b ≠ 1 := by rintro rfl; simp [mC, mGood, mem] at hb
    simp [mC, mGood, mem, h0, h1]
  · rcases key b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases key b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
    · exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
  · rcases key b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases key b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | (simp [pl₁, sBlk, bufBlk] <;> omega)
  · simp [mC, cSlot] at hc; subst hc; simp [Mem.locOf, pl₁]

/-- **With a hidden 8-byte, 8-aligned slot allocated first, as the
removed result slot was, the same parameter binds**: the slot takes the
constrained block and the parameter block 3. So on such a raw memory the
removal reverses the entry, and admission (`CallAdmits`): an exception
of the specification interface's raw entry memories, recorded here; on
a memory no comparison of which names an unallocated block, removing
the slot allocates less and places the parameters as before or better. -/
theorem i128_slotFirst_binds (dt : DeclTy) :
    ∃ a' m₃ bs, BindParams (LOf i128Ty 16) (Act.startIn 0 (fOf i128Ty 16) (bodyOf i128Ty 16) (some (.blk 1 0 .whole)))
      ((mC cSlot).bumpAmb.alloc 8 8 dt (.object true) .unit false).1 (bodyOf i128Ty 16).params.toList [.int 7] a' m₃ bs := by
  have hc : Mem.Consistent ((((mC cSlot).bumpAmb.alloc 8 8 dt (.object true) .unit false).1.alloc 16 16
      ((LOf i128Ty 16).declTy 0 i128Ty) (.object true) .unit false).1) pl₁ := by
    have key : ∀ x blk, (((mC cSlot).bumpAmb.alloc 8 8 dt (.object true) .unit false).1.alloc 16 16
        ((LOf i128Ty 16).declTy 0 i128Ty) (.object true) .unit false).1.blocks x = some blk →
        (x = 0 ∧ blk = sBlk) ∨ (x = 1 ∧ blk = bufBlk) ∨ (x = 2 ∧ blk.size = 8 ∧ blk.align = 8 ∧ blk.addr = none) ∨
          (x = 3 ∧ blk.size = 16 ∧ blk.align = 16 ∧ blk.addr = none) := by
      intro x blk hx
      simp only [Mem.alloc, Mem.update, Mem.bumpAmb, mC, mGood, mem] at hx
      by_cases h3 : x = 3
      · subst h3; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; exact .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))
      · by_cases h2 : x = 2
        · subst h2; simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, Option.some.injEq] at hx; subst hx
          exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
        · by_cases h0 : x = 0
          · subst h0; simp only [show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte,
              Option.some.injEq] at hx; exact .inl ⟨rfl, hx.symm⟩
          · by_cases h1 : x = 1
            · subst h1; simp only [show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 2 by decide,
                show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Option.some.injEq] at hx; exact .inr (.inl ⟨rfl, hx.symm⟩)
            · simp [h3, h2, h0, h1] at hx
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, ?_⟩
    · rcases key b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, ha, hd⟩ | ⟨rfl, hs, ha, hd⟩
      · exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
      · exact Block.placed_of_le (by decide) (by decide) (by decide) (fun a h => by cases h; rfl)
      · exact Block.placed_of_le (by simp [pl₁, ha]) (by decide) (by simp [pl₁, hs, Mem.addrBound])
          (fun a h => by rw [hd] at h; cases h)
      · exact Block.placed_of_le (by simp [pl₁, ha]) (by decide) (by simp [pl₁, hs, Mem.addrBound])
          (fun a h => by rw [hd] at h; cases h)
    · have hsz : ∀ x blk, (((mC cSlot).bumpAmb.alloc 8 8 dt (.object true) .unit false).1.alloc 16 16
          ((LOf i128Ty 16).declTy 0 i128Ty) (.object true) .unit false).1.blocks x = some blk →
          (x = 0 ∧ blk.size = 1) ∨ (x = 1 ∧ blk.size = 24) ∨ (x = 2 ∧ blk.size = 8) ∨ (x = 3 ∧ blk.size = 16) := by
        intro x blk hx
        rcases key x blk hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, -⟩ | ⟨rfl, hs, -⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inl ⟨rfl, hs⟩))
        · exact .inr (.inr (.inr ⟨rfl, hs⟩))
      rcases hsz b blk hb with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        rcases hsz b' blk' hb' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
        first | exact absurd rfl hne | (simp [pl₁, h, h'] <;> omega)
    · intro c hc
      simp [Mem.alloc, Mem.update, Mem.bumpAmb, mC, cSlot] at hc; subst hc; simp [Mem.locOf, pl₁]
  exact ⟨_, _, _, .cons (n := 16) (c := .int 16 true) (al := 16) rfl rfl ⟨_, hc⟩
    (.mk (.blk rfl rfl rfl (show 0 + 16 ≤ 16 by decide) (SemTestsVarargs.aligned_of rfl (show 16 ∣ 16 by decide)
      (Nat.dvd_zero 16))) rfl rfl) .nil⟩

end VerifiedCC.C.SemTestsRetMemEntry
