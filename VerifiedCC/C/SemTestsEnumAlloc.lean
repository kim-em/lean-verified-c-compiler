/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsEnumAccess
import VerifiedCC.C.SemTestsDeep
import VerifiedCC.C.SemTestsJump
import VerifiedCCSpec.Frontend.Slice

/-!
# Automatic enumerated objects: allocation and zero initialisation (docs/design/ENUMS.md, E2a)

The test depth ENUMS.md section 10 defers to E2a from E1b's review: an
automatic object of an enumerated type is allocated with its compatible
type's size (`objSize`) and its array's block with the 16-byte array
alignment (`localAlign`), and is zero initialised over that size, a
volatile one with its compatible type's event; all read in the
activation's unit's enum table (`L.enums a.unit`), so each test fails if
a site passes `#[]` (no size: no allocation, no zero step) or another
table.

The unit is `SemTestsEnumConv.unitE` (entry 0 `enum U`, compatible with
`unsigned int`; entry 3 the incomplete `enum F`).

* allocation (C17 6.2.4p6, 6.7.9p10): on ordinary block entry
  (`enum_local_alloc`, `enum_local_block_fresh`, `enum_local_alloc_only`),
  on a jump into its block (`enum_local_enter`), and none for an
  incomplete enum (`incomplete_local_no_alloc`);
* the array alignment (System V AMD64 ABI 3.1.2): `enum U[3]`, 12 bytes,
  keeps its own (`enum_array_align_below`), `enum U[4]`, 16 bytes, has 16
  (`enum_array_align_at`);
* zero initialisation (6.7.9p10, p21) of `a[1]` of `enum U a[3] = { A };`
  from nonzero bytes: four bytes at offset 4 become 0, the neighbours
  stay (`enum_zero_steps`, `enum_zero_bytes`); of a volatile one, a
  volatile write with its 32-bit event at 20 (`vol_enum_zero_event`),
  `= {}` split into its elements' (`vol_enum_zero_split`,
  `vol_enum_zero_all_events`), and undefined where the object cannot be
  placed (`vol_enum_zero_no_place`, restriction 1 (b));
* the intake's re-check of a refused volatile local's initialiser
  without the volatile qualifier (`Slice.compInitStep`): on
  `volatile enum U a[2] = { A };` the omitted element's zero step is
  found and sized, so no `slice.init` (`vol_enum_init_recheck`), which
  reads the unit's table (`vol_enum_init_recheck_table`).
-/

namespace VerifiedCC.C.SemTestsEnumAlloc

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsEnumConv (unitE LE)
open VerifiedCC.C.SemTestsVolatile (mem blk)

abbrev T : Target := Target.x86_64_linux

def eTy : QualType := .mk (.enum 0) {} none
def veTy : QualType := .mk (.enum 0) { volatile := true } none
def fTy : QualType := .mk (.enum 3) {} none
def arr (t : QualType) (n : Nat) : QualType := .mk (.array t (.fixed n)) {} none

/-! ### Allocation -/

/-- `enum U e;`, `enum F g;` (incomplete), `enum U a3[3]`, `enum U a4[4]`. -/
def lvE : LocalVar := { name := "e", type := eTy, align := 4, loc := default }
def lvF : LocalVar := { name := "g", type := fTy, align := 4, loc := default }
def lvA3 : LocalVar := { name := "a3", type := arr eTy 3, align := 4, loc := default }
def lvA4 : LocalVar := { name := "a4", type := arr eTy 4, align := 4, loc := default }

def fbE : FunctionBody := { params := #[], locals := #[lvE, lvF, lvA3, lvA4], body := .block #["e"] #[] }

/-- An activation in unit 0, whose enum table is `unitE.enums`. -/
def aE : Act := Act.start 0 (SemTestsR1.mainFd fbE) fbE

/-- The memory after `e`'s allocation. -/
def mE (m : Mem) : Mem :=
  (m.alloc 4 4 (LE.declTy aE.unit eTy) (.object true) .unit (regLikeIn aE.body lvE)).1

/-- **`enum U e;` is allocated on block entry with its compatible type's
size and alignment** (four bytes, `objSize` through the unit's table),
where it can be placed. -/
theorem enum_local_alloc (m : Mem) (hc : ∃ pl, (mE m).Consistent pl) :
    AllocLocals LE aE m ["e"] (aE.bind "e" m.next) (mE m) [m.next] :=
  .cons (lv := lvE) rfl rfl hc .nil

/-- ... its block is new, live, four bytes, 4-aligned, and indeterminate
(6.2.4p6, 6.7.9p10). -/
theorem enum_local_block_fresh (m : Mem) :
    ∃ blk, (mE m).blocks m.next = some blk ∧ blk.alive = true ∧ blk.size = 4 ∧ blk.align = 4 ∧
      ∀ i, blk.contents i = .undef := by
  simp [mE, Mem.alloc, Mem.update]

/-- **And only so**: every allocation of `e` has that block. -/
theorem enum_local_alloc_only {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : AllocLocals LE aE m ["e"] a' m' bs) : a' = aE.bind "e" m.next ∧ m' = mE m ∧ bs = [m.next] := by
  cases h with
  | cons hlv hsz _ hal =>
    cases hal
    have h1 : aE.localVar "e" = some lvE := rfl
    rw [h1] at hlv; cases hlv
    have h2 : objSize LE.target (LE.comps aE.unit) (LE.enums aE.unit) lvE.type.ty = some 4 := rfl
    rw [h2] at hsz; cases hsz
    exact ⟨rfl, rfl, rfl⟩

/-- **A jump into `e`'s block allocates it too** (6.2.4p6, 6.8p3: the
declaration jumped over does not run), the same block. -/
theorem enum_local_enter (m : Mem) (k : Cont) (hc : ∃ pl, (mE m).Consistent pl) :
    Enter LE aE m [.block ["e"]] k (aE.bind "e" m.next) (mE m) (.endBlock [m.next] k) :=
  .block (enum_local_alloc m hc) .nil

/-- An incomplete enumerated local has no size, so no allocation (its
block entry is not defined: `Step.block` has no step, nor `blockUB`). -/
theorem incomplete_local_no_alloc {m : Mem} {a' : Act} {m' : Mem} {bs : List BlockId} :
    ¬ AllocLocals LE aE m ["g"] a' m' bs := by
  intro h
  cases h with
  | cons hlv hsz =>
    have h1 : aE.localVar "g" = some lvF := rfl
    rw [h1] at hlv; cases hlv
    have h2 : objSize LE.target (LE.comps aE.unit) (LE.enums aE.unit) lvF.type.ty = none := rfl
    rw [h2] at hsz; cases hsz

/-! ### The array alignment -/

/-- **`enum U a3[3]`, 12 bytes, just below the threshold, keeps its own
alignment.** -/
theorem enum_array_align_below : localAlign T #[] unitE.enums lvA3 = 4 := rfl

/-- **`enum U a4[4]`, 16 bytes, at the threshold, has alignment 16**: its
size read in the unit's table (with `#[]` it has none, and would keep 4). -/
theorem enum_array_align_at : localAlign T #[] unitE.enums lvA4 = 16 := rfl

/-- ... and so its block does, allocated in the activation's unit. -/
theorem enum_array_align_alloc :
    localAlign LE.target (LE.comps aE.unit) (LE.enums aE.unit) lvA4 = 16 ∧
      objSize LE.target (LE.comps aE.unit) (LE.enums aE.unit) lvA4.type.ty = some 16 := ⟨rfl, rfl⟩

/-! ### Zero initialisation

`enum U a[3] = { A };`: block 0 (`SemTestsVolatile.mem`, revealed at 16),
of declared type `enum U[3]`, holds `0xaa` in every byte; `a[1]` is
zeroed (the frontend's `.zero #[.element 1]`). -/

def aa : Nat → AByte := fun _ => .int 0xaa

def eDecl (t : QualType) : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := unitE.enums, type := t }

def a3 : QualType := arr eTy 3
def mZ : Mem := mem 12 aa (eDecl a3)
def z1 : InitStep := .zero #[.element 1]

/-- The memory after `a[1]`'s zero step: four zero bytes at offset 4. -/
def mZ' : Mem := mZ.update 0 (Mem.setBytes (blk 12 aa (eDecl a3)) 4 (List.replicate 4 (.int 0)))

/-- **The zero step of an enumerated element writes its compatible
type's four zero bytes at its offset** (`Step.initZero`, with
`subobject` and `objSize` through the unit's table). -/
theorem enum_zero_steps (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LE E log (.stmt .null (.initRest 0 a3 [z1] k) aE [] mZ) none (.stmt .null (.initRest 0 a3 [] k) aE [] mZ') :=
  .initZero (off := 4) (sty := eTy) (n := 4) rfl rfl (.inl rfl) rfl rfl rfl (by decide)

/-- ... bytes 4 to 7 are zero, the neighbours 3 and 8 keep `0xaa`. -/
theorem enum_zero_bytes : ∃ blk', mZ'.blocks 0 = some blk' ∧
    blk'.contents 3 = .int 0xaa ∧ (∀ i, 4 ≤ i → i < 8 → blk'.contents i = .int 0) ∧ blk'.contents 8 = .int 0xaa := by
  refine ⟨Mem.setBytes (blk 12 aa (eDecl a3)) 4 (List.replicate 4 (.int 0)), rfl, rfl, ?_, rfl⟩
  intro i h₁ h₂
  obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals rfl

/-- **Only that step**: any zero step of `a[1]` leaves `mZ'`. -/
theorem enum_zero_only (E : EnvSpec) (log : List Event) (k : Cont) (ev : Option Event) (s : State)
    (h : Step LE E log (.stmt .null (.initRest 0 a3 [z1] k) aE [] mZ) ev s) :
    s = .stmt .null (.initRest 0 a3 [] k) aE [] mZ' := by
  have hs : subobject LE.target (LE.comps aE.unit) (LE.enums aE.unit) a3 [.element 1] = some (4, eTy) := rfl
  cases h with
  | initZeroBF hsub => simp [bfSubobject, a3, arr] at hsub
  | initZeroBFUB hsub => simp [bfSubobject, a3, arr] at hsub
  | initZero hsub _ _ hn hb =>
    cases hsub.symm.trans hs
    cases hn.symm.trans (rfl : objSize LE.target (LE.comps aE.unit) (LE.enums aE.unit) eTy.ty = some 4)
    simp only [mZ, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
  | initZeroSplit hsub ht => cases hsub.symm.trans hs; cases ht
  | initZeroVol hsub hv => cases hsub.symm.trans hs; exact absurd hv (by decide)
  | initZeroVolUB hsub hv => cases hsub.symm.trans hs; exact absurd hv (by decide)

/-! The volatile array `volatile enum U a[2]`: block 0 at 16 holds
`0xaa`. -/

def va2 : QualType := arr veTy 2
def mV : Mem := mem 8 aa (eDecl va2)
def z0 : InitStep := .zero #[.element 0]

/-- **The zero step of a volatile enumerated element is a volatile write
of its compatible type's zero** (`Step.initZeroVol`: `scalarSize` through
the unit's table): `a[1]` at 20, 32 bits. -/
theorem vol_enum_zero_event (E : EnvSpec) (log : List Event) (k : Cont) :
    ∃ m', Step LE E log (.stmt .null (.initRest 0 va2 [z1] k) aE [] mV)
      (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 va2 [] k) aE [] m') ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 0 8 =
        [.int 0xaa, .int 0xaa, .int 0xaa, .int 0xaa, .int 0, .int 0, .int 0, .int 0] := by
  refine ⟨_, Step.initZeroVol (off := 4) (sty := veTy) (n := 4) (base := 16) (w := 32) rfl (.inl rfl) (fun h => h) rfl rfl rfl
    (by decide) rfl (.known rfl rfl rfl) (by decide), ?_⟩
  intro blk' h
  simp only [Mem.update, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-- **`= {}` splits into the elements' zero steps** (`Step.initZeroSplit`). -/
theorem vol_enum_zero_split (E : EnvSpec) (log : List Event) (k : Cont) (m : Mem) :
    Step LE E log (.stmt .null (.initRest 0 va2 [.zero #[]] k) aE [] m) none
      (.stmt .null (.initRest 0 va2 [z0, z1] k) aE [] m) :=
  Step.initZeroSplit (rest := []) (path := #[]) (off := 0) (sty := va2) (q := veTy) (n := 2) rfl rfl (.inl rfl)

/-- **Then `a[0]` is written, then `a[1]`**, each with its event. -/
theorem vol_enum_zero_all_events (E : EnvSpec) (log : List Event) (k : Cont) :
    ∃ m₁ m₂,
      Step LE E log (.stmt .null (.initRest 0 va2 [z0, z1] k) aE [] mV)
        (some (.vol true 16 (.mk 32 0))) (.stmt .null (.initRest 0 va2 [z1] k) aE [] m₁) ∧
      Step LE E log (.stmt .null (.initRest 0 va2 [z1] k) aE [] m₁)
        (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 va2 [] k) aE [] m₂) :=
  ⟨_, _, Step.initZeroVol (off := 0) (sty := veTy) (n := 4) (base := 16) (w := 32) rfl (.inl rfl) (fun h => h) rfl rfl rfl
      (by decide) rfl (.known rfl rfl rfl) (by decide),
    Step.initZeroVol (off := 4) (sty := veTy) (n := 4) (base := 16) (w := 32) rfl (.inl rfl) (fun h => h) rfl rfl rfl
      (by decide) rfl (.known rfl rfl rfl) (by decide)⟩

/-! The no-placement fallback: a live `volatile enum U` (block 1), not
revealed, beside `SemTestsDeep.fullBlk`, which takes every address. -/

def vEBlk : Block :=
  { SemTestsDeep.oneBlk with size := 4, align := 4, ty := eDecl veTy }

def mFullE : Mem :=
  { blocks := fun b => if b = 0 then some SemTestsDeep.fullBlk else if b = 1 then some vEBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id,
    vaLive := fun _ _ => false }

theorem mFullE_no_reveal (bs : List AByte) :
    ¬ ∃ m₁ base, (mFullE.update 1 (Mem.setBytes vEBlk 0 bs)).Reveal 1 m₁ base := by
  rintro ⟨m₁, base, h⟩
  cases h with
  | known hb _ ha => simp [mFullE, Mem.update] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFullE, Mem.update] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have := hd 0 SemTestsDeep.fullBlk 1 (by decide) (by simp [mFullE, Mem.update]) rfl trivial
    simp [SemTestsDeep.fullBlk, vEBlk, SemTestsDeep.oneBlk, Mem.setBytes, Mem.addrBound] at h1 this
    omega

/-- **The zero initialisation of a volatile enumerated object that
cannot be placed is undefined** (`Step.initZeroVolUB`, restriction 1
(b)), at its compatible type's size and width. -/
theorem vol_enum_zero_no_place (E : EnvSpec) (log : List Event) (rest : List InitStep) (k : Cont) (stk : List Frame) :
    Step LE E log (.stmt .null (.initRest 1 veTy (.zero #[] :: rest) k) aE stk mFullE) none .wrong :=
  .initZeroVolUB (off := 0) (sty := veTy) (n := 4) (w := 32) rfl (.inl rfl) (fun h => h) rfl rfl rfl (by decide) rfl
    (fun h => by cases h) (mFullE_no_reveal _)

/-! ### The intake's re-check without the volatile qualifier -/

/-- The rejection ids of a local's initialisation step. -/
def initIds (es : Array EnumInfo) (ty : QualType) (st : InitStep) : List String :=
  (VerifiedCC.Frontend.Slice.compInitStep #[] es #[] default ty st).rejections.toList.map (·.id)

/-- **`volatile enum U a[2] = { A };`'s omitted element** (`a[1]`'s zero
step): refused for the volatile object only (`slice.volatile`), its
re-check without the qualifier finding the subobject and its size in
the unit's table, so no `slice.init`. -/
theorem vol_enum_init_recheck :
    initIds unitE.enums va2 z1 = ["slice.volatile"] ∧
      subobject T #[] unitE.enums (VerifiedCC.Frontend.Slice.QualType.unVol va2) [.element 1] = some (4, eTy) := by
  decide

/-- **The re-check reads that table**: with `#[]` the element has no
size, and the re-check adds `slice.init`; with the incomplete entry too. -/
theorem vol_enum_init_recheck_table :
    initIds #[] va2 z1 = ["slice.volatile", "slice.init"] ∧
      initIds unitE.enums (arr (.mk (.enum 3) { volatile := true } none) 2) z1 = ["slice.volatile", "slice.init"] := by
  decide

end VerifiedCC.C.SemTestsEnumAlloc
