/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.C.VolChecks
import VerifiedCC.C.WritableFacts

/-!
# Tests: a structure result returned in memory (Quake Q5 PR C1a-i)

A covered definition (`DefCovered`) whose result is a structure of more
than 16 bytes, on x86-64, returns it through an object of the caller's
(psABI §3.2.3, `retInMem`): the environment passes the object's address
as the first argument (`InArgs.mem`), the activation keeps it
(`Act.resDest`), and a return with a value stores the value there and
gives the environment the address back (`Step.retOutMem`). The fixture is
a definition `s` of internal linkage returning `struct t { long a, b,
c; }` whose body is a bare return (a Lean body: C17 6.8.6.4p1 forbids
`return;` there, so it is no C source), called in by the environment.

* **Which results are returned in memory** (`retInMem_t`,
  `not_retInMem_16`, `not_retInMem_union`, `not_retInMem_incomplete`,
  `not_retInMem_aarch64`, `not_retInMem_int`): a complete structure of
  more than 16 bytes on x86-64, and nothing else.
* **The definition is covered, and takes the address first**
  (`s_covered`, `s_inShapes`).
* **A call in with a good address enters `s` with the object as its
  result object**, after binding the result slot (`BindRes`), which the
  body's exit frees (`good_callIn`); **the slot is private and its
  binding leaves the object as it was** (`slot_private`); **a call in
  whose slot cannot be placed is `Step.callInUB`**, as one whose
  parameter cannot be placed (`slot_unplaced_ub`).
* **A bad address is the environment's violation** (`bad_no_inArgs`,
  `bad_envViolation`, `bad_envWrong`): no object at the address, so no
  arguments for the call in (`InArgs`), so `EnvViolation`, so
  `Step.envBad`, and the semantics asks nothing more of the units. Nor
  does a call in without the address read as one (`no_inArgs_nil`).
* **A result object gone by the return is the environment's violation**
  (`gone_envWrong`, `Step.retOutMemGone`), and so is one with a `const`
  bit, which the return cannot store into (`const_gone_envWrong`).
* **With a result object, the return to the environment is the
  memory path** (`ret_dest_steps`): never `retOut`, `retOutUB` or
  `retOutShareUB`.
* **A unit-internal return steps as before, whatever the activation**
  (`internal_ret_steps`), and **a unit-internal call starts an
  activation with no result object** (`internal_call_no_dest`).
-/

namespace VerifiedCC.C.SemTestsRetMem

open LeanCFrontend LeanCFrontend.Ast

variable (log : List Event)

/-! ### The fixture -/

def longTy : QualType := .mk (.int .long) {} none
def mLong (n : String) (off : Nat) : Member := { name := some n, type := longTy, offset := off, align := 8 }

/-- `struct t { long a, b, c; }`: 24 bytes. -/
def tComp : Composite :=
  { tag := some "t", isUnion := false, members := #[mLong "a" 0, mLong "b" 8, mLong "c" 16], size := 24, align := 8,
    complete := true, hasFlexibleArray := false, packed := false }
/-- `struct p { long a, b; }`: 16 bytes. -/
def pComp : Composite := { tComp with tag := some "p", members := #[mLong "a" 0, mLong "b" 8], size := 16 }
/-- A synthetic composite of 24 bytes with the union flag set (its members
keep `tComp`'s offsets, so it is no C union layout; only the flag
matters to `retInMem`). -/
def uComp : Composite := { tComp with tag := some "u", isUnion := true }
/-- An incomplete structure, with a recorded size of 24 bytes that
`retInMem` must not read. -/
def iComp : Composite := { tComp with tag := some "i", members := #[], complete := false }

def comps : Array Composite := #[tComp, pComp, uComp, iComp]

def tTy : QualType := .mk (.composite 0) {} none
def sBody : FunctionBody := { params := #[], locals := #[], body := .ret none }
def sTy : FunType := .mk tTy [] false true
def sF : FunctionDecl :=
  { name := "s", symbol := "s", type := sTy, linkage := .internal, definition := .external, isInline := false,
    noreturn := false, body := some sBody, loc := default }
def unitS : Program where
  target := "x86_64-linux"
  composites := comps
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[sF]
def LS : Linked := { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS] }

/-- `s`'s block, at 64, exposed and shared. -/
def sBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 64, exposed := true, born := 0,
    died := none, shared := true, kind := .function (some 0) "s", owner := .unit, ty := .untyped }
/-- The environment's object for the result, at 4096: 24 bytes, aligned
to 8, writable. -/
def bufBlk : Block :=
  { size := 24, align := 8, contents := fun _ => .undef, alive := true, addr := some 4096, exposed := true, born := 0,
    died := none, shared := true, kind := .object true, owner := .envHeap, ty := .unknown }

def mem (bs : BlockId → Option Block) : Mem :=
  { blocks := bs, next := 2, clock := 1, retMasks := [], vaSlots := fun _ _ => none, ambRep := id,
    vaLive := fun _ _ => false, handoffViews := [] }
/-- `s` and the object. -/
def mGood : Mem := mem fun b => if b = 0 then some sBlk else if b = 1 then some bufBlk else none
/-- `s` alone: nothing at 4096. -/
def mBad : Mem := mem fun b => if b = 0 then some sBlk else none
/-- `volatile long[3]`, 24 bytes, every bit volatile. -/
def vArr : QualType := .mk (.array (.mk (.int .long) { volatile := true } none) (.fixed 3)) {} none

/-- `s` and a writable volatile object at 4096, of the result's size: its
declared type is `volatile long[3]`. -/
def mVol : Mem := mem fun b => if b = 0 then some sBlk else if b = 1 then some { bufBlk with
  ty := .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := vArr } } else none
/-- `s` and a writable object at 4096 too short for the result: 16
bytes. -/
def mShort : Mem := mem fun b => if b = 0 then some sBlk else if b = 1 then some { bufBlk with size := 16 } else none

/-- The activation of `s` with the object as its result object. -/
def aS : Act := Act.startIn 0 sF sBody (some (.blk 1 0 .whole))

/-! ### Which results are returned in memory -/

theorem retInMem_t : retInMem Target.x86_64_linux comps #[] (.composite 0) = true := by decide
theorem not_retInMem_16 : retInMem Target.x86_64_linux comps #[] (.composite 1) = false := by decide
theorem not_retInMem_union : retInMem Target.x86_64_linux comps #[] (.composite 2) = false := by decide
theorem not_retInMem_incomplete : retInMem Target.x86_64_linux comps #[] (.composite 3) = false := by decide
theorem not_retInMem_aarch64 : retInMem Target.aarch64_linux comps #[] (.composite 0) = false := by decide
theorem not_retInMem_int : retInMem Target.x86_64_linux comps #[] (.int .long) = false := by decide

/-! ### The definition -/

theorem s_covered : DefCovered LS.target (LS.comps 0) (LS.enums 0) sF.type sBody = true := by decide

/-- A call in to `s` takes one argument, the object's address. -/
theorem s_inShapes : inShapes LS 0 sF sBody = [some (.int 64)] := by decide

theorem target_good : CallInTarget LS mGood 64 0 sF sBody := ⟨0, _, "s", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem target_bad : CallInTarget LS mBad 64 0 sF sBody := ⟨0, _, "s", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### A good address -/

theorem buf_cand : Mem.Cand mGood 4096 1 bufBlk 4096 := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem buf_only_cand (b : BlockId) (blk : Block) (a : Nat) : Mem.Cand mGood 4096 b blk a → b = 1 := by
  rintro ⟨hb, -, ho, -⟩
  by_cases h0 : b = 0
  · subst h0; simp only [mGood, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [sBlk, Block.isObject] at ho
  · by_cases h1 : b = 1
    · exact h1
    · simp [mGood, mem, h0, h1] at hb

/-- The type of `s`'s result slot (`BindRes`): `struct t *`. -/
def slotDecl : DeclTy := LS.declTy 0 (resSlotTy sF)

/-- The slot's type is an unqualified `struct t *`, not `void *` or the
structure itself. -/
theorem slotTy_eq : resSlotTy sF = .mk (.pointer tTy) {} none := rfl

/-- For a `const`-qualified result, the slot points to the qualified
type: the pointee keeps its qualifiers, and the pointer itself has none. -/
theorem slotTy_qual :
    resSlotTy { sF with type := .mk (.mk (.composite 0) { const := true } none) [] false true } =
      .mk (.pointer (.mk (.composite 0) { const := true } none)) {} none := rfl

/-- `mGood` (after the address's decoding) with the result slot
allocated: block 2, of 8 bytes. -/
def mSlot : Mem := (mGood.bumpAmb.alloc 8 8 slotDecl (.object true) .unit false).1

/-- A placement of `mSlot`: `s` at 64, the object at 4096, the slot at
8192. -/
def plSlot : BlockId → Nat := fun b => if b = 0 then 64 else if b = 1 then 4096 else 8192

theorem slot_consistent : mSlot.Consistent plSlot := by
  have hcase : ∀ x : Nat, x = 0 ∨ x = 1 ∨ x = 2 ∨ (x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2) := fun x => by omega
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [mSlot, Mem.alloc, Mem.update, Mem.bumpAmb, mGood, mem] at hc⟩
  · rcases hcase b with rfl | rfl | rfl | ⟨h0, h1, h2⟩ <;>
      simp [mSlot, Mem.alloc, Mem.update, Mem.bumpAmb, mGood, mem, *] at hb <;> subst hb <;>
      exact Block.placed_of_le (by decide) (by decide) (by decide) (by simp [sBlk, bufBlk, plSlot])
  · rcases hcase b with rfl | rfl | rfl | ⟨h0, h1, h2⟩ <;>
      rcases hcase b' with rfl | rfl | rfl | ⟨h0', h1', h2'⟩ <;>
      simp [mSlot, Mem.alloc, Mem.update, Mem.bumpAmb, mGood, mem, *] at hb hb' hne <;>
      subst hb hb' <;> simp [plSlot, sBlk, bufBlk]

/-- **A call in with the object's address enters `s`, with the object
as its result object** (`InArgs.mem`), **after binding the result slot**
(`BindRes`): the slot, block 2, is the one block the body's exit frees. -/
theorem good_callIn : ∃ m₃,
    Step LS EnvSpec.any log (.wait [] mGood) (some (.callIn 64 [.mk 64 4096] [] 0 0))
      (.stmt sBody.body (.endBlock [2] .stop) aS (recordEv [] (.callIn 64 [.mk 64 4096] [] 0 0)) m₃) := by
  apply Exists.intro
  exact .callIn (by exact trivial) target_good s_covered .nil
    (.mem (by decide) (.ptr (fun _ h => nomatch h) (.one (v := 4096) buf_cand buf_only_cand)) rfl rfl
      (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl (by writable_bytes)
      (by rintro ⟨_, _, -, -, -, h⟩; simp [Block.VolatileAt, bufBlk] at h) .nil)
    (.some (n := 8) rfl rfl ⟨plSlot, slot_consistent⟩
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl))
    rfl .nil (Mem.not_envMeets_zero _ _)

/-- **The result slot is private, and its binding leaves the result
object as it was**: whatever `BindRes` binds for `s` in `mGood`, after
the address's decoding, is block 2 alone, owned by the units, not
exposed and not shared, and block 1 (the environment's object) is unchanged. -/
theorem slot_private {m₂ : Mem} {rs : List BlockId} (h : BindRes LS aS mGood.bumpAmb (some (.blk 1 0 .whole)) m₂ rs) :
    rs = [2] ∧ (m₂.blocks 2).map (·.owner) = some .unit ∧ (m₂.blocks 2).map (·.exposed) = some false ∧
      (m₂.blocks 2).map (·.shared) = some false ∧ m₂.blocks 1 = mGood.blocks 1 := by
  cases h with
  | some _ _ _ hi =>
    cases hi with
    | mk _ hb _ =>
      simp only [Mem.alloc, Mem.update, Mem.bumpAmb, mGood, mem, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [Mem.update, Mem.commit, Mem.setBytes, Mem.alloc, Mem.bumpAmb, mGood, mem]

/-! ### A result slot that cannot be placed -/

/-- A function block at 8192, of which `mClash` has two. -/
def clashBlk : Block := { sBlk with addr := some 8192, kind := .function none "x" }
/-- `mGood` with two blocks both recorded at 8192: no placement places
both, so none places the result slot either. -/
def mClash : Mem := { mem (fun b => if b = 0 then some sBlk else if b = 1 then some bufBlk
  else if b = 2 then some clashBlk else if b = 3 then some clashBlk else none) with next := 4 }

theorem target_clash : CallInTarget LS mClash 64 0 sF sBody := ⟨0, _, "s", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem clash_cand : Mem.Cand mClash 4096 1 bufBlk 4096 := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem clash_only_cand (b : BlockId) (blk : Block) (a : Nat) : Mem.Cand mClash 4096 b blk a → b = 1 := by
  rintro ⟨hb, -, ho, -⟩
  have hcase : ∀ x : Nat, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ (x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3) := fun x => by omega
  rcases hcase b with rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3⟩
  · simp only [mClash, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [sBlk, Block.isObject] at ho
  · rfl
  · simp [mClash, mem] at hb; subst hb; simp [clashBlk, sBlk, Block.isObject] at ho
  · simp [mClash, mem] at hb; subst hb; simp [clashBlk, sBlk, Block.isObject] at ho
  · simp [mClash, mem, h0, h1, h2, h3] at hb

theorem clash_inArgs : InArgs LS mClash 0 sF sBody [.mk 64 4096] mClash.bumpAmb [] (some (.blk 1 0 .whole)) :=
  .mem (by decide) (.ptr (fun _ h => nomatch h) (.one (v := 4096) clash_cand clash_only_cand)) rfl rfl
    (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl (by writable_bytes)
    (by rintro ⟨_, _, -, -, -, h⟩; simp [Block.VolatileAt, bufBlk] at h) .nil

/-- No result slot can be placed in `mClash`. -/
theorem clash_no_slot {m₂ : Mem} {rs : List BlockId} :
    ¬ BindRes LS (Act.startIn 0 sF sBody (some (.blk 1 0 .whole))) mClash.bumpAmb (some (.blk 1 0 .whole)) m₂ rs := by
  intro h
  cases h with
  | some _ _ hpl _ =>
    obtain ⟨pl, hc⟩ := hpl
    have p2 := (hc.1 2 clashBlk rfl).2.2.2 8192 rfl
    have p3 := (hc.1 3 clashBlk rfl).2.2.2 8192 rfl
    have d := hc.2.1 2 3 clashBlk clashBlk (by decide) rfl rfl (by simp [Mem.lifetimesOverlap, clashBlk, sBlk])
      (by simp [Mem.lifetimesOverlap, clashBlk, sBlk])
    simp only [clashBlk, sBlk] at d
    omega

/-- **A call in whose result slot cannot be placed is `Step.callInUB`**,
as one whose parameter cannot be placed is (restriction 1 (a);
docs/C-SEMANTICS.md, the result slot): `s` has no parameters, so the
slot is what fails. -/
theorem slot_unplaced_ub :
    Step LS EnvSpec.any log (.wait [] mClash) (some (.callIn 64 [.mk 64 4096] [] 0 0)) .wrong :=
  .callInUB trivial target_clash s_covered .nil clash_inArgs
    (fun ⟨_, _, _, _, _, h, _⟩ => clash_no_slot h) (Mem.not_envMeets_zero _ _)

/-! ### A bad address -/

theorem resolve_obj {m : Mem} {q : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (h : Mem.Resolve m q n al b off) :
    ∃ blk, m.blocks b = some blk ∧ blk.isObject := by
  cases h with
  | blk hb _ ho | amb hb _ ho => exact ⟨_, hb, ho⟩

theorem resolve_size {m : Mem} {q : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (h : Mem.Resolve m q n al b off) :
    ∃ blk, m.blocks b = some blk ∧ n ≤ blk.size := by
  cases h with
  | blk hb _ _ hle => exact ⟨_, hb, by omega⟩
  | amb hb _ _ hle => exact ⟨_, hb, hle⟩

/-- `mBad` has no object. -/
theorem bad_no_obj (b : BlockId) (blk : Block) (hb : mBad.bumpAmb.blocks b = some blk) : blk.isObject = false := by
  by_cases h0 : b = 0
  · subst h0
    simp only [Mem.bumpAmb, mBad, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
  · simp [Mem.bumpAmb, mBad, mem, h0] at hb

/-- No object of `mBad` is at 4096. -/
theorem bad_no_cand (b : BlockId) (blk : Block) (a : Nat) : ¬ Mem.Cand mBad 4096 b blk a := by
  rintro ⟨hb, -, ho, -⟩
  by_cases h0 : b = 0
  · subst h0; simp only [mBad, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [sBlk, Block.isObject] at ho
  · simp [mBad, mem, h0] at hb

/-- **No arguments for a call in to `s` with an address where there is
no object.** -/
theorem bad_no_inArgs : ¬ ∃ m₂ vs dest, InArgs LS mBad 0 sF sBody [.mk 64 4096] m₂ vs dest := by
  rintro ⟨m₂, vs, dest, h⟩
  cases h with
  | scalar hr => exact absurd hr (by decide)
  | mem _ ha _ _ hres =>
    cases ha with
    | funPtr hf => cases hf
    | ptr _ _ =>
      obtain ⟨blk, hb, ho⟩ := resolve_obj hres
      rw [bad_no_obj _ _ hb] at ho; cases ho

/-- `mShort`'s blocks have at most 16 bytes. -/
theorem short_size (b : BlockId) (blk : Block) (hb : mShort.bumpAmb.blocks b = some blk) : blk.size ≤ 16 := by
  by_cases h0 : b = 0
  · subst h0
    simp only [Mem.bumpAmb, mShort, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; decide
  · by_cases h1 : b = 1
    · subst h1
      simp only [Mem.bumpAmb, mShort, mem, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hb; subst hb; decide
    · simp [Mem.bumpAmb, mShort, mem, h0, h1] at hb

/-- **No arguments for a call in to `s` with the address of a writable
object too short for the result.** -/
theorem short_no_inArgs : ¬ ∃ m₂ vs dest, InArgs LS mShort 0 sF sBody [.mk 64 4096] m₂ vs dest := by
  rintro ⟨m₂, vs, dest, h⟩
  cases h with
  | scalar hr => exact absurd hr (by decide)
  | mem _ ha hn _ hres =>
    cases hn
    cases ha with
    | funPtr hf => cases hf
    | ptr _ _ =>
      obtain ⟨blk, hb, hle⟩ := resolve_size hres
      have := short_size _ _ hb
      have h24 : (LS.comps 0)[0].size = 24 := rfl
      omega

/-- `mVol`'s only object is of 24 bytes, its first bit volatile. -/
theorem vol_obj (b : BlockId) (blk : Block) (hb : mVol.bumpAmb.blocks b = some blk) (ho : blk.isObject) :
    blk.VolatileAt 0 0 ∧ blk.size = 24 := by
  by_cases h0 : b = 0
  · subst h0
    simp only [Mem.bumpAmb, mVol, mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [sBlk, Block.isObject] at ho
  · by_cases h1 : b = 1
    · subst h1
      simp only [Mem.bumpAmb, mVol, mem, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hb; subst hb
      exact ⟨Block.volatileAt_of_volAtB (by decide +kernel), rfl⟩
    · simp [Mem.bumpAmb, mVol, mem, h0, h1] at hb

theorem resolve_off {m : Mem} {q : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (h : Mem.Resolve m q n al b off) :
    ∃ blk, m.blocks b = some blk ∧ blk.isObject ∧ off + n ≤ blk.size := by
  cases h with
  | blk hb _ ho hle => exact ⟨_, hb, ho, hle⟩
  | amb hb _ ho hle => exact ⟨_, hb, ho, by omega⟩

/-- **No arguments for a call in to `s` with the address of a writable
volatile object**: the callee's stores are no volatile accesses. -/
theorem vol_no_inArgs : ¬ ∃ m₂ vs dest, InArgs LS mVol 0 sF sBody [.mk 64 4096] m₂ vs dest := by
  rintro ⟨m₂, vs, dest, h⟩
  cases h with
  | scalar hr => exact absurd hr (by decide)
  | @mem a args m₀ p n al b off blk m₂ vs _ ha hn _ hres hb _ hv =>
    cases hn
    cases ha with
    | funPtr hf => cases hf
    | ptr _ _ =>
      obtain ⟨blk, hb', ho, hle⟩ := resolve_off hres
      rw [hb] at hb'; cases hb'
      obtain ⟨hvol, hsz⟩ := vol_obj _ _ hb ho
      have h24 : (LS.comps 0)[0].size = 24 := rfl
      obtain rfl : off = 0 := by omega
      exact hv ⟨0, 0, Nat.le_refl _, by omega, by decide, hvol⟩

/-- **Nor does a call in without the address read as one.** -/
theorem no_inArgs_nil {m : Mem} : ¬ ∃ m₂ vs dest, InArgs LS m 0 sF sBody [] m₂ vs dest := by
  rintro ⟨m₂, vs, dest, h⟩
  cases h with
  | scalar hr => exact absurd hr (by decide)

/-- **The call in with the bad address is the environment's
violation.** -/
theorem bad_envViolation : EnvViolation LS EnvSpec.any log [] mBad (.callIn 64 [.mk 64 4096] [] 0 0) :=
  .inr ⟨mBad, .nil, .inr ⟨0, sF, sBody, target_bad, s_covered, by decide⟩,
    .inr (.inr (.inl ⟨0, sF, sBody, target_bad, bad_no_inArgs⟩))⟩

/-- **So it steps to `envWrong`**: the semantics asks nothing of the
units after it. -/
theorem bad_envWrong :
    Step LS EnvSpec.any log (.wait [] mBad) (some (.callIn 64 [.mk 64 4096] [] 0 0)) .envWrong :=
  .envBad (bad_envViolation log)

/-- **But with operations that fail at placement, the bad address is no
violation that `Step.envPlaceUB` must see first**: the response passes
`EnvRespOK`, whose call in need only decode (`InArgsDecode`), since the
operations may be what announce the result object. -/
theorem bad_respOK : EnvRespOK LS [] mBad (.callIn 64 [.mk 64 4096] [] 0 0) := by
  refine ⟨0, sF, sBody, target_bad, s_covered, by decide, ?_⟩
  rw [InArgsDecode, if_pos (show retInMem LS.target (LS.comps 0) (LS.enums 0) sF.type.ret.ty = true from rfl)]
  exact ⟨_, [], _, _, _, _, rfl, .ptr (fun _ h => nomatch h) (.none bad_no_cand), .nil⟩

/-! ### A result object gone by the return -/

/-- **A return of `s` whose result object is no longer there is the
environment's violation** (`Step.retOutMemGone`). -/
theorem gone_envWrong {bs : List AByte} {k : Cont} : Step LS EnvSpec.any log (.ret (.agg bs) k aS [] mBad) none .envWrong :=
  .retOutMemGone (fun _ _ _ _ _ h => nomatch h) rfl (fun h => nomatch h) rfl rfl (by
    rintro ⟨b, off, blk, hr, hb, -⟩
    cases hr with
    | blk hb' =>
      simp [mBad, mem] at hb')

/-- `const long[3]`, 24 bytes, every bit `const`. -/
def cArr : QualType := .mk (.array (.mk (.int .long) { const := true } none) (.fixed 3)) {} none

/-- `s` and, at 4096, a live object of the result's size whose declared
type is `const long[3]`: storage (`object true`), but every bit `const`
(`Block.ConstAt`). -/
def mConst : Mem := mem fun b => if b = 0 then some sBlk else if b = 1 then some { bufBlk with
  ty := .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := cArr } } else none

/-- **A return of `s` whose result object has a `const` bit is the
environment's violation**, not stuck: `retOutMem`'s store
(`Mem.StoreAgg`) needs the bytes writable (`Block.WritableBytes`), and
`Step.retOutMemGone` asks exactly that no resolution of the address has
them, so one of the two applies. -/
theorem const_gone_envWrong {bs : List AByte} {k : Cont} :
    Step LS EnvSpec.any log (.ret (.agg bs) k aS [] mConst) none .envWrong :=
  .retOutMemGone (fun _ _ _ _ _ h => nomatch h) rfl (fun h => nomatch h) rfl rfl (by
    rintro ⟨b, off, blk, hr, hb, hw⟩
    cases hr with
    | blk hb' =>
      rw [hb'] at hb; cases hb
      simp only [mConst, mem, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hb'; subst hb'
      refine Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.le_refl _) (by decide) (by decide) ?_ hw
      refine ⟨by decide, ?_⟩
      exact VerifiedCC.C.constAt_array1 (m := 3) (e := .mk (.int .long) { const := true } none) (qa := {}) (w := none)
        rfl (by intro c h; cases h) (by intro e l h; cases h) (sz := 8) (by decide +kernel) rfl (by decide) (by decide))

/-! ### The return to the environment, with a result object -/

/-- **With a result object, a return to the environment is the memory
path**: it stores the result and gives back the address (`retOutMem`),
or, for a definition that returned no value, stores nothing and gives
any INTEGER bits (`retOutMemMissing`), or is
undefined (`retOutMemShareUB`, `retOutMemMissingShareUB`,
`retNoreturnUB`), the environment's violation (`retOutMemGone`), or the
placement refusal (`retOutMemRefused`, `retOutMemMissingRefused`); never
`retOut`, `retOutUB`, `retOutShareUB` or `retOutRefused`. -/
theorem ret_dest_steps {L : Linked} {E : EnvSpec} {v : Val} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {p : Ptr} {l : Option Event} {s : State} (hd : a.resDest = some p)
    (hn : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') (hs : Step L E log (.ret v k a stk m) l s) :
    s = .envWrong ∨ s = .wrong ∨ s = .refused ∨ ∃ r sn, l = some (.retOut (some r) sn) := by
  cases hs with
  | retInternal => exact absurd rfl (hn _ _ _ _ _)
  | retIndetUB => exact absurd rfl (hn _ _ _ _ _)
  | retOut _ h | retOutUB _ h | retOutShareUB _ h | retOutRefused _ h => rw [hd] at h; cases h
  | retOutMem => exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  | retOutMemMissing => exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  | retOutMemRefused | retOutMemMissingRefused => exact .inr (.inr (.inl rfl))
  | retOutMemShareUB | retOutMemMissingShareUB | retNoreturnUB => exact .inr (.inl rfl)
  | retOutMemGone => exact .inl rfl

/-! ### Unit-internal calls and returns -/

/-- **A unit-internal return steps as before, whatever the activation's
result object**: into the caller's hole, or undefined. -/
theorem internal_ret_steps {L : Linked} {E : EnvSpec} {v : Val} {k : Cont} {a : Act} {e : RExpr} {c : ExprCont}
    {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (hs : Step L E log (.ret v k a (.internal e c k' a' :: stk) m) l s) :
    l = none ∧ (s = .wrong ∨
      ∃ fp e', PlugRet e (.hole fp) (.val v fp.settleCall) e' ∧ s = .expr e' c k' a' stk (m.freeAll k.scopes)) := by
  cases hs with
  | retInternal _ hp => exact ⟨rfl, .inr ⟨_, _, hp, rfl⟩⟩
  | retIndetUB | retNoreturnUB => exact ⟨rfl, .inl rfl⟩
  | retOut hne | retOutUB hne | retOutShareUB hne | retOutMem hne | retOutMemMissing hne | retOutMemShareUB hne
    | retOutMemMissingShareUB hne | retOutMemGone hne | retOutRefused hne | retOutMemRefused hne
    | retOutMemMissingRefused hne => exact absurd rfl (hne _ _ _ _ _)

/-- Binding parameters keeps the activation's result object. -/
theorem bindParams_resDest {L : Linked} {a : Act} {m : Mem} {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : BindParams L a m ps vs a' m' bs) : a'.resDest = a.resDest := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih | consFlt _ _ _ _ _ _ _ _ _ _ _ ih | consAgg _ _ _ _ _ _ _ _ ih => exact ih

/-- **A unit-internal call starts an activation with no result object**
(`CallStep` binds the parameters of `Act.start`), so its return is
never the memory path: a normal one is `retInternal`, as before (the
other outcomes: `internal_ret_steps`). -/
theorem internal_call_no_dest {L : Linked} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {m : Mem}
    {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L (Act.start u d body) m ps vs a' m' bs) : a'.resDest = none :=
  bindParams_resDest h

end VerifiedCC.C.SemTestsRetMem
