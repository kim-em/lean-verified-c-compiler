/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: the loader's writes (ledger 195 T a)

A dynamic loader that runs before the program may write the units' data
objects that `Linked.loaderObjs` lists, a conservative list of candidates
(`EnvOp.loaderWrite`, `Block.loaderData`), until it hands control to the program
(`EnvOp.handoff`, `Mem.handedOff`; docs/C-SEMANTICS.md, *Linking*).
Tests of the definitions only; `scripts/mutation_check.py` checks that
they reject their mutations.

* before the handoff, a write of a listed object is a permitted
  operation, and the byte is there afterwards (`loader_write_before`);
* after the handoff the same write is not permitted, and is the
  environment's violation (`loader_write_after_handoff`);
* a second handoff is a violation too (`second_handoff_bad`);
* a write of an object the loader does not list is not permitted, and is
  a violation (`loader_write_unlisted`);
* a startup memory of a link with no list (every existing link) permits no
  handoff, which is the environment's violation, so those links permit
  the executions they did (`handoff_bad_of_loaderObjs_nil`,
  `no_handoff_of_loaderObjs_nil`, `handoff_without_list_bad`);
* startup-derived (#1304): in a link that lists `__malloc_replaced`, a
  unit's tentative definition of it with external linkage, the
  environment does not reach the block at startup, so a startup memory has
  it unshared, unexposed and marked (`listed_private_at_startup`); the
  loader writes it before the handoff (`listed_loader_write`), and after
  the handoff neither an ordinary write of the environment nor a loader
  write is permitted, both the environment's violation
  (`listed_after_handoff`).
-/

namespace VerifiedCC.C.SemTestsLoader

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

/-- A private `int` of the units, the loader's data object `obj`.

Built by hand; its startup-derived counterpart, a block a startup memory
(`InitMem`) gives a listed object, private because `ExportReach.sym`
excludes a loader data object (#1304), is `mrBlk`
(`listed_private_at_startup`). -/
def objBlk : Block := { blk0 fxInt 4 4 (.object true) .unit none false with loaderData := some "obj" }

/-- The memory with only `objBlk`, before the handoff, of a link that lists
loader data objects (`Mem.loaderOn`). -/
def mL : Mem := { mem1 objBlk with loaderOn := true }

/-- **Before the handoff** the loader may write `obj`'s first byte, though
the block is private, and the byte is 5 afterwards. -/
theorem loader_write_before :
    Mem.EnvOps EnvSpec.any.imageArea mL [.loaderWrite "obj" 0 5] (mL.update 0 (Mem.setBytes objBlk 0 [.int 5])) ∧
      ((mL.update 0 (Mem.setBytes objBlk 0 [.int 5])).blocks 0).map (·.contents 0) = some (.int 5) := by
  refine ⟨.loaderWrite rfl rfl rfl rfl (by decide) (by writable_bytes) .nil, ?_⟩
  simp [mL, mem1, Mem.update, Mem.setBytes]

/-- **After the handoff** the same write is not permitted, and is the
environment's violation. -/
theorem loader_write_after_handoff :
    (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea mL [.handoff, .loaderWrite "obj" 0 5] m') ∧
      Mem.EnvBadOps EnvSpec.any.imageArea mL [.handoff, .loaderWrite "obj" 0 5] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .handoff rfl rfl (.loaderWriteBad (.inl rfl))⟩
  cases h with
  | handoff _ _ h =>
    cases h with
    | loaderWrite h0 => exact absurd h0 (by decide)

/-- **A second handoff** is the environment's violation. -/
theorem second_handoff_bad : (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea mL [.handoff, .handoff] m') ∧
    Mem.EnvBadOps EnvSpec.any.imageArea mL [.handoff, .handoff] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .handoff rfl rfl (.handoffBad (.inr rfl))⟩
  cases h with
  | handoff _ _ h =>
    cases h with
    | handoff _ h0 => exact absurd h0 (by decide)

/-- **An object the loader does not list** (`loaderData = none`) may not
be written, before the handoff too. -/
theorem loader_write_unlisted :
    (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea (mem1 (blk0 fxInt 4 4 (.object true) .unit none false))
      [.loaderWrite "obj" 0 5] m') ∧
    Mem.EnvBadOps EnvSpec.any.imageArea (mem1 (blk0 fxInt 4 4 (.object true) .unit none false)) [.loaderWrite "obj" 0 5] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .loaderWriteBad (.inr fun b blk hb hd _ => ?_)⟩
  · cases h with
    | loaderWrite _ hb hd =>
      simp only [mem1] at hb
      split at hb
      · cases hb; cases hd
      · cases hb
  · simp only [mem1] at hb
    split at hb
    · cases hb; cases hd
    · cases hb

/-- **No handoff without a list**: in a startup memory of a link that
lists no loader data object, the handoff is the environment's violation. -/
theorem handoff_bad_of_loaderObjs_nil {L : Linked} {m : Mem} {A : Nat → Prop} {ops : List EnvOp}
    (h : InitMem L m) (hl : L.loaderObjs = []) : Mem.EnvBadOps A m (.handoff :: ops) :=
  .handoffBad (.inl (by rw [h.loaderOn, hl]; rfl))

/-- **No handoff without a list**, as a permitted operation: a startup
memory of a link with no list permits no handoff, so such a link (every
existing link) emits none. -/
theorem no_handoff_of_loaderObjs_nil {L : Linked} {m : Mem} {A : Nat → Prop} {ops : List EnvOp}
    (h : InitMem L m) (hl : L.loaderObjs = []) : ¬ ∃ m', Mem.EnvOps A m (.handoff :: ops) m' := by
  rintro ⟨m', hops⟩
  cases hops with
  | handoff hon _ _ =>
    rw [h.loaderOn, hl] at hon
    cases hon

/-- **A handoff without a list** (`Mem.loaderOn` false, the default of
every memory of a link with no list) is not permitted, and is the
environment's violation. -/
theorem handoff_without_list_bad :
    (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea (mem1 objBlk) [.handoff] m') ∧
      Mem.EnvBadOps EnvSpec.any.imageArea (mem1 objBlk) [.handoff] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .handoffBad (.inl rfl)⟩
  cases h with
  | handoff hon _ _ => exact absurd hon (by decide)

/-! ### Startup: a listed object is private (#1304) -/

/-- `int __malloc_replaced;`: a tentative definition with external
linkage, as the frontend gives it. -/
def gMR : GlobalVar :=
  { name := "__malloc_replaced", symbol := "__malloc_replaced", type := intTy, linkage := .external,
    status := .tentative, threadLocal := false, align := 4, loc := default }

def PMR : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[], globals := #[gMR], functions := #[] }

/-- The unit, linked with `__malloc_replaced` listed as a loader data
object (`Linked.loaderObjs`). -/
def LMR : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [PMR], loaderObjs := ["__malloc_replaced"] }

/-- `__malloc_replaced`'s startup block: four zero bytes (C17 6.9.2p2,
6.7.9p10), not shared, exposed or revealed, and marked as the loader's
data object. -/
def mrBlk : Block :=
  { size := 4, align := 4, contents := fun i => (List.replicate 4 (.int 0 : AByte)).getD i .undef, alive := true,
    addr := none, exposed := false, born := 0, died := none, shared := false, kind := .object true,
    owner := .unit, ty := LMR.declTy 0 intTy, loaderData := some "__malloc_replaced" }

def mMR₀ : Mem :=
  { blocks := fun b => if b = 0 then some mrBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false, loaderOn := true }

/-- `mMR₀` with its own shared view as the top-level environment's
initial view (`InitMem.handoffViews`). -/
def mMR : Mem := { mMR₀ with handoffViews := [mMR₀.sharedView] }

theorem mMR_cases {b : BlockId} {blk : Block} (h : mMR.blocks b = some blk) : b = 0 ∧ blk = mrBlk := by
  by_cases h0 : b = 0
  · subst h0; exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [mMR, mMR₀, h0] at h

/-- **A listed object is private at startup** (#1304): `mMR` is a
startup memory of `LMR` (`InitMem`), whose block of `__malloc_replaced`
is not shared, exposed or revealed, and is marked as the loader's data
object. The environment does not reach it: not by its symbol, which
`ExportReach.sym` excludes for a loader data object; it is no block of
the environment's; and no block holds a pointer to it. -/
theorem listed_private_at_startup :
    InitMem LMR mMR ∧ mMR.blocks 0 = some mrBlk ∧ mrBlk.shared = false ∧ mrBlk.exposed = false ∧
      mrBlk.addr = none ∧ mrBlk.loaderData = some "__malloc_replaced" := by
  have hs : LMR.syms = [⟨none, "__malloc_replaced"⟩] := by decide
  have hst : LMR.strs = [] := by decide
  have hun : ∀ b, ¬ ExportReach LMR mMR b := by
    intro b h
    induction h with
    | sym hs' hu hl =>
      rename_i b s
      rw [hs] at hs'
      match b, hs' with
      | 0, hs' => cases hs'; exact absurd hl (by decide)
    | env hb ho => obtain ⟨-, rfl⟩ := mMR_cases hb; cases ho
    | word _ _ _ _ ih => exact ih
  refine ⟨⟨by rw [hs, hst]; decide, rfl, ?_, fun i x h => by simp [hst] at h, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨_, consistent_one mrBlk 4096 (by decide) (by decide) (by decide) (fun x hx => by cases hx)⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, rfl, rfl,
    fun b blk hb ho _ => by obtain ⟨-, rfl⟩ := mMR_cases hb; simp [mrBlk, Block.isObject] at ho,
    fun b blk hb => by obtain ⟨-, rfl⟩ := mMR_cases hb; rfl⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  · intro b s h
    rw [hs] at h
    match b, h with
    | 0, h =>
      cases h
      exact ⟨mrBlk, rfl, .objUnit rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl, rfl, rfl, rfl⟩
  · intro b h1 h2; rw [hs, hst] at h1; simp only [List.length_singleton, List.length_nil] at h1
    have h2' : b < 1 := h2
    omega
  · intro b h
    have h' : 1 ≤ b := h
    show (if b = 0 then _ else none) = none
    have h0 : b ≠ 0 := fun e => by subst e; exact absurd h' (by decide)
    simp [h0]
  · intro b blk hb ho; obtain ⟨-, rfl⟩ := mMR_cases hb; cases ho
  · intro b blk hb
    obtain ⟨rfl, rfl⟩ := mMR_cases hb
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (hun 0)⟩
  · intro b blk hb; obtain ⟨rfl, rfl⟩ := mMR_cases hb; rfl
  · intro b blk hb; obtain ⟨rfl, rfl⟩ := mMR_cases hb; rfl
  · intro b blk hb; obtain ⟨rfl, rfl⟩ := mMR_cases hb; rfl
  · intro b blk hb; obtain ⟨rfl, rfl⟩ := mMR_cases hb; rfl
  · intro b blk hb; obtain ⟨rfl, rfl⟩ := mMR_cases hb; decide

/-- **Before the handoff** the loader writes the listed object of the
startup memory, though it is private. -/
theorem listed_loader_write :
    Mem.EnvOps EnvSpec.any.imageArea mMR [.loaderWrite "__malloc_replaced" 0 1]
      (mMR.update 0 (Mem.setBytes mrBlk 0 [.int 1])) :=
  .loaderWrite rfl rfl rfl rfl (by decide) (by writable_bytes) .nil

/-- **After the handoff** neither an ordinary write of the environment,
at any address, nor a loader write of the listed object is permitted, and
each is the environment's violation: the ordinary write because the
object is not shared, so no address is one the environment may write
(`SharedAt`); the loader write because the handoff has come
(`Mem.handedOff`), which forbids it even of a shared block. -/
theorem listed_after_handoff (a : Nat) :
    (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea mMR [.handoff, .write a 1] m') ∧
      Mem.EnvBadOps EnvSpec.any.imageArea mMR [.handoff, .write a 1] ∧
      (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea mMR [.handoff, .loaderWrite "__malloc_replaced" 0 1] m') ∧
      Mem.EnvBadOps EnvSpec.any.imageArea mMR [.handoff, .loaderWrite "__malloc_replaced" 0 1] := by
  have hsa : ∀ b blk base, ¬ Mem.SharedAt { mMR with handedOff := true } a b blk base := by
    rintro b blk base ⟨hb, -, -, hsh, -⟩
    obtain ⟨-, rfl⟩ := mMR_cases hb
    cases hsh
  refine ⟨fun ⟨m', h⟩ => ?_, .handoff rfl rfl (.writeBad fun b blk base h => absurd h (hsa b blk base)),
    fun ⟨m', h⟩ => ?_, .handoff rfl rfl (.loaderWriteBad (.inl rfl))⟩
  · cases h with
    | handoff _ _ h =>
      cases h with
      | write h => exact hsa _ _ _ h
  · cases h with
    | handoff _ _ h =>
      cases h with
      | loaderWrite h0 => exact absurd h0 (by decide)

end VerifiedCC.C.SemTestsLoader
