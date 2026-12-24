/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Types
import VerifiedCCSpec.C.Varargs

/-!
# The entry of a variadic definition (varargs-defs PR 1a)

The IRs with block memory (`Lc`, `Cfg`) enter a function of the units by
one rule, `CallStep.internal`, whose entry predicate `VaEntry` is the
identity for a function that is not variadic and, for a variadic one,
does what the C semantics' `C.CallStep.internalVa` does after binding the
named parameters: it allocates the register save area `R` (176 bytes)
and the overflow area `O` (the layout's size, at least one byte), both
aligned to 16, and installs the variadic arguments in them as the System
V psABI lays them out (`C.vaLayout`, `C.Mem.vaInstall`). The memory
effect is C's, step for step (the same `Mem.alloc` calls and the same
`vaInstall`), so the lowering's relation keeps memories equal.

A function records whether it is variadic, with the initial `gp_offset`,
`fp_offset` and overflow offset of its named parameters
(`C.vaFixed`), in its `va` field; a call into one records the C types of
its trailing arguments in its signature (`Sig.vaTys`).
-/

namespace VerifiedCC.IR

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The register save area and the overflow area of an entry, allocated
in `m` as `C.CallStep.internalVa` allocates them: the memory after both
allocations, and the two blocks. -/
def vaAlloc (m : Mem) (osz : Nat) : Mem × BlockId × BlockId :=
  let r := m.alloc vaRegSaveSize 16 .untyped (.object true) .unit false
  let o := r.1.alloc (max osz 1) 16 .untyped (.object true) .unit false
  (o.1, r.2, o.2)

/-- **The entry of a function's variadic arguments**, after its named
parameters' blocks `bs`. For a function that is not variadic
(`va = none`), nothing: no frame, the blocks `bs`, the memory unchanged,
whatever the trailing values. For a variadic one, with the initial
offsets `(gp, fp, o)` of its named parameters, the trailing arguments
`vs`, of the promoted C types `tys`, passed by a call from unit `u`, laid
out (`C.vaLayout`) and installed in two new blocks (`vaAlloc`), which must
have a placement (the restriction of `C.CallStep.internalVa`): the frame
`va_start` will read (`C.VaFrame`), and the blocks `bs` then the two new
ones, which end when the activation returns (as `C.CallStep.internalVa`'s
`endBlock (bs ++ [R, O])`). -/
inductive VaEntry (T : Target) (u : Nat) :
    Option (Nat × Nat × Nat) → List CType → List Val → Mem → List BlockId → Option VaFrame → List BlockId → Mem → Prop
  | plain {tys vs m bs} : VaEntry T u none tys vs m bs none bs m
  | va {gp fp o tys vs m bs lay osz} :
      vaLayout T gp fp o (vaArgsOf u tys vs) = some (lay, osz) →
      (∃ pl, Mem.Consistent (vaAlloc m osz).1 pl) →
      VaEntry T u (some (gp, fp, o)) tys vs m bs (some ⟨(vaAlloc m osz).2.1, (vaAlloc m osz).2.2, gp, fp, o⟩)
        (bs ++ [(vaAlloc m osz).2.1, (vaAlloc m osz).2.2])
        ((vaAlloc m osz).1.vaInstall (vaAlloc m osz).2.1 (vaAlloc m osz).2.2 lay)

/-- The arguments a function's named parameters bind: all of them for a
function that is not variadic, the first `n` (its parameters' number)
for a variadic one. -/
def namedArgs {α : Type} (va : Option (Nat × Nat × Nat)) (n : Nat) (vs : List α) : List α :=
  if va.isSome then vs.take n else vs

@[simp] theorem namedArgs_none {α : Type} (n : Nat) (vs : List α) : namedArgs none n vs = vs := rfl

theorem namedArgs_map {α β : Type} (f : α → β) (va : Option (Nat × Nat × Nat)) (n : Nat) (vs : List α) :
    namedArgs va n (vs.map f) = (namedArgs va n vs).map f := by
  unfold namedArgs; split <;> simp [List.map_take]

/-- The psABI class an argument of IR type `t` is passed in, as the flat
semantics and `Mx` lay a variadic argument out (varargs-defs 1a-ii): SSE
for a floating type, otherwise one INTEGER eightbyte (every IR integer
type and the pointer type are at most 8 bytes). -/
def vaClassOfSty (t : Sty) : VaClass := if t.isFlt then .sse else .int 1

/-- The chunk `ch` stores a value of IR type `t` as its `t.width / 8`
little-endian bytes: an integer chunk of the type's size (`_Bool`'s of
one byte), a pointer's (to a function's too), or the float's own. -/
def VaChunkFits : C.Chunk → Sty → Prop
  | .int n _, .int w _ => n = w.bytes
  | .bool, .int w _ => w.bytes = 1
  | .ptr, .ptr | .fnPtr, .ptr => True
  | .flt f, .flt f' => f = f'
  | _, _ => False

/-- **A trailing argument's C type fits the IR type it is passed at**
(varargs-defs 1a-ii): where C lays it out (`C.vaClass` and `C.chunkOf`
both defined), its class is the one the flat semantics gives the IR type
(`vaClassOfSty`) and its chunk stores the IR type's bytes
(`VaChunkFits`). -/
def VaTyFits (c : CType) (t : Sty) : Prop :=
  ∀ k ch, vaClass LeanCFrontend.Target.x86_64_linux c = some k →
    chunkOf LeanCFrontend.Target.x86_64_linux #[] c = some ch → k = vaClassOfSty t ∧ VaChunkFits ch t

/-- The cursors (`gp_offset`, `fp_offset`, overflow offset) past
parameters of IR types `ts`, placed as `vaNext` places arguments of
their classes (`vaClassOfSty`), from `gp`, `fp` and `o`. -/
def fvaFix : Nat → Nat → Nat → List Sty → Nat × Nat × Nat
  | gp, fp, o, [] => (gp, fp, o)
  | gp, fp, o, t :: ts =>
    fvaFix (vaNext gp fp o (vaClassOfSty t)).2.1 (vaNext gp fp o (vaClassOfSty t)).2.2.1
      (vaNext gp fp o (vaClassOfSty t)).2.2.2 ts

/-- **A variadic function's initial offsets, from its parameters' IR
types** (`Bridge.ProgOk.vaFix`): `vaNext` over their classes from
`(0, vaGpEnd, 0)`, as `C.vaFixed` computes them from the named
parameters' C types (Lower's `vaOf`), and as a caller passing every
argument the external way places them. -/
def fvaFixed (ps : List (SlotId × Sty)) : Nat × Nat × Nat := fvaFix 0 vaGpEnd 0 (ps.map (·.2))

/-- The SSE cursor only grows. -/
theorem fvaFix_fp : ∀ (gp fp o : Nat) (ts : List Sty), fp ≤ (fvaFix gp fp o ts).2.1
  | _, _, _, [] => Nat.le_refl _
  | gp, fp, o, t :: ts => by
    simp only [fvaFix]
    refine Nat.le_trans ?_ (fvaFix_fp _ _ _ ts)
    unfold vaNext vaClassOfSty
    split <;> (try split) <;> simp_all <;> omega

/-- The SSE cursor of a variadic function's offsets is past the INTEGER
registers' bytes. -/
theorem fvaFixed_fp (ps : List (SlotId × Sty)) : vaGpEnd ≤ (fvaFixed ps).2.1 := fvaFix_fp _ _ _ _

/-- `VaTyFits` pointwise: the trailing arguments' C types against the
trailing parameters' IR types, as many of each. -/
inductive VaTysFit : List CType → List Sty → Prop
  | nil : VaTysFit [] []
  | cons {c t cs ts} : VaTyFits c t → VaTysFit cs ts → VaTysFit (c :: cs) (t :: ts)

/-- **A call's signature fits the function it enters.** For a function
that is not variadic, the call has its signature (`sig = fsig`, as
before); for a variadic one, the call's starts with the function's
parameters and their marks and has its result (as `Lc.DeclSigOK` for a
variadic declaration), and its trailing arguments' C types
(`Sig.vaTys`) are the trailing parameters', one each, at the IR types
they are passed at (`VaTysFit`, varargs-defs 1a-ii): so the entry lays
out the values the call passes, as the flat semantics lays out their
bits; and the call is through a variadic prototype (`Sig.va`), so its
caller keeps the outgoing area the overflow area lies in. A call through
a prototype with another number of named parameters, or through a type
that is not variadic, does not fit (C17 6.5.2.2p9 with 6.7.6.3p15 makes
it undefined). -/
def SigFits (va : Option (Nat × Nat × Nat)) (fsig sig : Sig) : Prop :=
  if va.isSome then
    fsig.params <+: sig.params ∧ fsig.ret = sig.ret ∧
      fsig.fnParams = sig.fnParams.take fsig.params.length ∧ fsig.fnRet = sig.fnRet ∧
      VaTysFit sig.vaTys (sig.params.drop fsig.params.length) ∧ sig.va = true
  else fsig = sig

@[simp] theorem sigFits_none (fsig sig : Sig) : SigFits none fsig sig ↔ fsig = sig := by
  simp [SigFits]

theorem SigFits.ret {va : Option (Nat × Nat × Nat)} {fsig sig : Sig} (h : SigFits va fsig sig) : fsig.ret = sig.ret := by
  unfold SigFits at h; split at h
  · exact h.2.1
  · rw [h]

theorem SigFits.fnRet {va : Option (Nat × Nat × Nat)} {fsig sig : Sig} (h : SigFits va fsig sig) :
    fsig.fnRet = sig.fnRet := by
  unfold SigFits at h; split at h
  · exact h.2.2.2.1
  · rw [h]

/-- A variadic entry's trailing types are the trailing parameters'. -/
theorem SigFits.vaTys {va : Option (Nat × Nat × Nat)} {fsig sig : Sig} (h : SigFits va fsig sig)
    (hv : va.isSome = true) : VaTysFit sig.vaTys (sig.params.drop fsig.params.length) := by
  unfold SigFits at h; simp only [hv, ↓reduceIte] at h; exact h.2.2.2.2.1

/-- A variadic entry is through a variadic prototype (`Sig.va`): its
caller keeps its outgoing area, where the overflow area lies. -/
theorem SigFits.va {va : Option (Nat × Nat × Nat)} {fsig sig : Sig} (h : SigFits va fsig sig)
    (hv : va.isSome = true) : sig.va = true := by
  unfold SigFits at h; simp only [hv, ↓reduceIte] at h; exact h.2.2.2.2.2

theorem SigFits.params {va : Option (Nat × Nat × Nat)} {fsig sig : Sig} (h : SigFits va fsig sig) :
    fsig.params <+: sig.params := by
  unfold SigFits at h; split at h
  · exact h.1
  · rw [h]; exact List.prefix_refl _

theorem vaEntry_none {T : Target} {u : Nat} {tys : List CType} {vs : List Val} {m : Mem} {bs : List BlockId}
    {va : Option VaFrame} {bs' : List BlockId} {m' : Mem} (h : VaEntry T u none tys vs m bs va bs' m') :
    va = none ∧ bs' = bs ∧ m' = m := by
  cases h; exact ⟨rfl, rfl, rfl⟩

/-- An entry's blocks are the parameters', then its own. -/
theorem VaEntry.blocks {T : Target} {u : Nat} {va : Option (Nat × Nat × Nat)} {tys : List CType} {vs : List Val}
    {m : Mem} {bs : List BlockId} {vf : Option VaFrame} {bs' : List BlockId} {m' : Mem}
    (h : VaEntry T u va tys vs m bs vf bs' m') : ∃ xs, bs' = bs ++ xs := by
  cases h
  · exact ⟨[], (List.append_nil _).symm⟩
  · exact ⟨_, rfl⟩

/-- The plain entry, of a function that is not variadic. -/
theorem VaEntry.ofNone {T : Target} {u : Nat} {va : Option (Nat × Nat × Nat)} {tys : List CType} {vs : List Val}
    {m : Mem} {bs : List BlockId} (h : va = none) : VaEntry T u va tys vs m bs none bs m := h ▸ .plain

end VerifiedCC.IR
