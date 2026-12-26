/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteRound

/-!
# A promoted parameter's binding (M3-d-1)

docs/design/OPT.md, section 3.3 (M3), the ruling of 2026-12-25 for
parameter slots, option (a), its points 1 and 2 at the level of values
and bytes. A parameter's slot is initialised by `Cfg.BindParams` with
the argument `v` at the chunk of the parameter's IR type
(`Mem.Initialise` at `chunkOf t`; the named arguments after the hidden
result pointer, `slotArgs`). Both ways into a function give
determinate arguments: an internal call refuses an indeterminate one
(`Cfg.CallStep.internal`, `¬ v.Indet`), and a call from the environment
(`Cfg.Step.callIn`: a callback, or the open program's first call)
converts each by `Cfg.OfAbi`, which gives no indeterminate value
(`ofAbi_not_indet`, `ofAbiList_not_indet`). At an integer chunk `encode`
also accepts `.undef` and a `.mixed` value of the chunk's size; of a
value that is not indeterminate it succeeds only for an integer, and
gives integer bytes (`param_encode_int`): no pointer fragment and no
`.undef`. A `plain` or `char` load of those bytes at that type, through
the slot's own (unambiguous) address, leaves the memory as it is and
reads the integer converted to the type (`param_load`, `param_loadV`,
from `load_roundTrip` and `loadV_roundTrip`): the prologue's load that
M3-d-2 adds is effect-free and its value is a function of the bytes.
That every later load of the slot reads those bytes until a write is
M3-c's startup, ownership and privacy invariant.

That the binding's bytes are the slot's at the activation's start (with
the parameters' slots distinct, `Cfg.FuncOk`'s `paramsNodup`, and
`VaEntry` leaving them as they are) is M3-d-2a's
(`Proof/Opt/PromoteEntry.lean`'s `entry_par` at the binding, and
`trk_total`'s `Keep.vaEntry` step for a variadic internal call); that the prologue's load
has a step (point 3), with the simulation, is M3-d-2b's.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.C VerifiedCC.Compile.Opt

/-- **An ABI value from the environment is not indeterminate.** -/
theorem ofAbi_not_indet {m m' : Mem} {t : AbiTy} {a : AbiVal} {v : Val} (h : Cfg.OfAbi m t a m' v) : ¬ v.Indet := by
  cases h <;> simp [Val.Indet]

theorem ofAbiList_not_indet {m m' : Mem} {ts : List AbiTy} {as : List AbiVal} {vs : List Val}
    (h : Cfg.OfAbiList m ts as m' vs) : ∀ v ∈ vs, ¬ v.Indet := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ofAbi_not_indet h₁
    · exact ih v hv

/-- **A binding at an integer type**: the encoding of an argument that is
not indeterminate succeeds only for an integer, and its bytes are
integers. -/
theorem param_encode_int {w : Bits} {s : Bool} {v : Val} {bs : List AByte} (hv : ¬ v.Indet)
    (he : Mem.encode (Cfg.chunkOf (.int w s)) v = some bs) :
    ∃ z, v = .int z ∧ bs = (bytesOfInt w.bytes z).map .int := by
  cases v with
  | int z => simp only [Cfg.chunkOf, Mem.encode, Option.some.injEq] at he; exact ⟨z, rfl, he.symm⟩
  | undef => exact absurd (by simp [Val.Indet]) hv
  | mixed bs => exact absurd (by simp [Val.Indet]) hv
  | _ => simp [Cfg.chunkOf, Mem.encode] at he

/-- **The prologue's `plain` load of an integer parameter's binding**:
the memory is unchanged and the value is the argument converted to the
type. -/
theorem param_load {m m' : Mem} {w : Bits} {s : Bool} {v v' : Val} {bs : List AByte} {al : Nat} {q : Ptr}
    {b off : Nat} {blk : C.Block} (hv : ¬ v.Indet) (he : Mem.encode (Cfg.chunkOf (.int w s)) v = some bs)
    (hq : ∀ b₁ b₂ i sh, q ≠ .amb b₁ b₂ i sh) (hb : m.blocks b = some blk)
    (hbs : Mem.getBytes blk off (Cfg.chunkOf (.int w s)).size = bs)
    (h : Mem.Load m (Cfg.chunkOf (.int w s)) al q b off m' v') : m' = m ∧ v' = roundVal (.int w s) v := by
  obtain ⟨z, rfl, -⟩ := param_encode_int hv he
  exact load_roundTrip rfl (.inl ⟨z, rfl⟩) he hq hb hbs h

/-- **The same of a `char` load** (`Mem.LoadV`): no pick, the bytes being
integers. -/
theorem param_loadV {m m' : Mem} {w : Bits} {s : Bool} {v v' : Val} {bs : List AByte} {al : Nat} {q : Ptr}
    {b off : Nat} {blk : C.Block} (hv : ¬ v.Indet) (he : Mem.encode (Cfg.chunkOf (.int w s)) v = some bs)
    (hq : ∀ b₁ b₂ i sh, q ≠ .amb b₁ b₂ i sh) (hb : m.blocks b = some blk)
    (hbs : Mem.getBytes blk off (Cfg.chunkOf (.int w s)).size = bs)
    (h : Mem.LoadV m (Cfg.chunkOf (.int w s)) al q b off m' v') : m' = m ∧ v' = roundVal (.int w s) v := by
  obtain ⟨z, rfl, -⟩ := param_encode_int hv he
  exact loadV_roundTrip rfl (.inl ⟨z, rfl⟩) he hq hb hbs h

/-- **A parameter candidate's binding is of an integer type**
(`parOk`): the first entry of the parameters' list naming its slot binds
it at the candidate's access type, an integer type, no `alloc` or
`free` names it, no edge targets the entry block, and the function
references its slot. -/
theorem parOk_int {f : Func} {c : Cand} (h : parOk f (allocFreeSet f) (entryFree f) (refSlotSet f) c = true) :
    f.params.lookup c.slot = some c.ty ∧ (∃ w s, c.ty = Sty.int w s) ∧ c.slot ∉ allocFreeSlots f ∧
      entryFree f = true ∧ Proof.Opt.RefKey.slot f.name c.slot ∈ Proof.Opt.funcRefs f := by
  simp only [parOk, allocFreeSet, refSlotSet, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, ?_, by simpa using h3, h4, ?_⟩
  · revert h2
    cases c.ty <;> simp
  · obtain ⟨k, hk, he⟩ := List.mem_filterMap.mp h5
    cases k with
    | slot fn s =>
      simp only at he
      split at he
      · next hfn => cases he; exact hfn ▸ hk
      · cases he
    | _ => cases he

/-- **No edge targets an entry block that `entryFree` accepts.** -/
theorem entryFree_spec {f : Func} (h : entryFree f = true) :
    ∀ lb ∈ f.blocks, ∀ e ∈ lb.2.term.edges, e.target ≠ f.entry := by
  intro lb hlb e he hT
  simp only [entryFree, Bool.not_eq_true', List.any_eq_false] at h
  have := h lb hlb
  simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
  exact this e he hT

end VerifiedCC.Proof.Opt
