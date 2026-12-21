/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main
import CompiledLoadedTests

/-!
# The chain's volatile-range facts are general (volatile part (c), c-2b-i)

`Main.vols_in` and `Main.vols_correspond` (the layout's volatile bytes
lie in the units' objects, and are the startup blocks' volatile bytes)
used to be proved from the emptiness of the link's volatile ranges
(`Proof.Iface.vols_of`, through the removed `Main.ifaceOf_vols`). They
are now proved from what each volatile entry of the lowered units'
interface is (`Proof.Iface.volsOf_mem`: a lowered global, so of its own
type's size) and the link (`Main.volEntry_of`), whatever the entries.

* **The dependency check**, in the environment of the whole `Main`:
  `volEntry_of`, `vols_in`, `vols_correspond` and `volHit_initBlock`
  reach no `Proof.Iface.vols_of`, following the constants of the
  project's modules (`VerifiedCC.*` and `Main.*`, `opaque` bodies
  included), and `Main.ifaceOf_vols` is gone. Positive controls that the
  walk follows imported modules: `vols_in` reaches `volEntry_of` and
  `Proof.Iface.volsOf_mem`, `vols_correspond` reaches `volHit_initBlock`
  and `VolWhole.volRanges_whole`, and the lowering theorem
  `Proof.Lower.lower_lcOk` reaches the lowering's refusal
  (`Proof.Iface.global_noVol`, which the pipeline's totality proof still
  uses through it until c-2b-ii; the four roots above do not). Negative
  controls: a theorem built from `vols_of`, directly or only through an
  `opaque` body, is refused.
* **A concrete link with a volatile range**: the compiled link of
  `CompiledLoadedTests` (`ccL'`), loaded with an interface that lists
  `f`'s label as volatile with the size the link's symbol table gives
  `f` (46 bytes), has one range, at the label's linked address
  (`Open.volRangesOf` reads the image's `Image.addr`), and the layout
  gives the symbol `f` (`Emit.symName`) that address. This checks the
  range and label mapping against the symbol table's extent; it is not
  an instance of `vols_in`, whose units' symbols (`Bridge.symsOf`) give
  a function a one-byte extent. No unit compiles a volatile global yet
  (the lowering refuses one), so the whole of `volEntry_of`'s chain, from
  the pipeline, has no concrete instance with a nonempty range until
  c-2b-ii.
-/

namespace VerifiedCC.VolsTests

open Lean Elab Command
open VerifiedCC.Target VerifiedCC.Backend VerifiedCC.Compile.CompiledLoadedTests

/-! ### The dependency check -/

/-- The constants reachable from `todo`: those used by the type and the
value (an `opaque` body included) of every declaration of the project's
modules (`VerifiedCC.*`, `Main.*`) reached. -/
partial def reach (todo : List Name) (seen : NameSet) : CoreM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← reach rest seen
    let seen := seen.insert n
    let env ← getEnv
    let inProject := match env.getModuleIdxFor? n with
      | some i =>
        let m := env.header.moduleNames[i.toNat]!
        (`VerifiedCC).isPrefixOf m || (`Main).isPrefixOf m
      | none => true
    unless inProject do return ← reach rest seen
    let more := match env.find? n with
      | some ci => ci.type.getUsedConstants.toList ++
          ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
      | none => []
    reach (more ++ rest) seen

/-- Why `n` fails the check, if it does: it reaches a constant of
`avoid`, or misses one of `need`. -/
def fault (n : Name) (avoid : List Name) (need : List Name := []) : CoreM (Option String) := do
  unless (← getEnv).contains n do return some s!"unknown constant {n}"
  let s ← reach [n] {}
  for b in avoid do
    if s.contains b then return some s!"{n} depends on {b}"
  for g in need do
    unless s.contains g do return some s!"{n} does not use {g}"
  return none

/-- Fail if `n` reaches a constant of `avoid` or misses one of `need`. -/
def checkDeps (n : Name) (avoid : List Name) (need : List Name := []) : CommandElabM Unit := liftCoreM do
  if let some e ← fault n avoid need then throwError e

/-- Fail unless `checkDeps n avoid` throws, with the message `why`. -/
def rejects (n : Name) (avoid : List Name) (why : String) : CommandElabM Unit := do
  let thrown ← try checkDeps n avoid; pure none catch e => pure (some (← e.toMessageData.toString))
  match thrown with
  | some e => unless e = why do throwError "{n} is refused, but not as expected: {e}"
  | none => throwError "{n} is accepted, but should be refused: {why}"

/-- The emptiness of the lowered units' volatile ranges. -/
def emptiness : List Name := [``Proof.Iface.vols_of]

/-- Uses the emptiness directly. -/
theorem usesVolsOf : True := by have := @Proof.Iface.vols_of; trivial

/-- Uses the emptiness in an `opaque` body only. -/
opaque hidesVolsOf : Nat := let _h := @Proof.Iface.vols_of; 0

/-- Reaches the emptiness only through `hidesVolsOf`'s body. -/
theorem viaOpaque : hidesVolsOf = hidesVolsOf := rfl

run_cmd do
  checkDeps ``Main.volEntry_of emptiness
  checkDeps ``Main.vols_in emptiness [``Main.volEntry_of, ``Proof.Iface.volsOf_mem]
  checkDeps ``Main.vols_correspond emptiness [``Main.volHit_initBlock, ``Proof.Lower.VolWhole.volRanges_whole]
  checkDeps ``Main.volHit_initBlock emptiness
  if (← getEnv).contains `VerifiedCC.Main.ifaceOf_vols then throwError "Main.ifaceOf_vols is still there"
  rejects ``usesVolsOf emptiness
    "VerifiedCC.VolsTests.usesVolsOf depends on VerifiedCC.Proof.Iface.vols_of"
  rejects ``viaOpaque emptiness
    "VerifiedCC.VolsTests.viaOpaque depends on VerifiedCC.Proof.Iface.vols_of"
  rejects ``Proof.Lower.lower_lcOk [``Proof.Iface.global_noVol]
    "VerifiedCC.Proof.Lower.lower_lcOk depends on VerifiedCC.Proof.Iface.global_noVol"

/-! ### A concrete link with a volatile range -/

/-- The link's symbol table gives `f` 46 bytes. -/
theorem symSize_f : Open.symSize ccL' "f" = 46 := by decide

/-- `ccF`, with `f`'s label volatile, of the size the symbol table gives `f`. -/
def volF : Open.Iface := { ccF with vols := [("f", .size (Open.symSize ccL' "f"))] }

/-- The layout of the link loaded with `volF` (no emitted objects are
needed for a symbol of external linkage, `Emit.symName`). -/
def volFL : Bridge.FlatLayout := X64.Emit.layout ccL' [] ccSt volF

/-- One range, at `f`'s linked address, of 46 bytes. -/
theorem volFL_vols : volFL.vols = [(0x401000, 0x401000 + 46)] := by
  show Open.volRangesOf ccL' ccSt volF = _
  simp only [Open.volRangesOf, volF, ccF, List.filterMap_cons, List.filterMap_nil, cc_addr, cc_addrs.1,
    Option.map_some, symSize_f]
  rfl

/-- The symbol `f` is at the range's start. -/
theorem volFL_f : volFL.symAddr ⟨none, "f"⟩ = some 0x401000 := by
  show (ccL'.addr "f").map (·.toBitVec.toNat) = _
  rw [cc_addrs.1]; rfl

/-- **The range and label mapping on the concrete link**: each volatile
byte is in `f`'s extent as the symbol table gives it, at the address the
layout gives the symbol `f`. -/
theorem volFL_in : ∀ x, volFL.volB x = true →
    ∃ s n a, (s, n) ∈ [((⟨none, "f"⟩ : C.Sym), Open.symSize ccL' "f")] ∧ volFL.symAddr s = some a ∧ a ≤ x ∧ x < a + n := by
  intro x h
  simp only [Bridge.FlatLayout.volB, volFL_vols, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at h
  exact ⟨_, _, _, List.mem_singleton_self _, volFL_f, h.1, by rw [symSize_f]; exact h.2⟩

/-- The range is nonempty: its first and last bytes are volatile, the
byte past it is not. -/
theorem volFL_bytes : volFL.volB 0x401000 = true ∧ volFL.volB (0x401000 + 45) = true ∧
    volFL.volB (0x401000 + 46) = false := by
  simp [Bridge.FlatLayout.volB, volFL_vols]

end VerifiedCC.VolsTests
