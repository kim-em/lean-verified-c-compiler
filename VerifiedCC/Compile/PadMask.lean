/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Layout

/-!
# The padding bytes of a type, computed

`padB` decides `C.PadAt` on the types a structure assignment of the
slice copies (`Slice.copyTyOk`; it gives `false` for complex types and
flexible array members, which `PadAt` also has), with `fuel` bounding
the depth of structures and unions within one another; `padOffsets` is
the list of the padding offsets of an object of `n` bytes. The lowering
of a structure assignment writes zero at these offsets (`IR.Instr.copy`'s
`pad`), one of the bytes `C.PadStore` lets a padding byte take (C17
6.2.6.1p6). That `padB` is `PadAt` on every type a structure assignment
of the slice copies is `Frontend.padB_iff` (VerifiedCC/Frontend/CopyFacts.lean).
-/

namespace VerifiedCC.Compile

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `C.memberCovers`, decided. -/
def memberCoversB (T : Target) (cs : Array Composite) (es : Array EnumInfo) (mb : Member) (o : Nat) : Bool :=
  match mb.bitField with
  | some bf => mb.name.isSome && decide (bf.unitOffset + bf.bitPos / 8 ≤ o) &&
      decide (o * 8 < bf.unitOffset * 8 + bf.bitPos + bf.width)
  | none => decide (mb.offset ≤ o) &&
      match layoutSize T cs es mb.type.ty with
      | some s => decide (o < mb.offset + s)
      | none => true

/-- Byte `o` of an object of type `t` is a padding byte (`C.PadAt`),
decided for structures and unions nested at most `fuel` deep (deeper ones
give `false`), fixed-length arrays and floating types; complex types and
flexible array members, which `PadAt` also has, give `false`. -/
def padB (T : Target) (cs : Array Composite) (es : Array EnumInfo) : Nat → CType → Nat → Bool
  | fuel, .array (.mk t _ _) (.fixed n), o =>
    match layoutSize T cs es t with
    | some sz => decide (0 < sz) && decide (o < n * sz) && padB T cs es fuel t (o % sz)
    | none => false
  | fuel + 1, .composite c, o =>
    match cs[c]? with
    | some d => decide (o < d.size) &&
        d.members.all (fun mb => !memberCoversB T cs es mb o ||
          (mb.bitField.isNone && padB T cs es fuel mb.type.ty (o - mb.offset)))
    | none => false
  | _, .float k, o => decide (fmtBytes (T.floatFormat k) ≤ o) && decide (o < (T.floatLayout k).size)
  | _, _, _ => false
termination_by fuel t => (fuel, sizeOf t)

/-- The padding offsets of an object of type `t` among its first `n`
bytes, in increasing order. -/
def padOffsets (T : Target) (cs : Array Composite) (es : Array EnumInfo) (fuel : Nat) (t : CType) (n : Nat) : List Nat :=
  (List.range n).filter (padB T cs es fuel t)

/-- The padding offsets of a structure `k` of `n` bytes that an
assignment of it zeroes (`IR.Instr.copy`'s `pad`), with the fuel
`Slice.copyOk` gives `Slice.copyTyOk`. -/
def aggPad (T : Target) (cs : Array Composite) (es : Array EnumInfo) (k n : Nat) : List Nat :=
  padOffsets T cs es (cs.size + 1) (.composite k) n

theorem mem_aggPad {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {k n o : Nat} :
    o ∈ aggPad T cs es k n ↔ o < n ∧ padB T cs es (cs.size + 1) (.composite k) o = true := by
  simp [aggPad, padOffsets]

end VerifiedCC.Compile
