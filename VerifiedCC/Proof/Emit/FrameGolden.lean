/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Tests

/-!
# Fixtures for the emitted-frame goldens (milestone 11, P2a)

The units whose printed assembly `FrameGoldenTests.lean` compares with a
golden copy taken before the canary slot existed: an unprotected frame is
byte-identical to that one. Besides the emission tests' units, three with
frames the others lack: slots of every alignment emission gives
(`slotsFn`: 1, 2, 4, 8 and 16), a frame grown in three probed steps (`bigFn`)
and the smallest frame (`leafFn`).
-/

namespace VerifiedCC.Proof.Emit.FrameGolden

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Backend.X64 VerifiedCC.Proof.Emit.Tests

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

/-- `char[n]`: the type of the 2-aligned four-byte slot, which an `int`
(4-aligned on x86-64) would not fit. -/
private def charsTy (n : Nat) : LeanCFrontend.Ast.QualType := .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

/-- Slots aligned to 1, 2, 8, 16, 4 and 32 (the last given 16,
`slotAlign`), each stored to and read back. The sizes are chosen so that
a smaller alignment than each slot's shows in the offsets, in the frame
`FrameGoldenTests.lean` names for each: the 2-aligned slot is at 14, where alignment 1 would give 13 and 4
would give 16, the 8-aligned one at 32 (4: 28), the 4-aligned one at 56
(2: 54) and the 32-aligned one at 80, where alignment 32 would give 96. -/
def slotsFn : Mx.Func where
  name := { name := "slots" }
  sig := { params := [.cint], ret := some .cint }
  slots := [{ id := 0, size := 1, align := 1, volatile := [], type := slotTy 1 }, { id := 5, size := 4, align := 2, volatile := [], type := charsTy 4 },
    { id := 1, size := 11, align := 8, volatile := [], type := slotTy 11 },
    { id := 2, size := 16, align := 16, volatile := [], type := slotTy 16 }, { id := 3, size := 5, align := 4, volatile := [], type := slotTy 5 },
    { id := 4, size := 13, align := 32, volatile := [], type := slotTy 13 }]
  params := [(.b32, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.store .b8 { base := .slot 0 } (.reg (v 0)),
      .store .b32 { base := .slot 5 } (.reg (v 0)),
      .store .b64 { base := .slot 1 } (.reg (v 0)), .store .b32 { base := .slot 2 } (.reg (v 0)),
      .store .b32 { base := .slot 3 } (.reg (v 0)), .store .b8 { base := .slot 4 } (.reg (v 0)),
      .mov .b8 (v 1) (.mem { base := .slot 0 }), .mov .b32 (v 2) (.mem { base := .slot 5 }),
      .mov .b64 (v 3) (.mem { base := .slot 1 }), .mov .b32 (v 4) (.mem { base := .slot 2 }),
      .mov .b32 (v 5) (.mem { base := .slot 3 }), .mov .b8 (v 6) (.mem { base := .slot 4 })], term := .ret (some (.b32, v 5)) })]

/-- A 10000-byte slot: the prologue grows the frame in three probed steps. -/
def bigFn : Mx.Func where
  name := { name := "big" }
  sig := { params := [.cint], ret := some .cint }
  slots := [{ id := 0, size := 10000, align := 16, volatile := [], type := slotTy 10000 }]
  params := [(.b32, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.store .b32 { base := .slot 0 } (.reg (v 0)),
      .mov .b32 (v 1) (.mem { base := .slot 0 })], term := .ret (some (.b32, v 1)) })]

/-- `void leaf(void) { return; }`: no slot, save, spill, edge entry or
outgoing area, so the smallest frame. -/
def leafFn : Mx.Func where
  name := { name := "leaf" }
  sig := { params := [], ret := none }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := [], term := .ret none })]

def frameUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [slotsFn, bigFn, leafFn]

/-- The printed assembly of `u` under `al`, or the error's text. -/
def printed (o : Opts) (u : Mx.Unit) (al : Mx.Func → Assignment) : String :=
  match emit o u al with
  | .ok obj => obj.asm.print
  | .error e => s!"error: {repr e}"

end VerifiedCC.Proof.Emit.FrameGolden
