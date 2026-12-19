/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Tests

/-!
# Fixtures for the emitted-frame goldens (milestone 11, P2a)

The units whose printed assembly `FrameGoldenTests.lean` compares with a
golden copy taken before the canary slot existed: an unprotected frame is
byte-identical to that one. Besides the emission tests' units, two with
frames the others lack: slots of every alignment emission gives
(`slotsFn`), and a frame of several guard pages (`bigFn`).
-/

namespace VerifiedCC.Proof.Emit.FrameGolden

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Backend.X64 VerifiedCC.Proof.Emit.Tests

/-- Slots of sizes 1, 8, 16, 4 and 3, aligned to 1, 8, 16, 4 and 32 (the
last given 16, `slotAlign`), each stored to and read back. -/
def slotsFn : Mx.Func where
  name := { name := "slots" }
  sig := { params := [.cint], ret := some .cint }
  slots := [{ id := 0, size := 1, align := 1, volatile := [] }, { id := 1, size := 8, align := 8, volatile := [] },
    { id := 2, size := 16, align := 16, volatile := [] }, { id := 3, size := 4, align := 4, volatile := [] },
    { id := 4, size := 3, align := 32, volatile := [] }]
  params := [(.b32, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.store .b8 { base := .slot 0 } (.reg (v 0)),
      .store .b64 { base := .slot 1 } (.reg (v 0)), .store .b32 { base := .slot 2 } (.reg (v 0)),
      .store .b32 { base := .slot 3 } (.reg (v 0)), .store .b8 { base := .slot 4 } (.reg (v 0)),
      .mov .b32 (v 1) (.mem { base := .slot 3 })], term := .ret (some (.b32, v 1)) })]

/-- A 10000-byte slot: the prologue grows the frame in three probed steps. -/
def bigFn : Mx.Func where
  name := { name := "big" }
  sig := { params := [.cint], ret := some .cint }
  slots := [{ id := 0, size := 10000, align := 16, volatile := [] }]
  params := [(.b32, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.store .b32 { base := .slot 0 } (.reg (v 0)),
      .mov .b32 (v 1) (.mem { base := .slot 0 })], term := .ret (some (.b32, v 1)) })]

def frameUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [slotsFn, bigFn]

/-- The printed assembly of `u` under `al`, or the error's text. -/
def printed (o : Opts) (u : Mx.Unit) (al : Mx.Func → Assignment) : String :=
  match emit o u al with
  | .ok obj => obj.asm.print
  | .error e => s!"error: {repr e}"

end VerifiedCC.Proof.Emit.FrameGolden
