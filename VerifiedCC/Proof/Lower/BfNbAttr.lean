/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
# The simp set `bf_nb`

The typing of the accesses' nodes off a bit-field designator, at any
`bf` (BfPins.lean, `node'_load_nb` ...): conditional on the designator
being no bit-field's (`isBfDesig`), which `simp` discharges from a
hypothesis (`LowLAt.not_bf`).

Owner: lane A (`Lower.correct`).
-/

register_simp_attr bf_nb
