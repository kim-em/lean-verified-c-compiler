/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SliceV

/-! Unit tests of the untrusted mirrors of the admission of pointers to
volatile (#1190 (a)-1a, `VerifiedCC/Proof/Lower/SliceV.lean`):
`Lower.volPtrG` (a pointer to a volatile object of the slice, to
`volatile void`, or to such a pointer, at any depth), and the signature
views `Lower.sigSelG`, `Lower.sliceParamsVG` and `Lower.slicePG`.

* **Pointers to volatile**: `volatile int *`, `volatile int **`,
  `volatile void *`, `volatile void **`, and a pointer to a volatile
  array of fixed length 1.
* **Controls**: `int **`, a volatile intermediate pointer
  (`int * volatile *`, whose pointee is a volatile pointer, no object of
  `Slice.volObjTy`), `volatile _Bool *`, a pointer to a volatile array of
  fixed length 0, and a volatile pointer to `int` (`int * volatile`,
  qualified itself).
* **Parameter selection**: a pointer to volatile is selected at
  `sliceV?`, any other parameter at `slice?`. -/

namespace VerifiedCC.Tests.VolMirror

open LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof

def vq : Quals := { volatile := true }
def int' : QualType := .mk (.int .int) {} none
def vInt : QualType := .mk (.int .int) vq none
def ptr (q : QualType) (qs : Quals := {}) : QualType := .mk (.pointer q) qs none
def vVoid : QualType := .mk .void vq none
def vArr (n : Nat) : QualType := .mk (.array vInt (.fixed n)) vq none
def vBool : QualType := .mk (.int .bool) vq none

-- Pointers to volatile, at depth 1 and 2.
#guard Lower.volPtrG (ptr vInt)
#guard Lower.volPtrG (ptr (ptr vInt))
#guard Lower.volPtrG (ptr vVoid)
#guard Lower.volPtrG (ptr (ptr vVoid))
#guard Lower.volPtrG (ptr (vArr 1))

-- Controls.
#guard !Lower.volPtrG (ptr (ptr int'))
#guard !Lower.volPtrG (ptr (ptr int' vq))
#guard !Lower.volPtrG (ptr vBool)
#guard !Lower.volPtrG (ptr (vArr 0))
#guard !Lower.volPtrG (ptr int' vq)
#guard !Lower.volPtrG vInt

-- A pointer to volatile has no `slice?` type, and has a `sliceV?` one,
-- which the signature views select.
#guard (Slice.QualType.slice? #[] (ptr (ptr vInt))).isNone
#guard (Slice.QualType.sliceV? #[] (ptr (ptr vInt))).isSome
#guard Lower.sigSelG #[] (ptr (ptr vInt)) = Slice.QualType.sliceV? #[] (ptr (ptr vInt))
#guard Lower.slicePG #[] (ptr (ptr vVoid)) = Slice.QualType.sliceV? #[] (ptr (ptr vVoid))
-- Any other parameter is selected at `slice?`: a volatile intermediate
-- pointer is refused there, and `int *` is of the slice.
#guard Lower.sigSelG #[] (ptr (ptr int' vq)) = Slice.QualType.slice? #[] (ptr (ptr int' vq))
#guard (Lower.sigSelG #[] (ptr (ptr int' vq))).isNone
#guard Lower.sigSelG #[] (ptr int') = Slice.QualType.slice? #[] (ptr int')
#guard (Lower.sigSelG #[] (ptr int')).isSome
#guard Lower.sigSelG #[] (ptr vBool) = Slice.QualType.slice? #[] (ptr vBool)

-- The parameter lists: a pointer to volatile among them is admitted, at
-- its `sliceV?` type; a list without one is `sliceParams?`'s.
#guard (Lower.sliceParamsVG #[] [int', ptr vInt, ptr (ptr vVoid)]).isSome
#guard (Slice.QualType.sliceParams? #[] [int', ptr vInt]).isNone
#guard Lower.sliceParamsVG #[] [int', ptr int'] = Slice.QualType.sliceParams? #[] [int', ptr int']
#guard (Lower.sliceParamsVG #[] [ptr (ptr int' vq)]).isNone
#guard (Lower.sliceParamsVG #[] [ptr (vArr 0)]).isNone

end VerifiedCC.Tests.VolMirror
