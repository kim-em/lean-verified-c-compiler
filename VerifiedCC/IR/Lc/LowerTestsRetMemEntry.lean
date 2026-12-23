/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTestsRetMem
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.C.SemTestsRetMem
import VerifiedCC.C.SemTestsRetMemEntry

/-!
# Tests: the `Lc` entry of a lowered definition returning its result in memory (Quake Q5 R1)

The definition `s` below, returning a 24-byte structure in memory with
one parameter `long x`, is lowered by `Lower.func` (`LowerTestsRetMem.funcOf`).
The `#guard`s check the facts of the lowered function the entry uses:
its name, the temp entry parameter `resTemp` (`Func.resParam`), the one
slot parameter (slot 0, 8 bytes, aligned to 8), its ABI parameters and
no `va`. `lowered_callIn` takes any function with those facts, so the
lowered `s` among them, and enters it from the environment
(`Lc.Step.callIn`) at `SemTestsRetMem.mGood` (`s` at 64, the result
object at 4096), with the object's address and 7: the body starts with
the address in `resTemp`, `x` in its block (2, the next block, holding
7's bytes), the scope exactly that block, and no other block allocated.
-/

namespace VerifiedCC.IR.Lc.LowerTestsRetMemEntry

open VerifiedCC.IR VerifiedCC.IR.Lc VerifiedCC.IR.Lc.LowerTestsRetMem
open VerifiedCC.C (Mem Block BlockId)
open VerifiedCC.C.SemTestsRetMem

def srcS : String :=
  "struct S { long a, b, c; }; struct S s(long x) { struct S r; r.a = x; r.b = 2; r.c = 3; return r; }"

#guard inMem srcS "s" = some true
#guard (funcOf srcS "s").map (·.name.name) = some "s"
#guard (funcOf srcS "s").map (·.resParam) = some (some ⟨.ptr, ⟨0⟩⟩)
#guard (funcOf srcS "s").map (·.params) = some [(0, .int .b64 true)]
#guard (funcOf srcS "s").map (·.abiParams) = some [⟨.ptr, false⟩, ⟨.int .b64 true, false⟩]
#guard (funcOf srcS "s").map (fun fn => (IR.slotDecl fn.slots 0).map (fun d => (d.size, d.align))) =
  some (some (8, 8))
#guard (funcOf srcS "s").map (·.va) = some none

/-- A unit with the one function `fn`. -/
def unitOf (fn : Func) : Lc.Unit := { target := "x86_64-linux", syms := [fn.name], globals := [], decls := [], funcs := [fn] }

/-- **The environment calls the lowered `s` in** with the result
object's address (4096) and 7: `fn`'s body starts in scope `[2]`, with
4096's pointer in `resTemp` (temporary 0), slot 0 (`x`) at block 2, the
memory's next block 3, and block 2 holding 7's bytes. -/
theorem lowered_callIn (fn : Func) (hn : fn.name.name = "s") (hr : fn.resParam = some ⟨.ptr, ⟨0⟩⟩)
    (hp : fn.params = [(0, .int .b64 true)]) (habi : fn.abiParams = [⟨.ptr, false⟩, ⟨.int .b64 true, false⟩])
    (d : SlotDecl) (hd : IR.slotDecl fn.slots 0 = some d) (hsz : d.size = 8) (hal : d.align = 8)
    (hva : fn.va = none) :
    ∃ a' m', Step [unitOf fn] C.EnvSpec.any [] (.wait [] mGood) (some (.callIn 64 [.mk 64 4096, .mk 64 7] [] 0 0))
        (.stmt fn.body (.scope [2] .stop) a' [] m') ∧
      a'.fn = fn ∧ a'.temps ⟨.ptr, ⟨0⟩⟩ = .ptr (.blk 1 0 .whole) ∧ a'.slots 0 = some 2 ∧ m'.next = 3 ∧
      ((m'.blocks 2).map fun b => (List.range 8).map b.contents) = some ((C.bytesOfInt 8 7).map .int) := by
  obtain ⟨id, size, align, rl, type⟩ := d
  simp only at hsz hal; subst hsz hal
  have hcons : ∃ pl, Mem.Consistent (mGood.bumpAmb.alloc 8 8 (fn.tables.declTy 0 type) (.object true) .unit false).1 pl :=
    ⟨_, C.SemTestsRetMemEntry.alloc_consistent (show 128 % 8 = 0 by decide) (show 8 ≤ 16 by decide)⟩
  have habs : Cfg.OfAbiList mGood fn.abiParams [.mk 64 4096, .mk 64 7] mGood.bumpAmb [.ptr (.blk 1 0 .whole), .int 7] := by
    rw [habi]
    exact .cons (.ptr (.one (v := 4096) buf_cand buf_only_cand)) (.cons (Cfg.OfAbi.int (w := .b64) (s := true) (v := 7)) .nil)
  rcases fn with ⟨⟩
  simp only at hp hr hn; subst hp hr
  refine ⟨_, _, .callIn (u := 0) (by trivial) ⟨0, _, "s", rfl, rfl, rfl, rfl, rfl, ?ht, hva⟩ .nil habs
    (.cons hd hcons
      (.mk (.blk rfl rfl rfl (show 0 + 8 ≤ 8 by decide) (C.SemTestsVarargs.aligned_of rfl (show 8 ∣ 8 by decide)
        (Nat.dvd_zero 8))) rfl rfl) .nil)
    (C.Mem.not_envMeets_zero _ _), rfl, ?temps, ?slots, ?next, ?bytes⟩
  case ht => simp [funcIn, unitOf, hn]
  case temps => simp [Act.start, Cfg.Temps.start, Cfg.Temps.setAll, Cfg.Temps.set]
  case slots => rfl
  case next => rfl
  case bytes => rfl
