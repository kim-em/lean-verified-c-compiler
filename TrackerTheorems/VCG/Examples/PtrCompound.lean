/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachPtrCompound
import TrackerTheorems.VCG.Arrays

/-!
# `p += n` and the comma, by `c_vcg` on `Reach`

Frames written out, the statements in the frontend's node shapes:

* `p += n; x = p[1];`: the pointer slot `p` moved by `n` (2) elements
  of an array of `unsigned long`s outside the frame (`IntsAt`), then the
  element read through it (`pv_ptrIdx`, after `IntsAt.shift`).
* The `for` step `++i, p += n` (densenauty's `++i, gi += m`).
* The statement `i = 0, p = g;` (densenauty's for-init `i = 0, gi = g`).
* `p -= n;` for a static pointer variable (processnode's `fmptr -= 2*M`).

The pointer's move (`addPtr`) is the one premise `c_vcg` leaves; it is
closed by `IntsAt.addPtr` (by a hypothesis for the static pointer).
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- `int`. -/
abbrev tI4 : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `unsigned long *`. -/
abbrev tPU : QualType := .mk (.pointer tUL) {} none

/-- The value of the local `x` of type `t`. -/
abbrev rv (x : String) (t : QualType) (p : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue p) false false []) t .rvalue p

/-- `p += n` (`p -= n` if `sub`), `p` an `unsigned long *`, `n` an `int`. -/
abbrev pCpd (sub : Bool) (p : SrcPos) : Ast.Expr :=
  .mk (.ptrCompoundAssign (.mk (.var (.local "p")) tPU .lvalue p) (rv "n" tI4 p) 8 sub) tPU .rvalue p

/-- `x = p[1]`. -/
abbrev xRead (p : SrcPos) : Ast.Expr :=
  .mk (.assign (.mk (.var (.local "x")) tUL .lvalue p)
    (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rv "p" tPU p) (.mk (.intConst 1) tI4 .rvalue p) 8 false) tPU
      .rvalue p) true) tUL .lvalue p) false false []) tUL .rvalue p)) tUL .rvalue p

/-- `++i, p += n`. -/
abbrev incPCpd (p : SrcPos) : Ast.Expr :=
  .mk (.comma (.mk (.incDec true true (.mk (.var (.local "i")) tI4 .lvalue p) (.signed 32) tI4 false) tI4 .rvalue p)
    (pCpd false p)) tPU .rvalue p

/-- `i = 0, p = g`. -/
abbrev initIP (p : SrcPos) : Ast.Expr :=
  .mk (.comma (.mk (.assign (.mk (.var (.local "i")) tI4 .lvalue p) (.mk (.intConst 0) tI4 .rvalue p)) tI4 .rvalue p)
    (.mk (.assign (.mk (.var (.local "p")) tPU .lvalue p) (rv "g" tPU p)) tPU .rvalue p)) tPU .rvalue p

/-- `fmptr -= n`, `fmptr` a static `unsigned long *`. -/
abbrev fmCpd (p : SrcPos) : Ast.Expr :=
  .mk (.ptrCompoundAssign (.mk (.var (.global "fmptr" none)) tPU .lvalue p) (rv "n" tI4 p) 8 true) tPU .rvalue p

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {M : Mem} {k : Cont} {stk : List Frame} {p : SrcPos}

/-- **`p += n; x = p[1];`**: `p` at element 0 of four, `n` holding 2; `x`
reads element 3. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) {c b : BlockId} {f : Nat → Int}
    (hF : Fr L m₀ A [⟨c, 3, [⟨"p", c, .ptr, .ptr (.blk b 0 .whole)⟩, ⟨"n", c + 1, .int 4 true 4, .int 2⟩,
      ⟨"x", c + 2, .int 8 false 8, .undef⟩]⟩] M)
    (hA : IntsAt m₀ b 0 8 false 4 f) (hK : ∀ b, K b → b < m₀.next)
    (hk : ∀ M', Fr L m₀ A [⟨c, 3, [⟨"p", c, .ptr, .ptr (.blk b 16 .whole)⟩, ⟨"n", c + 1, .int 4 true 4, .int 2⟩,
      ⟨"x", c + 2, .int 8 false 8, .int (wrapInt false 8 (f 3))⟩]⟩] M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hI : I (.stmt (.expr (pCpd false p)) (.seq [.expr (xRead p)] k) A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (pCpd false p)) (.seq [.expr (xRead p)] k) A stk M, log) := by
  have hA' : IntsAt m₀ b ((((0 : Nat) : Int) + cpdBy false 2 8).toNat) 8 false 2 (fun k => f (k + 2)) :=
    hA.shift (j := 2) (by omega)
  c_vcg
  case hadd => exact (IntsAt.ofFr hF hA).addPtr (y := 2) (by decide) (by decide) _
  exact hk _ hF ‹_›

/-- **The `for` step `++i, p += n`**: `i` from 0 to 1, `p` one element on. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) {c b : BlockId} {f : Nat → Int}
    {cnd : Option Ast.Expr} {body : Stmt} {fi : ForInit}
    (hF : Fr L m₀ A [⟨c, 3, [⟨"i", c, .int 4 true 4, .int 0⟩, ⟨"p", c + 1, .ptr, .ptr (.blk b 0 .whole)⟩,
      ⟨"n", c + 2, .int 4 true 4, .int 1⟩]⟩] M)
    (hA : IntsAt m₀ b 0 8 false 4 f) (hK : ∀ b, K b → b < m₀.next)
    (hk : ∀ M', Fr L m₀ A [⟨c, 3, [⟨"i", c, .int 4 true 4, .int 1⟩, ⟨"p", c + 1, .ptr, .ptr (.blk b 8 .whole)⟩,
      ⟨"n", c + 2, .int 4 true 4, .int 1⟩]⟩] M' →
      I (.stmt (.for cnd (some (incPCpd p)) body fi) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for cnd (some (incPCpd p)) body fi) k A stk M', log))
    (hI : I (.stmt .null (.loopFor cnd (some (incPCpd p)) body fi k) A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor cnd (some (incPCpd p)) body fi k) A stk M, log) := by
  c_vcg
  case hadd => exact (IntsAt.ofFr hF hA).addPtr (y := 1) (by decide) (by decide) _
  exact hk _ ‹_› ‹_›

/-- **`i = 0, p = g;`**: `i` and `p` not yet set, `g` a pointer. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) {c : BlockId} {q : Ptr}
    (hF : Fr L m₀ A [⟨c, 3, [⟨"i", c, .int 4 true 4, .undef⟩, ⟨"p", c + 1, .ptr, .undef⟩,
      ⟨"g", c + 2, .ptr, .ptr q⟩]⟩] M)
    (hK : ∀ b, K b → b < m₀.next)
    (hk : ∀ M', Fr L m₀ A [⟨c, 3, [⟨"i", c, .int 4 true 4, .int 0⟩, ⟨"p", c + 1, .ptr, .ptr q⟩,
      ⟨"g", c + 2, .ptr, .ptr q⟩]⟩] M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hI : I (.stmt (.expr (initIP p)) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (initIP p)) k A stk M, log) := by
  c_vcg
  exact hk _ ‹_› ‹_›

/-- **`fmptr -= n;`** for a static pointer `fmptr` holding element 2 of
an array, `n` holding 2: `fmptr` at element 0 after, in the frame's entry
memory too. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) {c b bq : BlockId}
    (hF : Fr L m₀ A [⟨c, 1, [⟨"n", c, .int 4 true 4, .int 2⟩]⟩] M)
    (hres : L.resolve A.unit "fmptr" = some b) (hdv : declVol ⟨L, A⟩ (.global "fmptr" none) = false)
    (hc : ptrCellAt M b 0 8 = some (.blk bq 16 .whole)) (hs : SlotAt M b 0 8 8) (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    (hadd : addPtr M (.blk bq 16 .whole) (cpdBy true 2 8) = some (.blk bq 0 .whole))
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hk : ∀ m₀' M', Fr L m₀' A [⟨c, 1, [⟨"n", c, .int 4 true 4, .int 2⟩]⟩] M' →
      ptrCellAt M' b 0 8 = some (.blk bq 0 .whole) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hI : I (.stmt (.expr (fmCpd p)) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (fmCpd p)) k A stk M, log) := by
  c_vcg
  case hadd => exact hadd
  exact hk _ _ ‹_› (by rw [ptrCellAt_storePtrMem hs.readAt]; rfl) ‹_›

end

end VerifiedCC.Logic.VCG.Examples
