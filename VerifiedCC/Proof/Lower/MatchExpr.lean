/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.IntFits
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.Proof.Lower.Syms
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.Proof.Lower.OverflowVals

/-!
# The match relation, expressions in mid-evaluation

`MR X G ρ m e n code r n'` relates a C runtime expression `e`, an
operand evaluated as a value in the lowered context `X`, to the lowered
code `code` still to run for it, which gives the result `r`: `e` came
from a source expression lowered from fresh temporary `n` to `n'`
(`LowR X e₀ n code₀ r n'`), and `code` is what is left of `code₀` once
the parts of `e₀` evaluated in `e` have run. `ML` is the same for
designators (`LowL`), `MArgs` for the arguments of a call, `MCallee` for
its callee. `G` and `ρ` are the lowered activation's evaluation context
and temporaries, `m` the C memory.

* An operand not yet evaluated is its lowering (`MR.src`).
* An evaluated operand `val v fp` (`loc p fp`) is a result whose value in
  the temporaries is `v` (`ValR`; the address `p`), reading only
  temporaries below the operand's end (`RB`, `ReadsBelow`), so that the
  code still to run, which sets only fresher ones (`lowR_temps`), keeps
  it (`MR.agree`).
* A node is at the stage of its lowering's code: its operands are
  matched, left to right (an operand to the right of one whose code has
  not all run is not yet evaluated, `Seq2`), and the node's own
  instructions follow theirs. C may lag behind the lowered code on
  operands whose code is empty (locals, globals, constants, decays):
  `CatchUp.lean` evaluates them.
* A half-evaluated `&&`, `||`, `?:` or comma: the first operand done, its
  truth value ready for the lowered `ite` (`Ready`, in `m`); then the
  chosen operand running (`seqd`), with the lowered code of the chosen
  branch; a value whose lowered code still has to set its result
  temporary (`valSet`: `&&` found false, the value of `!`).
* Pointer arithmetic: after the conversion of the integer operand to an
  offset (and its negation), the `ptrAdd` (`ptrAddTail`).

What happens to a full expression's value (discard, the tests of `if`,
`while`, `do`, `for`, `return`, initialisation) is `MatchFull.lean`.

The states of the combined load-and-compute redexes between the lowered
load and the lowered store, in which the C memory is the one before the
combined step and the lowered memory the one after the load, are
`Combined.lean` (`compoundAssign` and `incDec`) and `CombinedPtr.lean`
(`ptrCompoundAssign` and `ptrIncDec`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- A value of lowered type `t`: an integer-typed one is not a pointer
or a floating value, and an integer in range of the type
(`Sty.IntFits`); a pointer-typed one not an integer (the C semantics'
operations, loads and conversions give an integer type integers of the
type or indeterminate values, and a pointer type pointers or
indeterminate values; a floating type neither, nor a floating value of
the other format: `ftruth` and the floating operators of the lowering
check the format of their operand, so a `double` temporary must not hold
a `float` value, as the bridge's `FltOk` says of the flat values). -/
def TyOK : Sty → C.Val → Prop
  | .int w s, v => (∀ p, v ≠ .ptr p) ∧ (∀ z, v = .int z → Sty.IntFits w s z) ∧ (∀ x, v ≠ .f32 x) ∧
      (∀ x, v ≠ .f64 x) ∧ (∀ x y, v ≠ .c32 x y) ∧ ∀ x y, v ≠ .c64 x y
  | .ptr, v => ∀ z, v ≠ .int z
  | .flt f, v => (∀ p, v ≠ .ptr p) ∧ (∀ z, v ≠ .int z) ∧ (∀ x, v = .f32 x → f = .f32) ∧
      ∀ x, v = .f64 x → f = .f64

/-- An integer in range of the type. -/
theorem TyOK.int {w : Bits} {s : Bool} {z : Int} (h : Sty.IntFits w s z) : TyOK (.int w s) (.int z) := by
  unfold TyOK
  exact ⟨fun _ h => (by cases h), (fun _ h' => by cases h'; exact h), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ _ h => by cases h), fun _ _ h => by cases h⟩

/-- An integer-typed value is not a pointer. -/
theorem TyOK.notPtr {w : Bits} {s : Bool} {v : C.Val} (h : TyOK (.int w s) v) : ∀ p, v ≠ .ptr p := h.1

/-- An integer of an integer-typed value is in range. -/
theorem TyOK.fits {w : Bits} {s : Bool} {z : Int} (h : TyOK (.int w s) (.int z)) : Sty.IntFits w s z := h.2.1 z rfl

/-- A value loaded at a lowered type has the shape of the type, and an
integer one is in range of it. -/
theorem load_tyOK {m m' : C.Mem} {t : Sty} {al : Nat} {q : C.Ptr} {b off : Nat} {v : C.Val}
    (h : m.Load (Cfg.chunkOf t) al q b off m' v) : TyOK t v := by
  cases h with
  | mk _ _ hd =>
    cases t with
    | int w s =>
      simp only [Cfg.chunkOf] at hd
      cases hd with
      | int _ hi =>
        unfold C.Mem.intBytes at hi
        exact TyOK.int (intOfBytes_fits (by rw [length_of_mapM hi]; simp [C.Mem.getBytes, C.Chunk.size]))
      | indet =>
        unfold TyOK
        exact ⟨fun p hp => (by split at hp <;> cases hp), (fun z hz => by split at hz <;> cases hz),
          (fun _ hz => by split at hz <;> cases hz), (fun _ hz => by split at hz <;> cases hz),
          (fun _ _ hz => by split at hz <;> cases hz), fun _ _ hz => by split at hz <;> cases hz⟩
    | ptr =>
      intro z hz
      simp only [Cfg.chunkOf] at hd
      cases hd with
      | ptrWhole => cases hz
      | ptrInts => cases hz
      | ptrIndet => cases hz
      | indet h₁ => exact absurd rfl h₁
    | flt f =>
      simp only [Cfg.chunkOf] at hd
      cases hd with
      | flt =>
        unfold TyOK
        cases f <;> exact ⟨fun _ h => by simp [C.fltOfBytes] at h, fun _ h => by simp [C.fltOfBytes] at h,
          fun _ h => by simp [C.fltOfBytes] at h ⊢, fun _ h => by simp [C.fltOfBytes] at h ⊢⟩
      | indet =>
        unfold TyOK
        exact ⟨fun p hp => (by split at hp <;> cases hp), (fun z hz => by split at hz <;> cases hz),
          (fun _ hz => by split at hz <;> cases hz), fun _ hz => by split at hz <;> cases hz⟩

/-- The value `v` of an evaluated operand is that of its lowered result;
an operand with no result (a `void` one: `Typed` gives a `void` `?:`
`void` operands and a `void` comma a `void` right operand) has the
value `.void`, which is what the lowered `ret none` returns. -/
def ValR (G : Cfg.Ctx) (ρ : Cfg.Temps) (v : C.Val) : Option AExpr → Prop
  | some r => r.2.eval G ρ = some v ∧ TyOK r.1 v
  | none => v = .void

/-- A condition is ready for the lowered `ite`: the integer it branches
on has the truth value, in the C memory, of the operand's value `v`. -/
def Ready (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) (v : C.Val)
    (cv : (w : Bits) × (s : Bool) × Expr (.int w s)) : Prop :=
  ∃ z b, cv.2.2.eval G ρ = some (.int z) ∧ C.truth m (.int z) = some b ∧ C.truth m v = some b

/-- An operand not yet evaluated. -/
def IsSrc (k : C.RExpr) : Prop := ∃ e, k = .src e

/-- Left to right: the second of two operands is not evaluated before
the code of the first has run. -/
def Seq2 (code : List St) (k : C.RExpr) : Prop := code = [] ∨ IsSrc k

/-- The tail of the lowered pointer arithmetic `p ± i * sc` (`PtrAddR`)
once the offset conversion has run: the negation still to run, or the
`ptrAdd` itself with the signed offset ready. -/
inductive PtrTail (G : Cfg.Ctx) (ρ : Cfg.Temps) (vp : Expr .ptr) (sc : Nat) (i : Int) (sub : Bool) :
    List St → Expr .ptr → Prop
  | last {o x : Nat} : (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int (if sub then -i else i)) →
      PtrTail G ρ vp sc i sub [.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sc none)] (.temp ⟨x⟩)
  | neg {o x : Nat} : sub = true → (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int i) →
      C.FitsSigned 64 (-i) →
      PtrTail G ρ vp sc i sub
        [.instr (.set (⟨o + 1⟩ : Temp .offset) (.un .neg (.temp ⟨o⟩))), .instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o + 1⟩) sc none)]
        (.temp ⟨x⟩)

/-- The lowered overflow-checking builtin `o` (`Compile.Overflow`, its
`set`s `es` into the temporaries from `n₀`) with its first `i` `set`s
run: the operands' lowered values `ea`, `eb`, `ep`, reading temporaries
below `n₀`, are the integers `x`, `y` (of 64-bit range) and the pointer
`q`, and the temporaries set hold their values (`OvfDone`). -/
structure OvfTail (G : Cfg.Ctx) (ρ : Cfg.Temps) (o : OverflowOp) (x y : Int) (q : C.Ptr) (n n₀ : Nat)
    {wa : Bits} {sa : Bool} {wb : Bits} {sb : Bool} (ea : Expr (.int wa sa)) (eb : Expr (.int wb sb))
    (ep : Expr .ptr) (wk : Bits) (sk : Bool) (es : List AExpr) (i : Nat) : Prop where
  sets : Overflow.sets o ea eb wk sk n₀ = some es
  le : n ≤ n₀
  i_le : i ≤ ovfLen o
  ra : ReadsBelow n₀ ea
  rb : ReadsBelow n₀ eb
  rp : ReadsBelow n₀ ep
  va : ea.eval G ρ = some (.int x)
  vb : eb.eval G ρ = some (.int y)
  vp : ep.eval G ρ = some (.ptr q)
  fx : In64 x
  fy : In64 y
  done : OvfDone ρ o x y wk sk n₀ i

section
variable (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem)

mutual
/-- A runtime operand evaluated as a value, against the lowered code
still to run for it. -/
inductive MR : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  /-- Not yet evaluated: its lowering. -/
  | src {e n code r n'} : LowR X e n code r n' → MR (.src e) n code r n'
  /-- A value: the result's value. -/
  | val {v fp n r n'} : ValR G ρ v r → RB n' r → n ≤ n' → MR (.val v fp) n [] r n'
  /-- A value whose result temporary the lowered code still sets. -/
  | valSet {v fp n t x n'} {e : Expr t} : e.eval G ρ = some v → TyOK t v → n ≤ x → x < n' →
      MR (.val v fp) n [.instr (.set (⟨x⟩ : Temp t) e)] (some ⟨t, .temp ⟨x⟩⟩) n'
  -- Nodes with one operand.
  | load {e ty k n code a n₁ t al cf fe} : ML k n code a n₁ → styOf? X.T ty.ty = some t →
      C.alignOf X.T e.ty.ty = some al →
      MR (.op (.conv .lvalue e cf fe) ty [k]) n (code ++ [.instr (.load (⟨n₁⟩ : Temp t) a al)])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | arrayDecay {e ty k n code a n₁ cf fe} : ML k n code a n₁ →
      MR (.op (.conv .arrayDecay e cf fe) ty [k]) n code (some ⟨.ptr, a⟩) n₁
  | funDecay {e ty k n code a n₁ cf fe} : ML k n code a n₁ →
      MR (.op (.conv .functionDecay e cf fe) ty [k]) n code (some ⟨.ptr, a⟩) n₁
  | toVoid {e ty k n code r n₁ cf fe} : MR k n code r n₁ → MR (.op (.conv .toVoid e cf fe) ty [k]) n code none n₁
  | nullPtr {e ty k n code r n₁ cf fe} : MR k n code r n₁ → (∀ p, r ≠ some ⟨.ptr, p⟩) →
      MR (.op (.conv .nullToPointer e cf fe) ty [k]) n code (some ⟨.ptr, .null⟩) n₁
  | nullKeep {e ty k n code p n₁ cf fe} : MR k n code (some ⟨.ptr, p⟩) n₁ →
      MR (.op (.conv .nullToPointer e cf fe) ty [k]) n code (some ⟨.ptr, p⟩) n₁
  | ptrPtr {e ty k n code p n₁ cf fe} : MR k n code (some ⟨.ptr, p⟩) n₁ →
      MR (.op (.conv .pointerToPointer e cf fe) ty [k]) n code (some ⟨.ptr, p⟩) n₁
  | ptrToInt {e ty k n code p n₁ w s cf fe} : MR k n code (some ⟨.ptr, p⟩) n₁ → styOf? X.T ty.ty = some (.int w s) →
      MR (.op (.conv .pointerToInt e cf fe) ty [k]) n (code ++ [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | intToPtr {e ty k n code w s v n₁ cf fe} : MR k n code (some ⟨.int w s, v⟩) n₁ →
      MR (.op (.conv .intToPointer e cf fe) ty [k]) n (code ++ [.instr (.intToPtr ⟨n₁⟩ v)])
        (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | convInt {ck e ty k n code w s v n₁ w' s' cf fe} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MR k n code (some ⟨.int w s, v⟩) n₁ → styOf? X.T ty.ty = some (.int w' s') →
      MR (.op (.conv ck e cf fe) ty [k]) n (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))])
        (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)
  | convPtr {ck e ty k n code p n₁ cf fe} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MR k n code (some ⟨.ptr, p⟩) n₁ → styOf? X.T ty.ty = some .ptr →
      MR (.op (.conv ck e cf fe) ty [k]) n code (some ⟨.ptr, p⟩) n₁
  | unary {op ak e ty k n code w s v n₁} : MR k n code (some ⟨.int w s, v⟩) n₁ → KindR ak (.int w s) →
      MR (.op (.unary op ak e) ty [k]) n
        (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v))])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | builtin {b e ty k n code w s v n₁ r nm fe} : MR k n code (some ⟨.int w s, v⟩) n₁ → BitOps.bitExpr? b v = some r →
      MR (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n (code ++ [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_trap()`, unfolded: its code is the `trap`. -/
  | trap {ty n nm fe} : MR (.op (.builtin .trap ⟨[]⟩ nm fe) ty []) n [.trap] none n
  | logNot {e ty k n code v n₁ cc cv n₂} : MR k n code (some v) n₁ → CondR v n₁ cc cv n₂ →
      MR (.op (.logNot e) ty [k]) n (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logNotReady {e ty w fp n cv n₂} : Ready G ρ m w cv → n ≤ n₂ →
      MR (.op (.logNot e) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBool {e ty k n code v n₁ cc cv n₂ cf fe} : MR k n code (some v) n₁ → CondR v n₁ cc cv n₂ →
      MR (.op (.conv .toBool e cf fe) ty [k]) n (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBoolReady {e ty w fp n cv n₂ cf fe} : Ready G ρ m w cv → n ≤ n₂ →
      MR (.op (.conv .toBool e cf fe) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))]
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  -- Nodes with two operands, left to right.
  | arith {op ak a b ty ka kb n ca va n₁ cb vb n₂ r fe} : MR ka n ca (some va) n₁ → MR kb n₁ cb (some vb) n₂ →
      Seq2 ca kb → KindR ak va.1 → ArithR op va vb r →
      MR (.op (.arith op ak a b fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpPtr {op a b ty ka kb n ca pa n₁ cb pb n₂ fe} : MR ka n ca (some ⟨.ptr, pa⟩) n₁ →
      MR kb n₁ cb (some ⟨.ptr, pb⟩) n₂ → Seq2 ca kb →
      MR (.op (.cmp op .pointer a b fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpInt {op ck a b ty ka kb n ca w s ea n₁ cb eb n₂ fe} : ck ≠ .pointer →
      MR ka n ca (some ⟨.int w s, ea⟩) n₁ → MR kb n₁ cb (some ⟨.int w s, eb⟩) n₂ → Seq2 ca kb →
      MR (.op (.cmp op ck a b fe) ty [ka, kb]) n
        (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))]) (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | ptrAdd {p i sz sub ty kp ki n cp vp n₁ ci vi n₂ cx x n₃} : MR kp n cp (some ⟨.ptr, vp⟩) n₁ →
      MR ki n₁ ci (some vi) n₂ → Seq2 cp ki → PtrAddR vp sz vi sub n₂ cx x n₃ → ValOk i.ty (some vi) →
      MR (.op (.ptrAdd p i sz sub) ty [kp, ki]) n (cp ++ ci ++ cx) (some ⟨.ptr, x⟩) n₃
  | ptrAddTail {p i sz sub ty q f₁ j f₂ n n₀ vp code x n₃} : vp.eval G ρ = some (.ptr q) → n ≤ n₀ →
      ReadsBelow n₀ vp → PtrTail G ρ vp sz j sub code x → n₀ ≤ n₃ → WritesIn n₀ n₃ code → ReadsBelow n₃ x →
      MR (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n code (some ⟨.ptr, x⟩) n₃
  | ptrDiff {a b sz ty ka kb n ca pa n₁ cb pb n₂} : MR ka n ca (some ⟨.ptr, pa⟩) n₁ →
      MR kb n₁ cb (some ⟨.ptr, pb⟩) n₂ → Seq2 ca kb → styOf? X.T ty.ty = some .offset →
      MR (.op (.ptrDiff a b sz) ty [ka, kb]) n (ca ++ cb ++ [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)])
        (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)
  -- Sequenced operators.
  | logAnd {a b ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} : MR ka n ca (some va) n₁ → CondR va n₁ cc cv n₂ →
      LowR X b (n₂ + 1) cb (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      MR (.op (.logAnd a b) ty [ka]) n
        (ca ++ cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logAndReady {a b ty w fp n cv n₂ cb vb n₃ sb} : Ready G ρ m w cv → n ≤ n₂ →
      LowR X b (n₂ + 1) cb (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      MR (.op (.logAnd a b) ty [.val w fp]) n
        [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOr {a b ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} : MR ka n ca (some va) n₁ → CondR va n₁ cc cv n₂ →
      LowR X b (n₂ + 1) cb (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      MR (.op (.logOr a b) ty [ka]) n
        (ca ++ cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOrReady {a b ty w fp n cv n₂ cb vb n₃ sb} : Ready G ρ m w cv → n ≤ n₂ →
      LowR X b (n₂ + 1) cb (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      MR (.op (.logOr a b) ty [.val w fp]) n
        [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  /-- The second operand of `&&` or `||` running; its truth value is the
  result. -/
  | logRight {nd ty fp kb n n₂ cb vb n₃ sb} : ((∃ a b, nd = .logAnd a b) ∨ ∃ a b, nd = .logOr a b) → n ≤ n₂ →
      MR kb (n₂ + 1) cb (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      MR (.seqd nd ty fp kb) n (cb ++ [sb]) (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | condVoid {cnd a b ty kc n cc vc n₁ ct cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void →
      MR kc n cc (some vc) n₁ → CondR vc n₁ ct cv n₂ → LowR X a n₂ ca ra n₃ → LowR X b n₃ cb rb n₄ →
      MR (.op (.cond cnd a b) ty [kc]) n (cc ++ ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)]) none n₄
  | condVoidReady {cnd a b ty w fp n cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void → Ready G ρ m w cv → n ≤ n₂ →
      LowR X a n₂ ca ra n₃ → LowR X b n₃ cb rb n₄ →
      MR (.op (.cond cnd a b) ty [.val w fp]) n [.ite cv.2.2 (seqList ca) (seqList cb)] none n₄
  /-- The chosen operand of a `void` `?:` running (from `n₂`, within the
  node's temporaries); it has no lowered result (`Typed` gives a `void`
  `?:` `void` operands, which have none: `condVoid_branch`,
  `SimVoid.lean`, for the step into this state). -/
  | condVoidRight {cnd a b ty fp kb n n₂ cb n₃ n₄} : ty.ty = .void → n ≤ n₂ → n₃ ≤ n₄ →
      MR kb n₂ cb none n₃ →
      MR (.seqd (.cond cnd a b) ty fp kb) n cb none n₄
  | condVal {cnd a b ty kc n cc vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void →
      MR kc n cc (some vc) n₁ → CondR vc n₁ ct cv n₂ → styOf? X.T ty.ty = some t →
      LowR X a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowR X b n₃ cb (some ⟨t, eb⟩) n₄ →
      MR (.op (.cond cnd a b) ty [kc]) n
        (cc ++ ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | condValReady {cnd a b ty w fp n cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void → Ready G ρ m w cv → n ≤ n₂ →
      styOf? X.T ty.ty = some t → LowR X a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowR X b n₃ cb (some ⟨t, eb⟩) n₄ →
      MR (.op (.cond cnd a b) ty [.val w fp]) n
        [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))]
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  /-- The chosen operand of a `?:` with a value running; the lowered code
  copies its result into the node's temporary `n₂`. -/
  | condValRight {cnd a b ty fp kb n n₂ t n₅ cb eb n₃ n₄} : ty.ty ≠ .void → n ≤ n₂ → n₂ < n₅ → n₃ ≤ n₄ →
      MR kb n₅ cb (some ⟨t, eb⟩) n₃ →
      MR (.seqd (.cond cnd a b) ty fp kb) n (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]) (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | comma {a b ty ka n ca ra n₁ cb rb n₂} : MR ka n ca ra n₁ → LowR X b n₁ cb rb n₂ →
      MR (.op (.comma a b) ty [ka]) n (ca ++ cb) rb n₂
  | commaRight {a b ty fp kb n n₁ cb rb n₂} : n ≤ n₁ → MR kb n₁ cb rb n₂ →
      MR (.seqd (.comma a b) ty fp kb) n cb rb n₂
  | addrOf {e ty k n code a n₁} : ML k n code a n₁ → MR (.op (.addrOf e) ty [k]) n code (some ⟨.ptr, a⟩) n₁
  -- Stores.
  | assign {lv rv ty kl kr n cl a n₁ t cr v n₂ al} : ML kl n cl a n₁ → styOf? X.T lv.ty.ty = some t →
      MR kr n₁ cr (some ⟨t, v⟩) n₂ → Seq2 cl kr → C.alignOf X.T lv.ty.ty = some al →
      MR (.op (.assign lv rv) ty [kl, kr]) n (cl ++ cr ++ [.instr (.store a v al)]) (some ⟨t, v⟩) n₂
  | compound {op ak lv rv ct tc fc ty kl kr n cl a n₁ cr vr n₂ wl sl wc sc al er fe} :
      ML kl n cl a n₁ → MR kr n₁ cr (some vr) n₂ → Seq2 cl kr → styOf? X.T lv.ty.ty = some (.int wl sl) →
      styOf? X.T ct.ty = some (.int wc sc) → C.alignOf X.T lv.ty.ty = some al → KindR ak (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      MR (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
        (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) a al),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)])
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | ptrCompound {lv i sz sub ty kl ki n cl a n₁ ci vi n₂ al cx x n₃} :
      ML kl n cl a n₁ → MR ki n₁ ci (some vi) n₂ → Seq2 cl ki → C.alignOf X.T lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ → ValOk i.ty (some vi) →
      MR (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) n
        (cl ++ ci ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) a al)] ++ cx ++ [.instr (.store a x al)])
        (some ⟨.ptr, x⟩) n₃
  | incDec {pre inc lv ak ct ty kl n cl a n₁ wl sl wc sc al fe} :
      ML kl n cl a n₁ → styOf? X.T lv.ty.ty = some (.int wl sl) → styOf? X.T ct.ty = some (.int wc sc) →
      C.alignOf X.T lv.ty.ty = some al → KindR ak (.int wc sc) →
      MR (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) a al),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)])
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrIncDec {pre inc lv sz ty kl n cl a n₁ al} :
      ML kl n cl a n₁ → C.alignOf X.T lv.ty.ty = some al →
      MR (.op (.ptrIncDec pre inc lv sz) ty [kl]) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp .ptr) a al),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  /-- An overflow-checking builtin: its operands, left to right, then its
  `set`s and the store. -/
  | overflow {o a b p ty ks n ca wa sa ea wb sb eb ep n₁ k pq wk sk al es nm fe} :
      C.ovfTarget [a, b, p] = some (k, pq) →
      MArgs ks n ca [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁ →
      styOf? X.T pq.ty = some (.int wk sk) → C.alignOf X.T pq.ty = some al →
      Overflow.sets o ea eb wk sk n₁ = some es →
      MR (.op (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) ty ks) n (ca ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
        (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)
  /-- An overflow-checking builtin on values, its first `i` `set`s run
  (`OvfTail`); C steps at the store. -/
  | ovfTail {o args ty x y q f₁ f₂ f₃ n n₀ wa sa wb sb ep k pq wk sk al es i nm fe}
      {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} :
      C.ovfTarget args.toList = some (k, pq) → styOf? X.T pq.ty = some (.int wk sk) →
      C.alignOf X.T pq.ty = some al → OvfTail G ρ o x y q n n₀ ea eb ep wk sk es i →
      MR (.op (.builtin (.overflow o) args nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃]) n
        (Overflow.setsFrom (n₀ + i) (es.drop i) ++
          [.instr (.store ep (.temp (⟨n₀ + Overflow.rkOff o⟩ : Temp (.int wk sk))) al)])
        (some ⟨.int .b8 false, .temp ⟨n₀ + es.length - 1⟩⟩) (n₀ + es.length)
  /-- `__builtin_memcpy(d, s, n)` of a constant size `v`: its operands, left
  to right, then the `copy`. -/
  | memcpy {d s k ty ks n ca pd ps v n₁ nm fe} : Frontend.Slice.memcpyLen? k = some v →
      MArgs ks n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁ →
      MR (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) n (ca ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat)])
        (some ⟨.ptr, pd⟩) n₁
  -- Calls: the callee, then the arguments, left to right.
  | callVoid {fn args fty ty kf ks n cc callee n₁ ca vs n₂ sig} :
      MCallee kf n cc callee n₁ → MArgs ks n₁ ca vs n₂ → (cc = [] ∨ ∀ k ∈ ks, IsSrc k) →
      sigOf? X.T fty = some sig → sig.ret = none → Pw (fun (e : Ast.Expr) (v : AExpr) => ValOk e.ty (some v)) args.toList vs →
      MR (.op (.call fn args fty) ty (kf :: ks)) n (cc ++ ca ++ [.instr (.call none callee sig vs)]) none n₂
  | callVal {fn args fty ty kf ks n cc callee n₁ ca vs n₂ sig t} :
      MCallee kf n cc callee n₁ → MArgs ks n₁ ca vs n₂ → (cc = [] ∨ ∀ k ∈ ks, IsSrc k) →
      sigOf? X.T fty = some sig → sig.ret = some t → Pw (fun (e : Ast.Expr) (v : AExpr) => ValOk e.ty (some v)) args.toList vs →
      MR (.op (.call fn args fty) ty (kf :: ks)) n
        (cc ++ ca ++ [.instr (.call (some ⟨t, ⟨n₂⟩⟩) callee sig vs)]) (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)

/-- A runtime designator, against the lowered code still to run for its
address `a`. -/
inductive ML : C.RExpr → Nat → List St → Expr .ptr → Nat → Prop
  | src {e n code a n'} : LowL X e n code a n' → ML (.src e) n code a n'
  | loc {p fp n a n'} : a.eval G ρ = some (.ptr p) → ReadsBelow n' a → n ≤ n' → ML (.loc p fp) n [] a n'
  | deref {e ty k n code p n₁ sb} : MR k n code (some ⟨.ptr, p⟩) n₁ → ML (.op (.deref e sb) ty [k]) n code p n₁
  /-- A member: its object's designator, then the `ptrAdd` of its offset
  (which runs with C's `Red.member`). -/
  | member {e c i ty k n code p n₁ mb} : ML k n code p n₁ → C.memberOf X.P.composites c i = some mb →
      ML (.op (.member e c i) ty [k]) n (code ++ [.instr (.ptrAdd ⟨n₁⟩ p (constOf .b64 true mb.offset) 1
        (memberWhole X.P.composites c))])
        (.temp ⟨n₁⟩) (n₁ + 1)

/-- The callee of a call. -/
inductive MCallee : C.RExpr → Nat → List St → Callee → Nat → Prop
  | src {e n code c n'} : CalleeR X e n code c n' → MCallee (.src e) n code c n'
  | val {v fp n c n'} : Cfg.calleeVal instrSem G ρ c = some v → (∀ p, c = .indirect p → ReadsBelow n' p) → n ≤ n' →
      MCallee (.val v fp) n [] c n'
  | indirect {k n code p n₁} : MR k n code (some ⟨.ptr, p⟩) n₁ → MCallee k n code (.indirect p) n₁

/-- The arguments of a call, left to right. -/
inductive MArgs : List C.RExpr → Nat → List St → List AExpr → Nat → Prop
  | nil {n} : MArgs [] n [] [] n
  | cons {k ks n c v n₁ cs vs n₂} : MR k n c (some v) n₁ → MArgs ks n₁ cs vs n₂ → (c = [] ∨ ∀ k' ∈ ks, IsSrc k') →
      MArgs (k :: ks) n (c ++ cs) (v :: vs) n₂
end

end

end VerifiedCC.Proof.Lower

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### Operands whose code has all run keep their match -/

theorem ValR.agree {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {hi : Nat} (h : AgreeBelow hi ρ ρ') {v : C.Val}
    {r : Option AExpr} (hr : RB hi r) (hv : ValR G ρ v r) : ValR G ρ' v r := by
  cases r with
  | none => exact hv
  | some r => exact ⟨by rw [← eval_agree h r.2 (hr r rfl)]; exact hv.1, hv.2⟩

theorem calleeVal_agree {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {hi : Nat} (h : AgreeBelow hi ρ ρ') {c : Callee}
    (hc : ∀ p, c = .indirect p → ReadsBelow hi p) :
    Cfg.calleeVal instrSem G ρ c = Cfg.calleeVal instrSem G ρ' c := by
  cases c with
  | direct => rfl
  | indirect p => exact eval_agree h p (hc p rfl)

theorem nil_of_append_nil {α : Type} {a b : List α} (h : a ++ b = []) : a = [] ∧ b = [] := List.append_eq_nil_iff.1 h

mutual
/-- An operand whose lowered code has all run matches in any
temporaries that agree below its end, and in any C memory. -/
theorem MR.done {X : ECtx} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} :
    ∀ {e n code r n'}, MR X G ρ m e n code r n' → code = [] → AgreeBelow n' ρ ρ' → MR X G ρ' m' e n code r n'
  | _, _, _, _, _, .src h, _, _ => .src h
  | _, _, _, _, _, .val hv hr hn, _, ha => .val (hv.agree ha hr) hr hn
  | _, _, _, _, _, .arrayDecay h, hc, ha => .arrayDecay (ML.done h hc ha)
  | _, _, _, _, _, .funDecay h, hc, ha => .funDecay (ML.done h hc ha)
  | _, _, _, _, _, .toVoid h, hc, ha => .toVoid (MR.done h hc ha)
  | _, _, _, _, _, .nullPtr h hp, hc, ha => .nullPtr (MR.done h hc ha) hp
  | _, _, _, _, _, .nullKeep h, hc, ha => .nullKeep (MR.done h hc ha)
  | _, _, _, _, _, .ptrPtr h, hc, ha => .ptrPtr (MR.done h hc ha)
  | _, _, _, _, _, .convPtr hk h ht, hc, ha => .convPtr hk (MR.done h hc ha) ht
  | _, _, _, _, _, .addrOf h, hc, ha => .addrOf (ML.done h hc ha)
  | _, _, _, _, _, .comma ha' hb, hc, ha => by
    obtain ⟨h₁, h₂⟩ := nil_of_append_nil hc
    subst h₁ h₂
    have := lowR_temps hb
    exact .comma (MR.done ha' rfl (ha.mono this.1)) hb
  | _, _, _, _, _, .commaRight hn h, hc, ha => .commaRight hn (MR.done h hc ha)
  | _, _, _, _, _, .condVoidRight hv h₁ h₂ h, hc, ha => .condVoidRight hv h₁ h₂ (MR.done h hc (ha.mono h₂))
  | _, _, _, _, _, .valSet .., hc, _ => by cases hc
  | _, _, _, _, _, .load .., hc, _ | _, _, _, _, _, .ptrToInt .., hc, _ | _, _, _, _, _, .intToPtr .., hc, _
  | _, _, _, _, _, .convInt .., hc, _ | _, _, _, _, _, .unary .., hc, _ | _, _, _, _, _, .logNot .., hc, _
  | _, _, _, _, _, .toBool .., hc, _ | _, _, _, _, _, .builtin .., hc, _
  | _, _, _, _, _, .arith .., hc, _ | _, _, _, _, _, .cmpPtr .., hc, _ | _, _, _, _, _, .cmpInt .., hc, _
  | _, _, _, _, _, .ptrDiff .., hc, _ | _, _, _, _, _, .logAnd .., hc, _ | _, _, _, _, _, .logOr .., hc, _
  | _, _, _, _, _, .condVoid .., hc, _ | _, _, _, _, _, .condVal .., hc, _ | _, _, _, _, _, .assign .., hc, _
  | _, _, _, _, _, .compound .., hc, _ | _, _, _, _, _, .ptrCompound .., hc, _ | _, _, _, _, _, .incDec .., hc, _
  | _, _, _, _, _, .ptrIncDec .., hc, _ | _, _, _, _, _, .callVoid .., hc, _ | _, _, _, _, _, .callVal .., hc, _
  | _, _, _, _, _, .ovfTail .., hc, _ | _, _, _, _, _, .memcpy .., hc, _ => by
    simp at hc
  | _, _, _, _, _, .overflow .., hc, _ => by simp [Overflow.code] at hc
  | _, _, _, _, _, .logNotReady .., hc, _ | _, _, _, _, _, .logAndReady .., hc, _
  | _, _, _, _, _, .toBoolReady .., hc, _
  | _, _, _, _, _, .logOrReady .., hc, _ | _, _, _, _, _, .condVoidReady .., hc, _
  | _, _, _, _, _, .condValReady .., hc, _ => by cases hc
  | _, _, _, _, _, .logRight .., hc, _ | _, _, _, _, _, .condValRight .., hc, _ => by simp at hc
  | _, _, _, _, _, .ptrAddTail _ _ _ ht _ _ _, hc, _ => by subst hc; cases ht
  | _, _, _, _, _, .ptrAdd _ _ _ hx _, hc, _ => by
    obtain ⟨-, h⟩ := nil_of_append_nil hc
    cases hx <;> cases h

theorem ML.done {X : ECtx} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} :
    ∀ {e n code a n'}, ML X G ρ m e n code a n' → code = [] → AgreeBelow n' ρ ρ' → ML X G ρ' m' e n code a n'
  | _, _, _, _, _, .src h, _, _ => .src h
  | _, _, _, _, _, .loc hv hr hn, _, ha => .loc (by rw [← eval_agree ha _ hr]; exact hv) hr hn
  | _, _, _, _, _, .deref h, hc, ha => .deref (MR.done h hc ha)
  | _, _, _, _, _, .member .., hc, _ => by simp at hc
end


/-! ### Temporaries of a match -/

mutual
/-- The code still to run for an operand sets only its own temporaries,
and its result reads only temporaries below its end. -/
theorem MR.bounds {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {e n code r n'}, MR X G ρ m e n code r n' → n ≤ n' ∧ WritesIn n n' code ∧ RB n' r
  | _, _, _, _, _, .src h => lowR_temps h
  | _, _, _, _, _, .val _ hr hn => ⟨hn, .nil, hr⟩
  | _, _, _, _, _, .trap => ⟨Nat.le_refl _, fun c hc i hi => by simp_all [stWrites], .none⟩
  | _, _, _, _, _, .valSet _ _ h₁ h₂ => ⟨by omega, .set h₁ h₂, .some (.temp h₂)⟩
  | _, _, _, _, _, .load h _ _ => by
    obtain ⟨h₁, h₂, h₃⟩ := ML.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .arrayDecay h | _, _, _, _, _, .funDecay h | _, _, _, _, _, .addrOf h => by
    obtain ⟨h₁, h₂, h₃⟩ := ML.bounds h
    exact ⟨h₁, h₂, .some h₃⟩
  | _, _, _, _, _, .toVoid h => by
    obtain ⟨h₁, h₂, -⟩ := MR.bounds h
    exact ⟨h₁, h₂, .none⟩
  | _, _, _, _, _, .nullPtr h _ => by
    obtain ⟨h₁, h₂, -⟩ := MR.bounds h
    exact ⟨h₁, h₂, .some (fun p hp => by simp [Expr.temps] at hp)⟩
  | _, _, _, _, _, .ptrPtr h | _, _, _, _, _, .convPtr _ h _ | _, _, _, _, _, .nullKeep h => MR.bounds h
  | _, _, _, _, _, .ptrToInt h _ | _, _, _, _, _, .intToPtr h | _, _, _, _, _, .convInt _ h _
  | _, _, _, _, _, .unary h _ | _, _, _, _, _, .builtin h _ => by
    obtain ⟨h₁, h₂, -⟩ := MR.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .logNot h hc | _, _, _, _, _, .toBool h hc => by
    obtain ⟨h₁, h₂, h₃⟩ := MR.bounds h
    obtain ⟨h₄, h₅, -⟩ := condR_temps hc (h₃ _ rfl)
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.set (by omega) (by omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .logNotReady _ hn | _, _, _, _, _, .toBoolReady _ hn =>
    ⟨by omega, .set hn (by omega), .some (.temp (by omega))⟩
  | _, _, _, _, _, .arith ha hb _ _ _ | _, _, _, _, _, .cmpPtr ha hb _ | _, _, _, _, _, .cmpInt _ ha hb _
  | _, _, _, _, _, .ptrDiff ha hb _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MR.bounds ha
    obtain ⟨h₄, h₅, -⟩ := MR.bounds hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .ptrAdd ha hb _ hx _ => by
    obtain ⟨h₁, h₂, -⟩ := MR.bounds ha
    obtain ⟨h₄, h₅, -⟩ := MR.bounds hb
    obtain ⟨h₆, h₇, h₈⟩ := ptrAddR_temps hx
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (h₇.mono (by omega) (by omega)), .some h₈⟩
  | _, _, _, _, _, .ptrAddTail _ h₀ _ _ hn hw hx => ⟨by omega, hw.mono h₀ (Nat.le_refl _), .some hx⟩
  | _, _, _, _, _, .logAnd ha hc hb ht | _, _, _, _, _, .logOr ha hc hb ht => by
    obtain ⟨h₁, h₂, h₃⟩ := MR.bounds ha
    obtain ⟨h₄, h₅, -⟩ := condR_temps hc (h₃ _ rfl)
    obtain ⟨h₆, h₇, -⟩ := lowR_temps hb
    have hsb := truthR_temps ht (Nat.lt_succ_self _) _ (Nat.le_refl _)
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.ite ?_ ?_), .some (.temp (by omega))⟩ <;>
    first
    | exact fun i hi => by simp [stWrites, Instr.dst] at hi; omega
    | exact stWrites_seqList ((h₇.mono (by omega) (Nat.le_refl _)).append
        (fun c hc i hi => by simp at hc; subst hc; have := hsb i hi; dsimp only at this; omega))
  | _, _, _, _, _, .logAndReady _ hn hb ht | _, _, _, _, _, .logOrReady _ hn hb ht => by
    obtain ⟨h₆, h₇, -⟩ := lowR_temps hb
    have hsb := truthR_temps ht (Nat.lt_succ_self _) _ (Nat.le_refl _)
    refine ⟨by omega, .ite ?_ ?_, .some (.temp (by omega))⟩ <;>
    first
    | exact fun i hi => by simp [stWrites, Instr.dst] at hi; omega
    | exact stWrites_seqList ((h₇.mono (by omega) (Nat.le_refl _)).append
        (fun c hc i hi => by simp at hc; subst hc; have := hsb i hi; dsimp only at this; omega))
  | _, _, _, _, _, .logRight _ hn hb ht => by
    obtain ⟨h₆, h₇, -⟩ := MR.bounds hb
    have hsb := truthR_temps ht (Nat.lt_succ_self _) _ (Nat.le_refl _)
    exact ⟨by omega, (h₇.mono (by omega) (Nat.le_refl _)).append
        (fun c hc i hi => by simp at hc; subst hc; have := hsb i hi; dsimp only at this; omega),
      .some (.temp (by omega))⟩
  | _, _, _, _, _, .condVoid _ hc ht ha hb => by
    obtain ⟨h₁, h₂, h₃⟩ := MR.bounds hc
    obtain ⟨h₄, h₅, -⟩ := condR_temps ht (h₃ _ rfl)
    obtain ⟨h₆, h₇, -⟩ := lowR_temps ha
    obtain ⟨h₈, h₉, -⟩ := lowR_temps hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.ite (stWrites_seqList (h₇.mono (by omega) (by omega))) (stWrites_seqList (h₉.mono (by omega) (by omega)))),
      .none⟩
  | _, _, _, _, _, .condVoidReady _ _ hn ha hb => by
    obtain ⟨h₆, h₇, -⟩ := lowR_temps ha
    obtain ⟨h₈, h₉, -⟩ := lowR_temps hb
    exact ⟨by omega, .ite (stWrites_seqList (h₇.mono (by omega) (by omega)))
      (stWrites_seqList (h₉.mono (by omega) (by omega))), .none⟩
  | _, _, _, _, _, .condVoidRight _ h₁ h₂ hb => by
    obtain ⟨h₆, h₇, -⟩ := MR.bounds hb
    exact ⟨by omega, h₇.mono (by omega) (by omega), .none⟩
  | _, _, _, _, _, .condVal _ hc ht _ ha hb => by
    obtain ⟨h₁, h₂, h₃⟩ := MR.bounds hc
    obtain ⟨h₄, h₅, -⟩ := condR_temps ht (h₃ _ rfl)
    obtain ⟨h₆, h₇, -⟩ := lowR_temps ha
    obtain ⟨h₈, h₉, -⟩ := lowR_temps hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.ite (stWrites_seqList ((h₇.mono (by omega) (by omega)).append (.set (by omega) (by omega))))
        (stWrites_seqList ((h₉.mono (by omega) (by omega)).append (.set (by omega) (by omega))))),
      .some (.temp (by omega))⟩
  | _, _, _, _, _, .condValReady _ _ hn _ ha hb => by
    obtain ⟨h₆, h₇, -⟩ := lowR_temps ha
    obtain ⟨h₈, h₉, -⟩ := lowR_temps hb
    exact ⟨by omega,
      .ite (stWrites_seqList ((h₇.mono (by omega) (by omega)).append (.set (by omega) (by omega))))
        (stWrites_seqList ((h₉.mono (by omega) (by omega)).append (.set (by omega) (by omega)))),
      .some (.temp (by omega))⟩
  | _, _, _, _, _, .condValRight _ h₁ h₂ h₃ hb => by
    obtain ⟨h₆, h₇, -⟩ := MR.bounds hb
    exact ⟨by omega, (h₇.mono (by omega) (by omega)).append (.set (by omega) (by omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .comma ha hb => by
    obtain ⟨h₁, h₂, -⟩ := MR.bounds ha
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hb
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega)), h₆⟩
  | _, _, _, _, _, .commaRight hn hb => by
    obtain ⟨h₄, h₅, h₆⟩ := MR.bounds hb
    exact ⟨by omega, h₅.mono (by omega) (by omega), h₆⟩
  | _, _, _, _, _, .assign hl _ hr _ _ => by
    obtain ⟨h₁, h₂, -⟩ := ML.bounds hl
    obtain ⟨h₄, h₅, h₆⟩ := MR.bounds hr
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), h₆⟩
  | _, _, _, _, _, .compound hl hr _ _ _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := ML.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MR.bounds hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | _, _, _, _, _, .ptrCompound hl hr _ _ hx _ => by
    obtain ⟨h₁, h₂, -⟩ := ML.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MR.bounds hr
    obtain ⟨h₆, h₇, h₈⟩ := ptrAddR_temps hx
    exact ⟨by omega, ((((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega))).append (h₇.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .some h₈⟩
  | _, _, _, _, _, .incDec (pre := pre) hl _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := ML.bounds hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))
  | _, _, _, _, _, .ptrIncDec (pre := pre) hl _ => by
    obtain ⟨h₁, h₂, -⟩ := ML.bounds hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by first | omega | simp))
  | _, _, _, _, _, .callVoid hc ha _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MCallee.bounds hc
    obtain ⟨h₄, h₅, -⟩ := MArgs.bounds ha
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .none⟩
  | _, _, _, _, _, .callVal hc ha _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MCallee.bounds hc
    obtain ⟨h₄, h₅, -⟩ := MArgs.bounds ha
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .overflow _ ha _ _ hs => by
    obtain ⟨h₁, h₂, -⟩ := MArgs.bounds ha
    have hl := ovfSets_length hs
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append ((ovfCode_writes _ _ _ _ _ _ _).mono (by omega) (by omega)),
      .some (.temp (by omega))⟩
  | _, _, _, _, _, .ovfTail (i := i) (es := es) (n₀ := n₀) _ _ _ ht => by
    have hl := ovfSets_length ht.sets
    have hw := setsFrom_writes (n₀ + i) (es.drop i)
    simp only [List.length_drop] at hw
    have := ht.i_le; have := ht.le
    unfold ovfLen at *
    exact ⟨by omega, (hw.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst])), .some (.temp (by omega))⟩
  | _, _, _, _, _, .memcpy _ ha => by
    obtain ⟨h₁, h₂, h₃⟩ := MArgs.bounds ha
    exact ⟨h₁, h₂.append (.instr (by simp [Instr.dst])), .some (h₃ _ (by simp))⟩

theorem ML.bounds {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {e n code a n'}, ML X G ρ m e n code a n' → n ≤ n' ∧ WritesIn n n' code ∧ ReadsBelow n' a
  | _, _, _, _, _, .src h => lowL_temps h
  | _, _, _, _, _, .loc _ hr hn => ⟨hn, .nil, hr⟩
  | _, _, _, _, _, .deref h => by
    obtain ⟨h₁, h₂, h₃⟩ := MR.bounds h
    exact ⟨h₁, h₂, h₃ _ rfl⟩
  | _, _, _, _, _, .member h _ => by
    obtain ⟨h₁, h₂, -⟩ := ML.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)),
      .temp (by omega)⟩

theorem MCallee.bounds {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {e n code c n'}, MCallee X G ρ m e n code c n' →
      n ≤ n' ∧ WritesIn n n' code ∧ ∀ p, c = .indirect p → ReadsBelow n' p
  | _, _, _, _, _, .src h => calleeR_temps h
  | _, _, _, _, _, .val _ hr hn => ⟨hn, .nil, hr⟩
  | _, _, _, _, _, .indirect h => by
    obtain ⟨h₁, h₂, h₃⟩ := MR.bounds h
    exact ⟨h₁, h₂, fun _ e => by cases e; exact h₃ _ rfl⟩

theorem MArgs.bounds {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {ks n code vs n'}, MArgs X G ρ m ks n code vs n' → n ≤ n' ∧ WritesIn n n' code ∧ ∀ v ∈ vs, ReadsBelow n' v.2
  | _, _, _, _, _, .nil => ⟨Nat.le_refl _, .nil, fun _ h => by cases h⟩
  | _, _, _, _, _, .cons h hs _ => by
    obtain ⟨h₁, h₂, h₃⟩ := MR.bounds h
    obtain ⟨h₄, h₅, h₆⟩ := MArgs.bounds hs
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega)), ?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (h₃ _ rfl).mono h₄
    · exact h₆ v hv
end


/-! ### Running the lowered code of a value -/

/-- A value whose lowered code still sets its result temporary: once the
`set` has run, the value matches with no code left. -/
theorem MR.valSet_run {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m m' : C.Mem} {v : C.Val} {fp n t x n' v'}
    {e : Expr t} (h : MR X G ρ m (.val v fp) n [.instr (.set (⟨x⟩ : Temp t) e)] (some ⟨t, .temp ⟨x⟩⟩) n')
    (he : e.eval G ρ = some v') :
    MR X G (ρ.set ⟨t, ⟨x⟩⟩ v') m' (.val v fp) n [] (some ⟨t, .temp ⟨x⟩⟩) n' := by
  cases h with
  | valSet he' hv h₁ h₂ =>
    rw [he] at he'
    cases he'
    exact .val ⟨by simp [Expr.eval, Cfg.Temps.set], hv⟩ (.some (.temp h₂)) (by omega)

end VerifiedCC.Proof.Lower
