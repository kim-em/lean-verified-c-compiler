/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.IntFits
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.Proof.Lower.Syms
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.Proof.Lower.OverflowVals
import VerifiedCC.Proof.Lower.LowRTy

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

The four are indexed by the lowering's flag, as `LowRAt` is: `MRAt X G ρ
m fl`, with the floating nodes' constructors (`fltConv`, `fneg`,
`farith`, `fcmp`, `fcompound`, `fincDec`) at `true` only, and `MR := MRAt
X G ρ m false` and the others are the instances the simulation uses. A
call's arguments have their types (`ArgsTy`): `ValOk`, and with the flag
also `FltOk`. The facts of this file (`MRAt.done`, `MRAt.bounds`,
`MRAt.valSet_run`), `MRAt.seqEq`, `MRAt.good`, `MRAt.src_any` and
`mr_plain` hold at either flag.

* An operand not yet evaluated is its lowering (`MRAt.src`).
* An evaluated operand `val v fp` (`loc p fp`) is a result whose value in
  the temporaries is `v` (`ValR`; the address `p`), reading only
  temporaries below the operand's end (`RB`, `ReadsBelow`), so that the
  code still to run, which sets only fresher ones (`lowR_temps`), keeps
  it (`MRAt.done`, by `ValR.agree`).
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

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- **A lowered read is the C read**: the `load` of an lvalue of type `q`
is marked with the kind of the read (`readKind`: a character read, a read
of a pointer to a function, or neither), so its step (`IR.LoadAt`) is the
C semantics' `C.Mem.LoadV` at the chunk of `q`. Both lemmas start
from the C chunk `c` (`.fnPtr` for a pointer to a function), so they do
not show that the `load`'s own chunk (`Cfg.chunkOf .ptr`, `.ptr`) reads
at `.fnPtr`; `fnChunk` does that (`Lc.SemTests.lc_load_fnPtr`). -/
theorem loadAt_readKind {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {c : C.Chunk} {al al' : Nat} {m m' : C.Mem} {p : C.Ptr}
    {b off : Nat} {v : C.Val} (hacc : C.accessOf T es q = some (c, al'))
    (h : IR.LoadAt (readKind T es q) m c al p b off m' v) : m.LoadV c al p b off m' v := by
  unfold readKind at h
  rw [hacc] at h
  match c, h with
  | .int 1 _, h | .int (_ + 2) _, h | .flt _, h | .cplx _, h | .ptr, h | .fnPtr, h => exact h
  | .int 0 _, h | .bool, h => exact .ofNonPick h rfl

/-- An ordinary `load` whose kind comes directly from `readKind` asks
`NoVolHit` exactly (`IR.LoadOk`: `readKind` never gives `entry`). -/
theorem readKind_loadOk {sl : SlotId → Option C.BlockId} {T : Target} {es : Array EnumInfo} {q : QualType} {m : C.Mem}
    {b off n : Nat} (h : IR.NoVolHit m b off n) : IR.LoadOk sl (readKind T es q) m b off n :=
  .of_noVolHit (readKind_ne_entry T es q) h

/-- The C read of a lowered read is the `load`'s step (`loadAt_readKind`). -/
theorem readKind_loadAt {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {c : C.Chunk} {al al' : Nat} {m m' : C.Mem} {p : C.Ptr}
    {b off : Nat} {v : C.Val} (hacc : C.accessOf T es q = some (c, al'))
    (h : m.LoadV c al p b off m' v) : IR.LoadAt (readKind T es q) m c al p b off m' v := by
  unfold readKind
  rw [hacc]
  match c, h with
  | .int 1 _, h | .int (_ + 2) _, h | .flt _, h | .cplx _, h | .ptr, h | .fnPtr, h => exact h
  | .int 0 _, h | .bool, h => exact h.load_of_nonPick rfl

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
      (∀ x, v = .f64 x → f = .f64) ∧ (∀ x y, v ≠ .c32 x y) ∧ ∀ x y, v ≠ .c64 x y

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
          fun _ h => by simp [C.fltOfBytes] at h ⊢, fun _ h => by simp [C.fltOfBytes] at h ⊢,
          fun _ _ h => by simp [C.fltOfBytes] at h, fun _ _ h => by simp [C.fltOfBytes] at h⟩
      | indet =>
        unfold TyOK
        exact ⟨fun p hp => (by split at hp <;> cases hp), (fun z hz => by split at hz <;> cases hz),
          (fun _ hz => by split at hz <;> cases hz), (fun _ hz => by split at hz <;> cases hz),
          (fun _ _ hz => by split at hz <;> cases hz), fun _ _ hz => by split at hz <;> cases hz⟩

/-- A value read at a lowered type (`C.Mem.LoadV`) has the shape of the
type: a character pick is an integer of one byte, a wide pick a value of
its chunk (`load_tyOK`). -/
theorem loadV_tyOK {m m' : C.Mem} {t : Sty} {al : Nat} {q : C.Ptr} {b off : Nat} {v : C.Val}
    (h : m.LoadV (Cfg.chunkOf t) al q b off m' v) : TyOK t v := by
  rcases C.Mem.loadV_cases h with ⟨h, -⟩ | ⟨s, _, _, x, hc, -, -, -, -, -, rfl⟩ | h
  · exact load_tyOK h
  · cases t with
    | int w s' =>
      simp only [Cfg.chunkOf, C.Chunk.int.injEq] at hc
      obtain ⟨hw, rfl⟩ := hc
      exact TyOK.int (intOfBytes_fits (w := w) (ints := [x]) (by rw [hw]; rfl))
    | ptr => cases hc
    | flt => cases hc
  · obtain ⟨_, _, _, _, -, -, -, -, hl⟩ := h
    exact load_tyOK hl

/-- The value `v` of an evaluated operand is that of its lowered result;
an operand with no result has the value `.void` (a `void` one: `Typed`
gives a `void` `?:` `void` operands and a `void` comma a `void` right
operand), which is what the lowered `ret none` returns, or a structure's
bytes (a structure assignment, whose value the slice discards). -/
def ValR (G : Cfg.Ctx) (ρ : Cfg.Temps) (v : C.Val) : Option AExpr → Prop
  | some r => r.2.eval G ρ = some v ∧ TyOK r.1 v
  | none => v = .void ∨ ∃ bs, v = .agg bs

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

/-- `code`, `set`s only, run from the temporaries `ρ`, leaves `v` in the
temporary `x` of type `t`, the last it sets: the new value of an
operate-then-fetch read-modify-write, recomputed after its `armw`
(`MRAt.valSets`). -/
inductive SetsTo (G : Cfg.Ctx) : Cfg.Temps → List St → Sty → Nat → C.Val → Prop
  | last {ρ t x v} {e : Expr t} : e.eval G ρ = some v → SetsTo G ρ [.instr (.set (⟨x⟩ : Temp t) e)] t x v
  | cons {ρ t₁ y u rest t x v} {e : Expr t₁} : e.eval G ρ = some u →
      SetsTo G (ρ.set ⟨t₁, ⟨y⟩⟩ u) rest t x v → SetsTo G ρ (.instr (.set (⟨y⟩ : Temp t₁) e) :: rest) t x v

theorem SetsTo.not_nil {G : Cfg.Ctx} {ρ : Cfg.Temps} {t : Sty} {x : Nat} {v : C.Val} (h : SetsTo G ρ [] t x v) : False := by
  cases h

/-- `SetsTo`'s code is `set`s: no other instruction starts it. -/
theorem SetsTo.head {G : Cfg.Ctx} {ρ : Cfg.Temps} {t : Sty} {x : Nat} {v : C.Val} {s : St} {rest : List St}
    (h : SetsTo G ρ (s :: rest) t x v) : ∃ t₁ y, ∃ e : Expr t₁, s = .instr (.set (⟨y⟩ : Temp t₁) e) := by
  cases h <;> exact ⟨_, _, _, rfl⟩

/-- The lowered arguments of a call have the types of its argument
expressions: their slice types (`ValOk`), and with the flag also their
floating types (`FltOk`). -/
def ArgsTy (es : Array EnumInfo) : Bool → List Ast.Expr → List AExpr → Prop
  | false, args, vs => Pw (fun (e : Ast.Expr) (v : AExpr) => ValOkAt es true e.ty (some v)) args vs
  | true, args, vs => Pw (fun (e : Ast.Expr) (v : AExpr) => ValOkAt es true e.ty (some v) ∧ FltOk es e.ty (some v)) args vs

section
variable (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem)

mutual
/-- A runtime operand evaluated as a value, against the lowered code
still to run for it. -/
inductive MRAt : Bool → C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  /-- Not yet evaluated: its lowering. -/
  | src {fl e n code r n'} : LowRAt X fl e n code r n' → MRAt fl (.src e) n code r n'
  /-- A value: the result's value. -/
  | val {fl v fp n r n'} : ValR G ρ v r → RB n' r → n ≤ n' → MRAt fl (.val v fp) n [] r n'
  /-- A value whose result temporary the lowered code still sets. -/
  | valSet {fl v fp n t x n'} {e : Expr t} : e.eval G ρ = some v → TyOK t v → n ≤ x → x < n' →
      MRAt fl (.val v fp) n [.instr (.set (⟨x⟩ : Temp t) e)] (some ⟨t, .temp ⟨x⟩⟩) n'
  -- Nodes with one operand.
  | load {fl e ty k n code a n₁ t al cf fe rp} : MLAt fl k n code a n₁ → styOf? X.P.enums X.T ty.ty fl = some t →
      C.alignOf X.T X.P.enums e.ty.ty = some al → e.ty.quals.volatile = false →
      (convKind X e cf = .entry → ∃ s, a = .slot s) →
      MRAt fl (.op (.conv .lvalue e cf fe rp) ty [k]) n (code ++ [.instr (.load (⟨n₁⟩ : Temp t) a al (convKind X e cf))])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | arrayDecay {fl e ty k n code a n₁ cf fe rp} : MLAt fl k n code a n₁ →
      MRAt fl (.op (.conv .arrayDecay e cf fe rp) ty [k]) n code (some ⟨.ptr, a⟩) n₁
  | funDecay {fl e ty k n code a n₁ cf fe rp} : MLAt fl k n code a n₁ →
      MRAt fl (.op (.conv .functionDecay e cf fe rp) ty [k]) n code (some ⟨.ptr, a⟩) n₁
  | toVoid {fl e ty k n code r n₁ cf fe rp} : MRAt fl k n code r n₁ → MRAt fl (.op (.conv .toVoid e cf fe rp) ty [k]) n code none n₁
  | nullPtr {fl e ty k n code r n₁ cf fe rp} : MRAt fl k n code r n₁ → (∀ p, r ≠ some ⟨.ptr, p⟩) →
      MRAt fl (.op (.conv .nullToPointer e cf fe rp) ty [k]) n code (some ⟨.ptr, .null⟩) n₁
  | nullKeep {fl e ty k n code p n₁ cf fe rp} : MRAt fl k n code (some ⟨.ptr, p⟩) n₁ →
      MRAt fl (.op (.conv .nullToPointer e cf fe rp) ty [k]) n code (some ⟨.ptr, p⟩) n₁
  | ptrPtr {fl e ty k n code p n₁ cf fe rp} : MRAt fl k n code (some ⟨.ptr, p⟩) n₁ →
      MRAt fl (.op (.conv .pointerToPointer e cf fe rp) ty [k]) n code (some ⟨.ptr, p⟩) n₁
  | ptrToInt {fl e ty k n code p n₁ w s cf fe rp} : MRAt fl k n code (some ⟨.ptr, p⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some (.int w s) →
      MRAt fl (.op (.conv .pointerToInt e cf fe rp) ty [k]) n (code ++ [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | intToPtr {fl e ty k n code w s v n₁ cf fe rp} : MRAt fl k n code (some ⟨.int w s, v⟩) n₁ →
      MRAt fl (.op (.conv .intToPointer e cf fe rp) ty [k]) n (code ++ [.instr (.intToPtr ⟨n₁⟩ v)])
        (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | convInt {fl ck e ty k n code w s v n₁ w' s' cf fe rp} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MRAt fl k n code (some ⟨.int w s, v⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some (.int w' s') →
      MRAt fl (.op (.conv ck e cf fe rp) ty [k]) n (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))])
        (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)
  | convPtr {fl ck e ty k n code p n₁ cf fe rp} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MRAt fl k n code (some ⟨.ptr, p⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some .ptr →
      MRAt fl (.op (.conv ck e cf fe rp) ty [k]) n code (some ⟨.ptr, p⟩) n₁
  | unary {fl op ak e ty k n code w s v n₁} : MRAt fl k n code (some ⟨.int w s, v⟩) n₁ → KindR ak (.int w s) →
      MRAt fl (.op (.unary op ak e) ty [k]) n
        (code ++ [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v))])
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | builtin {fl b e ty k n code w s v n₁ r nm fe} : MRAt fl k n code (some ⟨.int w s, v⟩) n₁ → BitOps.bitExpr? b v = some r →
      MRAt fl (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n (code ++ [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_va_start(ap, ..)`: its operand, then the `vaStart`. -/
  | vaStart {fl e ty k n code p n₁ nm fe} : MRAt fl k n code (some ⟨.ptr, p⟩) n₁ →
      MRAt fl (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) n (code ++ [.instr (.vaStart p)]) none n₁
  /-- `va_arg(ap, T)`: its operand, then the `vaArg`. -/
  | vaArg {fl e ty k n code p n₁ t} : styOf? X.P.enums X.T ty.ty fl = some t → vaArgTyOk (C.vaTy X.P.enums ty.ty) = true →
      MRAt fl k n code (some ⟨.ptr, p⟩) n₁ →
      MRAt fl (.op (.vaArg e) ty [k]) n (code ++ [.instr (.vaArg (⟨n₁⟩ : Temp t) p (isFnPtr ty.ty))])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_va_end(ap)`: its operand, then the `vaEnd`. -/
  | vaEnd {fl e ty k n code p n₁ nm fe} : MRAt fl k n code (some ⟨.ptr, p⟩) n₁ →
      MRAt fl (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) n (code ++ [.instr (.vaEnd p)]) none n₁
  /-- `__builtin_va_copy(dest, src)`: its operands, then the `vaCopy`. -/
  | vaCopy {fl d s ty ks n ca pd ps n₁ nm fe} : MArgsAt fl ks n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩] n₁ →
      MRAt fl (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks) n (ca ++ [.instr (.vaCopy pd ps)]) none n₁
  /-- `__builtin_trap()`, unfolded: its code is the `trap`. -/
  | trap {fl ty n nm fe} : MRAt fl (.op (.builtin .trap ⟨[]⟩ nm fe) ty []) n [.trap] none n
  | logNot {fl e ty k n code v n₁ cc cv n₂} : MRAt fl k n code (some v) n₁ → CondRAt fl v n₁ cc cv n₂ →
      MRAt fl (.op (.logNot e) ty [k]) n (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logNotReady {fl e ty w fp n cv n₂} : Ready G ρ m w cv → n ≤ n₂ →
      MRAt fl (.op (.logNot e) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBool {fl e ty k n code v n₁ cc cv n₂ cf fe rp} : MRAt fl k n code (some v) n₁ → CondRAt fl v n₁ cc cv n₂ →
      MRAt fl (.op (.conv .toBool e cf fe rp) ty [k]) n (code ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBoolReady {fl e ty w fp n cv n₂ cf fe rp} : Ready G ρ m w cv → n ≤ n₂ →
      MRAt fl (.op (.conv .toBool e cf fe rp) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))]
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  -- Nodes with two operands, left to right.
  | arith {fl op ak a b ty ka kb n ca va n₁ cb vb n₂ r fe} : MRAt fl ka n ca (some va) n₁ → MRAt fl kb n₁ cb (some vb) n₂ →
      Seq2 ca kb → KindR ak va.1 → ArithR op va vb r →
      MRAt fl (.op (.arith op ak a b fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)])
        (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpPtr {fl op a b ty ka kb n ca pa n₁ cb pb n₂ fe} : MRAt fl ka n ca (some ⟨.ptr, pa⟩) n₁ →
      MRAt fl kb n₁ cb (some ⟨.ptr, pb⟩) n₂ → Seq2 ca kb →
      MRAt fl (.op (.cmp op .pointer a b fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpInt {fl op ck a b ty ka kb n ca w s ea n₁ cb eb n₂ fe} : ck ≠ .pointer →
      MRAt fl ka n ca (some ⟨.int w s, ea⟩) n₁ → MRAt fl kb n₁ cb (some ⟨.int w s, eb⟩) n₂ → Seq2 ca kb →
      MRAt fl (.op (.cmp op ck a b fe) ty [ka, kb]) n
        (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))]) (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | ptrAdd {fl p i sz sub ty kp ki n cp vp n₁ ci vi n₂ cx x n₃} : MRAt fl kp n cp (some ⟨.ptr, vp⟩) n₁ →
      MRAt fl ki n₁ ci (some vi) n₂ → Seq2 cp ki → PtrAddR vp sz vi sub n₂ cx x n₃ → ValOkAt X.P.enums true i.ty (some vi) →
      MRAt fl (.op (.ptrAdd p i sz sub) ty [kp, ki]) n (cp ++ ci ++ cx) (some ⟨.ptr, x⟩) n₃
  | ptrAddTail {fl p i sz sub ty q f₁ j f₂ n n₀ vp code x n₃} : vp.eval G ρ = some (.ptr q) → n ≤ n₀ →
      ReadsBelow n₀ vp → PtrTail G ρ vp sz j sub code x → n₀ ≤ n₃ → WritesIn n₀ n₃ code → ReadsBelow n₃ x →
      MRAt fl (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n code (some ⟨.ptr, x⟩) n₃
  | ptrDiff {fl a b sz ty ka kb n ca pa n₁ cb pb n₂} : MRAt fl ka n ca (some ⟨.ptr, pa⟩) n₁ →
      MRAt fl kb n₁ cb (some ⟨.ptr, pb⟩) n₂ → Seq2 ca kb → styOf? X.P.enums X.T ty.ty fl = some .offset →
      MRAt fl (.op (.ptrDiff a b sz) ty [ka, kb]) n (ca ++ cb ++ [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)])
        (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)
  -- Milestone 9 (docs/design/VLA.md section 10, PR 2c-i): the variably
  -- modified nodes, unfolded (`Red.vmUnfold`) and, for pointer arithmetic,
  -- with the element size appended once both operands are values
  -- (`Red.vmStride`).
  /-- `sizeof` of a variable length array type: the size operand's
  match; the node has no code of its own (`Red.vlaSizeof`). -/
  | vlaSizeof {fl t sz ty k n code r n'} : MRAt fl k n code r n' →
      MRAt fl (.op (.vlaSizeof t sz) ty [k]) n code r n'
  /-- Pointer plus or minus an integer on a pointer to a variable length
  array, before its element size is started: the operands, the size's
  lowering, then `ptrAddDyn`. -/
  | vmPtrAdd {fl p i sz sub ty kp ki n cp vp n₁ ci w s ei n₂ cs es n₃} : MRAt fl kp n cp (some ⟨.ptr, vp⟩) n₁ →
      MRAt fl ki n₁ ci (some ⟨.int w s, ei⟩) n₂ → Seq2 cp ki → LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃ →
      MRAt fl (.op (.vmPtrAdd p i sz sub) ty [kp, ki]) n (cp ++ ci ++ cs ++ [.instr (.ptrAddDyn ⟨n₃⟩ vp ei sub es)])
        (some ⟨.ptr, .temp ⟨n₃⟩⟩) (n₃ + 1)
  /-- The same once both operands are values and the element size is
  started (`Red.vmStride`): the size's match, then `ptrAddDyn`. -/
  | vmPtrAddSz {fl p i sz sub ty v₁ f₁ v₂ f₂ ks n vp n₁ w s ei n₂ cs es n₃} :
      MRAt fl (.val v₁ f₁) n [] (some ⟨.ptr, vp⟩) n₁ → MRAt fl (.val v₂ f₂) n₁ [] (some ⟨.int w s, ei⟩) n₂ →
      MRAt fl ks n₂ cs (some ⟨.size, es⟩) n₃ →
      MRAt fl (.op (.vmPtrAdd p i sz sub) ty [.val v₁ f₁, .val v₂ f₂, ks]) n
        (cs ++ [.instr (.ptrAddDyn ⟨n₃⟩ vp ei sub es)]) (some ⟨.ptr, .temp ⟨n₃⟩⟩) (n₃ + 1)
  /-- A difference of pointers to a variable length array, before its
  element size is started: the operands, the size's lowering, then
  `ptrDiffDyn`. -/
  | vmPtrDiff {fl a b sz ty ka kb n ca pa n₁ cb pb n₂ cs es n₃} : MRAt fl ka n ca (some ⟨.ptr, pa⟩) n₁ →
      MRAt fl kb n₁ cb (some ⟨.ptr, pb⟩) n₂ → Seq2 ca kb → LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃ →
      styOf? X.P.enums X.T ty.ty fl = some .offset →
      MRAt fl (.op (.vmPtrDiff a b sz) ty [ka, kb]) n (ca ++ cb ++ cs ++ [.instr (.ptrDiffDyn ⟨n₃⟩ pa pb es)])
        (some ⟨.offset, .temp ⟨n₃⟩⟩) (n₃ + 1)
  /-- The same once both operands are values and the element size is
  started (`Red.vmStride`). -/
  | vmPtrDiffSz {fl a b sz ty v₁ f₁ v₂ f₂ ks n pa n₁ pb n₂ cs es n₃} :
      MRAt fl (.val v₁ f₁) n [] (some ⟨.ptr, pa⟩) n₁ → MRAt fl (.val v₂ f₂) n₁ [] (some ⟨.ptr, pb⟩) n₂ →
      MRAt fl ks n₂ cs (some ⟨.size, es⟩) n₃ → styOf? X.P.enums X.T ty.ty fl = some .offset →
      MRAt fl (.op (.vmPtrDiff a b sz) ty [.val v₁ f₁, .val v₂ f₂, ks]) n
        (cs ++ [.instr (.ptrDiffDyn ⟨n₃⟩ pa pb es)]) (some ⟨.offset, .temp ⟨n₃⟩⟩) (n₃ + 1)
  -- VLA PR 2c-ii: `+=`/`-=` and `++`/`--` on a pointer to a variable
  -- length array, unfolded (`Red.vmUnfold`) and, once the operands are
  -- evaluated, with the element size appended (`Red.vmCompoundStride`,
  -- `Red.vmIncDecStride`); and the bound of a VLA type name in an
  -- expression (`vlaBoundExpr`), unfolded, then sequenced (`Red.vlaBoundL`).
  /-- `l += i`, `l -= i` on a pointer to a variable length array, before
  its element size is started: the designator, the index, the size's
  lowering, then the read, `ptrAddDyn` and the write. -/
  | vmPtrCompound {fl lv i sz sub ty kl ki n cl a n₁ ci w s ei n₂ cs es n₃ al} : lv.ty.quals.volatile = false →
      MLAt fl kl n cl a n₁ → MRAt fl ki n₁ ci (some ⟨.int w s, ei⟩) n₂ → Seq2 cl ki →
      LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      MRAt fl (.op (.vmPtrCompoundAssign lv i sz sub) ty [kl, ki]) n
        (cl ++ ci ++ cs ++ [.instr (.load (⟨n₃⟩ : Temp .ptr) a al .char),
          .instr (.ptrAddDyn ⟨n₃ + 1⟩ (.temp ⟨n₃⟩) ei sub es),
          .instr (.store a (.temp (⟨n₃ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp ⟨n₃ + 1⟩⟩) (n₃ + 2)
  /-- The same once the designator and the index are evaluated and the
  element size is started (`Red.vmCompoundStride`), with no read of the
  designator held (`C.heldRead`; the held stages, `Red.vmCompoundStrideHeld`,
  are C steps the simulation does not take): the size's match, then the
  read, `ptrAddDyn` and the write. -/
  | vmPtrCompoundSz {fl lv i sz sub ty p f₁ y f₂ ks n a n₁ w s ei n₂ cs es n₃ al} : lv.ty.quals.volatile = false →
      MLAt fl (.loc p f₁) n [] a n₁ → MRAt fl (.val y f₂) n₁ [] (some ⟨.int w s, ei⟩) n₂ →
      MRAt fl ks n₂ cs (some ⟨.size, es⟩) n₃ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      C.heldRead (.vmPtrCompoundAssign lv i sz sub) [.loc p f₁, .val y f₂, ks] = false →
      MRAt fl (.op (.vmPtrCompoundAssign lv i sz sub) ty [.loc p f₁, .val y f₂, ks]) n
        (cs ++ [.instr (.load (⟨n₃⟩ : Temp .ptr) a al .char),
          .instr (.ptrAddDyn ⟨n₃ + 1⟩ (.temp ⟨n₃⟩) ei sub es),
          .instr (.store a (.temp (⟨n₃ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp ⟨n₃ + 1⟩⟩) (n₃ + 2)
  /-- `++`/`--` on a pointer to a variable length array, before its
  element size is started: the designator, the size's lowering, then
  the read, `ptrAddDyn` by one and the write. -/
  | vmPtrIncDec {fl pre inc lv sz ty kl n cl a n₁ cs es n₂ al} : lv.ty.quals.volatile = false →
      MLAt fl kl n cl a n₁ → LowRAt X fl sz n₁ cs (some ⟨.size, es⟩) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      MRAt fl (.op (.vmPtrIncDec pre inc lv sz) ty [kl]) n
        (cl ++ cs ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) a al .char),
          .instr (.ptrAddDyn ⟨n₂ + 1⟩ (.temp ⟨n₂⟩) (constOf .b32 true 1) (!inc) es),
          .instr (.store a (.temp (⟨n₂ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₂ + 1⟩ else ⟨n₂⟩)⟩) (n₂ + 2)
  /-- The same once the designator is evaluated and the element size is
  started (`Red.vmIncDecStride`). -/
  | vmPtrIncDecSz {fl pre inc lv sz ty p fp ks n a n₁ cs es n₂ al} : lv.ty.quals.volatile = false →
      MLAt fl (.loc p fp) n [] a n₁ → MRAt fl ks n₁ cs (some ⟨.size, es⟩) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      MRAt fl (.op (.vmPtrIncDec pre inc lv sz) ty [.loc p fp, ks]) n
        (cs ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) a al .char),
          .instr (.ptrAddDyn ⟨n₂ + 1⟩ (.temp ⟨n₂⟩) (constOf .b32 true 1) (!inc) es),
          .instr (.store a (.temp (⟨n₂ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₂ + 1⟩ else ⟨n₂⟩)⟩) (n₂ + 2)
  /-- The bound of a VLA type name in an expression, its size operand
  running: the size's match, the `init` of the hidden bound object, then
  the lowering of `rest`. -/
  | vlaBound {fl x sz rest ty ks n cs w s e n₁ sl al cr r n₂} : MRAt fl ks n cs (some ⟨.int w s, e⟩) n₁ →
      X.slotOf x = some sl → C.alignOf X.T X.P.enums (.int X.T.sizeT) = some al → LowRAt X fl rest n₁ cr r n₂ →
      MRAt fl (.op (.vlaBoundExpr x sz rest) ty [ks]) n (cs ++ [.instr (.init (.slot sl) (.conv e : Expr .size) al)] ++ cr) r n₂
  /-- The same once the bound is stored (`Red.vlaBoundL`): `rest` running,
  as the second operand of a comma. -/
  | vlaBoundRight {fl x sz rest ty fp kr n n₁ cr r n₂} : n ≤ n₁ → MRAt fl kr n₁ cr r n₂ →
      MRAt fl (.seqd (.vlaBoundExpr x sz rest) ty fp kr) n cr r n₂
  -- Sequenced operators.
  | logAnd {fl a b ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} : MRAt fl ka n ca (some va) n₁ → CondRAt fl va n₁ cc cv n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      MRAt fl (.op (.logAnd a b) ty [ka]) n
        (ca ++ cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logAndReady {fl a b ty w fp n cv n₂ cb vb n₃ sb} : Ready G ρ m w cv → n ≤ n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      MRAt fl (.op (.logAnd a b) ty [.val w fp]) n
        [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOr {fl a b ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} : MRAt fl ka n ca (some va) n₁ → CondRAt fl va n₁ cc cv n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      MRAt fl (.op (.logOr a b) ty [ka]) n
        (ca ++ cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | logOrReady {fl a b ty w fp n cv n₂ cb vb n₃ sb} : Ready G ρ m w cv → n ≤ n₂ →
      LowRAt X fl b (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      MRAt fl (.op (.logOr a b) ty [.val w fp]) n
        [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  /-- The second operand of `&&` or `||` running; its truth value is the
  result. -/
  | logRight {fl nd ty fp kb n n₂ cb vb n₃ sb} : ((∃ a b, nd = .logAnd a b) ∨ ∃ a b, nd = .logOr a b) → n ≤ n₂ →
      MRAt fl kb (n₂ + 1) cb (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      MRAt fl (.seqd nd ty fp kb) n (cb ++ [sb]) (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | condVoid {fl cnd a b ty kc n cc vc n₁ ct cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void →
      MRAt fl kc n cc (some vc) n₁ → CondRAt fl vc n₁ ct cv n₂ → LowRAt X fl a n₂ ca ra n₃ → LowRAt X fl b n₃ cb rb n₄ →
      MRAt fl (.op (.cond cnd a b) ty [kc]) n (cc ++ ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)]) none n₄
  | condVoidReady {fl cnd a b ty w fp n cv n₂ ca ra n₃ cb rb n₄} : ty.ty = .void → Ready G ρ m w cv → n ≤ n₂ →
      LowRAt X fl a n₂ ca ra n₃ → LowRAt X fl b n₃ cb rb n₄ →
      MRAt fl (.op (.cond cnd a b) ty [.val w fp]) n [.ite cv.2.2 (seqList ca) (seqList cb)] none n₄
  /-- The chosen operand of a `void` `?:` running (from `n₂`, within the
  node's temporaries); it has no lowered result (`Typed` gives a `void`
  `?:` `void` operands, which have none: `condVoid_branch`,
  `SimVoid.lean`, for the step into this state). -/
  | condVoidRight {fl cnd a b ty fp kb n n₂ cb n₃ n₄} : ty.ty = .void → n ≤ n₂ → n₃ ≤ n₄ →
      MRAt fl kb n₂ cb none n₃ →
      MRAt fl (.seqd (.cond cnd a b) ty fp kb) n cb none n₄
  | condVal {fl cnd a b ty kc n cc vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void →
      MRAt fl kc n cc (some vc) n₁ → CondRAt fl vc n₁ ct cv n₂ → styOf? X.P.enums X.T ty.ty fl = some t →
      LowRAt X fl a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowRAt X fl b n₃ cb (some ⟨t, eb⟩) n₄ →
      MRAt fl (.op (.cond cnd a b) ty [kc]) n
        (cc ++ ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | condValReady {fl cnd a b ty w fp n cv n₂ t ca ea n₃ cb eb n₄} : ty.ty ≠ .void → Ready G ρ m w cv → n ≤ n₂ →
      styOf? X.P.enums X.T ty.ty fl = some t → LowRAt X fl a (n₂ + 1) ca (some ⟨t, ea⟩) n₃ → LowRAt X fl b n₃ cb (some ⟨t, eb⟩) n₄ →
      MRAt fl (.op (.cond cnd a b) ty [.val w fp]) n
        [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))]
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  /-- The chosen operand of a `?:` with a value running; the lowered code
  copies its result into the node's temporary `n₂`. -/
  | condValRight {fl cnd a b ty fp kb n n₂ t n₅ cb eb n₃ n₄} : ty.ty ≠ .void → n ≤ n₂ → n₂ < n₅ → n₃ ≤ n₄ →
      MRAt fl kb n₅ cb (some ⟨t, eb⟩) n₃ →
      MRAt fl (.seqd (.cond cnd a b) ty fp kb) n (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]) (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | comma {fl a b ty ka n ca ra n₁ cb rb n₂} : MRAt fl ka n ca ra n₁ → LowRAt X fl b n₁ cb rb n₂ →
      MRAt fl (.op (.comma a b) ty [ka]) n (ca ++ cb) rb n₂
  | commaRight {fl a b ty fp kb n n₁ cb rb n₂} : n ≤ n₁ → MRAt fl kb n₁ cb rb n₂ →
      MRAt fl (.seqd (.comma a b) ty fp kb) n cb rb n₂
  | addrOf {fl e ty k n code a n₁} : MLAt fl k n code a n₁ → MRAt fl (.op (.addrOf e) ty [k]) n code (some ⟨.ptr, a⟩) n₁
  -- Stores.
  | assign {fl lv rv ty kl kr n cl a n₁ t cr v n₂ al} : MLAt fl kl n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some t →
      MRAt fl kr n₁ cr (some ⟨t, v⟩) n₂ → Seq2 cl kr → C.alignOf X.T X.P.enums lv.ty.ty = some al → lv.ty.quals.volatile = false →
      MRAt fl (.op (.assign lv rv) ty [kl, kr]) n (cl ++ cr ++ [.instr (.store a v al)]) (some ⟨t, v⟩) n₂
  /-- A read through a volatile lvalue (`LowRAt.vload`), its designator
  unfolded: the designator's code, then the `vload` (`C.VolStep.load`). -/
  | vload {fl e ty k n code a n₁ t al cf fe rp} : MLAt fl k n code a n₁ → styOf? X.P.enums X.T ty.ty fl = some t →
      C.alignOf X.T X.P.enums e.ty.ty = some al → e.ty.quals.volatile = true → volOk t (readKind X.T X.P.enums e.ty) = true →
      MRAt fl (.op (.conv .lvalue e cf fe rp) ty [k]) n (code ++ [.instr (.vload (⟨n₁⟩ : Temp t) a al (readKind X.T X.P.enums e.ty))])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A simple assignment to a volatile lvalue (`LowRAt.vassign`), unfolded:
  the operands' code, left to right, then the `vstore` (`C.VolStep.store`). -/
  | vassign {fl lv rv ty kl kr n cl a n₁ t cr v n₂ al} : MLAt fl kl n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some t →
      MRAt fl kr n₁ cr (some ⟨t, v⟩) n₂ → Seq2 cl kr → C.alignOf X.T X.P.enums lv.ty.ty = some al → lv.ty.quals.volatile = true →
      volOk t (readKind X.T X.P.enums lv.ty) = true →
      MRAt fl (.op (.assign lv rv) ty [kl, kr]) n (cl ++ cr ++ [.instr (.vstore a v al)]) (some ⟨t, v⟩) n₂
  /-- A structure assignment `lv = e` (`LowRAt.assignAgg`), its right
  operand not yet unfolded: the left designator, then the right one's
  code, then the `copy`. -/
  | assignAgg {fl lv e cf fe rp rty c' l' ty kl n cl a n₁ ce b n₂ k sz} : lv.ty.ty = .composite k →
      MLAt fl kl n cl a n₁ → LowLAt X fl e n₁ ce b n₂ → AggCopy X k sz →
      MRAt fl (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')])
        n (cl ++ ce ++ [.instr (.copy a b sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))]) none n₂
  /-- A structure assignment whose left designator's lowered code is
  exhausted (its C expression may still be unevaluated, as a named
  global's `.src x`, which C catches up on) and whose right operand's
  lvalue conversion is unfolded (`Red.unfold`). -/
  | assignAggOp {fl lv e cf fe rp rty c' l' ty kl ke n a n₁ ce b n₂ k sz} : lv.ty.ty = .composite k →
      MLAt fl kl n [] a n₁ → MLAt fl ke n₁ ce b n₂ → AggCopy X k sz →
      MRAt fl (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]])
        n (ce ++ [.instr (.copy a b sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))]) none n₂
  | compound {fl op ak lv rv ct tc fc ty kl kr n cl a n₁ cr vr n₂ wl sl wc sc al er fe} :
      MLAt fl kl n cl a n₁ → MRAt fl kr n₁ cr (some vr) n₂ → Seq2 cl kr → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR ak (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      MRAt fl (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
        (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)])
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | ptrCompound {fl lv i sz sub ty kl ki n cl a n₁ ci vi n₂ al cx x n₃} :
      MLAt fl kl n cl a n₁ → MRAt fl ki n₁ ci (some vi) n₂ → Seq2 cl ki → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ → ValOkAt X.P.enums true i.ty (some vi) →
      MRAt fl (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) n
        (cl ++ ci ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) a al .char)] ++ cx ++ [.instr (.store a x al)])
        (some ⟨.ptr, x⟩) n₃
  | incDec {fl pre inc lv ak ct ty kl n cl a n₁ wl sl wc sc al fe} :
      MLAt fl kl n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) → styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) →
      C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR ak (.int wc sc) →
      MRAt fl (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store a (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)])
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrIncDec {fl pre inc lv sz ty kl n cl a n₁ al} :
      MLAt fl kl n cl a n₁ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      MRAt fl (.op (.ptrIncDec pre inc lv sz) ty [kl]) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp .ptr) a al .char),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)])
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  /-- An overflow-checking builtin: its operands, left to right, then its
  `set`s and the store. -/
  | overflow {fl o a b p ty ks n ca wa sa ea wb sb eb ep n₁ k pq wk sk al es nm fe} :
      C.ovfTarget [a, b, p] = some (k, pq) →
      MArgsAt fl ks n ca [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁ →
      styOf? X.P.enums X.T pq.ty fl = some (.int wk sk) → C.alignOf X.T X.P.enums pq.ty = some al →
      Overflow.sets o ea eb wk sk n₁ = some es →
      MRAt fl (.op (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) ty ks) n (ca ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
        (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)
  /-- An overflow-checking builtin on values, its first `i` `set`s run
  (`OvfTail`); C steps at the store. -/
  | ovfTail {fl o args ty x y q f₁ f₂ f₃ n n₀ wa sa wb sb ep k pq wk sk al es i nm fe}
      {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} :
      C.ovfTarget args.toList = some (k, pq) → styOf? X.P.enums X.T pq.ty fl = some (.int wk sk) →
      C.alignOf X.T X.P.enums pq.ty = some al → OvfTail G ρ o x y q n n₀ ea eb ep wk sk es i →
      MRAt fl (.op (.builtin (.overflow o) args nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃]) n
        (Overflow.setsFrom (n₀ + i) (es.drop i) ++
          [.instr (.store ep (.temp (⟨n₀ + Overflow.rkOff o⟩ : Temp (.int wk sk))) al)])
        (some ⟨.int .b8 false, .temp ⟨n₀ + es.length - 1⟩⟩) (n₀ + es.length)
  /-- `__builtin_memcpy(d, s, n)` of a constant size `v`: its operands, left
  to right, then the `copy`. -/
  | memcpy {fl d s k ty ks n ca pd ps v n₁ nm fe} : Frontend.Slice.memcpyLen? X.P.enums k = some v →
      MArgsAt fl ks n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁ →
      MRAt fl (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) n (ca ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])])
        (some ⟨.ptr, pd⟩) n₁
  -- The floats slice (`fl = true`; `LowRAt`'s floating constructors,
  -- docs/design/FLOATS.md, *Status (floats PR 3b-2c)*).
  | fltConv {ck e ty k n code v n₁ t st cf fe rp} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MRAt true k n code (some v) n₁ → styOf? X.P.enums X.T ty.ty true = some t → ty.ty ≠ .int .bool →
      FltConvR v t n₁ st → ValOkAt X.P.enums true e.ty (some v) ∧ FltOk X.P.enums e.ty (some v) →
      MRAt true (.op (.conv ck e cf fe rp) ty [k]) n (code ++ [st]) (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | fneg {ak e ty k n code f x n₁} : MRAt true k n code (some ⟨.flt f, x⟩) n₁ → C.arithFltOf X.T ak = some f →
      MRAt true (.op (.unary .neg ak e) ty [k]) n
        (code ++ [.instr (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x))]) (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | farith {op ak a b ty ka kb n ca f ea n₁ cb eb n₂ o fe} : MRAt true ka n ca (some ⟨.flt f, ea⟩) n₁ →
      MRAt true kb n₁ cb (some ⟨.flt f, eb⟩) n₂ → Seq2 ca kb → C.arithFltOf X.T ak = some f →
      fbinOf op = some o →
      MRAt true (.op (.arith op ak a b fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.farith ⟨n₂⟩ o ea eb)])
        (some ⟨.flt f, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | fcmp {op ck a b ty ka kb n ca f ea n₁ cb eb n₂ fe} : ck ≠ .pointer →
      MRAt true ka n ca (some ⟨.flt f, ea⟩) n₁ → MRAt true kb n₁ cb (some ⟨.flt f, eb⟩) n₂ → Seq2 ca kb →
      C.cmpFltOf X.T ck = some f →
      MRAt true (.op (.cmp op ck a b fe) ty [ka, kb]) n
        (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.fcmp (cmpOf op) ea eb))]) (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | fcompound {op ak lv rv ct tc fc ty kl kr n cl a n₁ cr f er n₂ tl al o y z fe} :
      MLAt true kl n cl a n₁ → MRAt true kr n₁ cr (some ⟨.flt f, er⟩) n₂ → Seq2 cl kr →
      styOf? X.P.enums X.T lv.ty.ty true = some tl → styOf? X.P.enums X.T ct.ty true = some (.flt f) → lv.ty.ty ≠ .int .bool →
      C.alignOf X.T X.P.enums lv.ty.ty = some al → C.arithFltOf X.T ak = some f → fbinOf op = some o →
      FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) y → FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) z →
      MRAt true (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
        (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp tl) a al (readKind X.T X.P.enums lv.ty)), y,
          .instr (.farith ⟨n₂ + 2⟩ o (.temp (⟨n₂ + 1⟩ : Temp (.flt f))) er), z,
          .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp tl)) al)])
        (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | fincDec {pre inc lv ak ct ty kl n cl a n₁ f al fe} :
      MLAt true kl n cl a n₁ → styOf? X.P.enums X.T lv.ty.ty true = some (.flt f) →
      styOf? X.P.enums X.T ct.ty true = some (.flt f) → C.alignOf X.T X.P.enums lv.ty.ty = some al → C.arithFltOf X.T ak = some f →
      MRAt true (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
        (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.flt f)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.farith ⟨n₁ + 1⟩ (if inc then .add else .sub) (.temp ⟨n₁⟩) (fltOneE f)),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp (.flt f))) al)])
        (some (if pre then ⟨.flt f, .temp ⟨n₁ + 1⟩⟩ else ⟨.flt f, .temp ⟨n₁⟩⟩)) (n₁ + 2)
  -- Calls: the callee, then the arguments, left to right.
  | callVoid {fl fn args fty gen ty kf ks n cc callee n₁ ca vs n₂ sig} :
      MCalleeAt fl kf n cc callee n₁ → MArgsAt fl ks n₁ ca vs n₂ → (cc = [] ∨ ∀ k ∈ ks, IsSrc k) →
      sigOf? X.P.enums X.T (Frontend.Slice.callType fty args) fl = some sig → sig.ret = none → ArgsTy X.P.enums fl args.toList vs →
      CalleeOf X fn callee →
      MRAt fl (.op (.call fn args fty gen) ty (kf :: ks)) n (cc ++ ca ++ [.instr (.call none callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs)]) none n₂
  | callVal {fl fn args fty gen ty kf ks n cc callee n₁ ca vs n₂ sig t} :
      MCalleeAt fl kf n cc callee n₁ → MArgsAt fl ks n₁ ca vs n₂ → (cc = [] ∨ ∀ k ∈ ks, IsSrc k) →
      sigOf? X.P.enums X.T (Frontend.Slice.callType fty args) fl = some sig → sig.ret = some t → ArgsTy X.P.enums fl args.toList vs →
      CalleeOf X fn callee →
      MRAt fl (.op (.call fn args fty gen) ty (kf :: ks)) n
        (cc ++ ca ++ [.instr (.call (some ⟨t, ⟨n₂⟩⟩) callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs)]) (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)
  -- The atomic operations (docs/design/ATOMICS.md, A5-4b), unfolded: the
  -- object's designator, then the value operand, left to right, then the
  -- access (`LowRAt.aload` .. `LowRAt.asfence`).
  /-- An atomic load (`LowRAt.aload`), unfolded. -/
  | aload {fl obj o ty k n code a n₁ t al lk} : MLAt fl k n code a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → o.isLoadOrder = true →
      MRAt fl (.op (.atomicLoad obj o false) ty [k]) n (code ++ [.instr (.aload (⟨n₁⟩ : Temp t) a al o lk)])
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- An atomic store (`LowRAt.astore`), unfolded. -/
  | astore {fl obj val o ty kl kr n cl a n₁ t al lk cr v n₂} : MLAt fl kl n cl a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → o.isStoreOrder = true →
      MRAt fl kr n₁ cr (some ⟨t, v⟩) n₂ → Seq2 cl kr →
      MRAt fl (.op (.atomicStore obj val o false) ty [kl, kr]) n (cl ++ cr ++ [.instr (.astore a v al o)])
        (storeRes ty ⟨t, v⟩) n₂
  /-- An atomic exchange (`LowRAt.axchg`), unfolded. -/
  | axchg {fl obj val o ty kl kr n cl a n₁ t al lk cr v n₂} : MLAt fl kl n cl a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → MRAt fl kr n₁ cr (some ⟨t, v⟩) n₂ → Seq2 cl kr →
      MRAt fl (.op (.atomicExchange obj val o false) ty [kl, kr]) n
        (cl ++ cr ++ [.instr (.armw .xchg (⟨n₂⟩ : Temp t) a v al o lk)]) (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A fetch-then-operate read-modify-write (`LowRAt.armwOld`), unfolded. -/
  | armwOld {fl op k ct tc fc obj val o ty kl kr n cl a n₁ cr wv sv ev n₂ w s al lk rop wc sc} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      MLAt fl kl n cl a n₁ → MRAt fl kr n₁ cr (some ⟨.int wv sv, ev⟩) n₂ → Seq2 cl kr →
      MRAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty [kl, kr]) n
        (cl ++ cr ++ [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
          .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) a (.temp ⟨n₂⟩) al o lk)])
        (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2)
  /-- An operate-then-fetch read-modify-write (`LowRAt.armwNew`), unfolded. -/
  | armwNew {fl op k ct tc fc obj val o ty kl kr n cl a n₁ cr wv sv ev n₂ w s al lk rop wc sc er} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      MLAt fl kl n cl a n₁ → MRAt fl kr n₁ cr (some ⟨.int wv sv, ev⟩) n₂ → Seq2 cl kr →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩ →
      MRAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty [kl, kr]) n
        (cl ++ cr ++ [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
          .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) a (.temp ⟨n₂⟩) al o lk),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc)))))])
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- `atomic_thread_fence` (`LowRAt.afence`), unfolded: no operand. -/
  | afence {fl o ty n} : MRAt fl (.op (.atomicFence o) ty []) n [.instr (.afence o)] none n
  /-- `atomic_signal_fence` (`LowRAt.asfence`), unfolded: no operand. -/
  | asfence {fl o ty n} : MRAt fl (.op (.atomicSignalFence o) ty []) n [.instr (.asfence o)] none n
  /-- A fetch-then-operate read-modify-write on values, its operand
  converted to the object's type (in `n₂`): the `armw` still to run. -/
  | armwOldArm {fl op k ct tc fc obj val o ty q f₁ yb f₂ n pa n₂ w s al lk rop wc sc} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      pa.eval G ρ = some (.ptr q) → ReadsBelow n₂ pa → n ≤ n₂ →
      (Expr.temp (⟨n₂⟩ : Temp (.int w s))).eval G ρ = some (.int (convTo w s yb)) →
      MRAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty [.loc q f₁, .val (.int yb) f₂]) n
        [.instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) pa (.temp ⟨n₂⟩) al o lk)]
        (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2)
  /-- An operate-then-fetch read-modify-write on values, its operand
  converted (in `n₂`): the `armw` and the new value's `set`s still to
  run. -/
  | armwNewArm {fl op k ct tc fc obj val o ty q f₁ yb f₂ n pa n₂ w s al lk rop wc sc wv sv ev er} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      pa.eval G ρ = some (.ptr q) → ReadsBelow n₂ pa → n ≤ n₂ →
      (Expr.temp (⟨n₂⟩ : Temp (.int w s))).eval G ρ = some (.int (convTo w s yb)) →
      (ev : Expr (.int wv sv)).eval G ρ = some (.int yb) → ReadsBelow n₂ ev →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩ →
      MRAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty [.loc q f₁, .val (.int yb) f₂]) n
        [.instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) pa (.temp ⟨n₂⟩) al o lk),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc)))))]
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- A value whose lowered `set`s (`SetsTo`) are still to run: an
  operate-then-fetch read-modify-write after its `armw`. -/
  | valSets {fl v fp n code t x n'} : SetsTo G ρ code t x v → TyOK t v → WritesIn n n' code → x < n' → n ≤ n' →
      MRAt fl (.val v fp) n code (some ⟨t, .temp ⟨x⟩⟩) n'
  /-- A value whose lowered `bfload` (into temporary `x`) is still to run:
  every step of the `bfload` in the current memory leaves the memory as
  it is and the value in the result temporary `y`, and it has one. It is
  the read-back of a bit-field store, compound assignment or `++`/`--`
  after its `bfstore`, C having taken the redex (`head_bfassign`,
  `MidHAt.step`; `bfreadback_det`, `bfreadback_sim`): `y` is `x` but for
  a postfix `++`/`--`, whose value is the `bfload`'s temporary before the
  stages (BF-4b-iii-c-2). Its code is never empty, so `MRAt.done` (any
  memory) never applies to it. -/
  | valBfRead {fl v fp n x y n' a bf sz w s} :
      (∀ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz) m ρ' m' →
        m' = m ∧ (Expr.temp (⟨y⟩ : Temp (.int w s))).eval G ρ' = some v) →
      (∃ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz) m ρ' m') →
      TyOK (.int w s) v → n ≤ x → x < n' → y < n' →
      MRAt fl (.val v fp) n [.instr (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz)] (some ⟨.int w s, .temp ⟨y⟩⟩) n'
  -- The bit-field accesses (docs/design/BITFIELDS.md, BF-4b-ii), the
  -- bit-field designator unfolded (`.op (.bitField x c i) bty [k]`, its
  -- structure designator `k`): the designator's code, then the value
  -- operand's, then the access (`LowRAt.bfload` .. `LowRAt.bfincDec`),
  -- which C's `Red.bfLoad`, `bfAssign` (or `bfAssignIndet`), `bfCompound`, `bfIncDec` take in
  -- one step.
  /-- The lvalue conversion of a bit-field (`LowRAt.bfload`), unfolded. -/
  | bfload {fl cf fe rp ty x c' i bty c₀ l₀ k n code a n₁ bf sz w s} : MLAt fl k n code a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      MRAt fl (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) n
        (code ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) a bf sz)]) (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A store to a bit-field (`LowRAt.bfassign`), unfolded. -/
  | bfassign {fl rv ty x c' i bty c₀ l₀ kl kr n cl a n₁ cr n₂ bf sz w s} {v : Expr (.int w s)} : MLAt fl kl n cl a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      MRAt fl kr n₁ cr (some ⟨.int w s, v⟩) n₂ → Seq2 cl kr →
      MRAt fl (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) n
        (cl ++ cr ++ [.instr (.bfstore a v bf sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) a bf sz)])
        (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A compound assignment to a bit-field (`LowRAt.bfcompound`), unfolded. -/
  | bfcompound {fl op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n cl a n₁ cr vr n₂ bf sz w s wc sc er} :
      MLAt fl kl n cl a n₁ → bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      MRAt fl kr n₁ cr (some vr) n₂ → Seq2 cl kr → styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → KindR k (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      MRAt fl (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]) n
        (cl ++ cr ++ [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) a bf sz),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bf sz false),
          .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) a bf sz)])
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- `++`/`--` of a bit-field (`LowRAt.bfincDec`), unfolded. -/
  | bfincDec {fl pre inc k ct fe ty x c' i bty c₀ l₀ kl n cl a n₁ bf sz w s wc sc} :
      MLAt fl kl n cl a n₁ → bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → KindR k (.int wc sc) →
      MRAt fl (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) n
        (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) a bf sz),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bf sz false),
          .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz)])
        (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5)

/-- A runtime designator, against the lowered code still to run for its
address `a`. -/
inductive MLAt : Bool → C.RExpr → Nat → List St → Expr .ptr → Nat → Prop
  | src {fl e n code a n'} : LowLAt X fl e n code a n' → MLAt fl (.src e) n code a n'
  | loc {fl p fp n a n'} : a.eval G ρ = some (.ptr p) → ReadsBelow n' a → n ≤ n' → MLAt fl (.loc p fp) n [] a n'
  | deref {fl e ty k n code p n₁ sb} : MRAt fl k n code (some ⟨.ptr, p⟩) n₁ → MLAt fl (.op (.deref e sb) ty [k]) n code p n₁
  /-- A member: its object's designator, then the `ptrAdd` of its offset
  (which runs with C's `Red.member`). -/
  | member {fl e c i ty k n code p n₁ mb} : MLAt fl k n code p n₁ → C.memberOf X.P.composites c i = some mb →
      MLAt fl (.op (.member e c i) ty [k]) n (code ++ [.instr (.ptrAdd ⟨n₁⟩ p (constOf .b64 true mb.offset) 1
        (memberWhole X.P.composites c))])
        (.temp ⟨n₁⟩) (n₁ + 1)

/-- The callee of a call. -/
inductive MCalleeAt : Bool → C.RExpr → Nat → List St → Callee → Nat → Prop
  | src {fl e n code c n'} : CalleeRAt X fl e n code c n' → MCalleeAt fl (.src e) n code c n'
  | val {fl v fp n c n'} : Cfg.calleeVal instrSem G ρ c = some v → (∀ p, c = .indirect p → ReadsBelow n' p) → n ≤ n' →
      MCalleeAt fl (.val v fp) n [] c n'
  | indirect {fl k n code p n₁} : MRAt fl k n code (some ⟨.ptr, p⟩) n₁ → MCalleeAt fl k n code (.indirect p) n₁

/-- The arguments of a call, left to right. -/
inductive MArgsAt : Bool → List C.RExpr → Nat → List St → List AExpr → Nat → Prop
  | nil {fl n} : MArgsAt fl [] n [] [] n
  | cons {fl k ks n c v n₁ cs vs n₂} : MRAt fl k n c (some v) n₁ → MArgsAt fl ks n₁ cs vs n₂ → (c = [] ∨ ∀ k' ∈ ks, IsSrc k') →
      MArgsAt fl (k :: ks) n (c ++ cs) (v :: vs) n₂
end

/-- `MRAt` without the flag: the match of the lowering `lower` runs. -/
abbrev MR := MRAt X G ρ m false
/-- `MLAt` without the flag. -/
abbrev ML := MLAt X G ρ m false
/-- `MCalleeAt` without the flag. -/
abbrev MCallee := MCalleeAt X G ρ m false
/-- `MArgsAt` without the flag. -/
abbrev MArgs := MArgsAt X G ρ m false

end

end VerifiedCC.Proof.Lower

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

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
theorem MRAt.done {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} :
    ∀ {e n code r n'}, MRAt X G ρ m fl e n code r n' → code = [] → AgreeBelow n' ρ ρ' → MRAt X G ρ' m' fl e n code r n'
  | _, _, _, _, _, .src h, _, _ => .src h
  | _, _, _, _, _, .val hv hr hn, _, ha => .val (hv.agree ha hr) hr hn
  | _, _, _, _, _, .arrayDecay h, hc, ha => .arrayDecay (MLAt.done h hc ha)
  | _, _, _, _, _, .funDecay h, hc, ha => .funDecay (MLAt.done h hc ha)
  | _, _, _, _, _, .toVoid h, hc, ha => .toVoid (MRAt.done h hc ha)
  | _, _, _, _, _, .nullPtr h hp, hc, ha => .nullPtr (MRAt.done h hc ha) hp
  | _, _, _, _, _, .nullKeep h, hc, ha => .nullKeep (MRAt.done h hc ha)
  | _, _, _, _, _, .ptrPtr h, hc, ha => .ptrPtr (MRAt.done h hc ha)
  | _, _, _, _, _, .convPtr hk h ht, hc, ha => .convPtr hk (MRAt.done h hc ha) ht
  | _, _, _, _, _, .addrOf h, hc, ha => .addrOf (MLAt.done h hc ha)
  | _, _, _, _, _, .comma ha' hb, hc, ha => by
    obtain ⟨h₁, h₂⟩ := nil_of_append_nil hc
    subst h₁ h₂
    have := lowR_temps hb
    exact .comma (MRAt.done ha' rfl (ha.mono this.1)) hb
  | _, _, _, _, _, .commaRight hn h, hc, ha => .commaRight hn (MRAt.done h hc ha)
  | _, _, _, _, _, .vlaSizeof h, hc, ha => .vlaSizeof (MRAt.done h hc ha)
  | _, _, _, _, _, .vmPtrAdd .., hc, _ | _, _, _, _, _, .vmPtrAddSz .., hc, _
  | _, _, _, _, _, .vmPtrDiff .., hc, _ | _, _, _, _, _, .vmPtrDiffSz .., hc, _ => by simp at hc
  | _, _, _, _, _, .vmPtrCompound .., hc, _ | _, _, _, _, _, .vmPtrCompoundSz .., hc, _
  | _, _, _, _, _, .vmPtrIncDec .., hc, _ | _, _, _, _, _, .vmPtrIncDecSz .., hc, _
  | _, _, _, _, _, .vlaBound .., hc, _ => by simp at hc
  | _, _, _, _, _, .vlaBoundRight hn h, hc, ha => .vlaBoundRight hn (MRAt.done h hc ha)
  | _, _, _, _, _, .condVoidRight hv h₁ h₂ h, hc, ha => .condVoidRight hv h₁ h₂ (MRAt.done h hc (ha.mono h₂))
  | _, _, _, _, _, .valSet .., hc, _ => by cases hc
  | _, _, _, _, _, .load .., hc, _ | _, _, _, _, _, .ptrToInt .., hc, _ | _, _, _, _, _, .intToPtr .., hc, _
  | _, _, _, _, _, .convInt .., hc, _ | _, _, _, _, _, .unary .., hc, _ | _, _, _, _, _, .logNot .., hc, _
  | _, _, _, _, _, .toBool .., hc, _ | _, _, _, _, _, .builtin .., hc, _
  | _, _, _, _, _, .arith .., hc, _ | _, _, _, _, _, .cmpPtr .., hc, _ | _, _, _, _, _, .cmpInt .., hc, _
  | _, _, _, _, _, .ptrDiff .., hc, _ | _, _, _, _, _, .logAnd .., hc, _ | _, _, _, _, _, .logOr .., hc, _
  | _, _, _, _, _, .condVoid .., hc, _ | _, _, _, _, _, .condVal .., hc, _ | _, _, _, _, _, .assign .., hc, _
  | _, _, _, _, _, .compound .., hc, _ | _, _, _, _, _, .ptrCompound .., hc, _ | _, _, _, _, _, .incDec .., hc, _
  | _, _, _, _, _, .ptrIncDec .., hc, _ | _, _, _, _, _, .callVoid .., hc, _ | _, _, _, _, _, .callVal .., hc, _
  | _, _, _, _, _, .ovfTail .., hc, _ | _, _, _, _, _, .memcpy .., hc, _
  | _, _, _, _, _, .vaStart .., hc, _ | _, _, _, _, _, .vaEnd .., hc, _ | _, _, _, _, _, .vaArg .., hc, _
  | _, _, _, _, _, .vaCopy .., hc, _
  | _, _, _, _, _, .assignAgg .., hc, _ | _, _, _, _, _, .assignAggOp .., hc, _
  | _, _, _, _, _, .vload .., hc, _ | _, _, _, _, _, .vassign .., hc, _
  | _, _, _, _, _, .fltConv .., hc, _ | _, _, _, _, _, .fneg .., hc, _ | _, _, _, _, _, .farith .., hc, _
  | _, _, _, _, _, .fcmp .., hc, _ | _, _, _, _, _, .fcompound .., hc, _ | _, _, _, _, _, .fincDec .., hc, _ => by
    simp at hc
  | _, _, _, _, _, .overflow .., hc, _ => by simp [Overflow.code] at hc
  | _, _, _, _, _, .aload .., hc, _ | _, _, _, _, _, .astore .., hc, _ | _, _, _, _, _, .axchg .., hc, _
  | _, _, _, _, _, .armwOld .., hc, _ | _, _, _, _, _, .armwNew .., hc, _ | _, _, _, _, _, .afence, hc, _
  | _, _, _, _, _, .asfence, hc, _ | _, _, _, _, _, .armwOldArm .., hc, _ | _, _, _, _, _, .armwNewArm .., hc, _ => by
    simp at hc
  | _, _, _, _, _, .bfload .., hc, _ | _, _, _, _, _, .bfassign .., hc, _ | _, _, _, _, _, .bfcompound .., hc, _
  | _, _, _, _, _, .bfincDec .., hc, _ => by simp at hc
  | _, _, _, _, _, .valSets hs .., hc, _ => by subst hc; cases hs
  | _, _, _, _, _, .valBfRead .., hc, _ => by cases hc
  | _, _, _, _, _, .logNotReady .., hc, _ | _, _, _, _, _, .logAndReady .., hc, _
  | _, _, _, _, _, .toBoolReady .., hc, _
  | _, _, _, _, _, .logOrReady .., hc, _ | _, _, _, _, _, .condVoidReady .., hc, _
  | _, _, _, _, _, .condValReady .., hc, _ => by cases hc
  | _, _, _, _, _, .logRight .., hc, _ | _, _, _, _, _, .condValRight .., hc, _ => by simp at hc
  | _, _, _, _, _, .ptrAddTail _ _ _ ht _ _ _, hc, _ => by subst hc; cases ht
  | _, _, _, _, _, .ptrAdd _ _ _ hx _, hc, _ => by
    obtain ⟨-, h⟩ := nil_of_append_nil hc
    cases hx <;> cases h

theorem MLAt.done {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} :
    ∀ {e n code a n'}, MLAt X G ρ m fl e n code a n' → code = [] → AgreeBelow n' ρ ρ' → MLAt X G ρ' m' fl e n code a n'
  | _, _, _, _, _, .src h, _, _ => .src h
  | _, _, _, _, _, .loc hv hr hn, _, ha => .loc (by rw [← eval_agree ha _ hr]; exact hv) hr hn
  | _, _, _, _, _, .deref h, hc, ha => .deref (MRAt.done h hc ha)
  | _, _, _, _, _, .member .., hc, _ => by simp at hc
end


/-! ### Temporaries of a match -/

-- The match on `MRAt` takes more than the default heartbeats.
set_option maxHeartbeats 400000 in
mutual
/-- The code still to run for an operand sets only its own temporaries,
and its result reads only temporaries below its end. -/
theorem MRAt.bounds {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {e n code r n'}, MRAt X G ρ m fl e n code r n' → n ≤ n' ∧ WritesIn n n' code ∧ RB n' r
  | _, _, _, _, _, .src h => lowR_temps h
  | _, _, _, _, _, .val _ hr hn => ⟨hn, .nil, hr⟩
  | _, _, _, _, _, .trap => ⟨Nat.le_refl _, fun c hc i hi => by simp_all [stWrites], .none⟩
  | _, _, _, _, _, .valSet _ _ h₁ h₂ => ⟨by omega, .set h₁ h₂, .some (.temp h₂)⟩
  | _, _, _, _, _, .load h _ _ _ _ | _, _, _, _, _, .vload h _ _ _ _ => by
    obtain ⟨h₁, h₂, h₃⟩ := MLAt.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .arrayDecay h | _, _, _, _, _, .funDecay h | _, _, _, _, _, .addrOf h => by
    obtain ⟨h₁, h₂, h₃⟩ := MLAt.bounds h
    exact ⟨h₁, h₂, .some h₃⟩
  | _, _, _, _, _, .toVoid h => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds h
    exact ⟨h₁, h₂, .none⟩
  | _, _, _, _, _, .nullPtr h _ => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds h
    exact ⟨h₁, h₂, .some (fun p hp => by simp [Expr.temps] at hp)⟩
  | _, _, _, _, _, .ptrPtr h | _, _, _, _, _, .convPtr _ h _ | _, _, _, _, _, .nullKeep h => MRAt.bounds h
  | _, _, _, _, _, .ptrToInt h _ | _, _, _, _, _, .intToPtr h | _, _, _, _, _, .convInt _ h _
  | _, _, _, _, _, .unary h _ | _, _, _, _, _, .builtin h _ | _, _, _, _, _, .fneg h _
  | _, _, _, _, _, .vaArg _ _ h => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .logNot h hc | _, _, _, _, _, .toBool h hc => by
    obtain ⟨h₁, h₂, h₃⟩ := MRAt.bounds h
    obtain ⟨h₄, h₅, -⟩ := condR_temps hc (h₃ _ rfl)
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.set (by omega) (by omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .logNotReady _ hn | _, _, _, _, _, .toBoolReady _ hn =>
    ⟨by omega, .set hn (by omega), .some (.temp (by omega))⟩
  | _, _, _, _, _, .arith ha hb _ _ _ | _, _, _, _, _, .cmpPtr ha hb _ | _, _, _, _, _, .cmpInt _ ha hb _
  | _, _, _, _, _, .ptrDiff ha hb _ _ | _, _, _, _, _, .farith ha hb _ _ _ | _, _, _, _, _, .fcmp _ ha hb _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds ha
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .ptrAdd ha hb _ hx _ => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds ha
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hb
    obtain ⟨h₆, h₇, h₈⟩ := ptrAddR_temps hx
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (h₇.mono (by omega) (by omega)), .some h₈⟩
  | _, _, _, _, _, .ptrAddTail _ h₀ _ _ hn hw hx => ⟨by omega, hw.mono h₀ (Nat.le_refl _), .some hx⟩
  | _, _, _, _, _, .vlaSizeof h => MRAt.bounds h
  | _, _, _, _, _, .vmPtrAdd ha hb _ hs | _, _, _, _, _, .vmPtrDiff ha hb _ hs _ => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds ha
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hb
    obtain ⟨h₆, h₇, -⟩ := lowR_temps hs
    exact ⟨by omega, (((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (h₇.mono (by omega) (by omega))).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .vmPtrAddSz ha hb hs | _, _, _, _, _, .vmPtrDiffSz ha hb hs _ => by
    obtain ⟨h₁, -, -⟩ := MRAt.bounds ha
    obtain ⟨h₄, -, -⟩ := MRAt.bounds hb
    obtain ⟨h₆, h₇, -⟩ := MRAt.bounds hs
    exact ⟨by omega, (h₇.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)),
      .some (.temp (by omega))⟩
  | _, _, _, _, _, .vmPtrCompound _ hl hr _ hs _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    obtain ⟨h₆, h₇, -⟩ := lowR_temps hs
    exact ⟨by omega, (((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (h₇.mono (by omega) (by omega))).append (fun c hc i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega), .some (.temp (by omega))⟩
  | _, _, _, _, _, .vmPtrCompoundSz _ hl hr hs _ _ => by
    obtain ⟨h₁, -, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, -, -⟩ := MRAt.bounds hr
    obtain ⟨h₆, h₇, -⟩ := MRAt.bounds hs
    exact ⟨by omega, (h₇.mono (by omega) (by omega)).append (fun c hc i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega), .some (.temp (by omega))⟩
  | _, _, _, _, _, .vmPtrIncDec (pre := pre) _ hl hs _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₆, h₇, -⟩ := lowR_temps hs
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₇.mono (by omega) (by omega))).append (fun c hc i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega), ?_⟩
    cases pre <;> exact .some (.temp (by omega))
  | _, _, _, _, _, .vmPtrIncDecSz (pre := pre) _ hl hs _ => by
    obtain ⟨h₁, -, -⟩ := MLAt.bounds hl
    obtain ⟨h₆, h₇, -⟩ := MRAt.bounds hs
    refine ⟨by omega, (h₇.mono (by omega) (by omega)).append (fun c hc i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega), ?_⟩
    cases pre <;> exact .some (.temp (by omega))
  | _, _, _, _, _, .vlaBound ha _ _ hb => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds ha
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]))).append
      (h₅.mono (by omega) (by omega)), h₆⟩
  | _, _, _, _, _, .vlaBoundRight hn hb => by
    obtain ⟨h₄, h₅, h₆⟩ := MRAt.bounds hb
    exact ⟨by omega, h₅.mono (by omega) (by omega), h₆⟩
  | _, _, _, _, _, .logAnd ha hc hb ht | _, _, _, _, _, .logOr ha hc hb ht => by
    obtain ⟨h₁, h₂, h₃⟩ := MRAt.bounds ha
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
    obtain ⟨h₆, h₇, -⟩ := MRAt.bounds hb
    have hsb := truthR_temps ht (Nat.lt_succ_self _) _ (Nat.le_refl _)
    exact ⟨by omega, (h₇.mono (by omega) (Nat.le_refl _)).append
        (fun c hc i hi => by simp at hc; subst hc; have := hsb i hi; dsimp only at this; omega),
      .some (.temp (by omega))⟩
  | _, _, _, _, _, .condVoid _ hc ht ha hb => by
    obtain ⟨h₁, h₂, h₃⟩ := MRAt.bounds hc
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
    obtain ⟨h₆, h₇, -⟩ := MRAt.bounds hb
    exact ⟨by omega, h₇.mono (by omega) (by omega), .none⟩
  | _, _, _, _, _, .condVal _ hc ht _ ha hb => by
    obtain ⟨h₁, h₂, h₃⟩ := MRAt.bounds hc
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
    obtain ⟨h₆, h₇, -⟩ := MRAt.bounds hb
    exact ⟨by omega, (h₇.mono (by omega) (by omega)).append (.set (by omega) (by omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .comma ha hb => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds ha
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hb
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega)), h₆⟩
  | _, _, _, _, _, .commaRight hn hb => by
    obtain ⟨h₄, h₅, h₆⟩ := MRAt.bounds hb
    exact ⟨by omega, h₅.mono (by omega) (by omega), h₆⟩
  | _, _, _, _, _, .assign hl _ hr _ _ _ | _, _, _, _, _, .vassign hl _ hr _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, h₆⟩ := MRAt.bounds hr
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), h₆⟩
  | _, _, _, _, _, .aload h _ _ => by
    obtain ⟨h₁, h₂, h₃⟩ := MLAt.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .astore hl _ _ hr _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, h₆⟩ := MRAt.bounds hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), ?_⟩
    unfold storeRes; split
    · exact .none
    · exact h₆
  | _, _, _, _, _, .axchg hl _ hr _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .armwOld _ _ _ _ _ _ hl hr _ | _, _, _, _, _, .armwNew _ _ _ _ _ _ hl hr _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | _, _, _, _, _, .afence => ⟨Nat.le_refl _, .instr (by simp [Instr.dst]), .none⟩
  | _, _, _, _, _, .asfence => ⟨Nat.le_refl _, .instr (by simp [Instr.dst]), .none⟩
  | _, _, _, _, _, .armwOldArm _ _ _ _ _ _ _ _ h₀ _ =>
    ⟨by omega, .instr (by simp [Instr.dst]; omega), .some (.temp (by omega))⟩
  | _, _, _, _, _, .armwNewArm _ _ _ _ _ _ _ _ h₀ _ _ _ _ => by
    refine ⟨by omega, ?_, .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | _, _, _, _, _, .valSets _ _ hw hx hn => ⟨hn, hw, .some (.temp hx)⟩
  | _, _, _, _, _, .valBfRead _ _ _ h₁ h₂ h₃ => ⟨by omega, .instr (by simp [Instr.dst]; omega), .some (.temp h₃)⟩
  | _, _, _, _, _, .bfload h _ => by
    obtain ⟨h₁, h₂, h₃⟩ := MLAt.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .bfassign hl _ hr _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | _, _, _, _, _, .bfcompound hl _ hr _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | _, _, _, _, _, .bfincDec (pre := pre) hl _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))
  | _, _, _, _, _, .compound hl hr _ _ _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | _, _, _, _, _, .ptrCompound hl hr _ _ hx _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    obtain ⟨h₆, h₇, h₈⟩ := ptrAddR_temps hx
    exact ⟨by omega, ((((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega))).append (h₇.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .some h₈⟩
  | _, _, _, _, _, .incDec (pre := pre) hl _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))
  | _, _, _, _, _, .ptrIncDec (pre := pre) hl _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by first | omega | simp))
  | _, _, _, _, _, .callVoid hc ha _ _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MCalleeAt.bounds hc
    obtain ⟨h₄, h₅, -⟩ := MArgsAt.bounds ha
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .none⟩
  | _, _, _, _, _, .callVal hc ha _ _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MCalleeAt.bounds hc
    obtain ⟨h₄, h₅, -⟩ := MArgsAt.bounds ha
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | _, _, _, _, _, .overflow _ ha _ _ hs => by
    obtain ⟨h₁, h₂, -⟩ := MArgsAt.bounds ha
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
    obtain ⟨h₁, h₂, h₃⟩ := MArgsAt.bounds ha
    exact ⟨h₁, h₂.append (.instr (by simp [Instr.dst])), .some (h₃ _ (by simp))⟩
  | _, _, _, _, _, .vaStart h | _, _, _, _, _, .vaEnd h => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds h
    exact ⟨h₁, h₂.append (.instr (by simp [Instr.dst])), .none⟩
  | _, _, _, _, _, .vaCopy ha => by
    obtain ⟨h₁, h₂, -⟩ := MArgsAt.bounds ha
    exact ⟨h₁, h₂.append (.instr (by simp [Instr.dst])), .none⟩
  | _, _, _, _, _, .assignAgg _ hl he _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := lowL_temps he
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .none⟩
  | _, _, _, _, _, .assignAggOp _ hl he _ => by
    obtain ⟨h₁, -, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MLAt.bounds he
    exact ⟨by omega, (h₅.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst])), .none⟩
  | _, _, _, _, _, .fltConv _ h _ _ hst _ => by
    obtain ⟨h₁, h₂, -⟩ := MRAt.bounds h
    cases hst <;>
      exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)),
        .some (.temp (by omega))⟩
  | _, _, _, _, _, .fcompound hl hr _ _ _ _ _ _ _ hy hz => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    obtain ⟨h₄, h₅, -⟩ := MRAt.bounds hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    cases hy <;> cases hz <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | _, _, _, _, _, .fincDec (pre := pre) hl _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))

theorem MLAt.bounds {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {e n code a n'}, MLAt X G ρ m fl e n code a n' → n ≤ n' ∧ WritesIn n n' code ∧ ReadsBelow n' a
  | _, _, _, _, _, .src h => lowL_temps h
  | _, _, _, _, _, .loc _ hr hn => ⟨hn, .nil, hr⟩
  | _, _, _, _, _, .deref h => by
    obtain ⟨h₁, h₂, h₃⟩ := MRAt.bounds h
    exact ⟨h₁, h₂, h₃ _ rfl⟩
  | _, _, _, _, _, .member h _ => by
    obtain ⟨h₁, h₂, -⟩ := MLAt.bounds h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)),
      .temp (by omega)⟩

theorem MCalleeAt.bounds {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {e n code c n'}, MCalleeAt X G ρ m fl e n code c n' →
      n ≤ n' ∧ WritesIn n n' code ∧ ∀ p, c = .indirect p → ReadsBelow n' p
  | _, _, _, _, _, .src h => calleeR_temps h
  | _, _, _, _, _, .val _ hr hn => ⟨hn, .nil, hr⟩
  | _, _, _, _, _, .indirect h => by
    obtain ⟨h₁, h₂, h₃⟩ := MRAt.bounds h
    exact ⟨h₁, h₂, fun _ e => by cases e; exact h₃ _ rfl⟩

theorem MArgsAt.bounds {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    ∀ {ks n code vs n'}, MArgsAt X G ρ m fl ks n code vs n' → n ≤ n' ∧ WritesIn n n' code ∧ ∀ v ∈ vs, ReadsBelow n' v.2
  | _, _, _, _, _, .nil => ⟨Nat.le_refl _, .nil, fun _ h => by cases h⟩
  | _, _, _, _, _, .cons h hs _ => by
    obtain ⟨h₁, h₂, h₃⟩ := MRAt.bounds h
    obtain ⟨h₄, h₅, h₆⟩ := MArgsAt.bounds hs
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega)), ?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (h₃ _ rfl).mono h₄
    · exact h₆ v hv
end


/-! ### Running the lowered code of a value -/

/-- A value whose lowered code still sets its result temporary: once the
`set` has run, the value matches with no code left. -/
theorem MRAt.valSet_run {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m m' : C.Mem} {v : C.Val} {fp n t x n' v'}
    {e : Expr t} (h : MRAt X G ρ m fl (.val v fp) n [.instr (.set (⟨x⟩ : Temp t) e)] (some ⟨t, .temp ⟨x⟩⟩) n')
    (he : e.eval G ρ = some v') :
    MRAt X G (ρ.set ⟨t, ⟨x⟩⟩ v') m' fl (.val v fp) n [] (some ⟨t, .temp ⟨x⟩⟩) n' := by
  cases h with
  | valSet he' hv h₁ h₂ =>
    rw [he] at he'
    cases he'
    exact .val ⟨by simp [Expr.eval, Cfg.Temps.set], hv⟩ (.some (.temp h₂)) (by omega)
  | valSets hs hv _ h₂ hn =>
    cases hs with
    | last he' =>
      rw [he] at he'
      cases he'
      exact .val ⟨by simp [Expr.eval, Cfg.Temps.set], hv⟩ (.some (.temp h₂)) hn
    | cons _ hr => cases hr

end VerifiedCC.Proof.Lower
