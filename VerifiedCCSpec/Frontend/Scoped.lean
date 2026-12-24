/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed

/-!
# `Scoped`: the source facts progress needs beyond `Typed`

`C.progress` (`VerifiedCC/Proof/Progress/Main.lean`) holds of the
units in the first slice with the typing facts of `Typed` and these two
decidable facts about the AST, which the frontend's output has when
it is `WellTyped` and `InSlice` (`WellTyped.scoped_of_wt`). `Typed` now states both too (its scoping check
`Typed.stmtScoped`, and integer conversion kinds of integer operands
only, or a `cast` of a pointer to its own type, `Slice.identityPtrCast`,
#808),
so `Scoped p` follows from `Typed p` and `InSlice p`
(`WellTyped.scoped_of_typed`, `VerifiedCC/Proof/WellTyped/Scoped.lean`);
the points below give each fact's reason:

* **Scoping.** Every local a function's code names (a variable, or the
  object an initialisation initialises) is a parameter, or an object of
  a block that encloses the use. The C semantics binds a
  block's objects when the block is entered (`Step.block`,
  `AllocLocals`), so a use of an object outside its block has no rule
  (`Red.localVar` needs the binding) and no undefined-behaviour rule
  either: `{ { int x; } x = 1; }`, with `x` among the function's
  `locals`, would be stuck. The frontend resolves names lexically
  (`LocalVar.name`: "shadowing is resolved"), so its output never does
  this.
* **No integer conversion of a pointer, other than a cast.** An integer
  conversion kind other than `cast` (`intPromotion`, `usualArith`,
  `defaultArgPromotion`, `assign`) is not applied to a pointer operand
  of the slice (see `convOk`). An AST may
  have one between two identical pointer types, which the lowering would
  treat as a no-op. For `cast` the C semantics has a rule
  (`Conv.castPtr`, #808), but for the other kinds it has none (`Conv.int` is
  for integers) and does not count it as undefined, so
  `int x, *p, *q = &x; p = (conv assign q);` would be stuck.
  The frontend emits one only for a cast of a pointer to its own type
  (`(int *)p` for `int *p`: an identity `conv cast` marked `fromCast`,
  lean-c-frontend `docs/AST.md`, *Conversions*); it leaves an implicit
  conversion between identical pointer types out, and uses
  `pointerToPointer` between different ones (`Elab/Expr.lean`,
  `convertAssign`, and `Elab/Body.lean`, `castConv`), so this never
  refuses a unit in the slice.

The first is a gap between an AST and the frontend's output, not between
the C semantics and C: a C program never has that form.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

/-- A conversion that `Scoped` admits: not an integer conversion kind
other than `cast` applied to a pointer. -/
def convOk (k : ConvKind) (e : Expr) : Bool := !(Typed.intConv k && k != .cast && Typed.isPtr e)

mutual
/-- Every local `e` names is in `B`, and no integer conversion kind other
than `cast` is applied to a pointer in it (`convOk`). -/
def scE (B : List String) : Expr → Bool
  | .mk n _ _ _ => scN B n

def scN (B : List String) : ExprNode → Bool
  | .var (.local x) => decide (x ∈ B)
  | .conv k e _ _ _ => convOk k e && scE B e
  | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ | .incDec _ _ e _ _ _
  | .ptrIncDec _ _ e _ | .vaArg e => scE B e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b | .comma a b | .assign a b
  | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ => scE B a && scE B b
  | .cond c a b => scE B c && scE B a && scE B b
  | .call f args _ _ => scE B f && scArgs B args
  -- Every builtin, `__builtin_alloca` (`IsAlloca`) included: its operands.
  | .builtin _ args _ _ => scArgs B args
  -- The VLA nodes (refused, `slice.vla`): a type name's bound object is
  -- in scope, and so are the locals of their operands, the saved bounds
  -- a canonical size or a stride reads among them (C17 6.2.1p4, p7,
  -- 6.2.4p6).
  | .vlaBoundExpr b s r => decide (b ∈ B) && scE B s && scE B r
  | .vlaSizeof _ e => scE B e
  | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .vmPtrCompoundAssign a b c _ => scE B a && scE B b && scE B c
  | .vmPtrIncDec _ _ a s => scE B a && scE B s
  | _ => true

def scArgs (B : List String) : Array Expr → Bool
  | ⟨es⟩ => scList B es

def scList (B : List String) : List Expr → Bool
  | [] => true
  | e :: es => scE B e && scList B es
end

/-- An initialisation step whose value names only locals in `B`. -/
def scStep (B : List String) : InitStep → Bool
  | .store _ e => scE B e
  | _ => true

mutual
/-- The statement uses only locals in scope: those of `B` and of the
blocks that enclose the use within it. -/
def scS (B : List String) : Stmt → Bool
  | .expr e =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => scSs B body
    | none => scE B e
  | .init x steps => decide (x ∈ B) && steps.toList.all (scStep B)
  | .block xs body => scSs (xs.toList ++ B) body
  | .ite c t e => scE B c && scS B t && scS B e
  | .while c b | .doWhile b c => scE B c && scS B b
  | .for c st b _ =>
    (match c with
      | some c => scE B c
      | none => true) &&
    (match st with
      | some e => scE B e
      | none => true) && scS B b
  | .ret (some e) => scE B e
  | .switch e b => scE B e && scS B b
  | .case _ _ s | .default s | .label _ s => scS B s
  -- The VLA statements (refused, `slice.vla`): a declarator's bound
  -- object, the arrays a cleanup frees and a variably modified object
  -- marked are in scope, and so are the locals of a bound, of a canonical
  -- size and of the jump a `vlaExit` wraps. An array is in no block's
  -- list: its scope begins at its allocation (`scSL`, `Typed.vlaAllocs`;
  -- C17 6.2.1p7, 6.2.4p7).
  | .vlaBound b e => decide (b ∈ B) && scE B e
  | .vlaAlloc _ e _ => scE B e
  | .vlaFree xs => xs.toList.all (· ∈ B)
  | .vlaExit xs j => xs.toList.all (· ∈ B) && scS B j
  | .vmDecl x => decide (x ∈ B)
  | _ => true
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def scSs (B : List String) : Array Stmt → Bool
  | ⟨ss⟩ => scSL B ss
  termination_by ss => sizeOf ss

def scSL (B : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => scS B s && scSL (Typed.vlaAllocs s ++ B) ss
  termination_by ss => sizeOf ss
end

/-- The decidable check: every function the unit defines uses only
locals in scope, its parameters at the top. -/
def Scoped.check (p : Program) : Bool :=
  p.functions.toList.all fun f => match f.body with
    | some b => scS (b.params.toList.map (·.var.name)) b.body
    | none => true

/-- **`Scoped`**: see the module documentation. -/
def Scoped (p : Program) : Prop := Scoped.check p = true

instance (p : Program) : Decidable (Scoped p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Proof.Progress
