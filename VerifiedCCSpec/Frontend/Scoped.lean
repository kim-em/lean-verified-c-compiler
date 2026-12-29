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
def convOk (es : Array EnumInfo) (k : ConvKind) (e : Expr) : Bool := !(Typed.intConv k && k != .cast && Typed.isPtr es e)

mutual
/-- Every local `e` names is in `B`, and no integer conversion kind other
than `cast` is applied to a pointer in it (`convOk`). -/
def scE (es : Array EnumInfo) (B : List String) : Expr → Bool
  | .mk n _ _ _ => scN es B n

def scN (es : Array EnumInfo) (B : List String) : ExprNode → Bool
  | .var (.local x) => decide (x ∈ B)
  | .conv k e _ _ _ => convOk es k e && scE es B e
  | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ | .bitField e _ _ | .incDec _ _ e _ _ _
  | .ptrIncDec _ _ e _ | .vaArg e => scE es B e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b | .comma a b | .assign a b
  | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ => scE es B a && scE es B b
  | .cond c a b => scE es B c && scE es B a && scE es B b
  | .call f args _ _ => scE es B f && scArgs es B args
  -- Every builtin, `__builtin_alloca` (`IsAlloca`) included: its operands.
  | .builtin _ args _ _ => scArgs es B args
  -- The VLA nodes (refused, `slice.vla`): a type name's bound object is
  -- in scope, and so are the locals of their operands, the saved bounds
  -- a canonical size or a stride reads among them (C17 6.2.1p4, p7,
  -- 6.2.4p6).
  | .vlaBoundExpr b s r => decide (b ∈ B) && scE es B s && scE es B r
  | .vlaSizeof _ e => scE es B e
  | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .vmPtrCompoundAssign a b c _ => scE es B a && scE es B b && scE es B c
  | .vmPtrIncDec _ _ a s => scE es B a && scE es B s
  -- The atomic operations (docs/design/ATOMICS.md, A5-3): the locals of
  -- their operands are in scope.
  | .atomicLoad e _ _ => scE es B e
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => scE es B a && scE es B b
  | .atomicCompareExchange a b c _ _ _ _ _ => scE es B a && scE es B b && scE es B c
  | _ => true

def scArgs (es : Array EnumInfo) (B : List String) : Array Expr → Bool
  | ⟨xs⟩ => scList es B xs

def scList (es : Array EnumInfo) (B : List String) : List Expr → Bool
  | [] => true
  | e :: xs => scE es B e && scList es B xs
end

/-- An initialisation step whose value names only locals in `B`. -/
def scStep (es : Array EnumInfo) (B : List String) : InitStep → Bool
  | .store _ e => scE es B e
  | _ => true

mutual
/-- The statement uses only locals in scope: those of `B` and of the
blocks that enclose the use within it. -/
def scS (es : Array EnumInfo) (B : List String) : Stmt → Bool
  | .expr e =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => scSs es B body
    | none => scE es B e
  | .init x steps => decide (x ∈ B) && steps.toList.all (scStep es B)
  | .block xs body => scSs es (xs.toList ++ B) body
  | .ite c t e => scE es B c && scS es B t && scS es B e
  | .while c b | .doWhile b c => scE es B c && scS es B b
  | .for c st b _ =>
    (match c with
      | some c => scE es B c
      | none => true) &&
    (match st with
      | some e => scE es B e
      | none => true) && scS es B b
  | .ret (some e) => scE es B e
  | .switch e b => scE es B e && scS es B b
  | .case _ _ s | .default s | .label _ s => scS es B s
  -- The VLA statements (refused, `slice.vla`): a declarator's bound
  -- object, the arrays a cleanup frees and a variably modified object
  -- marked are in scope, and so are the locals of a bound, of a canonical
  -- size and of the jump a `vlaExit` wraps. An array is in no block's
  -- list: its scope begins at its allocation (`scSL`, `Typed.vlaAllocs`;
  -- C17 6.2.1p7, 6.2.4p7).
  | .vlaBound b e => decide (b ∈ B) && scE es B e
  | .vlaAlloc _ e _ => scE es B e
  | .vlaFree xs => xs.toList.all (· ∈ B)
  | .vlaExit xs j => xs.toList.all (· ∈ B) && scS es B j
  | .vmDecl x => decide (x ∈ B)
  | _ => true
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def scSs (es : Array EnumInfo) (B : List String) : Array Stmt → Bool
  | ⟨ss⟩ => scSL es B ss
  termination_by ss => sizeOf ss

def scSL (es : Array EnumInfo) (B : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => scS es B s && scSL es (Typed.vlaAllocs s ++ B) ss
  termination_by ss => sizeOf ss
end

/-- The decidable check: every function the unit defines uses only
locals in scope, its parameters at the top. -/
def Scoped.check (p : Program) : Bool :=
  p.functions.toList.all fun f => match f.body with
    | some b => scS p.enums (b.params.toList.map (·.var.name)) b.body
    | none => true

/-- **`Scoped`**: see the module documentation. -/
def Scoped (p : Program) : Prop := Scoped.check p = true

instance (p : Program) : Decidable (Scoped p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Proof.Progress
