/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanon.Program
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.AmbStep

/-!
# The v1 leaves of nauty are of the fragment

For each of `nextelement`, `permset`, `orbjoin`, `fmptn`, `breakout`,
`shortprune`, `longprune` (`nautil.c`) and `cheapautom` (`naugraph.c`), as
the units of nauty-canon16 have them (`TrackerTheorems/NautyCanon/Program.lean`):
its body is of the fragment (`sfragOK`), and so is the continuation a call
starts it with (`.endBlock bs .stop`, `CallStep`); and every parameter and
local is a non-volatile integer or pointer (`ScalarOK`), so of a type of the
fragment (`TyOK`) and not empty, which is `ActTy` of any activation of it on
x86-64 (`actTy_of`). Each check is a kernel `decide`.
-/

namespace VerifiedCC.Logic.VCG
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

/-- The body of the definition of `s` in `P`, if `P` defines it. -/
def defBody? (P : Program) (s : String) : Option FunctionBody :=
  (P.functions.toList.find? (fun d => d.symbol == s && d.body.isSome)).bind (·.body)

/-- A non-volatile integer or pointer. -/
def ScalarOK : QualType → Bool
  | .mk (.int _) q _ | .mk (.pointer _) q _ => !q.volatile
  | _ => false

/-- Every parameter and local of `b` is `ScalarOK`, and has a positive
size where it has one. -/
def LocalsOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) (b : FunctionBody) : Bool :=
  (b.params.toList.map (·.var) ++ b.locals.toList).all fun v =>
    ScalarOK v.type && match objSize T cs es v.type.ty with
      | some n => decide (0 < n)
      | none => true

theorem tyOK_of_scalar {L : Linked} {u : Nat} {ty : QualType} (h : ScalarOK ty = true) : TyOK L u ty := by
  obtain ⟨t, q, nm⟩ := ty
  have ht : (∃ k, t = .int k) ∨ ∃ p, t = .pointer p := by
    cases t <;> simp_all [ScalarOK]
  have hq : q.volatile = false := by
    rcases ht with ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simpa [ScalarOK] using h
  refine ⟨fun path => ?_, fun path off sty hs => ?_⟩
  · rcases ht with ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> cases path <;> (try rename_i s rest; cases s) <;>
      simp [bfSubobject]
  · cases path with
    | nil =>
      simp only [subobject, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      rcases ht with ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact hq | rfl | (intro c h; cases h) | (intro h; cases h) | simp [hasVolatile, hq]
    | cons s rest =>
      rcases ht with ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> cases s <;> simp [subobject] at hs

/-- **`ActTy` of an activation whose body's locals are `LocalsOK`.** -/
theorem actTy_of {L : Linked} {a : Act}
    (h : LocalsOK L.target (L.comps a.unit) (L.enums a.unit) a.body = true) : ActTy L a := by
  intro x lv hx
  have hm : lv ∈ a.body.params.toList.map (·.var) ++ a.body.locals.toList := List.mem_of_find?_eq_some hx
  have := List.all_eq_true.mp h lv hm
  simp only [Bool.and_eq_true] at this
  refine ⟨tyOK_of_scalar this.1, fun n hn => ?_⟩
  rw [hn] at this
  simpa using this.2

/-- The continuation a call starts a body with is of the fragment. -/
theorem contOK_entry (bs : List BlockId) : ContOK (.endBlock bs .stop) = true := rfl

/-- **The fragment checks of a leaf**: `s` is defined in `P`, its body is
of the fragment, and its locals are `LocalsOK` on x86-64. A check of shape
only: the slice (floating formats of the target included) is `UnitsAt`'s,
which every consumer also takes. -/
def LeafOK (P : Program) (s : String) : Bool :=
  match defBody? P s with
  | some b => sfragOK b.body && LocalsOK Target.x86_64_linux P.composites P.enums b
  | none => false

open TrackerTheorems.NautyCanon in
theorem leaves_ok :
    LeafOK nautil "nextelement" = true ∧ LeafOK nautil "permset" = true ∧ LeafOK nautil "orbjoin" = true ∧
    LeafOK nautil "fmptn" = true ∧ LeafOK nautil "breakout" = true ∧ LeafOK nautil "shortprune" = true ∧
    LeafOK nautil "longprune" = true ∧ LeafOK naugraph "cheapautom" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The same of the units of nauty-canon16's I/O build (`NautyCanonIO`),
whose `nautil` the permset wrapper (`Examples/PermsetOpen.lean`) runs. -/
theorem leaves_ok_io :
    LeafOK TrackerTheorems.NautyCanonIO.nautil "nextelement" = true ∧ LeafOK TrackerTheorems.NautyCanonIO.nautil "permset" = true ∧
    LeafOK TrackerTheorems.NautyCanonIO.nautil "orbjoin" = true ∧ LeafOK TrackerTheorems.NautyCanonIO.nautil "fmptn" = true ∧
    LeafOK TrackerTheorems.NautyCanonIO.nautil "breakout" = true ∧ LeafOK TrackerTheorems.NautyCanonIO.nautil "shortprune" = true ∧
    LeafOK TrackerTheorems.NautyCanonIO.nautil "longprune" = true ∧ LeafOK TrackerTheorems.NautyCanonIO.naugraph "cheapautom" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`ActTy` of an activation of a leaf**, from `LeafOK`: in a link on
x86-64 whose unit `a.unit` is `P`, of the body `LeafOK` checked. -/
theorem actTy_leaf {L : Linked} {a : Act} {P : Program} {s : String} {b : FunctionBody}
    (hT : L.target = Target.x86_64_linux) (hu : L.units[a.unit]? = some P) (hb : defBody? P s = some b)
    (ha : a.body = b) (h : LeafOK P s = true) : ActTy L a := by
  simp only [LeafOK, hb, Bool.and_eq_true] at h
  apply actTy_of
  simpa [hT, ha, Linked.comps, Linked.enums, hu] using h.2

/-- **`sfragOK` of a leaf's body**, from `LeafOK`. -/
theorem sfragOK_leaf {P : Program} {s : String} {b : FunctionBody} (hb : defBody? P s = some b)
    (h : LeafOK P s = true) : sfragOK b.body = true := by
  simp only [LeafOK, hb, Bool.and_eq_true] at h
  exact h.1

/-! ### Stores that may write a pointer's fragments

A leaf's stores to objects outside its own frame (`AmbKeep.lean`). For a
value that is no `.mixed` value with fragments (`MixFree`, which the
simulation supplies through `ERel`), a store writes a pointer's fragments
only through a chunk of a pointer (`Mem.encode`,
VerifiedCCSpec/C/Mem.lean:1114-1124: an integer, floating or complex
value is stored as integer bytes, `.undef` as indeterminate bytes, a
partly indeterminate value `.mixed bs` of the chunk's size as `bs`, at any
chunk, and a pointer at a chunk that is not a pointer's has no encoding);
the `.mixed` values loads make are of `intAByte` bytes
(`Mem.Decode.indet`, `ptrIndet`, `fnIndet`, Mem.lean:1094-1111), each
`.int` or `.undef` (Mem.lean:1048-1051), so fragment-free.
So a scalar store at an integer type (`FragFree`), a character type among
them, of a value that is no `.mixed` value with fragments (`MixFree`),
writes no fragment, and only the other stores (of a pointer, a function
pointer, a floating, complex or aggregate value, or `nullptr_t`) are
restricted, conservatively: their designator must be a
local variable of the leaf, whose object is the leaf's own (`fragLhs`,
`StmtStoreOK`). An aggregate assignment copies bytes by its own rule,
not through `Mem.encode`; the fragment's nodes exclude it (`NodeOK`),
as they exclude a call such as `memcpy`. The check is of the leaf alone: its values are computed
inside it (it makes no call), and its integer arguments are integers
(`ArgsFit`), so no `.mixed` value with fragments reaches a store. -/

/-- An integer type (a character type and `_Bool` among them) or an
enumerated type: one whose stores, at the matching chunk, write no
pointer fragment for a value with no fragment-carrying `.mixed` part
(`MixFree`). -/
def FragFree : CType → Bool
  | .int _ | .enum _ => true
  | _ => false

/-- The designator of a store of the fragment that may write a pointer's
fragments: a simple or compound assignment or `++`/`--` at a type not
`FragFree`, and `+=`, `-=`, `++`, `--` on a pointer. -/
def fragLhs : ExprNode → Option Ast.Expr
  | .assign l _ | .compoundAssign _ _ l _ _ _ _ _ | .incDec _ _ l _ _ _ =>
      if FragFree l.ty.ty then none else some l
  | .ptrCompoundAssign l _ _ _ | .ptrIncDec _ _ l _ => some l
  | _ => none

/-- A local variable, as a designator. -/
def isLocalVar : Ast.Expr → Bool
  | .mk (.var (.local _)) _ _ _ => true
  | _ => false

/-- A store that may write a pointer's fragments, to a designator other
than a local variable. -/
def BadStore (n : ExprNode) : Bool :=
  match fragLhs n with
  | some l => !isLocalVar l
  | none => false

/-- No node of the expression is a `BadStore`. -/
def ExprStoreOK (e : Ast.Expr) : Bool := !VerifiedCC.Frontend.Slice.Expr.anyNode BadStore e

/-- No node of any expression of the statement is a `BadStore`. -/
def StmtStoreOK (s : Stmt) : Bool := !VerifiedCC.Frontend.Slice.Stmt.anyNode BadStore s

/-- **The store check of a leaf**: `s` is defined in `P`, and its body's
stores that may write a pointer's fragments are to its local variables.
It checks the `BadStore` nodes only, and is used alongside the fragment
check `LeafOK`, which rejects the rest (a call, a byte copy). -/
def LeafStoreOK (P : Program) (s : String) : Bool :=
  match defBody? P s with
  | some b => StmtStoreOK b.body
  | none => false

open TrackerTheorems.NautyCanon in
theorem leaves_store_ok :
    LeafStoreOK nautil "nextelement" = true ∧ LeafStoreOK nautil "permset" = true ∧
    LeafStoreOK nautil "orbjoin" = true ∧ LeafStoreOK nautil "fmptn" = true ∧ LeafStoreOK nautil "breakout" = true ∧
    LeafStoreOK nautil "shortprune" = true ∧ LeafStoreOK nautil "longprune" = true ∧
    LeafStoreOK naugraph "cheapautom" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The same of the units of nauty-canon16's I/O build. -/
theorem leaves_store_ok_io :
    LeafStoreOK TrackerTheorems.NautyCanonIO.nautil "nextelement" = true ∧
    LeafStoreOK TrackerTheorems.NautyCanonIO.nautil "permset" = true ∧
    LeafStoreOK TrackerTheorems.NautyCanonIO.nautil "orbjoin" = true ∧
    LeafStoreOK TrackerTheorems.NautyCanonIO.nautil "fmptn" = true ∧
    LeafStoreOK TrackerTheorems.NautyCanonIO.nautil "breakout" = true ∧
    LeafStoreOK TrackerTheorems.NautyCanonIO.nautil "shortprune" = true ∧
    LeafStoreOK TrackerTheorems.NautyCanonIO.nautil "longprune" = true ∧
    LeafStoreOK TrackerTheorems.NautyCanonIO.naugraph "cheapautom" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The check is not vacuous: `refine` (naugraph.c), which is defined
in the unit and calls, is not of the fragment. -/
example : (defBody? TrackerTheorems.NautyCanon.naugraph "refine").isSome = true ∧
    LeafOK TrackerTheorems.NautyCanon.naugraph "refine" = false := by decide

/-! ### The call check, isolated

`int f(int (*g)(void)) { g; return g(); }` against the same definition
with `return 0;`: both read `g`, and the bodies differ only in the call
node, so the rejection is the call's. -/

section CallTest

private abbrev cI : QualType := .mk (.int .int) {} none
private abbrev cFT : FunType := .mk cI [] false true
private abbrev cG : QualType := .mk (.pointer (.mk (.function cFT) {} none)) {} none

/-- `g`, read. -/
private def cGRd : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "g")) cG .lvalue default) false false []) cG .rvalue default

/-- `f`'s body `g; return e;`, `g` its one parameter. -/
private def cBody (e : Ast.Expr) : FunctionBody :=
  { params := #[{ var := { name := "g", type := cG, align := 8, loc := default }, incoming := cG }]
    locals := #[]
    body := .block #[] #[.expr cGRd, .ret (some e)] }

private def cUnit (e : Ast.Expr) : Program :=
  { (default : Program) with
    target := "x86_64-linux"
    functions := #[{ (default : FunctionDecl) with name := "f", symbol := "f", body := some (cBody e) }] }

/-- `g; return 0;` is of the fragment. -/
example : LeafOK (cUnit (.mk (.intConst 0) cI .rvalue default)) "f" = true := by decide

/-- `g; return g();` is not: only its call node differs. -/
example : LeafOK (cUnit (.mk (.call cGRd #[] cFT false) cI .rvalue default)) "f" = false := by decide

end CallTest

end VerifiedCC.Logic.VCG
