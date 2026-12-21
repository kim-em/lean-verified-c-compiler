/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsStructAbi
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Structures and unions as values at the frontend boundary

The steps of `SemTestsStructAbi` take hand-built programs. These tests
run the pinned frontend on C source and check that it gives the shapes
those steps take:

* for
  ```c
  struct pt { char c; int x; long y; };
  struct pt h(struct pt p) { return p; }
  int f(void) { struct pt t = { 1, 2, 3 }; return h(t).x; }
  ```
  the table entry of `struct pt` is `ptComp`'s layout, `h`'s body is
  `return p;` reading the parameter whole (`hBody`: `Red.loadAgg`,
  `echo_body`), and `f`'s `h(t).x` is a member of the call's value, no
  lvalue (`Red.memberVal`, `echo_member_x`), of member 1 of `struct pt`'s
  entry (at another index than the tests' 0: the table starts with the
  target's builtin entries), its argument the lvalue conversion of `t`,
  read whole before the call (`Red.loadAgg`, `valsOf`);
  `t`'s initialiser is exactly the stores of members 0, 1 and 2 of that
  entry, at offsets 0, 4 and 8 (`frontend_echo`). `echo_member_distinct`
  reads `x` from such a value with distinct members;
* `struct pt s = make();` is one store of the call's value at the empty
  path (`wholeInit`: no zeroing first, then
  `Step.initAggV`; `frontend_whole_init`);
* an unnamed bit-field is a member with no name, so `memberCovers` makes
  its bytes padding (`uwComp`, `pad_at_unnamed_bitfield`;
  `frontend_unnamed_bitfield`), and a volatile one gives the structure
  no volatile part (`uvComp`, `unnamed_vol_novol`;
  `frontend_unnamed_vol_bitfield`).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsStructAbiFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsStructAbi (uwComp uvComp)
open VerifiedCC.C.SemTestsStructs (ptComp)

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def expect (b : Bool) (what : String) : TacticM Unit :=
  unless b do throwError m!"failed: {what}"

/-- The body of the function `name` of a program. -/
def bodyOf (p : Ast.Program) (name : String) : Option FunctionBody :=
  (p.functions.toList.find? fun d => d.name == name && d.body.isSome).bind (·.body)

def isComp (c : Nat) (q : QualType) : Bool := match q.ty with
  | .composite c' => c' == c
  | _ => false

def isInt (q : QualType) : Bool := match q.ty with
  | .int .int => true
  | _ => false

/-- The index and entry of the table entry with tag `tag`. -/
def compOf (p : Ast.Program) (tag : String) : Option (Nat × Composite) :=
  (p.composites.toList.zipIdx.find? fun (c, _) => c.tag == some tag).map fun (c, i) => (i, c)

/-- `return p;` with `p` a parameter of structure type `i`, read whole. -/
def echoShape (i : Nat) (b : FunctionBody) : Bool :=
  b.params.size == 1 && match b.body with
  | .block _ ss => match ss.toList with
    | [.ret (some (.mk (.conv .lvalue (.mk (.var (.local "p")) pt .lvalue _) _ _ _) rt .rvalue _))] =>
      isComp i pt && isComp i rt
    | _ => false
  | .ret (some (.mk (.conv .lvalue (.mk (.var (.local "p")) pt .lvalue _) _ _ _) rt .rvalue _)) =>
    isComp i pt && isComp i rt
  | _ => false

/-- The argument `t`: the lvalue conversion of the local `t` of
structure type `i`, so that it is evaluated whole (`Red.loadAgg`) before
the call takes it (`valsOf`). -/
def argShapeOf (i : Nat) (a : Ast.Expr) : Bool := match a with
  | .mk (.conv .lvalue (.mk (.var (.local "t")) lt .lvalue _) _ _ _) at' .rvalue _ => isComp i lt && isComp i at'
  | _ => false

/-- One step of `t`'s initialiser as the subobject path of a store
(the composite entry and member of each step), or `none` for any other
step (a zero, a string). -/
def storePath : InitStep → Option (List (Nat × Nat))
  | .store path _ => path.toList.mapM fun
    | .member c j => some (c, j)
    | .element _ => none
  | _ => none

/-- The complete paths of the steps of `t`'s initialiser (`none` if any
step is not a store), and whether `f` returns `h(t).x`: member 1 of
entry `i` of the call's value, no lvalue. -/
def callerShape (i : Nat) (b : FunctionBody) : Option (List (List (Nat × Nat)) × Bool) :=
  match b.body with
  | .block _ ss => match ss.toList with
    | [.init _ steps, .ret (some (.mk (.member (.mk (.call _ args _ _) ct .rvalue _) i' 1) xt .rvalue _))] =>
      (steps.toList.mapM storePath).map fun ps =>
        (ps, i' == i && isComp i ct && isInt xt && args.size == 1 && args.all (argShapeOf i))
    | _ => none
  | _ => none

/-- `struct pt s = make();`: the initialiser is one store at the empty
path (the whole object) of a call's value of structure type `i`, so it
takes `Step.wholeInit` (no zeroing first) and `Step.initAggV`. -/
def wholeInitShape (i : Nat) (b : FunctionBody) : Bool :=
  match b.body with
  | .block _ ss => match ss.toList with
    | .init _ steps :: _ => match steps.toList with
      | [.store path (.mk (.call _ _ _ _) vt .rvalue _)] => path.isEmpty && isComp i vt && wholeInit steps
      | _ => false
    | _ => false
  | _ => false

def echoSrc : String :=
  "struct pt { char c; int x; long y; }; struct pt h(struct pt p) { return p; } " ++
  "int f(void) { struct pt t = { 1, 2, 3 }; return h(t).x; }"

theorem frontend_echo : True := by
  run_tac do
    match parse echoSrc with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let some (i, c) := compOf p "pt" | throwError "no struct pt"
      expect (c.members == ptComp.members && c.size == ptComp.size && c.align == ptComp.align && !c.isUnion)
        "struct pt is ptComp's layout"
      let some hb := bodyOf p "h" | throwError "no h"
      expect (echoShape i hb) "h returns its parameter read whole"
      let some fb := bodyOf p "f" | throwError "no f"
      match callerShape i fb with
      | some (idx, ok) =>
        expect ok "f returns h(t).x, a member of the call's value, its argument t read whole"
        expect (idx == [[(i, 0)], [(i, 1)], [(i, 2)]])
          s!"t's initialiser is exactly the stores of members 0, 1, 2 of entry {i}, got {idx}"
      | none => throwError "f is not an initialised t (stores only) then return h(t).x"
  trivial

theorem frontend_whole_init : True := by
  run_tac do
    match parse "struct pt { char c; int x; long y; }; struct pt make(void); int f(void) { struct pt s = make(); return s.x; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let some (i, _) := compOf p "pt" | throwError "no struct pt"
      let some fb := bodyOf p "f" | throwError "no f"
      expect (wholeInitShape i fb) s!"s's initialiser is one store of make()'s value at the empty path, got {repr fb.body}"
  trivial

theorem frontend_unnamed_bitfield : True := by
  run_tac do
    match parse "struct uw { unsigned char x; unsigned : 8; unsigned char y; }; int f(struct uw *p) { return p->y; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let some (_, c) := compOf p "uw" | throwError "no struct uw"
      expect (c.members == uwComp.members && c.size == uwComp.size && c.align == uwComp.align)
        s!"struct uw is uwComp's layout, got {repr c.members}, size {c.size}, align {c.align}"
  trivial

theorem frontend_unnamed_vol_bitfield : True := by
  run_tac do
    match parse "struct uv { char c; volatile unsigned : 0; char d; }; int f(struct uv *p) { return p->d; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let some (_, c) := compOf p "uv" | throwError "no struct uv"
      expect (c.members == uvComp.members && c.size == uvComp.size && c.align == uvComp.align)
        s!"struct uv is uvComp's layout, got {repr c.members}, size {c.size}, align {c.align}"
  trivial

end VerifiedCC.C.SemTestsStructAbiFrontend
