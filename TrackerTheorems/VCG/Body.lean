/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import VerifiedCCLogic

/-!
# `c_body`: a function's body, its source positions abstracted

`c_body N := t`, for a closed term `t : Stmt` that reduces to constructor
form (a function's body in a frozen program, `fooBody.body`; not a local
variable), reduces `t` by the kernel to its constructors
and defines

* `N.body (p : Nat → SrcPos) : Stmt`, the body with its `i`-th source
  position (in a depth-first walk) replaced by `p i`;
* `N.L<line> (p : Nat → SrcPos) : Stmt`, one definition per statement
  of the body other than `;`, an `init` and a statement with no position
  in it (each statement of a block, the branches of an `if` and the
  bodies of loops), named by the least positive line among the positions
  in it, nested statements and expressions included (`_2`, `_3`, … on a
  repeat, or on a name the environment has; `L0` if no position in it has
  a positive line); `N.body` and each of
  these refer to the definitions of the statements in them, so a goal
  that runs through the body shows the statement it is at by its name;
* `N.ty<k>`, an abbreviation of each position-free type (`QualType`)
  the walk reaches (not the types inside one it abbreviates), with the
  same collision suffix (`N.ty0_2` when `N.ty0` exists);
* `N.eq : ∃ p, t = N.body p`, checked by the kernel (`rfl`).

The positions are in the program's terms (and a few facts of the
semantics compare whole expressions, positions included); `N.eq` gives
the original term back as `N.body p` for one `p`, so a proof over
`N.body p` is one over the program; with `obtain ⟨p, hp⟩ := N.eq; rw [hp]` a proof sees
them as `p i`, never as literals, so no lemma has to match them. The
definitions are ordinary (not reducible): the statement rules see one
only once it is unfolded (`unfold N.L138`, or `c_vcg`, which unfolds the
statement it is at).

Integers in the body are numerals (`8`, `-1`), not `Int.ofNat 8`.
-/

namespace VerifiedCC.Logic.VCG

open Lean Meta Elab Command

local notation "QT" => LeanCFrontend.Ast.QualType
local notation "ST" => LeanCFrontend.Ast.Stmt

/-- The extractor's state. -/
structure BodyState where
  /-- The positions met so far, in order. -/
  pos : Array Expr := #[]
  /-- The types met so far, with their abbreviations' names. -/
  tys : Array (Expr × Name) := #[]
  /-- The names used. -/
  used : NameSet := {}

abbrev BodyM := StateRefT BodyState MetaM

/-- The kernel's weak head normal form of a closed term. -/
def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok e' => pure e'
  | .error ex => throwError "c_body: the kernel cannot reduce {e}: {← ex.toMessageData {} |>.toString}"

/-- `e` with every constructor application reduced, recursively: the
constructor form of a closed value. Integers become numerals, arrays
`List.toArray` of lists. -/
partial def ctorForm (e : Expr) : MetaM Expr := do
  let e ← kwhnf e
  match e with
  | .lit (.natVal n) => pure (mkNatLit n)
  | .lit _ => pure e
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let .const c us := f | throwError "c_body: not a constructor form: {e}"
    let env ← getEnv
    let some (.ctorInfo ci) := env.find? c | throwError "c_body: not a constructor: {c}"
    if c == ``Int.ofNat then
      let n ← ctorForm args[0]!
      let some k := n.nat? | throwError "c_body: an integer that is not a numeral: {e}"
      return mkIntLit k
    if c == ``Int.negSucc then
      let n ← ctorForm args[0]!
      let some k := n.nat? | throwError "c_body: an integer that is not a numeral: {e}"
      return mkIntLit (-((k : Int) + 1))
    if c == ``Nat.succ then
      let n ← ctorForm args[0]!
      let some k := n.nat? | throwError "c_body: a natural number that is not a numeral: {e}"
      return mkNatLit (k + 1)
    if c == ``Nat.zero then return mkNatLit 0
    -- A bit vector (under `UInt64` and the like): the literal
    -- `BitVec.ofNat w v`, not `Fin.mk`'s bound proof.
    if c == ``BitVec.ofFin && args.size == 2 then
      let fe ← kwhnf args[1]!
      if fe.isAppOfArity ``Fin.mk 3 then
        let v ← ctorForm fe.getAppArgs[1]!
        if v.nat?.isSome then return mkApp2 (mkConst ``BitVec.ofNat) args[0]! v
    -- Parameters (types) and proofs are kept; fields are reduced.
    let mut out := #[]
    for i in [0:args.size] do
      if i < ci.numParams || (← isProof args[i]!) then out := out.push args[i]!
      else out := out.push (← ctorForm args[i]!)
    let r := mkAppN (.const c us) out
    if c == ``Array.mk then
      return mkAppN (.const ``List.toArray us) out
    return r
where
  mkIntLit (k : Int) : Expr := toExpr k


/-- A fresh name under `N`: `base`, else `base_2`, `base_3`, …, one
neither this extraction nor the environment has. -/
def freshName (N : Name) (base : String) : BodyM Name := do
  let mut k := 1
  repeat
    let n := if k == 1 then N.str base else N.str s!"{base}_{k}"
    unless (← get).used.contains n || (← getEnv).contains n do
      modify fun st => { st with used := st.used.insert n }
      return n
    k := k + 1
  unreachable!

/-- The line of a position `SrcPos.mk file line col offset`. -/
def posLine (e : Expr) : Option Nat := (e.getAppArgs[1]?).bind Expr.nat?

/-- Whether `e` has a position in it. -/
def hasPos (e : Expr) : Bool := (e.find? fun x => x.isAppOfArity ``LeanCFrontend.SrcPos.mk 4).isSome

/-- The definitions' value: `fun p => e`. -/
def addDef (n : Name) (p : Expr) (e : Expr) (ty : Expr) (reducible : Bool) : BodyM Unit := do
  let v ← mkLambdaFVars #[p] e
  let t ← mkArrow (← mkArrow (mkConst ``Nat) (mkConst ``LeanCFrontend.SrcPos)) ty
  addDecl (.defnDecl (mkDefinitionValEx n [] t v (if reducible then .abbrev else .regular 1) .safe [n]))
  if reducible then setReducibleAttribute n

/-- The walk (module documentation): `e` with its positions replaced by
`p i`, its types by their abbreviations and its statements by their
definitions. -/
partial def abstr (N : Name) (p : Expr) (e : Expr) : BodyM Expr := do
  if e.isAppOfArity ``LeanCFrontend.SrcPos.mk 4 then
    let i := (← get).pos.size
    modify fun st => { st with pos := st.pos.push e }
    return mkApp p (mkNatLit i)
  if e.isAppOfArity ``LeanCFrontend.Ast.QualType.mk 3 && !hasPos e then
    if let some q := (← get).tys.find? (·.1 == e) then return mkConst q.2
    let n ← freshName N s!"ty{(← get).tys.size}"
    addDecl (.defnDecl (mkDefinitionValEx n [] (mkConst ``LeanCFrontend.Ast.QualType) e .abbrev .safe [n]))
    setReducibleAttribute n
    modify fun st => { st with tys := st.tys.push (e, n) }
    return mkConst n
  let f := e.getAppFn
  let args := e.getAppArgs
  if args.isEmpty then return e
  let i₀ := (← get).pos.size
  let args' ← args.mapM (abstr N p)
  let e' := mkAppN f args'
  let isStmt := match f with
    | .const c _ => c.getPrefix == ``LeanCFrontend.Ast.Stmt && c != ``LeanCFrontend.Ast.Stmt.null && c != ``LeanCFrontend.Ast.Stmt.init
    | _ => false
  if isStmt then
    let ps := (← get).pos
    if ps.size > i₀ then
      let lines := (ps.extract i₀ ps.size).filterMap posLine |>.filter (· > 0)
      let line := lines.foldl min (lines[0]?.getD 0)
      let n ← freshName N s!"L{line}"
      addDef n p e' (mkConst ``LeanCFrontend.Ast.Stmt) false
      return mkApp (mkConst n) p
  return e'

/-- **`c_body N := t`** (module documentation). -/
elab "c_body " id:ident " := " t:term : command => liftTermElabM do
  -- `_root_.M` names `M` itself.
  let ns ← getCurrNamespace
  let N := if id.getId.getRoot == `_root_ then id.getId.replacePrefix `_root_ .anonymous
    else ns ++ id.getId
  -- The reserved names checked before anything is added.
  for n in [N.str "body", N.str "eq"] do
    if (← getEnv).contains n then throwError "c_body: {n} already exists"
  let te ← Term.elabTermEnsuringType t (mkConst ``LeanCFrontend.Ast.Stmt)
  Term.synthesizeSyntheticMVarsNoPostponing
  let te ← instantiateMVars te
  let cf ← ctorForm te
  let posTy ← mkArrow (mkConst ``Nat) (mkConst ``LeanCFrontend.SrcPos)
  withLocalDeclD `p posTy fun p => do
    let (b, st) ← (abstr N p cf).run {}
    let bodyN := N.str "body"
    let b' := if b.isApp && b.appArg! == p && b.appFn!.isConst then b.appFn!.constName! else Name.anonymous
    let bv := if b'.isAnonymous then b else mkApp (mkConst b') p
    let _ ← (addDef bodyN p bv (mkConst ``LeanCFrontend.Ast.Stmt) false).run st
    -- `N.eq`.
    let tbl := Expr.lam `i (mkConst ``Nat)
      (mkApp4 (.const ``List.getD [0]) (mkConst ``LeanCFrontend.SrcPos)
        (← mkListLit (mkConst ``LeanCFrontend.SrcPos) st.pos.toList) (.bvar 0)
        (mkApp2 (.const ``Inhabited.default [1]) (mkConst ``LeanCFrontend.SrcPos)
          (← synthInstance (mkApp (.const ``Inhabited [1]) (mkConst ``LeanCFrontend.SrcPos))))) .default
    let pred := Expr.lam `p posTy (mkApp3 (.const ``Eq [1]) (mkConst ``LeanCFrontend.Ast.Stmt) te (mkApp (mkConst bodyN) (.bvar 0))) .default
    let ty := mkApp2 (.const ``Exists [1]) posTy pred
    let pf := mkApp4 (.const ``Exists.intro [1]) posTy pred tbl (mkApp2 (.const ``Eq.refl [1]) (mkConst ``LeanCFrontend.Ast.Stmt) te)
    let tv : TheoremVal := { name := N.str "eq", levelParams := [], type := ty, value := pf, all := [N.str "eq"] }
    addDecl (.thmDecl tv)

end VerifiedCC.Logic.VCG
