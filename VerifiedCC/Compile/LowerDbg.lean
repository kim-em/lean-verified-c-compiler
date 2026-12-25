/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc
import VerifiedCC.IR.Dbg
import LeanCFrontend.Ast.Program
import VerifiedCCSpec.Frontend.StmtExpr

/-!
# The variable table and scope tree of a lowered body (`Lc.Func.dbg`)

Milestone 11, D2b1a (`IR/Dbg.lean`; docs/design/DEBUG-LOCATIONS.md
sections 4 and 6). `tables s b` gives the function body `s` and its
lowering `b` (`Lower.stmt`) their scopes and rows. As `LowerPos.walk`
does for the positions, `walk` follows `s` and `b` together, in the
shapes `Lower.stmt` gives each statement, and counts `b`'s nodes in
pre-order: a `Stmt.block` lowered to a `Lc.Stmt.scope` at node `off` is
the scope `[off, off + size)`, and a `Stmt.init x` at node `off` is the
declaration point of `x`. Where `b` is not of the expected shape, the
subtree gives nothing: its blocks have no scope and its objects no
declaration point, so they are visible nowhere, which claims less, never
more.

The tables then hold, by construction (`tables_rows`, `tables_slots`,
`tables_named`, `tables_nested`, `tables_decl`):

1. each row `(i, v)` is the `i`-th object of `objs s` (the slot
   lowering gives it, `Lower.funcScalar`), with its identifier,
   declarator position and type, and `param` exactly for the parameters;
2. no two rows have one slot;
3. no row is an unnamed object's (one with no identifier: a compound
   literal, a GNU range designator's temporary);
4. each scope's range lies in its parent's, and its parent comes first;
5. each block-scope row that has both a scope and a declaration point
   has the point in its scope's range (an object with no executable
   declaration, as one the frontend keeps from a discarded expression,
   `sizeof(({ int x = 1; x; }))`, has neither, and is visible nowhere).

Invariants 4 and 5 hold by normalisation (`clamp`, and the check of a
row's declaration point against its scope): a range is cut to its
parent's, and a declaration point outside its scope is dropped. The walk
gives ranges and points that already satisfy them: the corpus test
(`PosCorpusTests.dbgCheck`) compares the walk's raw output (`raw`) with
the tables, and the scopes with an independent enumeration of the
body's `scope` nodes.
-/

namespace VerifiedCC.Compile.LowerDbg

open LeanCFrontend.Ast VerifiedCC.IR

/-- What the walk collects: the scopes, in pre-order (a parent before
its children), and each declaration point, by object name, with the
scope it is in. -/
structure Acc where
  scopes : Array ScopeInfo := #[]
  decls : List (String × Option Nat × Nat) := []

mutual
/-- The scopes and declaration points of `b`, the lowering of statement
`t`, whose first node is node `off`, in the scope `cur`. -/
def walk (cur : Option Nat) (off : Nat) : Stmt → Lc.Stmt → Acc → Acc
  | .expr e, b, a =>
    match _h : VerifiedCC.Frontend.Stmt.voidStmtExpr? (.expr e) with
    | some body => walkArr cur off body b a
    | none => a
  | .init x _, _, a => { a with decls := (x, cur, off) :: a.decls }
  | .block _ body, .scope ss b, a =>
    let i := a.scopes.size
    let a := { a with scopes := a.scopes.push { parent := cur, lo := off, hi := off + (Lc.Stmt.scope ss b).size } }
    walkArr (some i) (off + 1) body b a
  | .ite _ t e, .seq sc (.ite _ bt be), a =>
    let o := off + 2 + sc.size
    walk cur (o + bt.size) e be (walk cur o t bt a)
  | .while _ body, .loop (.seq test (.block b)), a => walk cur (off + 3 + test.size) body b a
  | .doWhile body _, .loop (.seq (.block b) _), a => walk cur (off + 3) body b a
  | .for _ _ body _, .loop (.seq test (.seq (.block b) _)), a => walk cur (off + 4 + test.size) body b a
  | .switch _ body, .seq sc (.switch _ b), a => walk cur (off + 2 + sc.size) body b a
  | .case _ _ t, .case _ _ _ b, a => walk cur (off + 1) t b a
  | .default t, .dflt _ b, a => walk cur (off + 1) t b a
  | .label _ t, .label _ b, a => walk cur (off + 1) t b a
  | _, _, a => a
  termination_by t => sizeOf t
  decreasing_by all_goals first | exact VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

/-- As `walk`, for `seqList` of the lowerings of `ss` (`Lower.stmts`). -/
def walkArr (cur : Option Nat) (off : Nat) : Array Stmt → Lc.Stmt → Acc → Acc
  | ⟨ss⟩, b, a => walkList cur off ss b a
  termination_by ss => sizeOf ss

/-- As `Lower.seqList`: none is `skip`, one is itself, more a `seq`. -/
def walkList (cur : Option Nat) (off : Nat) : List Stmt → Lc.Stmt → Acc → Acc
  | [], _, a => a
  | [s], b, a => walk cur off s b a
  | s :: ss, .seq x r, a => walkList cur (off + 1 + x.size) ss r (walk cur (off + 1) s x a)
  | _, _, a => a
  termination_by ss => sizeOf ss
end

/-! ### Normalisation -/

/-- The scope `s` after the scopes `out`: its range cut to its parent's,
and no parent when the parent does not come first. -/
def clampOne (out : List ScopeInfo) (s : ScopeInfo) : ScopeInfo :=
  match s.parent with
  | some p =>
    match out[p]? with
    | some ps => { parent := some p, lo := max s.lo ps.lo, hi := min s.hi ps.hi }
    | none => { s with parent := none }
  | none => s

/-- Every scope after those before it (`clampOne`). -/
def clamp (ss : List ScopeInfo) : List ScopeInfo :=
  ss.foldl (fun out s => out ++ [clampOne out s]) []

/-- The tree's invariant: each scope's parent comes before it, and its
range lies in the parent's. -/
def Nested (ss : List ScopeInfo) : Prop :=
  ∀ (i : Nat) (s : ScopeInfo), ss[i]? = some s → ∀ p, s.parent = some p →
    p < i ∧ ∃ ps : ScopeInfo, ss[p]? = some ps ∧ ps.lo ≤ s.lo ∧ s.hi ≤ ps.hi

theorem clampOne_nested {out : List ScopeInfo} (h : Nested out) (s : ScopeInfo) :
    Nested (out ++ [clampOne out s]) := by
  unfold Nested
  intro i x hx p hp
  rcases Nat.lt_or_ge i out.length with hi | hi
  · rw [List.getElem?_append_left hi] at hx
    obtain ⟨h1, ps, h2, h3⟩ := h i x hx p hp
    exact ⟨h1, ps, by rw [List.getElem?_append_left (by omega)]; exact h2, h3⟩
  · rw [List.getElem?_append_right hi] at hx
    have hz : i - out.length = 0 := by
      rcases Nat.lt_or_ge (i - out.length) 1 with h' | h'
      · omega
      · simp [List.getElem?_eq_none (by simp; omega : [clampOne out s].length ≤ i - out.length)] at hx
    rw [hz] at hx
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    unfold clampOne at hp
    cases hpar : s.parent with
    | none => simp [hpar] at hp
    | some q =>
      cases hq : out[q]? with
      | none => simp [hpar, hq] at hp
      | some ps =>
        simp only [hpar, hq, Option.some.injEq] at hp
        subst hp
        have hlt : q < out.length := by
          rcases Nat.lt_or_ge q out.length with h' | h'
          · exact h'
          · simp [List.getElem?_eq_none h'] at hq
        refine ⟨by omega, ps, by rw [List.getElem?_append_left hlt]; exact hq, ?_, ?_⟩
        · simp only [clampOne, hpar, hq]; exact Nat.le_max_right _ _
        · simp only [clampOne, hpar, hq]; exact Nat.min_le_right _ _

theorem clamp_foldl_nested : ∀ (ss out : List ScopeInfo), Nested out →
    Nested (ss.foldl (fun out s => out ++ [clampOne out s]) out)
  | [], _, h => h
  | s :: ss, _, h => clamp_foldl_nested ss _ (clampOne_nested h s)

/-- **Invariant 4.** -/
theorem clamp_nested (ss : List ScopeInfo) : Nested (clamp ss) :=
  clamp_foldl_nested ss [] (by unfold Nested; intro i s hs; simp at hs)

/-! ### The tables -/

/-- A function body's automatic objects, in slot order: the parameters,
then the block-scope objects (`Lower.funcScalar`'s `vars`, whose index
is the slot; `Proof.Lower.funcVars`). -/
def objs (s : FunctionBody) : List LocalVar := s.params.toList.map (·.var) ++ s.locals.toList

/-- The row of `v`, the `i`-th object, with the declaration points `ds`
and the (normalised) scopes `sc`: a parameter's, or a block-scope
object's with its declaration point when that lies in its scope. -/
def rowOf (np : Nat) (sc : List ScopeInfo) (ds : List (String × Option Nat × Nat)) (v : LocalVar) (i : Nat) : VarInfo :=
  let base : VarInfo := { source := v.source, loc := v.loc, type := v.type, param := decide (i < np) }
  if i < np then base
  else match ds.find? (·.1 == v.name) with
    | some (_, some k, n) =>
      match sc[k]? with
      | some s => if s.lo ≤ n ∧ n < s.hi then { base with scope := some k, decl := some n } else base
      | none => base
    | _ => base

/-- The walk's output before normalisation, for the tests (the corpus
test compares it with the tables). -/
def raw (s : FunctionBody) (b : Lc.Stmt) : Acc := walk none 0 s.body b {}

/-- **The tables of a lowered body** `b` of the function body `s`. -/
def tables (s : FunctionBody) (b : Lc.Stmt) : DbgInfo :=
  let a := walk none 0 s.body b {}
  let sc := clamp a.scopes.toList
  { scopes := sc,
    vars := ((objs s).zipIdx.filter fun (v, _) => v.source != "").map fun (v, i) =>
      (i, rowOf s.params.size sc a.decls v i) }

/-- **Invariant 1**: each row is the `i`-th object, with its fields. -/
theorem tables_rows (s : FunctionBody) (b : Lc.Stmt) :
    ∀ i v, (i, v) ∈ (tables s b).vars → ∃ lv, (objs s)[i]? = some lv ∧
      v.source = lv.source ∧ v.loc = lv.loc ∧ v.type = lv.type ∧ (v.param ↔ i < s.params.size) := by
  intro i v hv
  simp only [tables, List.mem_map, List.mem_filter, Prod.mk.injEq] at hv
  obtain ⟨⟨lv, j⟩, ⟨hmem, _⟩, rfl, rfl⟩ := hv
  refine ⟨lv, ?_, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?] at hmem; simpa using hmem
  · unfold rowOf
    split
    · simp_all
    · split
      · split
        · split <;> simp_all
        · simp_all
      · simp_all

/-- **Invariant 2**: no two rows have one slot. -/
theorem tables_slots (s : FunctionBody) (b : Lc.Stmt) : ((tables s b).vars.map (·.1)).Nodup := by
  simp only [tables, List.map_map]
  have hs : (((objs s).zipIdx.filter fun (v, _) => v.source != "").map Prod.snd).Sublist ((objs s).zipIdx.map Prod.snd) :=
    (List.filter_sublist).map _
  rw [List.zipIdx_map_snd] at hs
  have he : ((fun x : SlotId × VarInfo => x.1) ∘ fun (x : LocalVar × Nat) =>
      (x.2, rowOf s.params.size (clamp (walk none 0 s.body b {}).scopes.toList) (walk none 0 s.body b {}).decls x.1 x.2)) =
      Prod.snd := by funext x; rfl
  rw [he]
  exact (List.nodup_range' ..).sublist hs

/-- **Invariant 3**: no row is an unnamed object's (a compound literal's,
a GNU range designator's temporary's). -/
theorem tables_named (s : FunctionBody) (b : Lc.Stmt) : ∀ i v, (i, v) ∈ (tables s b).vars → v.source ≠ "" := by
  intro i v hv
  simp only [tables, List.mem_map, List.mem_filter, Prod.mk.injEq] at hv
  obtain ⟨⟨lv, j⟩, ⟨_, hn⟩, rfl, rfl⟩ := hv
  have h : lv.source ≠ "" := by simpa using hn
  unfold rowOf
  split
  · exact h
  · split
    · split
      · split <;> exact h
      · exact h
    · exact h

/-- **Invariant 4**: the scopes nest. -/
theorem tables_nested (s : FunctionBody) (b : Lc.Stmt) : Nested (tables s b).scopes := clamp_nested _

/-- **Invariant 5**: a row with a scope and a declaration point has the
point in its scope's range (a row may have neither: it is then visible
nowhere). -/
theorem tables_decl (s : FunctionBody) (b : Lc.Stmt) : ∀ i v, (i, v) ∈ (tables s b).vars →
    ∀ k n, v.scope = some k → v.decl = some n → ∃ sc, (tables s b).scopes[k]? = some sc ∧ sc.lo ≤ n ∧ n < sc.hi := by
  intro i v hv k n hk hn
  simp only [tables, List.mem_map, List.mem_filter, Prod.mk.injEq] at hv
  obtain ⟨⟨lv, j⟩, _, rfl, rfl⟩ := hv
  simp only [tables]
  unfold rowOf at hk hn
  split at hk
  · simp at hk
  · split at hk
    · split at hk
      · next sc' hsc =>
        split at hk
        · next hin =>
          simp only [Option.some.injEq] at hk hn
          split at hn <;> simp_all
        · simp at hk
      · simp at hk
    · simp at hk

end VerifiedCC.Compile.LowerDbg
