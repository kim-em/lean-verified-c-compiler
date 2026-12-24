/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Pool
import TrackerTheorems.Cells.PrintBody

/-!
# `sum_chain`'s specification, as `main`'s proof uses it

`sum_chain(c)` follows the chain of cells from `c`, counting its links,
and returns that count times 1000 plus the number in its last cell:

    static long sum_chain(struct cell *c) {
      long s = 0;
      while (c->is_link) {
        s += 1;
        c = c->v.next;
      }
      return s * 1000 + c->v.num;
    }

The definition in the frozen AST (`sumDecl`, `sumBody`, its body's parts
with their shapes, `sumBody_body`, by evaluation), and the statement of
what `main`'s proof assumes of it (`SumSpec`), not its proof: from
`sum_chain`'s entry for `main`'s call `sum_chain(&pool[i])`, `i ≤ 63`,
its parameter `c` in a fresh cell at the caller's `m.next` (in the
activation `sAct`) holding the pointer `16 * i` bytes into `pool`'s
block `bp`, the caller's memory sound (`MemOK`), `bp` a pool block
(`PoolBlock`) holding what `main`'s first loop and the two stores after
it leave (`Chain`: cell `j < 63` links to cell `j + 1`, cell 63
holds 42), every execution returns `chainSum i` (`Output.lean`),
silently, the continuation given the activation the call returns in
(of which it may use `.fn = sumDecl`), and the guarantees on the memory
after freeing both the local and the parameter scopes: the caller's
memory kept (`Keeps`), and sound.

The members, by the composite table of the unit (`program`): `struct
cell` is entry 10, 16 bytes, its `is_link` (an `int`) at offset 0 and its
`v` (a `union value`) at 8; `union value` is entry 11, 8 bytes, its `num`
(a `long`) and `next` (a `struct cell *`) both at 0 (C17 6.7.2.1p16).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- `sum_chain`'s type, `long (struct cell *)`, with a prototype. -/
abbrev sumFty : FunType := .mk tL [tPC] false true

/-! ### The definition -/

/-- `sum_chain`'s declaration. -/
def sumDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "sum_chain")).get!

/-- `sum_chain`'s body. -/
def sumBody : FunctionBody := sumDecl.body.get!

theorem sumDecl_body : sumDecl.body = some sumBody := by rfl
theorem sumDecl_type : sumDecl.type = sumFty := by rfl
theorem sumDecl_variadic : sumDecl.type.variadic = false := by rfl
theorem sumBody_hasVolParam : hasVolParam sumBody = false := by rfl
theorem sumDecl_noreturn (L : Linked) : ¬ L.NoreturnFn sumDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show sumDecl.noreturn = false by rfl, show sumDecl.linkage = .internal by rfl] at h

theorem sumBody_names : sumBody.params.toList.map (·.var.name) = ["c"] := by rfl

theorem sumBody_incoming : sumBody.params.toList.map (·.incoming.ty.nonAtomic) = [.pointer tCell] := by rfl

/-- `sum_chain`'s parameter is a pointer. -/
theorem sumBody_params : ∃ p₁, sumBody.params.toList = [p₁] ∧ PtrParam Target.x86_64_linux p₁ :=
  ⟨_, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl⟩

/-- `sum_chain`'s activation, its parameter `c` in the block `b`. -/
abbrev sAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u sumDecl sumBody) ["c"] b

/-- The activation of `sum_chain`'s block, its local `s` in the block
`b + 1`. -/
abbrev sBodyAct (u : Nat) (b : BlockId) : Act := bindFrom (sAct u b) ["s"] (b + 1)

/-- The memory at `sum_chain`'s entry from the caller's `m`: one pointer
cell, at `m.next`, holding `p`. -/
abbrev sEntry (L : Linked) (u : Nat) (m : Mem) (p : Ptr) : Mem :=
  pushArgs (L.declTy u) m sumBody.params.toList [.ptr p]

/-! ### The body -/

/-- The rvalue of the parameter `c`. -/
abbrev rdC (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "c")) tPC .lvalue l₁) false false []) tPC .rvalue l₂

/-- `*c`, the cell `c` points to. -/
abbrev starC (l : List SrcPos) : Expr := .mk (.deref (rdC l[0]! l[1]!) false) tCell .lvalue l[2]!

/-- `c->is_link`, read: the frontend's `(*c).is_link`. -/
abbrev isLinkC (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.member (starC l) 10 0) tI .lvalue l[3]!) false false []) tI .rvalue l[4]!

/-- `c->v`. -/
abbrev vC (l : List SrcPos) : Expr := .mk (.member (starC l) 10 1) tValue .lvalue l[3]!

/-- `c->v.next`, read. -/
abbrev nextC (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.member (vC l) 11 1) tPC .lvalue l[4]!) false false []) tPC .rvalue l[5]!

/-- `c->v.num`, read. -/
abbrev numC (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.member (vC l) 11 0) tL .lvalue l[4]!) false false []) tL .rvalue l[5]!

/-- The rvalue of the local `s`. -/
abbrev rdS (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "s")) tL .lvalue l₁) false false []) tL .rvalue l₂

/-- The `long` variable `s`, an lvalue. -/
abbrev lvS (l : SrcPos) : Expr := .mk (.var (.local "s")) tL .lvalue l

/-- `long s = 0;`. -/
abbrev initS (l₁ l₂ : SrcPos) : Stmt :=
  .init "s" #[.store #[] (.mk (.conv .assign (.mk (.intConst 0) tI .rvalue l₁) false false []) tL .rvalue l₂)]

/-- `s += 1;`. -/
abbrev incS (l : List SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .add (.signed 64) (lvS l[0]!) (cL 1 l[1]! l[2]!) tL .usualArith .assign false) tL
    .rvalue l[3]!)

/-- `c = c->v.next;`. -/
abbrev stepC (l : List SrcPos) (a b : SrcPos) : Stmt :=
  .expr (.mk (.assign (.mk (.var (.local "c")) tPC .lvalue a) (nextC l)) tPC .rvalue b)

/-- `s * 1000 + c->v.num`. -/
abbrev retE (l ln : List SrcPos) : Expr :=
  .mk (.arith .add (.signed 64)
    (.mk (.arith .mul (.signed 64) (rdS l[0]! l[1]!) (cL 1000 l[2]! l[3]!) false) tL .rvalue l[4]!)
    (numC ln) false) tL .rvalue l[5]!

/-- **`sum_chain`'s body**: the declaration of `s`, the loop, and the
`return`, in a block declaring `s`. -/
theorem sumBody_body : ∃ (l₀ l₁ : SrcPos) (lc li ln lr lrn : List SrcPos) (a b : SrcPos),
    sumBody.body = .block #["s"] #[initS l₀ l₁, .while (isLinkC lc) (.block #[] #[incS li, stepC ln a b]),
      .ret (some (retE lr lrn))] :=
  ⟨_, _, [_, _, _, _, _], [_, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _, _], _, _, rfl⟩

/-! ### What the proof assumes -/

/-- **What the proof of `sum_chain` assumes of the link**: unit `u`
defines `sum_chain`, whose block is `bs`, with its type and parameter
type compatible with themselves (what a call of it checks), and the
unit's composite table is `program`'s (the members' offsets). That the
block is live is `SumBlock`'s. -/
structure SumLink (L : Linked) (u bs : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "sum_chain" = some (sumDecl, sumBody)
  compat : L.CompatTy u u (.function sumDecl.type) (.function sumFty)
  argCompat : L.CompatTy u u (.pointer tCell) (.pointer tCell)
  resolve : L.resolve u "sum_chain" = some bs
  comps : L.comps u = program.composites

/-- `sum_chain`'s block, live, in `m`. -/
abbrev SumBlock (u : Nat) (bs : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bs = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "sum_chain"

/-! ### The specification -/

/-- **`sum_chain(&pool[i])` returns `chainSum i`** (module
documentation): for the link and environment `L`, `E`, from
`sum_chain`'s entry, its parameter bound on the caller's sound `m`
(`sEntry`) to the pointer `16 * i` bytes into `pool`'s block `bp`, for
`i ≤ 63`, `bp` a pool (`PoolBlock`) holding the chains (`Chain`) in
`m`, a silent segment (`Exec`: `sum_chain` makes no event) to its return
of `chainSum i`, the continuation receiving the activation this call
returns in (of which it may use `a'.fn = sumDecl`) and the continuation
`k` (the body's blocks, whose scopes `k.scopes` die at
the return), and, once the scopes are freed (`m₂.freeAll k.scopes`, what
the return's step continues in), `m` kept (`Keeps`) and the memory
sound, from which the continuation goes on. -/
def SumSpec (L : Linked) (E : EnvSpec) (u bp : Nat) : Prop :=
  ∀ {Q : State → Prop} (i : Nat), i ≤ 63 → ∀ (m : Mem) (log : List Event) (stk : List Frame),
    MemOK m → PoolBlock bp m → Chain bp m →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = sumDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (chainSum i)) k a' stk m₂)) →
    Exec L E log Q
      (.stmt sumBody.body (.endBlock (List.range' m.next 1) .stop) (sAct u m.next) stk (sEntry L u m (.blk bp (16 * i) .whole)))

/-- **`sum_chain`'s specification at every link**: it holds of every link
with `SumLink`, in every environment. `sumSpecOK` (`Sum.lean`) proves
it; the whole-program theorem (`Theorem.lean`, `facts_of`) takes it and
specializes it at `link_sum`, and `main`'s proof takes that `SumSpec`. -/
abbrev SumSpecOK : Prop := ∀ {L : Linked} {E : EnvSpec} {u bs bp : Nat}, SumLink L u bs → SumSpec L E u bp

end TrackerTheorems.Cells
