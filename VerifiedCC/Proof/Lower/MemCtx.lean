/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Activation

/-!
# The context of a call returned in memory in its full expression

The two full expressions with a call returned in memory at statement
position (`Typed.memStmt`, `Lower.memStmt`; Quake Q5 PR C2-low-1b-iii-B):
`f(args);`, where the call is the full expression (`MemCtx.top`), and
`x = f(args);`, where it is the right operand of a structure assignment
whose left designator C has evaluated, to `q` (`MemCtx.assignR`).

C's assignment operands are unsequenced (C17 6.5.16p3). The lowering
evaluates the destination's address first, then makes the call, and the
simulation is backward, so it takes the C order that evaluates the left
operand first (a valid order). The call is then made in the context
`MemCtx.assignR`.

`MemCtxAt`: the lowered code after the call's `callMem` and before
`endFull`. For `top` that is no code; for `assignR` it is the `copy` from
the result object, in temporary `p`, to the destination's address `aa`,
which evaluates to `q`. Temporaries from the call's first one `n` up may
change on the way, and `aa`'s value is unaffected. `MemValAt`: once the
call of an assignment has returned a structure value, `p` holds the
address of the result object, which holds the value's bytes. At `top`,
or for a value of another shape (a missing result's `.void`), it asks
nothing.

Owner: Quake Q5 PR C2-low-1b-iii-B-2.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.CStep

/-- The context of a call returned in memory in its full expression:
the full expression itself (`f(args);`), or the right operand of a
structure assignment `lv = r` of type `ty` whose left designator is
evaluated, to `q` with footprint `f₁` (`x = f(args);`). -/
inductive MemCtx where
  | top
  | assignR (lv r : Ast.Expr) (ty : QualType) (q : C.Ptr) (f₁ : C.Footprint)

/-- The full expression of the context, with `e` in its hole. -/
def MemCtx.plug : MemCtx → C.RExpr → C.RExpr
  | .top, e => e
  | .assignR lv r ty q f₁, e => .op (.assign lv r) ty [.loc q f₁, e]

@[simp] theorem MemCtx.plug_top (e : C.RExpr) : MemCtx.top.plug e = e := rfl

@[simp] theorem MemCtx.plug_assignR (lv r : Ast.Expr) (ty : QualType) (q : C.Ptr) (f₁ : C.Footprint) (e : C.RExpr) :
    (MemCtx.assignR lv r ty q f₁).plug e = .op (.assign lv r) ty [.loc q f₁, e] := rfl

/-- The context is one of C's evaluation contexts. -/
theorem MemCtx.isCtx : ∀ W : MemCtx, IsCtx W.plug
  | .top => IsCtx.id
  | .assignR lv r ty q f₁ => by
    have := IsCtx.kid (.assign lv r) ty (kids := [.loc q f₁, C.RExpr.hole []]) (i := 1) (by simp)
    show IsCtx fun x => C.RExpr.op (.assign lv r) ty [.loc q f₁, x]
    simpa using this

/-- A value returned into the context's hole fills it (`C.PlugRet`). -/
theorem MemCtx.plugRet (W : MemCtx) (r r' : C.RExpr) : C.PlugRet (W.plug r) r r' (W.plug r') := by
  cases W with
  | top => exact .here
  | assignR lv rv ty q f₁ =>
    simpa using C.PlugRet.kid (n := .assign lv rv) (ty := ty) (kids := [.loc q f₁, r]) (i := 1) rfl .here

/-- A context is kept by `SeqEq` (the left operand of an assignment is a
location). -/
theorem MemCtx.seqEq (W : MemCtx) {x y : C.RExpr} (h : SeqEq (W.plug x) y) : ∃ y', y = W.plug y' ∧ SeqEq x y' := by
  cases W with
  | top => exact ⟨y, rfl, h⟩
  | assignR lv r ty q f₁ =>
    cases h with
    | op hs =>
      cases hs with
      | cons h₁ hs =>
        cases h₁
        cases hs with
        | cons h₂ hs => cases hs; exact ⟨_, rfl, h₂⟩

/-- A redex in the context's hole is one of the full expression (`C.Plug`). -/
theorem MemCtx.plug_of (W : MemCtx) {e r r' e' : C.RExpr} (h : C.Plug e r r' e') : C.Plug (W.plug e) r r' (W.plug e') :=
  Plug.trans (W.isCtx e e') h

section
variable (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps)

/-- **The lowered code after a call returned in memory in its context**
(`post`), before `endFull`. The call's temporaries run from `n` to `n'`,
and its result temporary is `n' - 1`. For an assignment, the code is the
`copy` of the result object's bytes, zero at the structure's padding
bytes (`Compile.aggPad`), to the destination's address `aa`. `aa`
evaluates to the designator's address `q` while the temporaries below
`n` are kept. -/
inductive MemCtxAt : MemCtx → Nat → Nat → List St → Prop
  | top {n n'} : MemCtxAt .top n n' []
  | assignR {lv r ty q f₁ aa k sz n p} : lv.ty.ty = .composite k → lv.ty.quals.volatile = false → AggCopy X k sz →
      (∃ fn args fty gen rty rc rl, r = .mk (.call fn args fty gen) rty rc rl) → n ≤ p →
      (∀ ρ', AgreeBelow n ρ ρ' → aa.eval G ρ' = some (.ptr q)) →
      MemCtxAt (.assignR lv r ty q f₁) n (p + 1)
        [.instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))]

end

/-- After an assignment's call, its result object `bt` is the full
expression's only temporary, and the call's result temporary `p` holds
its address. -/
def MemPtrAt (ρ : Cfg.Temps) (bs : List C.BlockId) : List St → Prop
  | [.instr (.copy _ (.temp p) _ _)] => ∃ bt, bs = [bt] ∧ ρ ⟨.ptr, p⟩ = .ptr (.blk bt 0 .whole)
  | _ => True

/-- **A suspended full expression of a call returned in memory**
(`FrameRAt.internalMem`, `FrameRAt.pendingMem`): its context with the
call's hole, the code `post` after the call (`MemCtxAt`, for the
caller's temporaries `ρ`), and the result object (`MemPtrAt`). -/
def MemHoleAt (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (bs : List C.BlockId) (e : C.RExpr) (post : List St) : Prop :=
  ∃ W fp n n', e = W.plug (.hole fp) ∧ MemCtxAt X G ρ W n n' post ∧ MemPtrAt ρ bs post

/-- **The returned value of a call returned in memory, against the code
after it** (`MemCtxAt`). For an assignment's `copy` from temporary `p`,
a structure value `.agg bs'` is the bytes of the result object `bt`,
whose address `p` holds. `bt` is the full expression's only temporary,
an object with no declared type. A value of another shape asks nothing:
C's assignment of it has no step (`Red.assignAgg` asks a structure
value). -/
def MemValAt (ρ : Cfg.Temps) (m : C.Mem) (bs : List C.BlockId) : List St → C.Val → Prop
  | [.instr (.copy _ (.temp p) _ _)], v => ∀ bs', v = .agg bs' → ∃ bt blk, bs = [bt] ∧
      ρ ⟨.ptr, p⟩ = .ptr (.blk bt 0 .whole) ∧ m.blocks bt = some blk ∧ blk.kind = .object true ∧ blk.ty = .untyped ∧
      bs'.length = blk.size ∧ bs' = C.Mem.getBytes blk 0 bs'.length
  | _, _ => True

/-- **The full expression of a call returned in memory, against the code
after the call** (`MSAt.memExpr`): a returned value is of `MemValAt`;
while the call's operands are evaluated, an assignment's full expression
has no temporaries yet (its call's result object, allocated at the call,
is its only one, `C.ExprCont.addTmp`). While the caller is suspended in
the call, the frame relation's `MemHoleAt` holds instead. -/
def MemEAt (ρ : Cfg.Temps) (m : C.Mem) (bs : List C.BlockId) (post : List St) : C.RExpr → Prop
  | .val v _ => MemValAt ρ m bs post v
  | _ => post = [] ∨ bs = []

/-- A value no structure or union satisfies `MemValAt` at any context. -/
theorem memValAt_of_notAgg {ρ : Cfg.Temps} {m : C.Mem} {bs : List C.BlockId} {post : List St} {v : C.Val}
    (h : ∀ bs', v ≠ .agg bs') : MemValAt ρ m bs post v := by
  unfold MemValAt; split
  · intro bs' hv; exact absurd hv (h bs')
  · trivial

/-- A context's code after the call, then the full expression's end, is
at no ordinary call (`MemMRAt.not_call`'s premise). -/
theorem MemCtxAt.not_call {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {W n n' post} (h : MemCtxAt X G ρ W n n' post)
    (L : List St) {dst f sig args} : ∀ r, post ++ .endFull :: L ≠ .instr (.call dst f sig args) :: r := by
  cases h <;> simp

/-- Freeing blocks keeps every block's contents, kind, declared type
and size (`Mem.free` marks a block dead only). -/
theorem freeAll_keep : ∀ (bs : List C.BlockId) (m : C.Mem) {b : C.BlockId} {blk : C.Block}, m.blocks b = some blk →
    ∃ blk', (m.freeAll bs).blocks b = some blk' ∧ blk'.contents = blk.contents ∧ blk'.kind = blk.kind ∧
      blk'.ty = blk.ty ∧ blk'.size = blk.size
  | [], _, _, blk, h => ⟨blk, h, rfl, rfl, rfl, rfl⟩
  | x :: bs, m, b, blk, h => by
    simp only [C.Mem.freeAll]
    split
    · rename_i blkx hx
      by_cases hb : b = x
      · subst hb
        rw [h] at hx; cases hx
        obtain ⟨blk', h', hc, hk, ht, hs⟩ := freeAll_keep bs (m.free b blk) (b := b)
          (blk := { blk with alive := false, died := some m.clock }) (by simp [C.Mem.free, C.Mem.update])
        exact ⟨blk', h', hc, hk, ht, hs⟩
      · exact freeAll_keep bs (m.free x blkx) (by simp [C.Mem.free, C.Mem.update, hb, h])
    · exact freeAll_keep bs m h

theorem MemCtxAt.agree {X : ECtx} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {W n n' post} (h : MemCtxAt X G ρ W n n' post)
    {lo : Nat} (hlo : n ≤ lo) (hag : AgreeBelow lo ρ ρ') : MemCtxAt X G ρ' W n n' post := by
  cases h with
  | top => exact .top
  | assignR hk hv hc hr hp ha =>
    exact .assignR hk hv hc hr hp fun ρ'' h'' => ha ρ'' fun x hx => (hag x (by omega)).trans (h'' x hx)

/-- A context is kept by setting the call's result temporary (`q`, at
the end of the call's code; `Lc.Act.withRes`). -/
theorem MemCtxAt.set {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {W n q post} (h : MemCtxAt X G ρ W n (q + 1) post)
    (v : C.Val) : MemCtxAt X G (ρ.set ⟨.ptr, ⟨q⟩⟩ v) W n (q + 1) post := by
  cases h with
  | top => exact .top
  | assignR hk hv hc hr hp ha =>
    refine (MemCtxAt.assignR hk hv hc hr hp ha).agree (Nat.le_refl _) fun x hx => ?_
    simp only [Cfg.Temps.set]
    split
    · next h => subst h; simp at hx; omega
    · rfl

/-- The result temporary of a call holds its result object, the full
expression's only temporary for an assignment (`MemPtrAt`). -/
theorem MemCtxAt.ptr {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {W n q post} {bs : List C.BlockId}
    (h : MemCtxAt X G ρ W n (q + 1) post) (hpe : post = [] ∨ bs = []) (bt : C.BlockId) :
    MemPtrAt (ρ.set ⟨.ptr, ⟨q⟩⟩ (.ptr (.blk bt 0 .whole))) (bs ++ [bt]) post := by
  cases h with
  | top => trivial
  | assignR =>
    rcases hpe with h | rfl
    · cases h
    · exact ⟨bt, rfl, by simp [Cfg.Temps.set]⟩

/-- A context's code at a returned call: its first temporary no later
than its last (`MemMRAt.done`'s premise). -/
theorem MemCtxAt.done {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {W n n' post} (h : MemCtxAt X G ρ W n n' post) :
    ∃ n₁, n₁ ≤ n' ∧ MemCtxAt X G ρ W n₁ n' post := by
  cases h with
  | top => exact ⟨0, Nat.zero_le _, .top⟩
  | assignR hk hv hc hr hp ha => exact ⟨_, by omega, .assignR hk hv hc hr hp ha⟩

/-- A context's code is none exactly at `MemCtx.top`. -/
theorem MemCtxAt.top_iff {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {W n n' post} (h : MemCtxAt X G ρ W n n' post) :
    W = .top ↔ post = [] := by
  cases h with
  | top => simp
  | assignR => simp

end VerifiedCC.Proof.Lower
