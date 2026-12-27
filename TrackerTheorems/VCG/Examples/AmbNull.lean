/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbNull

/-!
# An ambiguous pointer against null: regressions

For `VCG/AmbNull.lean`:

* `b₂`'s address revealed (`Mem.PtrEq.known`): the outcome false, the
  comparison of the normal form by `Red.ptrEq` false too, under every
  recorded choice.
* both addresses unrevealed (`Mem.PtrEq.unknownNe`: every consistent
  placement puts a block at a positive address): the same.
* `b₁` dead: no outcome (the stated limit); with `b₁` alive, `b₂` alive
  and both address checks passing it is false.
* `p == NULL` by `c_val`, `p` read as the ambiguous pointer.
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbNullEx

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast

/-- `b₂`'s address revealed, 4096: `ptrEqVal` false, and `Mem.PtrEq` of
the normal form false under each choice (`Mem.PtrEq.known` when the
normal form is the ambiguous pointer or `.blk b₂ 0`). -/
example {m : Mem} {b₁ b₂ : BlockId} {k₁ k₂ : Block} {i : Nat} (hb₁ : m.blocks b₁ = some k₁) (hb₂ : m.blocks b₂ = some k₂)
    (ha₁ : k₁.alive = true) (ha₂ : k₂.alive = true) (hx₁ : k₁.addr = some 4000) (hz₁ : k₁.size = 96)
    (hx₂ : k₂.addr = some 4096) :
    ptrEqVal m (.amb b₁ b₂ i .whole) (.addr 0) = some false ∧
      ∀ c : Option Bool, m.PtrEq ({ m with ambChoice := fun _ => c }.norm (.amb b₁ b₂ i .whole)) (.addr 0) false := by
  have h₁ : m.isAlive b₁ := ⟨_, hb₁, ha₁⟩
  have h₂ : m.isAlive b₂ := ⟨_, hb₂, ha₂⟩
  have hn₁ : nonNullB m b₁ (m.blockSize b₁) = true := by simp [nonNullB, Mem.blockSize, hb₁, hx₁, hz₁]
  have hn₂ : nonNullB m b₂ 0 = true := by simp [nonNullB, hb₂, hx₂]
  exact ⟨pe_ambNullR h₁ h₂ hn₁ hn₂, fun c => ptrEq_ambNull (m₁ := { m with ambChoice := fun _ => c }) rfl h₁ h₂ hn₁ hn₂⟩

/-- Both addresses unrevealed: `nonNullB` holds by itself, the outcome
false (`Mem.PtrEq.unknownNe`: no consistent placement puts a block's base
at 0). -/
example {m : Mem} {b₁ b₂ : BlockId} {k₁ k₂ : Block} {i : Nat} (hb₁ : m.blocks b₁ = some k₁) (hb₂ : m.blocks b₂ = some k₂)
    (ha₁ : k₁.alive = true) (ha₂ : k₂.alive = true) (hx₁ : k₁.addr = none) (hx₂ : k₂.addr = none) :
    m.PtrEq (m.norm (.amb b₁ b₂ i .whole)) (.addr 0) false := by
  have hn₁ : nonNullB m b₁ (m.blockSize b₁) = true := by simp [nonNullB, hb₁, hx₁]
  have hn₂ : nonNullB m b₂ 0 = true := by simp [nonNullB, hb₂, hx₂]
  exact ptrEq_ambNull rfl ⟨_, hb₁, ha₁⟩ ⟨_, hb₂, ha₂⟩ hn₁ hn₂

/-- `b₁` dead: no outcome (the stated limit). -/
example {m : Mem} {b₁ b₂ : BlockId} {i : Nat} (hd : m.aliveB b₁ = false) :
    ptrEqVal m (.amb b₁ b₂ i .whole) (.addr 0) = none := by
  simp [ptrEqVal, ambNonNullB, hd]

/-- `p == NULL` by `c_val`, `p` read as the ambiguous pointer, in a
memory with a consistent placement. -/
example {X : Ctx} {m : Mem} {a n : Ast.Expr} {b₁ b₂ : BlockId} {i : Nat} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hok : MemOK m) (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂)
    (ha : ptrVal X m a = some (.amb b₁ b₂ i .whole)) (hn : ptrVal X m n = some (.addr 0)) :
    condVal X m (.mk (.cmp .eq .pointer a n false) ty cat loc) = some 0 := by
  have := hok.nonNullB b₁ (m.blockSize b₁)
  have := hok.nonNullB b₂ 0
  rw [show condVal X m (.mk (.cmp .eq .pointer a n false) ty cat loc) = some _ by c_val]; rfl

/-! ### An ambiguous pointer as an operand of `!`, `&&` or `||`

canonio.c:70, `if (!g || !h || !lab || !ptn || !orbits) return 1;`, each
a fresh `malloc` result. In the model a successful `malloc` result can be
ambiguous (`OfAbi.ptr`, `Mem.IntToPtr.two`): when the new block begins
where another exposed live block ends. -/

/-- `int`. -/
abbrev intT : QualType := .mk (.int .int) {} none

/-- The truth `Red.logNot` takes is true under every recorded choice,
with both candidates live: `Mem.norm` gives the ambiguous pointer,
`.blk b₁ (blockSize b₁)` or `.blk b₂ 0`, each true. -/
example {m : Mem} {b₁ b₂ : BlockId} {i : Nat} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (c : Option Bool) :
    truth { m with ambChoice := fun _ => c } (.ptr (.amb b₁ b₂ i .whole)) = some true :=
  truth_ptr (m := { m with ambChoice := fun _ => c }) (ptv_amb (m := { m with ambChoice := fun _ => c }) h₁ h₂)

/-- `b₁` dead: `ptrTruthVal` gives none (the stated limit; `truth` may
still give one, by the recorded choice). -/
example {m : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (hd : m.aliveB b₁ = false) :
    ptrTruthVal m (.amb b₁ b₂ i s) = none := by
  simp [ptrTruthVal, hd]

/-- `b₂` dead: `ptrTruthVal` gives none too. -/
example {m : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (hd : m.aliveB b₂ = false) :
    ptrTruthVal m (.amb b₁ b₂ i s) = none := by
  simp [ptrTruthVal, hd]

/-- `!g`, `g` read as an ambiguous pointer with both candidates live, by
`c_val`: 0. -/
example {X : Ctx} {m : Mem} {g : Ast.Expr} {b₁ b₂ : BlockId} {i : Nat} {q : QualType} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (hty : g.ty.ty = .pointer q)
    (hg : ptrVal X m g = some (.amb b₁ b₂ i .whole)) :
    condVal X m (.mk (.logNot g) ty cat loc) = some 0 := by
  have : ptrDst g.ty.ty = true := by simp [hty, ptrDst]
  rw [show condVal X m (.mk (.logNot g) ty cat loc) = some _ by c_val]
  rfl

/-- `!g || !h`, canonio's shape, `g` ambiguous and `h` into a live block,
by `c_val`: 0. -/
example {X : Ctx} {m : Mem} {g h : Ast.Expr} {b₁ b₂ b : BlockId} {i o : Nat} {q : QualType} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (hb : m.isAlive b)
    (htg : g.ty.ty = .pointer q) (hth : h.ty.ty = .pointer q)
    (hg : ptrVal X m g = some (.amb b₁ b₂ i .whole)) (hh : ptrVal X m h = some (.blk b o .whole)) :
    condVal X m (.mk (.logOr (.mk (.logNot g) intT .rvalue loc) (.mk (.logNot h) intT .rvalue loc)) ty cat loc) =
      some 0 := by
  have : ptrDst g.ty.ty = true := by simp [htg, ptrDst]
  have : ptrDst h.ty.ty = true := by simp [hth, ptrDst]
  rw [show condVal X m (.mk (.logOr (.mk (.logNot g) intT .rvalue loc) (.mk (.logNot h) intT .rvalue loc)) ty cat
    loc) = some _ by c_val]
  rfl

/-- `g && h`, both ambiguous with their candidates live, by `c_val`: 1
(the right operand evaluated, C17 6.5.13p3-4). -/
example {X : Ctx} {m : Mem} {g h : Ast.Expr} {b₁ b₂ c₁ c₂ : BlockId} {i j : Nat} {q : QualType} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (k₁ : m.isAlive c₁) (k₂ : m.isAlive c₂)
    (htg : g.ty.ty = .pointer q) (hth : h.ty.ty = .pointer q)
    (hg : ptrVal X m g = some (.amb b₁ b₂ i .whole)) (hh : ptrVal X m h = some (.amb c₁ c₂ j .whole)) :
    condVal X m (.mk (.logAnd g h) ty cat loc) = some 1 := by
  have : ptrDst g.ty.ty = true := by simp [htg, ptrDst]
  have : ptrDst h.ty.ty = true := by simp [hth, ptrDst]
  rw [show condVal X m (.mk (.logAnd g h) ty cat loc) = some _ by c_val]
  rfl

/-- `g || r`, `g` ambiguous with its candidates live and `r` with no
value: 1 (`r` skipped, C17 6.5.14p4). -/
example {X : Ctx} {m : Mem} {g r : Ast.Expr} {b₁ b₂ : BlockId} {i : Nat} {q : QualType} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (htg : g.ty.ty = .pointer q)
    (hg : ptrVal X m g = some (.amb b₁ b₂ i .whole)) :
    condVal X m (.mk (.logOr g r) ty cat loc) = some 1 := by
  have : ptrDst g.ty.ty = true := by simp [htg, ptrDst]
  rw [show condVal X m (.mk (.logOr g r) ty cat loc) = some _ by c_val]

/-- `n || g`, `n` null and `g` ambiguous with its candidates live: 1
(`g` evaluated, C17 6.5.14p3). -/
example {X : Ctx} {m : Mem} {n g : Ast.Expr} {b₁ b₂ : BlockId} {i : Nat} {q : QualType} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (htn : n.ty.ty = .pointer q)
    (htg : g.ty.ty = .pointer q) (hn : ptrVal X m n = some (.addr 0))
    (hg : ptrVal X m g = some (.amb b₁ b₂ i .whole)) :
    condVal X m (.mk (.logOr n g) ty cat loc) = some 1 := by
  have : ptrDst n.ty.ty = true := by simp [htn, ptrDst]
  have : ptrDst g.ty.ty = true := by simp [htg, ptrDst]
  rw [show condVal X m (.mk (.logOr n g) ty cat loc) = some _ by c_val]
  rfl

/-- `!g || !h`, both ambiguous (distinct candidate pairs and
identifiers), their candidates live: 0. -/
example {X : Ctx} {m : Mem} {g h : Ast.Expr} {b₁ b₂ c₁ c₂ : BlockId} {i j : Nat} {q : QualType} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (k₁ : m.isAlive c₁) (k₂ : m.isAlive c₂)
    (htg : g.ty.ty = .pointer q) (hth : h.ty.ty = .pointer q)
    (hg : ptrVal X m g = some (.amb b₁ b₂ i .whole)) (hh : ptrVal X m h = some (.amb c₁ c₂ j .whole)) :
    condVal X m (.mk (.logOr (.mk (.logNot g) intT .rvalue loc) (.mk (.logNot h) intT .rvalue loc)) ty cat loc) =
      some 0 := by
  have : ptrDst g.ty.ty = true := by simp [htg, ptrDst]
  have : ptrDst h.ty.ty = true := by simp [hth, ptrDst]
  rw [show condVal X m (.mk (.logOr (.mk (.logNot g) intT .rvalue loc) (.mk (.logNot h) intT .rvalue loc)) ty cat
    loc) = some _ by c_val]
  rfl

/-- `!g || !h`, `g` ambiguous with its candidates live and `h` null: 1
(the right operand evaluated and true). -/
example {X : Ctx} {m : Mem} {g h : Ast.Expr} {b₁ b₂ : BlockId} {i : Nat} {q : QualType} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂)
    (htg : g.ty.ty = .pointer q) (hth : h.ty.ty = .pointer q)
    (hg : ptrVal X m g = some (.amb b₁ b₂ i .whole)) (hh : ptrVal X m h = some (.addr 0)) :
    condVal X m (.mk (.logOr (.mk (.logNot g) intT .rvalue loc) (.mk (.logNot h) intT .rvalue loc)) ty cat loc) =
      some 1 := by
  have : ptrDst g.ty.ty = true := by simp [htg, ptrDst]
  have : ptrDst h.ty.ty = true := by simp [hth, ptrDst]
  rw [show condVal X m (.mk (.logOr (.mk (.logNot g) intT .rvalue loc) (.mk (.logNot h) intT .rvalue loc)) ty cat
    loc) = some _ by c_val]
  rfl

end VerifiedCC.Logic.VCG.Examples.AmbNullEx
