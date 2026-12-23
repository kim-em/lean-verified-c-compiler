/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.Start
import TrackerTheorems.Ptrdiff.PrintSpec

/-!
# `find`'s specification, as `main`'s proof uses it

`find(p, end, v)` scans from `p` to `end` for the first element equal
to `v`:

    static int *find(int *p, int *end, int v) {
      while (p != end && *p != v)
        p++;
      return p;
    }

The definition in the frozen AST (`fdDecl`, `fdBody`, its body's parts
with their shapes, `fdBody_body`, by evaluation), and the statement of
what `main`'s proof assumes of it (`FindSpec`), not its proof: from
`find`'s entry for `main`'s call `find(table, end, v)`, its parameters
`p`, `end` and `v` in three fresh cells at the caller's `m.next`,
`m.next + 1` and `m.next + 2` (in the activation `fdAct`) holding the
start of `table`'s block `bt`, the pointer 48 bytes on (one past its
last element) and `v` (`FindFrame`, which the frame of any binding of
the parameters meets), with `table`'s block holding the table
(`TableBlock`), every execution returns the pointer `4 * scan v` bytes
into the block (`Output.lean`'s `scan`: the first element equal to
`v`, or the one-past pointer), silently, in any activation of `find`,
the caller's memory, once the frame's blocks die at the return, kept
but for the placement constraints its comparisons of pointers record
(`KeepsP`), and sound.

What the proof may assume of the link: `FdLink` (unit `u` defines
`find`, whose block is `bf`); its block alive is `FindBlock`.
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The definition -/

/-- `int *`. -/
abbrev tP : QualType := .mk (.pointer tI) {} none

/-- `find`'s type, `int *(int *, int *, int)`, with a prototype. -/
abbrev fdFty : FunType := .mk tP [tP, tP, tI] false true

theorem access_tP {es : Array LeanCFrontend.Ast.EnumInfo} {L : Linked} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tP = some (.ptr, 8) := by
  rw [hT]; rfl

theorem access_tI {es : Array LeanCFrontend.Ast.EnumInfo} {L : Linked} (hT : L.target = Target.x86_64_linux) :
    accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl

/-- `find`'s declaration. -/
def fdDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "find")).get!

/-- `find`'s body. -/
def fdBody : FunctionBody := fdDecl.body.get!

theorem fdDecl_body : fdDecl.body = some fdBody := by rfl
theorem fdDecl_type : fdDecl.type = fdFty := by rfl
theorem fdDecl_variadic : fdDecl.type.variadic = false := by rfl
theorem fdBody_hasVolParam : hasVolParam fdBody = false := by rfl
theorem fdDecl_noreturn (L : Linked) : ¬ L.NoreturnFn fdDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show fdDecl.noreturn = false by rfl, show fdDecl.linkage = .internal by rfl] at h

theorem fdBody_names : fdBody.params.toList.map (·.var.name) = ["p", "end", "v"] := by rfl

theorem fdBody_incoming :
    fdBody.params.toList.map (·.incoming.ty.nonAtomic) = [.pointer tI, .pointer tI, .int .int] := by rfl

/-- `find`'s activation, its parameters `p`, `end` and `v` in the blocks
`b`, `b + 1` and `b + 2`. -/
abbrev fdAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u fdDecl fdBody) ["p", "end", "v"] b

/-! ### The body -/

/-- The rvalue of the pointer parameter `x` (`p` or `end`). -/
abbrev rdP (x : String) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tP .lvalue l₁) false false []) tP .rvalue l₂

/-- The rvalue of the `int` parameter `v`. -/
abbrev rdV (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "v")) tI .lvalue l₁) false false []) tI .rvalue l₂

/-- `p != end`. -/
abbrev neEnd (l : List SrcPos) : Expr :=
  .mk (.cmp .ne .pointer (rdP "p" l[0]! l[1]!) (rdP "end" l[2]! l[3]!) false) tI .rvalue l[4]!

/-- `*p`, read. -/
abbrev rdStar (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (rdP "p" l[0]! l[1]!) false) tI .lvalue l[2]!) false false []) tI .rvalue l[3]!

/-- `*p != v`. -/
abbrev neV (l : List SrcPos) : Expr :=
  .mk (.cmp .ne (.signed 32) (rdStar l) (rdV l[4]! l[5]!) false) tI .rvalue l[6]!

/-- `p != end && *p != v`. -/
abbrev fdCond (l₁ l₂ : List SrcPos) (l : SrcPos) : Expr := .mk (.logAnd (neEnd l₁) (neV l₂)) tI .rvalue l

/-- `p++;`. -/
abbrev incP (l₁ l₂ : SrcPos) : Stmt :=
  .expr (.mk (.ptrIncDec false true (.mk (.var (.local "p")) tP .lvalue l₁) 4) tP .rvalue l₂)

/-- **`find`'s body**: the loop, then `return p;`, in a block with no
declarations. -/
theorem fdBody_body : ∃ (l₁ l₂ : List SrcPos) (l a b c d : SrcPos),
    fdBody.body = .block #[] #[.while (fdCond l₁ l₂ l) (incP a b), .ret (some (rdP "p" c d))] :=
  ⟨[_, _, _, _, _], [_, _, _, _, _, _, _], _, _, _, _, _, rfl⟩

/-! ### What the proof assumes -/

/-- **What the proof of `find` assumes of the link**: unit `u` defines
`find`, whose block is `bf`, with its type and parameter types
compatible with themselves (what a call of it checks). That the block
is live is `FindBlock`'s. -/
structure FdLink (L : Linked) (u bf : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "find" = some (fdDecl, fdBody)
  compat : L.CompatTy u u (.function fdDecl.type) (.function fdFty)
  argCompatP : L.CompatTy u u (.pointer tI) (.pointer tI)
  argCompatI : L.CompatTy u u (.int .int) (.int .int)
  resolve : L.resolve u "find" = some bf

/-- `find`'s block, live, in `m`. -/
abbrev FindBlock (u : Nat) (bf : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "find"

/-- **`find`'s frame**: the memory `M` at its entry has the blocks of
the caller's `m` below `m.next` as in `m`, and three cells at `m.next`,
`m.next + 1` and `m.next + 2`: the pointer parameters `p` and `end`,
eight-byte cells aligned to 8 holding `p` and `q`, and the `int`
parameter `v`, holding `v`. `M.next` is `m.next + 3`, the clock is no
earlier, every other field is as in `m`, and every block from `m.next`
on is private (not shared, not exposed). -/
structure FindFrame (m M : Mem) (p q : Ptr) (v : Int) : Prop where
  next : M.next = m.next + 3
  old : ∀ c, c < m.next → M.blocks c = m.blocks c
  clock_le : m.clock ≤ M.clock
  rest : { M with blocks := m.blocks, next := m.next, clock := m.clock } = m
  fresh : VerifiedCC.Logic.Mem.Fresh m
  pCell : CellAt M m.next 8 8
  pVal : ptrCellAt M m.next 0 8 = some p
  eCell : CellAt M (m.next + 1) 8 8
  eVal : ptrCellAt M (m.next + 1) 0 8 = some q
  vVal : cellVal M (m.next + 2) 4 true 4 = some v
  priv : ∀ c blk, m.next ≤ c → M.blocks c = some blk → blk.shared = false ∧ blk.exposed = false

/-! ### The frame of the binding -/

/-- **`find`'s parameters**: `p` and `end` pointers, `v` an `int`. -/
theorem fdBody_params : ∃ p₁ p₂ p₃, fdBody.params.toList = [p₁, p₂, p₃] ∧ PtrParam Target.x86_64_linux p₁ ∧
    PtrParam Target.x86_64_linux p₂ ∧ IntParam Target.x86_64_linux p₃ 4 true :=
  ⟨_, _, _, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl,
    PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

/-- **The memory at `find`'s entry** from the caller's `m`: its
parameters' cells pushed (`pushArgs`), holding `p`, `q` and `v`. -/
abbrev fdEntry (L : Linked) (u : Nat) (m : Mem) (p q : Ptr) (v : Int) : Mem :=
  pushArgs (L.declTy u) m fdBody.params.toList [.ptr p, .ptr q, .int v]

theorem fdArgs_fit {T : Target} (hT : T = Target.x86_64_linux) {p q : Ptr} {v : Int} (hv : Fits true 4 v) :
    ArgsFit T fdBody.params.toList [.ptr p, .ptr q, .int v] := by
  subst hT
  obtain ⟨p₁, p₂, p₃, he, h₁, h₂, h₃⟩ := fdBody_params
  rw [he]; exact .ptr h₁ (.ptr h₂ (.int h₃ hv .nil))

theorem memOK_fdEntry {L : Linked} {u : Nat} {m : Mem} (h : MemOK m) (p q : Ptr) {v : Int} (hv : Fits true 4 v) :
    MemOK (fdEntry L u m p q v) := MemOK.pushArgs (fdArgs_fit rfl hv) h

/-- **The binding's frame is `FindFrame`'s**: `find`'s entry memory from
a sound `m` meets it. -/
theorem findFrame_fdEntry {L : Linked} {u : Nat} {m : Mem} (hok : MemOK m) (p q : Ptr) {v : Int} (hv : Fits true 4 v) :
    FindFrame m (fdEntry L u m p q v) p q v := by
  have hargs := fdArgs_fit (p := p) (q := q) rfl hv
  have hp := pushArgs_pushed (dt := L.declTy u) hargs m
  have hokM := memOK_fdEntry (L := L) (u := u) hok p q hv
  obtain ⟨p₁, p₂, p₃, he, h₁, h₂, h₃⟩ := fdBody_params
  have hM : fdEntry L u m p q v = pushCell (pushPtr (pushPtr m (L.declTy u p₁.var.type) p) (L.declTy u p₂.var.type) q) 4
      (L.declTy u p₃.var.type) v := by
    simp only [fdEntry, he, pushArgs, pushVal, h₃.var.align]
  have hn2 : (pushPtr (pushPtr m (L.declTy u p₁.var.type) p) (L.declTy u p₂.var.type) q).next = m.next + 2 := by simp only [pushPtr_next]
  refine ⟨hp.next, hp.old, by rw [hp.clock]; omega, ?_, hok.fresh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := hp.rest
    conv => rhs; rw [← e]
    rw [hp.ext]
  · rw [hM]; unfold CellAt
    have h1 : m.next ≠ (pushPtr (pushPtr m (L.declTy u p₁.var.type) p) (L.declTy u p₂.var.type) q).next := by
      rw [hn2]; simp
    have h2 : m.next ≠ (pushPtr m (L.declTy u p₁.var.type) p).next := by rw [pushPtr_next]; simp
    rw [pushCell_blocks_ne h1, pushPtr_blocks_ne h2]
    exact pushPtr_cellAt m _ p (tyVolFree_declared h₁.var.obj.noVol h₁.var.obj.noComp)
      (tyConstFree_declared h₁.var.obj.noConst h₁.var.obj.noComp)
  · simpa using (pushArgs_ptr (dt := L.declTy u) hargs m 0 (by simp) rfl).1
  · rw [hM]; unfold CellAt
    have h1 : m.next + 1 ≠ (pushPtr (pushPtr m (L.declTy u p₁.var.type) p) (L.declTy u p₂.var.type) q).next := by
      rw [hn2]; simp
    rw [pushCell_blocks_ne h1]
    have := pushPtr_cellAt (pushPtr m (L.declTy u p₁.var.type) p) (L.declTy u p₂.var.type) q
      (tyVolFree_declared h₂.var.obj.noVol h₂.var.obj.noComp)
      (tyConstFree_declared h₂.var.obj.noConst h₂.var.obj.noComp)
    rwa [pushPtr_next] at this
  · exact (pushArgs_ptr (dt := L.declTy u) hargs m 1 (by simp) rfl).1
  · have hargs' : ArgsFit Target.x86_64_linux [p₁, p₂, p₃] [.ptr p, .ptr q, .int v] := .ptr h₁ (.ptr h₂ (.int h₃ hv .nil))
    have := pushArgs_cell (dt := L.declTy u) hargs' m 2 (by simp) rfl h₃
    simpa [fdEntry, he] using this
  · intro c blk hc hb
    by_cases hlt : c < m.next + 3
    · obtain ⟨blk', hb', hs, hx, -⟩ := hp.new c hc (by simpa using hlt)
      rw [hb] at hb'; cases hb'; exact ⟨hs, hx⟩
    · have := hokM.fresh c (by rw [hp.next]; simpa using hlt)
      rw [hb] at this; cases this

/-! ### The specification -/

/-- **`find(table, table + 12, v)` returns `table + scan v`** (module
documentation): for the link and environment `L`, `E`, from `find`'s
entry, its parameters bound on the caller's sound `m` (`fdEntry`, which
meets `FindFrame`: `findFrame_fdEntry`) with `p` the start of `table`'s
block `bt`, `end` 48 bytes on, and an `int` `v`, `bt` holding the table
in `m` (`TableBlock`), a silent segment (`Exec`: `find` makes no event)
to its return of the pointer `4 * scan v` bytes into `bt`, in any
activation of `find` (`a'.fn = fdDecl`) and continuation `k` (the
body's blocks, whose scopes `k.scopes` die at the return), the pointer
passable, and, once the scopes are freed (`m₂.freeAll k.scopes`, what
the return's step continues in), `m` kept but for the placement
constraints (`KeepsP`) and the memory sound, from which the
continuation goes on. -/
def FindSpec (L : Linked) (E : EnvSpec) (u bt : Nat) : Prop :=
  ∀ {Q : State → Prop} (v : Int) (m : Mem) (log : List Event) (stk : List Frame),
    MemOK m → Fits true 4 v → TableBlock bt m →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = fdDecl → Passable m₂ (.ptr (.blk bt (4 * scan v) .whole)) →
      KeepsP m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.ptr (.blk bt (4 * scan v) .whole)) k a' stk m₂)) →
    Exec L E log Q
      (.stmt fdBody.body (.endBlock (List.range' m.next 3) .stop) (fdAct u m.next) stk
        (fdEntry L u m (.blk bt 0 .whole) (.blk bt 48 .whole) v))

/-- **The hypothesis `main`'s proof takes**: `find`'s specification
holds of every link with `FdLink`, in every environment. -/
abbrev FindSpecOK : Prop := ∀ {L : Linked} {E : EnvSpec} {u bf bt : Nat}, FdLink L u bf → FindSpec L E u bt

end TrackerTheorems.Ptrdiff
