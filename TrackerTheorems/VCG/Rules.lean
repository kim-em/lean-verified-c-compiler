/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Arrays
import TrackerTheorems.VCG.CondEval
import TrackerTheorems.VCG.IncCmpV
import TrackerTheorems.VCG.Attr

/-!
# Statements over the symbolic frame

The rules of `VerifiedCCLogic/Rules.lean` restated over `Fr`: each one
that changes the memory hands its continuation the frame in an arbitrary
memory (`∀ M', Fr .. M' → ..`), so no memory term grows in the goal.

* `vcg_assign`, `vcg_init`: an assignment to, and an initialised
  declaration of, an integer local; `vcg_initNone`: a declaration with no
  initialiser, of an integer or pointer local, resets its slot.
* `vcg_block`, `vcg_end`: a block with objects opens a scope; its end
  closes it. `vcg_endNil` is the end of a block with none.
* `vcg_iteInc`: `if (++x op R)` (`exec_iteIncV`).
* `vcg_loop`: a loop cut at a statement, an invariant over ghost values
  `a`, the activation and the memory, and a measure of the ghost values.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {log : List Event} {Q : State → Prop} {m₀ : Mem} {A : Act}
  {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x = e;`** for an integer slot `x`. -/
theorem vcg_assign (hF : Fr L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} {l : SrcPos} (hlo : LayOK L A t (.int n sg al))
    {rhs : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M rhs = some v) {v' : Int} (hw : wrapInt sg n v = v')
    {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → Exec L E log Q (.stmt .null k A stk M')) :
    Exec L E log Q (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M) :=
  exec_assignStmt (hF.asg hl hlay hlo hv) (h _ (hw ▸ hF.store hl hlay v))

/-- The declaration facts of a local: its declaration, an integer of the
slot's layout, no composite, no bit-field, not `volatile`. -/
structure IntDecl (L : Linked) (A : Act) (x : String) (n : Nat) (sg : Bool) (al : Nat) : Prop where
  lv : ∃ lv, A.localVar x = some lv ∧ holdsComp lv.type.ty = false ∧
    bfSubobject L.target (L.comps A.unit) (L.enums A.unit) lv.type [] = none ∧
    accessOf L.target (L.enums A.unit) lv.type = some (.int n sg, al) ∧ lv.type.quals.volatile = false ∧
    objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n

theorem IntDecl.mk' {L : Linked} {A : Act} {x : String} {n : Nat} {sg : Bool} {al : Nat} {lv : LocalVar}
    (hlv : A.localVar x = some lv) (hc : holdsComp lv.type.ty = false)
    (hbf : bfSubobject L.target (L.comps A.unit) (L.enums A.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums A.unit) lv.type = some (.int n sg, al))
    (hvol : lv.type.quals.volatile = false)
    (hsz : objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n) : IntDecl L A x n sg al :=
  ⟨⟨lv, hlv, hc, hbf, hacc, hvol, hsz⟩⟩

/-- **`T x = e;`** for an integer slot `x`. -/
theorem vcg_init (hF : Fr L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) (hd : IntDecl L A x n sg al) {e : Ast.Expr} {v : Int}
    (hv : pureVal ⟨L, A⟩ M e = some v) {v' : Int} (hw : wrapInt sg n v = v')
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → Exec L E log Q (.stmt .null k A stk M')) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k A stk M) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  obtain ⟨lv, hlv, hc, hbf, hacc, hvol, -⟩ := hd.lv
  have hcell : CellAt M s.b n al := by
    have := (hF.base.slots s (by simpa [flat] using hs)).val; rw [hlay] at this; exact this.cellAt
  exact exec_init (hF.base.slots s (by simpa [flat] using hs)).loc hlv hc hbf hacc hvol hcell hv
    (h _ (hw ▸ hF.store hl hlay v))

/-- **`T x;`** for a slot `x`. -/
theorem vcg_initNone (hF : Fr L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {lv : LocalVar}
    {n : Nat} (hlv : A.localVar x = some lv) (hc : holdsComp lv.type.ty = false)
    (hn : objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n)
    (h : ∀ M', Fr L m₀ A (upd S x .undef) M' → Exec L E log Q (.stmt .null k A stk M')) :
    Exec L E log Q (.stmt (.init x #[]) k A stk M) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  exact exec_initNone (hF.base.slots s (by simpa [flat] using hs)).loc hlv hc hn fun M' hr => h _ (hF.reset hl hr)

theorem DeclsOK.nil' {L : Linked} {A : Act} : DeclsOK L A [] [] := trivial

/-- A scalar local of the layout `l`. -/
theorem DeclsOK.cons' {L : Linked} {A : Act} {x : String} {xs : List String} {l : Lay} {ds : List Lay} {lv : LocalVar}
    (hlv : A.localVar x = some lv) (ho : ObjVar L.target lv l.size) (hal : l.al = l.size)
    (hv : declVol ⟨L, A⟩ (.local x) = false) (h : DeclsOK L A xs ds) : DeclsOK L A (x :: xs) (l :: ds) :=
  ⟨⟨lv, hlv, by rw [hal]; exact ho.local _ _⟩, hv, h⟩

/-- **A block with objects**, of layouts `ds`: a scope opened. -/
theorem vcg_block (hF : Fr L m₀ A S M) {xs : Array String} {body : Array Stmt} {ds : List Lay}
    (hd : DeclsOK L A xs.toList ds) (hnd : xs.toList.Nodup) (hnew : ∀ s ∈ flat S, s.x ∉ xs.toList)
    (h : ∀ M', Fr L m₀ (bindFrom A xs.toList M.next) (⟨M.next, xs.toList.length, newSlots xs.toList ds M.next⟩ :: S) M' →
      Exec L E log Q (.stmt .null (.seq body.toList (.endBlock (List.range' M.next xs.toList.length) k))
        (bindFrom A xs.toList M.next) stk M')) :
    Exec L E log Q (.stmt (.block xs body) k A stk M) := by
  obtain ⟨M', hal, hF'⟩ := hF.alloc hd hnd hnew
  exact exec_block hal (h M' hF')

/-- **The end of a block**: its scope closed. -/
theorem vcg_end {c n : Nat} {τ : List Slot} (hF : Fr L m₀ A (⟨c, n, τ⟩ :: S) M)
    (h : ∀ M', Fr L m₀ A S M' → Exec L E log Q (.stmt .null k A stk M')) :
    Exec L E log Q (.stmt .null (.endBlock (List.range' c n) k) A stk M) :=
  exec_nullEnd (h _ hF.pop)

/-- **The end of a block with no objects.** -/
theorem vcg_endNil (h : Exec L E log Q (.stmt .null k A stk M)) :
    Exec L E log Q (.stmt .null (.endBlock [] k) A stk M) := exec_nullEnd h

/-- A slot's variable's block. -/
theorem FrB.refBlock (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) :
    VerifiedCC.Logic.refBlock ⟨L, A⟩ (.local x) = some s.b := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  exact (hF.base.slots s (by simpa [flat] using hs)).loc

/-- Two variables' slots are at two blocks. -/
theorem FrB.b_ne (hF : FrB heap L m₀ A S M) {x y : String} {s t : Slot} (hx : look S x = some s)
    (hy : look S y = some t) (hxy : x ≠ y) : t.b ≠ s.b := by
  obtain ⟨hs, rfl⟩ := lookL_mem hx
  obtain ⟨ht, rfl⟩ := lookL_mem hy
  intro hb
  exact hxy (congrArg Slot.x (slot_eq_of_b hF.base.nodup (by simpa [flat] using ht)
    (by simpa [flat] using hs) hb)).symm

/-- **A read of `y` keeps its values** once another slot `s` is stored. -/
theorem FrB.agreeRd (hF : FrB heap L m₀ A S M) {y : String} {s t : Slot} (hx : look S s.x = some s)
    (hy : look S y = some t) (hxy : s.x ≠ y) {n : Nat} {v : Int} {ty ty' : QualType} {l l' : SrcPos} {f₁ f₂ : Bool}
    {cat : ValueCat} :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local y)) ty .lvalue l) f₁ f₂ []) ty' cat l') →
      ValsAgree ⟨L, A⟩ (storeMem M s.b n v) M e₀ :=
  allSub_conv (va_rdVar (hF.refBlock hy) (storeMem_blocks_ne (hF.b_ne hx hy hxy))) (allSub_var va_var)

/-- **A read of `y` avoids another slot `s`'s block.** -/
theorem FrB.avoidRd (hF : FrB heap L m₀ A S M) {y : String} {s t : Slot} (hx : look S s.x = some s)
    (hy : look S y = some t) (hxy : s.x ≠ y) {ty ty' : QualType} {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat} :
    LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local y)) ty .lvalue l) f₁ f₂ []) ty' cat l') :=
  loadsAvoid_of (allSub_conv (la_rdVar (hF.refBlock hy) (hF.b_ne hx hy hxy))
    (allSub_var (la_other fun _ _ _ _ _ _ _ h => by cases h)))

/-- `FrB.agreeRd` with the slot's lookup by its name. -/
theorem FrB.agreeRd' (hF : FrB heap L m₀ A S M) {x y : String} {s t : Slot} (hx : look S x = some s)
    (hy : look S y = some t) (hxy : x ≠ y) {n : Nat} {v : Int} {ty ty' : QualType} {l l' : SrcPos} {f₁ f₂ : Bool}
    {cat : ValueCat} :
    ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local y)) ty .lvalue l) f₁ f₂ []) ty' cat l') →
      ValsAgree ⟨L, A⟩ (storeMem M s.b n v) M e₀ := by
  obtain ⟨_, rfl⟩ := lookL_mem hx; exact hF.agreeRd hx hy hxy

/-- `FrB.avoidRd` with the slot's lookup by its name. -/
theorem FrB.avoidRd' (hF : FrB heap L m₀ A S M) {x y : String} {s t : Slot} (hx : look S x = some s)
    (hy : look S y = some t) (hxy : x ≠ y) {ty ty' : QualType} {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat} :
    LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local y)) ty .lvalue l) f₁ f₂ []) ty' cat l') := by
  obtain ⟨_, rfl⟩ := lookL_mem hx; exact hF.avoidRd hx hy hxy

/-- **`if (++x op R) t else e`** for an integer slot `x` and a pure `R`
whose reads avoid `x`'s block, of the same values once `x` is stored;
the value compared is the converted result `r'` (`++x`) or the old `z`
(`x++`). -/
theorem vcg_iteInc (hF : Fr L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n r') M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n r' = v') {tS eS : Stmt}
    (ht : cmpRes o (if pre then r' else z) y ≠ 0 → ∀ M', Fr L m₀ A (upd S x (.int v')) M' →
      Exec L E log Q (.stmt tS k A stk M'))
    (he : cmpRes o (if pre then r' else z) y = 0 → ∀ M', Fr L m₀ A (upd S x (.int v')) M' →
      Exec L E log Q (.stmt eS k A stk M')) :
    Exec L E log Q (.stmt (.ite (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
      tyI catI locI) R fe') ty cat loc) tS eS) k A stk M) := by
  subst hzc hrc
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  let I : ICS := ICS.mk (.mk (.var (.local s.x)) t .lvalue l) pre inc kd ct fe tyI catI locI o kcm R fe' ty cat loc
    s.b n sg al z r kl y
  have hS : I.OK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact exec_iteIncV (S := I) hS (fun hz => ht hz _ hF') (fun hz => he hz _ hF')


/-! ### A function's entry -/

theorem ParamsOK.nil' {A : Act} : ParamsOK L A [] [] [] := trivial

theorem ParamsOK.consInt {A : Act} {p : Param} {ps : List Param} {x : Int} {vs : List Val} {ls : List Lay}
    {n : Nat} {sg : Bool} (hp : IntParam L.target p n sg) (hx : Fits sg n x)
    (hv : declVol ⟨L, A⟩ (.local p.var.name) = false) (h : ParamsOK L A ps vs ls) :
    ParamsOK L A (p :: ps) (.int x :: vs) (.int n sg n :: ls) := ⟨⟨n, sg, rfl, hp, hx⟩, hv, h⟩

theorem ParamsOK.consPtr {A : Act} {p : Param} {ps : List Param} {q : Ptr} {vs : List Val} {ls : List Lay}
    (hp : PtrParam L.target p) (hv : declVol ⟨L, A⟩ (.local p.var.name) = false) (h : ParamsOK L A ps vs ls) :
    ParamsOK L A (p :: ps) (.ptr q :: vs) (.ptr :: ls) := ⟨⟨rfl, hp⟩, hv, h⟩

/-- An x86-64 integer parameter, its size and signedness looked up. -/
theorem IntParam.x86' {p : Param} {k : IntKind} {an : Option String} {n : Nat} {sg : Bool}
    (ht : p.var.type = .mk (.int k) {} an) (hi : p.incoming.ty = .int k)
    (hk : x86Ints.find? (·.1 == k) = some (k, n, sg))
    (ha : p.var.align = n) : IntParam Target.x86_64_linux p n sg :=
  IntParam.x86 ht hi ha (List.mem_of_find?_eq_some hk)

/-- The parameters' slots, by their names. -/
def namedSlots : List String → List Val → List Lay → BlockId → List Slot
  | x :: xs, v :: vs, l :: ls, b => ⟨x, b, l, svOf v⟩ :: namedSlots xs vs ls (b + 1)
  | _, _, _, _ => []

theorem entrySlots_named : ∀ (ps : List Param) (vs : List Val) (ls : List Lay) (b : BlockId),
    entrySlots ps vs ls b = namedSlots (ps.map (·.var.name)) vs ls b
  | _ :: ps, _ :: vs, _ :: ls, b => by simp [entrySlots, namedSlots, entrySlots_named ps vs ls (b + 1)]
  | [], _, _, _ => by simp [entrySlots, namedSlots]
  | _ :: _, [], _, _ => by simp [entrySlots, namedSlots]
  | _ :: _, _ :: _, [], _ => by simp [entrySlots, namedSlots]

/-- **A function's entry**: its body from the memory with the arguments
pushed (`pushArgs`), in the activation `A` binding the parameters `xs`
from `m.next`, runs on the frame of the parameters' scope. -/
theorem vcg_entry {u : Nat} {m : Mem} {ps : List Param} {vs : List Val} {xs : List String} {A₀ : Act} {s : Stmt}
    (hok : MemOK m) (hn : ps.map (·.var.name) = xs) (hA : A = bindFrom A₀ xs m.next) (hnd : xs.Nodup)
    {ls : List Lay} (hp : ParamsOK L A ps vs ls)
    (h : ∀ M', Fr L m A [⟨m.next, vs.length, namedSlots xs vs ls m.next⟩] M' → Exec L E log Q (.stmt s k A stk M'))
    (hv : AmbJoin m (ValsAmb vs) := by amb_none) :
    Exec L E log Q (.stmt s k A stk (pushArgs (L.declTy u) m ps vs)) := by
  subst hA hn
  have hF := FrB.entry (heap := false) (u := u) (A₀ := A₀) hok hp hnd hv
  rw [entrySlots_named] at hF
  exact h _ hF

end

/-- **An activation of the function of `A₀`**: the same unit,
declaration and body (other fields, such as `va` or the result
destinations, may differ; `bindFrom` changes only the bindings). A loop's invariant states it of the
activation at the loop's head, which a block in the body changes. -/
structure SameFn (A₀ A : Act) : Prop where
  unit : A.unit = A₀.unit
  fn : A.fn = A₀.fn
  body : A.body = A₀.body

theorem SameFn.refl (A : Act) : SameFn A A := ⟨rfl, rfl, rfl⟩

theorem SameFn.symm {A₀ A : Act} (h : SameFn A₀ A) : SameFn A A₀ := ⟨h.unit.symm, h.fn.symm, h.body.symm⟩

/-- `SameFn` up to block bindings at either end. -/
theorem sameFn_bindFrom_left {A₀ A : Act} {xs : List String} {b : BlockId} :
    SameFn (VerifiedCC.Logic.bindFrom A₀ xs b) A ↔ SameFn A₀ A :=
  ⟨fun h => ⟨by simp [h.unit], by simp [h.fn], by simp [h.body]⟩,
   fun h => ⟨by simp [h.unit], by simp [h.fn], by simp [h.body]⟩⟩

theorem sameFn_bindFrom_right {A₀ A : Act} {xs : List String} {b : BlockId} :
    SameFn A₀ (VerifiedCC.Logic.bindFrom A xs b) ↔ SameFn A₀ A :=
  ⟨fun h => ⟨by simpa using h.unit, by simpa using h.fn, by simpa using h.body⟩,
   fun h => ⟨by simp [h.unit], by simp [h.fn], by simp [h.body]⟩⟩

theorem SameFn.bindFrom {A₀ A : Act} (h : SameFn A₀ A) (xs : List String) (b : BlockId) :
    SameFn A₀ (VerifiedCC.Logic.bindFrom A xs b) := ⟨by simp [h.unit], by simp [h.fn], by simp [h.body]⟩

theorem SameFn.localVar {A₀ A : Act} (h : SameFn A₀ A) (x : String) : A.localVar x = A₀.localVar x := by
  simp [Act.localVar, h.body]

theorem SameFn.declVol {A₀ A : Act} (h : SameFn A₀ A) (L : Linked) (x : String) :
    declVol ⟨L, A⟩ (.local x) = declVol ⟨L, A₀⟩ (.local x) := by
  simp [VerifiedCC.Logic.declVol, h.localVar]

/-- A block's bindings keep a local's volatility. -/
@[simp] theorem declVol_bindFrom (L : Linked) (A : Act) (xs : List String) (b : BlockId) (x : String) :
    declVol ⟨L, VerifiedCC.Logic.bindFrom A xs b⟩ (.local x) = declVol ⟨L, A⟩ (.local x) :=
  ((SameFn.refl A).bindFrom xs b).declVol L x

/-- A global's volatility through a block's bindings (the unit kept). -/
@[simp] theorem declVol_bindFrom_global (L : Linked) (A : Act) (xs : List String) (b : BlockId) (s : String)
    (an : Option String) :
    declVol ⟨L, VerifiedCC.Logic.bindFrom A xs b⟩ (.global s an) = declVol ⟨L, A⟩ (.global s an) := by
  simp only [declVol, bindFrom_unit]

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {log : List Event} {Q : State → Prop} {s : Stmt} {k : Cont} {stk : List Frame}

/-- **A loop cut at the statement `s`**: an invariant `I` of ghost values
`a`, the activation and the memory, and a measure `μ` of the ghost
values; each pass from the invariant reaches `s` again with a smaller
measure, or leaves. -/
theorem vcg_loop {α : Type} (I : α → Act → Mem → Prop) (μ : α → Nat)
    (h : ∀ a A M, I a A M → (∀ a' A' M', I a' A' M' → μ a' < μ a → Exec L E log Q (.stmt s k A' stk M')) →
      Exec L E log Q (.stmt s k A stk M)) :
    ∀ a A M, I a A M → Exec L E log Q (.stmt s k A stk M) := by
  intro a
  induction hn : μ a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    intro A M hI
    exact h a A M hI fun a' A' M' hI' hlt => ih (μ a') (hn ▸ hlt) a' rfl A' M' hI'

/-- **A `return` to the specification's continuation**: the `.ret` state
over `M`, given to the continuation `hk` of a function `fn₀` returning
`R` with the facts of `M.freeAll k.scopes` (`Keeps`, `MemOK`), the value
`v` returned `R`. -/
theorem vcg_retSpec {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {fn₀ : FunctionDecl} {v R : Int}
    (hF : Fr L m₀ A S M) (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = fn₀ → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret (.int R) k a' stk m₂))
    (hfn : A.fn = fn₀) (hv : v = R) : Exec L E log Q (.ret (.int v) k A stk M) :=
  hv ▸ hk k M A hfn (hF.ret hsc).1 (hF.ret hsc).2

end

/-- The function goal of `c_ret` by the newest `SameFn` hypothesis. -/
macro "c_ret_fn" : tactic => `(tactic| first
  | (simp only [bindFrom_fn, ‹SameFn _ _›.fn]; done)
  | (rw [‹SameFn _ _›.fn]; simp only [bindFrom_fn, VerifiedCC.C.Act.start]; done)
  | (simp only [bindFrom_fn]; rw [‹SameFn _ _›.fn]; simp only [VerifiedCC.C.Act.start]; done)
  | (simp only [bindFrom_fn]; rw [‹SameFn _ _›.fn]; done)
  | ((try simp only [bindFrom_fn]); rw [‹SameFn _ _›.fn] <;>
      first | c_assum | (simp only [bindFrom_fn, VerifiedCC.C.Act.start] at *; c_assum)))

/-- `c_ret hk`: a `return` goal by `vcg_retSpec` with the specification's
continuation `hk`; the goal left is the value's equation. -/
macro "c_ret " hk:term : tactic => `(tactic| (
  refine vcg_retSpec ‹Fr _ _ _ _ _› (by first | c_assum | simp [Cont.scopes, scopes]) $hk ?_ ?_
  · first
    | c_assum
    | (simp only [bindFrom_fn, VerifiedCC.C.Act.start]; done)
    | (simp only [bindFrom_fn]; c_assum)
    | (simp only [bindFrom_fn, VerifiedCC.C.Act.start] at *; c_assum)
    -- Each `SameFn` hypothesis, in either direction.
    | (c_each_hyp (SameFn _ _) =>
        (try simp only [sameFn_bindFrom_left, sameFn_bindFrom_right] at $(Lean.mkIdent `_hsel):ident); first
        | c_ret_fn
        | (have _hsym := (‹SameFn _ _›).symm; c_ret_fn))))

end VerifiedCC.Logic.VCG
