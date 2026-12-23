/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.UnionAdmitB2

/-!
# B1: the touches match the designations (ledger 188 H a, A2)

`ExprReachH` forgets the memory between steps, which B2 does not need.
B1 needs one valuation for a whole execution, so it is stated over
`ExprRun`, which threads the memory: each step of a redex is from the
memory the previous step left. A call's start and return may change the
memory arbitrarily (the callee runs in between). Its states are
abstract run states: a covered evaluation (`Expr.covered`: no volatile
access, whose steps are `Step.vol`'s and `Step.volRMW`'s, not
`C.Red`'s) is an `ExprRun` when each of its red steps meets the chosen
condition `G`, and `ExprRun` has more states than that. It omits the
guards the semantics adds around a redex step: an `ExprConflict`
(6.5p2) makes the state go wrong and allows no ordinary redex step or
call start, while a run may go on there; and a call's start asks only
that the operands be values, not the call's validation (a callee to
enter, 6.5.2.2p1), its scheduling (6.5.2.2p10), or that no sibling has
an open read-modify-write (`rmwOpen`, 6.5.2.4p2, 6.5.16.2p3). A return
keeps the semantics' two settlings of footprints: the call's own
(`fp.settleCall`) and the earlier operands of enclosing sequenced
operators (`PlugRet.seqd`). Every `ExprRun` is an `ExprReachH`
(`ExprRun.reachH`), so B2 applies to it.

Each red step of an `ExprRun` carries a condition `G` on its redex and
result (a call's start and return carry none). `b1` concludes `Agrees`
for one valuation for a run whose every red step meets `StepOk`, two
conditions that are debts PR B's composed theorem must not carry, each
about the red steps of that run only: no operand of a step is an
ambiguous pointer (`NoAmb`, `Ptr.amb`, #1253), and each read of a `ptr`
root that gives a block pointer gives the one pointer `pb` names for
that root (`PtrStable`, #1255).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-- Abstract run states and memories of the evaluation of the full
expression `e` in its own activation, with context `X`, and which nodes
made each touch (as `ExprReachH`); a covered evaluation whose red
steps meet `G` is one, and more states are (the module docstring lists
the guards it omits): each step of a redex is from the
memory the previous step left, and its redex `x` and result `y` meet
`G x y`; a call's start and its return may leave any memory (the callee
runs in between). -/
inductive ExprRun (X : C.Ctx) (e : Expr) (G : C.RExpr → C.RExpr → Prop) :
    C.RExpr → C.Mem → Hist → Prop
  | start {m} : ExprRun X e G (.src e) m fun _ _ => False
  | red {r x y r' m m' H} : ExprRun X e G r m H → C.PlugRed r x y r' → C.Red X x m y m' → G x y →
      ExprRun X e G r' m' fun p t => H p t ∨ (PlugAt x.isBuiltin e r p x y r' ∧ Made x y t)
  | call {r f args fty gen ty kids vs fps r' m m' H} : ExprRun X e G r m H →
      C.Plug r (.op (.call f args fty gen) ty kids) (.hole fps.flatten) r' →
      C.valsOf kids = some (vs, fps) → ExprRun X e G r' m' H
  | ret {r fp v r' m m' H} : ExprRun X e G r m H → C.PlugRet r (.hole fp) (.val v fp.settleCall) r' →
      ExprRun X e G r' m' H

/-- An `ExprRun` is an `ExprReachH`: B2 applies to it. -/
theorem ExprRun.reachH {X : C.Ctx} {e : Expr} {G : C.RExpr → C.RExpr → Prop} {r : C.RExpr} {m : C.Mem}
    {H : Hist} (h : ExprRun X e G r m H) : ExprReachH X e r H := by
  induction h with
  | start => exact .start
  | red _ hp hr _ ih => exact .red ih hp hr
  | call _ hp hv ih => exact .call ih hp hv
  | ret _ hp ih => exact .ret ih hp

/-! ## The premises

`SizeAgrees` ties the access sizes the designations use to the
semantics'. `NoAmb` and `PtrStable` are debts (#1253, #1255): PR B's
composed theorem must not carry them. They are conditions on one step,
which `b1` asks of every step of the run it is given (`StepOk`). -/

/-- The sizes `size` gives are those of the chunks the semantics
accesses with: a type with a size has a chunk (`C.accessOf`). That
leaves out structures and unions, whose accesses (`Red.loadAgg`,
`Red.assignAgg`) are not one touch of a chunk's size, and `nullptr_t`,
for which `accessOf` gives no chunk (`Red.loadNullptr` and
`Red.assignNullptr` choose their chunks themselves). -/
def SizeAgrees (X : C.Ctx) (size : QualType → Option Nat) : Prop :=
  ∀ q n, size q = some n → ∃ c al, C.accessOf X.L.target (X.L.enums X.act.unit) q = some (c, al) ∧ n = c.size

/-- `p` is not an ambiguous pointer (`Ptr.amb`). -/
def NotAmb : C.Ptr → Prop
  | .amb .. => False
  | _ => True

/-- The operand state `k` holds no ambiguous pointer as its designator
or pointer value. -/
def NotAmbR : C.RExpr → Prop
  | .loc p _ => NotAmb p
  | .val (.ptr p) _ => NotAmb p
  | _ => True

/-- A step condition (#1253): when the redex `x` is an operator node,
none of its immediate operands is a designator (`.loc`) or pointer value
that is an ambiguous pointer. Other redexes are unconstrained. -/
def NoAmb (x : C.RExpr) : Prop :=
  ∀ n ty ks, x = .op n ty ks → ∀ k ∈ ks, NotAmbR k

/-- A step condition (#1255): when the redex `x` is the lvalue
conversion of a `ptr` root `x'` (an automatic object that the full
expression `e` does not write and whose address is not taken,
`ptrRootOk`) and its result `y` is a block pointer `.blk b o`, `pb x'`
is `(b, o)`. A read that gives any other value (a null, integer or
ambiguous pointer, or a non-pointer) constrains nothing. Asked of every step of one run, with one
`pb`, it says the run's block-pointer reads of each such root agree. -/
def PtrStable (addr : List String) (e : Expr) (pb : String → Option (C.BlockId × Nat))
    (x y : C.RExpr) : Prop :=
  ∀ x' lty lcat lloc cst fe rp ty ks v fp b o s,
    x = .op (.conv .lvalue (.mk (.var (.local x')) lty lcat lloc) cst fe rp) ty ks →
    ptrRootOk addr (Expr.writtenLocals e) x' = true → y = .val v fp → v = .ptr (.blk b o s) →
    pb x' = some (b, o)

/-- The condition `b1` asks of every step of the run: both debts. -/
def StepOk (addr : List String) (e : Expr) (pb : String → Option (C.BlockId × Nat))
    (x y : C.RExpr) : Prop :=
  NoAmb x ∧ PtrStable addr e pb x y

/-! ## Decompositions of designators -/

/-- The bases of the roots that do not depend on an access: a variable's
block at offset 0, for the one root record extraction gives the variable
(`Expr.desigPath`: a local's `unreached` flag is whether `addr` leaves
it out, a global's is `false`), and the pointer `pb` gives a `ptr` root.
Every other named root has no base, so two named roots never share a
variable's block through the flag alone (`DVal.Wf.named_ne`). -/
def rootBase (X : C.Ctx) (addr : List String) (pb : String → Option (C.BlockId × Nat)) :
    DRoot → Option (C.BlockId × Nat)
  | .named u true x => if u = !addr.contains x then (X.act.locals x).map (·, 0) else none
  | .named u false x => if u = false then (X.L.resolve X.act.unit x).map (·, 0) else none
  | .ptr x => pb x
  | .opaque _ => none

/-- `σ` gives the roots that do not depend on an access the bases `B`
gives. -/
def Fixes (B : DRoot → Option (C.BlockId × Nat)) (σ : DVal) : Prop :=
  ∀ r, (∀ q, r ≠ .opaque q) → σ.base r = B r

/-- The pointer `p` is the address the root and path `rp` give under
`σ`. -/
def PtrAt (cs : Array Composite) (σ : DVal) (rp : DRoot × List DStep) (p : C.Ptr) : Prop :=
  ∃ b off s o k, p = .blk b off s ∧ σ.base rp.1 = some (b, o) ∧ pathOff cs σ rp.2 = some k ∧
    (off : Int) = o + k

/-- Where `p` has a block, some valuation that fixes `B` decomposes it
along `rp`. -/
def DecOk (cs : Array Composite) (B : DRoot → Option (C.BlockId × Nat)) (rp : DRoot × List DStep)
    (p : C.Ptr) : Prop :=
  ∀ b off s, p = .blk b off s → ∃ σ, Fixes B σ ∧ PtrAt cs σ rp p

/-- A finished state of the source node `k`: where its designator is a
block pointer and `k` has an extracted designation path, the designator
decomposes along that path, for every access position; where its value
is a block pointer, it decomposes along `k`'s path as the operand of a
`*` (`Expr.ptrDesig`), and the pointer of an array decay along the
array's path. A pointer that is not a block pointer (null, a nonzero
address without provenance, or ambiguous) asks nothing (`DecOk`). -/
def ValOk (cs : Array Composite) (B : DRoot → Option (C.BlockId × Nat)) (addr ws : List String)
    (k : Expr) : C.RExpr → Prop
  | .loc p _ => ∀ pos rp, Expr.desigPath addr ws pos k = some rp → DecOk cs B rp p
  | .val (.ptr p) _ => (∀ pos, DecOk cs B (Expr.ptrDesig addr ws pos k) p) ∧
      ∀ a cst fe rp' ty cat loc, k = .mk (.conv .arrayDecay a cst fe rp') ty cat loc →
        ∀ pos rp, Expr.desigPath addr ws pos a = some rp → DecOk cs B rp p
  | _ => True

/-! ## Paths -/

theorem pathOff_snoc_mem {cs : Array Composite} {σ : DVal} {c : CompositeId} {i : Nat}
    {mb : Member} (hm : C.memberOf cs c i = some mb) :
    ∀ {p : List DStep} {k : Int}, pathOff cs σ p = some k →
      pathOff cs σ (p ++ [.mem c i]) = some (k + mb.offset)
  | [], k, h => by
    simp only [pathOff, Option.some.injEq] at h; subst h
    simp [pathOff, hm]
  | .mem c' i' :: p, k, h => by
    simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨m', hm', o, ho, rfl⟩ := h
    have := pathOff_snoc_mem hm ho
    simp only [List.cons_append, pathOff, hm', this, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq]
    omega
  | .elem s l sl :: p, k, h => by
    simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, ho, rfl⟩ := h
    have := pathOff_snoc_mem hm ho
    simp only [List.cons_append, pathOff, this, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq]
    omega

theorem pathOff_snoc_elem {cs : Array Composite} {σ : DVal} {s : Nat} {l : Option Nat}
    {sl : List Nat × Nat} :
    ∀ {p : List DStep} {k : Int}, pathOff cs σ p = some k →
      pathOff cs σ (p ++ [.elem s l sl]) = some (k + s * σ.idx sl)
  | [], k, h => by
    simp only [pathOff, Option.some.injEq] at h; subst h
    simp [pathOff]
  | .mem c' i' :: p, k, h => by
    simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨m', hm', o, ho, rfl⟩ := h
    have := pathOff_snoc_elem (s := s) (l := l) (sl := sl) ho
    simp only [List.cons_append, pathOff, hm', this, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq]
    omega
  | .elem s' l' sl' :: p, k, h => by
    simp only [pathOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, ho, rfl⟩ := h
    have := pathOff_snoc_elem (s := s) (l := l) (sl := sl) ho
    simp only [List.cons_append, pathOff, this, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq]
    omega

/-- `pathOff` reads the valuation only at the path's slots. -/
theorem pathOff_congr {cs : Array Composite} {σ σ' : DVal} :
    ∀ {p : List DStep}, (∀ s l sl, DStep.elem s l sl ∈ p → σ.idx sl = σ'.idx sl) →
      pathOff cs σ p = pathOff cs σ' p
  | [], _ => rfl
  | .mem c i :: p, h => by
    simp only [pathOff, pathOff_congr (p := p) (fun s l sl hm => h s l sl (List.mem_cons_of_mem _ hm))]
  | .elem s l sl :: p, h => by
    simp only [pathOff, pathOff_congr (p := p) (fun s l sl hm => h s l sl (List.mem_cons_of_mem _ hm)),
      h s l sl List.mem_cons_self]

/-- The keys of a root and path that are local to the access at `pos`:
an opaque root, if the root is one, is `pos`'s, and every subscript slot
is `pos`'s, at a place before the path's end. Named and `ptr` roots are
shared by every position that names them. -/
def LocalTo (pos : List Nat) (rp : DRoot × List DStep) : Prop :=
  (∀ q, rp.1 = .opaque q → q = pos) ∧ ∀ s l sl, DStep.elem s l sl ∈ rp.2 → sl.1 = pos ∧ sl.2 < rp.2.length

theorem localTo_aux (addr ws : List String) (pos : List Nat) : ∀ (n : Nat) (k : Expr), sizeOf k < n →
    (∀ rp, Expr.desigPath addr ws pos k = some rp → LocalTo pos rp) ∧
      LocalTo pos (Expr.ptrDesig addr ws pos k)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => by
    have hnil : ∀ r, (∀ q, r = DRoot.opaque q → q = pos) → LocalTo pos (r, []) :=
      fun r hr => ⟨hr, fun _ _ _ h => by cases h⟩
    have hop : LocalTo pos (.opaque pos, []) := hnil _ (fun q h => by cases h; rfl)
    have hptr : ∀ x, LocalTo pos (.ptr x, []) := fun x => hnil _ (fun q h => by cases h)
    constructor
    · intro rp hrp
      rw [Expr.desigPath.eq_def] at hrp
      split at hrp
      · simp only [Option.some.injEq] at hrp; subst hrp
        exact hnil _ (fun q h => by cases h)
      · simp only [Option.some.injEq] at hrp; subst hrp
        exact hnil _ (fun q h => by cases h)
      · rename_i e c i _ _ _
        simp only [Option.map_eq_some_iff] at hrp
        obtain ⟨⟨r, p⟩, he, rfl⟩ := hrp
        have hs : sizeOf e < n := by
          simp only [Expr.mk.sizeOf_spec, ExprNode.member.sizeOf_spec] at h; omega
        obtain ⟨h1, h2⟩ := (localTo_aux addr ws pos n e hs).1 _ he
        refine ⟨h1, fun s l sl hm => ?_⟩
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm
        have := h2 s l sl hm
        dsimp only at this ⊢
        exact ⟨this.1, by simp only [List.length_append, List.length_singleton]; omega⟩
      · rename_i q _ _ _ _
        simp only [Option.some.injEq] at hrp; subst hrp
        have hs : sizeOf q < n := by
          simp only [Expr.mk.sizeOf_spec, ExprNode.deref.sizeOf_spec] at h; omega
        exact (localTo_aux addr ws pos n q hs).2
      · cases hrp
    · rw [Expr.ptrDesig.eq_def]
      split
      · rename_i a _ _ _ _ _ _ _ _ _ _ _
        split
        · rename_i r p ha
          have hs : sizeOf a < n := by
            simp only [Expr.mk.sizeOf_spec, ExprNode.ptrAdd.sizeOf_spec, ExprNode.conv.sizeOf_spec] at h
            omega
          obtain ⟨h1, h2⟩ := (localTo_aux addr ws pos n a hs).1 _ ha
          refine ⟨h1, fun s l sl hm => ?_⟩
          simp only [List.mem_append, List.mem_singleton, DStep.elem.injEq] at hm
          simp only [List.length_append, List.length_singleton]
          rcases hm with hm | ⟨_, _, rfl⟩
          · have := h2 s l sl hm; dsimp only at this; exact ⟨this.1, by omega⟩
          · exact ⟨rfl, by omega⟩
        · exact hop
      · split
        · split
          · refine ⟨fun q h => by simp at h, fun s l sl hm => ?_⟩
            simp only [List.mem_singleton, DStep.elem.injEq] at hm
            obtain ⟨_, _, rfl⟩ := hm; exact ⟨rfl, by simp⟩
          · exact hop
        · exact hop
      · split
        · split
          · exact hptr _
          · exact hop
        · exact hop

theorem localTo_desigPath {addr ws : List String} {pos : List Nat} {k : Expr} {rp : DRoot × List DStep}
    (h : Expr.desigPath addr ws pos k = some rp) : LocalTo pos rp :=
  (localTo_aux addr ws pos _ k (Nat.lt_succ_self _)).1 rp h

theorem localTo_ptrDesig {addr ws : List String} {pos : List Nat} {k : Expr} :
    LocalTo pos (Expr.ptrDesig addr ws pos k) :=
  (localTo_aux addr ws pos _ k (Nat.lt_succ_self _)).2

/-! ## Each rule of the designation spine keeps the decompositions -/

section Spine

variable {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {addr ws : List String}

/-- An opaque root takes any pointer with a block as its base. -/
theorem decOk_opaque {pos : List Nat} {p : C.Ptr} : DecOk cs B (.opaque pos, []) p := by
  intro b off s hp
  refine ⟨⟨fun r => if r = .opaque pos then some (b, off) else B r, fun _ => 0⟩, fun r hr => ?_, ?_⟩
  · simp only [hr pos, ite_false]
  · exact ⟨b, off, s, off, 0, hp, by simp, rfl, by simp⟩

theorem norm_notAmb {m : C.Mem} {p : C.Ptr} (h : NotAmb p) : m.norm p = p := by
  cases p with
  | amb => exact absurd h id
  | _ => rfl

/-- A local variable's designator is its block. -/
theorem valOk_localVar {X : C.Ctx} {pb : String → Option (C.BlockId × Nat)} {x : String} {b : C.BlockId}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {f : C.Footprint} (hx : X.act.locals x = some b) :
    ValOk cs (rootBase X addr pb) addr ws (.mk (.var (.local x)) ty cat loc) (.loc (.blk b 0 .whole) f) := by
  intro pos rp h b' off s hp
  simp only [Expr.desigPath, Option.some.injEq] at h; subst h
  cases hp
  exact ⟨⟨rootBase X addr pb, fun _ => 0⟩, fun _ _ => rfl, b, 0, _, 0, 0, rfl, by simp [rootBase, hx], rfl, by simp⟩

/-- A global's designator is its symbol's block. -/
theorem valOk_globalVar {X : C.Ctx} {pb : String → Option (C.BlockId × Nat)} {x : String} {b : C.BlockId}
    {nm : Option String} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {f : C.Footprint}
    (hx : X.L.resolve X.act.unit x = some b) :
    ValOk cs (rootBase X addr pb) addr ws (.mk (.var (.global x nm)) ty cat loc) (.loc (.blk b 0 .whole) f) := by
  intro pos rp h b' off s hp
  simp only [Expr.desigPath, Option.some.injEq] at h; subst h
  cases hp
  exact ⟨⟨rootBase X addr pb, fun _ => 0⟩, fun _ _ => rfl, b, 0, _, 0, 0, rfl, by simp [rootBase, hx], rfl, by simp⟩

/-- `*q` designates what `q` points to. -/
theorem valOk_deref {q : Expr} {sb : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p : C.Ptr}
    {f f' : C.Footprint} (hq : ValOk cs B addr ws q (.val (.ptr p) f)) :
    ValOk cs B addr ws (.mk (.deref q sb) ty cat loc) (.loc p f') := by
  intro pos rp h
  simp only [Expr.desigPath, Option.some.injEq] at h; subst h
  exact hq.1 pos

/-- A member's designator is its containing structure's or union's, plus
its offset. -/
theorem valOk_member {m : C.Mem} {e : Expr} {c : CompositeId} {i : Nat} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p p' : C.Ptr} {f f' : C.Footprint} {mb : Member} (he : ValOk cs B addr ws e (.loc p f))
    (hn : NotAmb p) (hm : C.memberOf cs c i = some mb) (ha : m.PtrAdd (m.norm p) mb.offset p') :
    ValOk cs B addr ws (.mk (.member e c i) ty cat loc) (.loc p' f') := by
  intro pos rp h b' off' s' hp'
  simp only [Expr.desigPath, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, pa⟩, hpa, rfl⟩ := h
  rw [norm_notAmb hn] at ha
  generalize hko : (mb.offset : Int) = ko at ha
  cases ha with
  | @blk b off s k blk _ _ _ _ h0 _ =>
    obtain ⟨σ, hf, b₁, off₁, s₁, o, k₁, hp, hb, hk, ho⟩ := he pos _ hpa b off s rfl
    cases hp; cases hp'
    refine ⟨σ, hf, _, _, _, o, k₁ + mb.offset, rfl, hb, pathOff_snoc_mem hm hk, ?_⟩
    omega
  | ambZero => exact absurd hn id
  | ambUp => exact absurd hn id
  | ambDown => exact absurd hn id

theorem ptrDesig_decay {pos : List Nat} {a i : Expr} {c fe : Bool} {rp : List ConvKind} {t₁ ty : QualType}
    {c₁ cat : ValueCat} {l₁ loc : SrcPos} {sz : Nat} :
    Expr.ptrDesig addr ws pos (.mk (.ptrAdd (.mk (.conv .arrayDecay a c fe rp) t₁ c₁ l₁) i sz false) ty cat loc) =
      match Expr.desigPath addr ws pos a with
      | some (r, p) => (r, p ++ [.elem sz (arrLen a.ty) (pos, p.length)])
      | none => (.opaque pos, []) := by
  rw [Expr.ptrDesig.eq_def]; rfl

theorem ptrDesig_ptrAdd {pos : List Nat} {b i : Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {sz : Nat}
    (hb : ∀ a c fe rp t₁ c₁ l₁, b ≠ .mk (.conv .arrayDecay a c fe rp) t₁ c₁ l₁) :
    Expr.ptrDesig addr ws pos (.mk (.ptrAdd b i sz false) ty cat loc) =
      match Expr.loadOf? b with
      | some x => if ptrRootOk addr ws x then (.ptr x, [.elem sz none (pos, 0)]) else (.opaque pos, [])
      | none => (.opaque pos, []) := by
  rw [Expr.ptrDesig.eq_def]
  split
  · rename_i h; simp only [Expr.mk.injEq, ExprNode.ptrAdd.injEq] at h
    exact absurd h.1.1 (hb _ _ _ _ _ _ _)
  · rename_i h; simp only [Expr.mk.injEq, ExprNode.ptrAdd.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl, -⟩, -⟩ := h; rfl
  · rename_i h₁ h₂; exact (h₂ _ _ _ _ _ _ rfl).elim

theorem ptrDesig_other {pos : List Nat} {q : Expr}
    (hq : ∀ b i sz ty cat loc, q ≠ .mk (.ptrAdd b i sz false) ty cat loc) :
    Expr.ptrDesig addr ws pos q =
      match Expr.loadOf? q with
      | some x => if ptrRootOk addr ws x then (.ptr x, []) else (.opaque pos, [])
      | none => (.opaque pos, []) := by
  rw [Expr.ptrDesig.eq_def]
  split
  · exact absurd rfl (hq _ _ _ _ _ _)
  · exact absurd rfl (hq _ _ _ _ _ _)
  · rfl

/-- A successful `Mem.PtrAdd` on a pointer that is not ambiguous starts
from a block pointer and stays in its block. The model bounds it by the
block, not by C17's array (6.5.6p7–8): `s.a + 2` for `struct S { int
a[1]; int b, c; } s` is formed within `s`'s block. -/
theorem ptrAdd_blk {m : C.Mem} {p p' : C.Ptr} {k : Int} (hn : NotAmb p) (ha : m.PtrAdd (m.norm p) k p') :
    ∃ b off s, p = .blk b off s ∧ p' = .blk b ((off : Int) + k).toNat s ∧ 0 ≤ (off : Int) + k := by
  rw [norm_notAmb hn] at ha
  cases ha with
  | blk _ _ _ _ h0 _ => exact ⟨_, _, _, rfl, rfl, h0⟩
  | ambZero => exact absurd hn id
  | ambUp => exact absurd hn id
  | ambDown => exact absurd hn id

/-- An array's decay points where the array is. -/
theorem valOk_arrayDecay {a : Expr} {c fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p : C.Ptr} {f f' : C.Footprint} (ha : ValOk cs B addr ws a (.loc p f)) :
    ValOk cs B addr ws (.mk (.conv .arrayDecay a c fe rp) ty cat loc) (.val (.ptr p) f') := by
  refine ⟨fun pos => ?_, fun a' c' fe' rp' ty' cat' loc' h pos rp'' hd => ?_⟩
  · rw [ptrDesig_other (fun _ _ _ _ _ _ h => by cases h)]
    exact decOk_opaque
  · simp only [Expr.mk.injEq, ExprNode.conv.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    exact ha pos _ hd

/-- An element: the array's designator or the `ptr` root's pointer, plus
the subscript times the stride, the subscript's value being its slot's
(the offset is recorded even where the value designates no element of
the C array, the model's pointer arithmetic being bounded by the block,
`ptrAdd_blk`). Other pointer arithmetic gives an opaque root. -/
theorem valOk_ptrAdd {m : C.Mem} {b i : Expr} {sz : Nat} {sub : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p p' : C.Ptr} {n : Int} {f₁ f : C.Footprint}
    (hb : ValOk cs B addr ws b (.val (.ptr p) f₁)) (hn : NotAmb p)
    (ha : m.PtrAdd (m.norm p) ((if sub then -n else n) * sz) p') :
    ValOk cs B addr ws (.mk (.ptrAdd b i sz sub) ty cat loc) (.val (.ptr p') f) := by
  refine ⟨fun pos => ?_, fun _ _ _ _ _ _ _ h => by cases h⟩
  cases sub
  case true =>
    rw [ptrDesig_other (fun _ _ _ _ _ _ h => by simp at h)]
    exact decOk_opaque
  case false =>
  simp only [Bool.false_eq_true, ite_false] at ha
  obtain ⟨b₀, off₀, s₀, rfl, rfl, h0⟩ := ptrAdd_blk hn ha
  -- The new slot is past every slot of the array's path.
  have hset : ∀ (σ : DVal) (pa : List DStep) (j : Nat), (∀ s l sl, DStep.elem s l sl ∈ pa → sl.2 < j) →
      pathOff cs { σ with idx := fun sl => if sl = (pos, j) then n else σ.idx sl } pa = pathOff cs σ pa := by
    intro σ pa j hs
    refine pathOff_congr fun s l sl hm => ?_
    have := hs s l sl hm
    have : sl ≠ (pos, j) := by rintro rfl; simp at this
    simp [this]
  by_cases hd : ∃ a c fe rp t₁ c₁ l₁, b = .mk (.conv .arrayDecay a c fe rp) t₁ c₁ l₁
  · obtain ⟨a, c, fe, rp, t₁, c₁, l₁, rfl⟩ := hd
    rw [ptrDesig_decay]
    split
    · rename_i r pa hpa
      intro b' off' s' hp'
      cases hp'
      obtain ⟨σ, hf, _, _, _, o, k, hp, hbase, hk, ho⟩ := hb.2 a c fe rp t₁ c₁ l₁ rfl pos _ hpa b₀ off₀ s₀ rfl
      cases hp
      refine ⟨{ σ with idx := fun sl => if sl = (pos, pa.length) then n else σ.idx sl }, hf, _, _, _, o,
        k + sz * n, rfl, hbase, ?_, ?_⟩
      · have := pathOff_snoc_elem (cs := cs) (s := sz) (l := arrLen a.ty) (sl := (pos, pa.length))
          (σ := { σ with idx := fun sl => if sl = (pos, pa.length) then n else σ.idx sl })
          (p := pa) (k := k) (by
            rw [hset σ pa pa.length (fun s l sl hm => ((localTo_desigPath hpa).2 s l sl hm).2)]; exact hk)
        simpa using this
      · rw [Int.toNat_of_nonneg h0]; rw [Int.mul_comm]; omega
    · exact decOk_opaque
  · rw [ptrDesig_ptrAdd (fun a c fe rp t₁ c₁ l₁ h => hd ⟨a, c, fe, rp, t₁, c₁, l₁, h⟩)]
    split
    · rename_i x hx
      split
      · rename_i hok
        intro b' off' s' hp'
        cases hp'
        have hq : Expr.ptrDesig addr ws pos b = (.ptr x, []) := by
          rw [ptrDesig_other (fun _ _ _ _ _ _ h => by subst h; simp [Expr.loadOf?] at hx), hx]
          simp [hok]
        have := hb.1 pos b₀ off₀ s₀ rfl
        rw [hq] at this
        obtain ⟨σ, hf, _, _, _, o, k, hp, hbase, hk, ho⟩ := this
        cases hp
        simp only [pathOff, Option.some.injEq] at hk; subst hk
        refine ⟨{ σ with idx := fun sl => if sl = (pos, 0) then n else σ.idx sl }, hf, _, _, _, o,
          sz * n, rfl, hbase, by simp [pathOff], ?_⟩
        rw [Int.toNat_of_nonneg h0]; rw [Int.mul_comm]; omega
      · exact decOk_opaque
    · exact decOk_opaque

/-- A read: of a `ptr` root, the pointer the run reads there
(`PtrStable`); otherwise an opaque root. -/
theorem valOk_load {l : Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {v : C.Val} {f : C.Footprint} {X : C.Ctx} {pb : String → Option (C.BlockId × Nat)}
    (hs : ∀ x lty lcat lloc b o s, l = .mk (.var (.local x)) lty lcat lloc → ptrRootOk addr ws x = true →
      v = .ptr (.blk b o s) → pb x = some (b, o)) :
    ValOk cs (rootBase X addr pb) addr ws (.mk (.conv .lvalue l cst fe rp) ty cat loc) (.val v f) := by
  cases v with
  | ptr p =>
    refine ⟨fun pos => ?_, fun _ _ _ _ _ _ _ h => by simp at h⟩
    rw [ptrDesig_other (fun _ _ _ _ _ _ h => by simp at h)]
    split
    · rename_i x hx
      split
      · rename_i hok
        intro b off s hp
        subst hp
        have hl : ∃ lty lcat lloc, l = .mk (.var (.local x)) lty lcat lloc := by
          unfold Expr.loadOf? at hx
          split at hx
          · rename_i x' _ _ _ _ _ _ _ _ _ heq
            simp only [Option.some.injEq] at hx; subst hx
            simp only [Expr.mk.injEq, ExprNode.conv.injEq] at heq
            exact ⟨_, _, _, heq.1.2.1⟩
          · cases hx
        obtain ⟨lty, lcat, lloc, rfl⟩ := hl
        exact ⟨⟨rootBase X addr pb, fun _ => 0⟩, fun _ _ => rfl, b, off, s, off, 0, rfl,
          by simp [rootBase, hs x lty lcat lloc b off s rfl hok rfl], rfl, by simp⟩
      · exact decOk_opaque
    · exact decOk_opaque
  | _ => trivial

/-- A node off the designation spine: its finished states need no
decomposition along a designation path; a block-pointer value still
needs one along `Expr.ptrDesig`'s path, which is an opaque root of the
position, given that pointer's base. -/
theorem valOk_plain {k : Expr} {s : C.RExpr}
    (h₁ : ∀ b i sz ty cat loc, k ≠ .mk (.ptrAdd b i sz false) ty cat loc) (h₂ : Expr.loadOf? k = none)
    (h₃ : ∀ a c fe rp ty cat loc, k ≠ .mk (.conv .arrayDecay a c fe rp) ty cat loc)
    (h₄ : ∀ pos, Expr.desigPath addr ws pos k = none) : ValOk cs B addr ws k s := by
  cases s with
  | loc p _ => intro pos rp h; rw [h₄ pos] at h; cases h
  | val v _ =>
    cases v with
    | ptr p =>
      refine ⟨fun pos => ?_, fun a c fe rp ty cat loc h => absurd h (h₃ a c fe rp ty cat loc)⟩
      rw [ptrDesig_other h₁, h₂]; exact decOk_opaque
    | _ => trivial
  | _ => trivial

/-- A value of a node off the spine of a `*` operand: a block pointer
(as `f()` in `*f()`) decomposes along the position's opaque root, given
that pointer's base. -/
theorem valOk_plainV {k : Expr} {v : C.Val} {fp : C.Footprint}
    (h₁ : ∀ b i sz ty cat loc, k ≠ .mk (.ptrAdd b i sz false) ty cat loc) (h₂ : Expr.loadOf? k = none)
    (h₃ : ∀ a c fe rp ty cat loc, k ≠ .mk (.conv .arrayDecay a c fe rp) ty cat loc) :
    ValOk cs B addr ws k (.val v fp) := by
  cases v with
  | ptr p =>
    refine ⟨fun pos => ?_, fun a c fe rp ty cat loc h => absurd h (h₃ a c fe rp ty cat loc)⟩
    rw [ptrDesig_other h₁, h₂]; exact decOk_opaque
  | _ => trivial

theorem conv_kind {T : Target} {P : Program} {m m' : C.Mem} {k : ConvKind} {s d : CType} {v v' : C.Val}
    (h : C.Conv T P m k s d v m' v') : k ≠ .lvalue ∧ k ≠ .arrayDecay := by
  cases h <;> refine ⟨?_, ?_⟩ <;> intro heq <;> simp_all

end Spine

/-! ## The decompositions hold in every state -/

section Tree

variable (cs : Array Composite) (B : DRoot → Option (C.BlockId × Nat)) (addr ws : List String)

mutual
/-- `r` is a state of the evaluation of the source node `k` (as `St`,
`UnionAdmitB2`) whose finished operands decompose (`ValOk`). -/
def VT (k : Expr) : C.RExpr → Prop
  | .src e => e = k
  | .val v fp => ValOk cs B addr ws k (.val v fp)
  | .loc p fp => ValOk cs B addr ws k (.loc p fp)
  | .hole _ => ∃ f args fty gen ty' cat loc, k = .mk (.call f args fty gen) ty' cat loc
  | .op n _ ks => (∃ ty' cat loc, k = .mk n ty' cat loc) ∧ VTL n 0 ks
  | .seqd n _ _ rest => (∃ ty' cat loc, k = .mk n ty' cat loc) ∧
      ∃ j b, (kids n)[j]? = some b ∧ 0 < j ∧ VT b rest
  | .pend _ e => VT k e

/-- The operands `ks` of `n`, from operand `i`. -/
def VTL (n : ExprNode) (i : Nat) : List C.RExpr → Prop
  | [] => True
  | r :: ks => (match (kids n)[i]? with
      | some a => VT a r
      | none => r.done.isSome) ∧ VTL n (i + 1) ks
end

end Tree

section TreeLemmas

variable {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {addr ws : List String}

/-- Operand `i` of `n` in the state `r`. -/
def KidVT (cs : Array Composite) (B : DRoot → Option (C.BlockId × Nat)) (addr ws : List String)
    (n : ExprNode) (i : Nat) (r : C.RExpr) : Prop :=
  match (kids n)[i]? with
  | some a => VT cs B addr ws a r
  | none => r.done.isSome

theorem vtL_iff {n : ExprNode} {ks : List C.RExpr} {i : Nat} :
    VTL cs B addr ws n i ks ↔ ∀ (j : Nat) (r : C.RExpr), ks[j]? = some r → KidVT cs B addr ws n (i + j) r := by
  induction ks generalizing i with
  | nil => simp [VTL]
  | cons k ks ih =>
    simp only [VTL, ih]
    constructor
    · rintro ⟨h0, hs⟩ j r hr
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hr; subst hr; exact h0
      | succ j => have := hs j r hr; rw [show i + (j + 1) = i + 1 + j by omega]; exact this
    · intro h
      refine ⟨h 0 k rfl, fun j r hr => ?_⟩
      have := h (j + 1) r hr
      rw [show i + 1 + j = i + (j + 1) by omega]; exact this

theorem vt_op {k : Expr} {n : ExprNode} {ty : QualType} {ks : List C.RExpr} :
    VT cs B addr ws k (.op n ty ks) ↔
      (∃ ty' cat loc, k = .mk n ty' cat loc) ∧ ∀ (i : Nat) (r : C.RExpr), ks[i]? = some r → KidVT cs B addr ws n i r := by
  rw [VT, vtL_iff]; simp only [Nat.zero_add]

theorem vtL_set {n : ExprNode} {ks : List C.RExpr} {i : Nat} {r : C.RExpr}
    (h : ∀ (j : Nat) (r : C.RExpr), ks[j]? = some r → KidVT cs B addr ws n j r) (hr : KidVT cs B addr ws n i r) :
    ∀ (j : Nat) (r' : C.RExpr), (ks.set i r)[j]? = some r' → KidVT cs B addr ws n j r' := by
  intro j r' hj
  rw [List.getElem?_set] at hj
  split at hj
  · split at hj
    · subst_vars; simp only [Option.some.injEq] at hj; subst hj; exact hr
    · cases hj
  · exact h j r' hj

/-- The redex of a plug into a state: a state of the source node at its
position, filling the hole with another gives a state again (as
`St.plugB`). -/
theorem VT.plugB {ret : Bool} {r x y r' : C.RExpr} (hp : PlugB ret r x y r') (hx : x.done = none) :
    ∀ {e : Expr}, Expr.covered e = true → VT cs B addr ws e r →
      ∃ k, Expr.covered k = true ∧ VT cs B addr ws k x ∧ (VT cs B addr ws k y → VT cs B addr ws e r') := by
  induction hp with
  | here => intro e hc hs; exact ⟨e, hc, hs, id⟩
  | @kid n ty ks i k₀ x y k' hk hp ih =>
    intro e hc hs
    obtain ⟨hn, hks⟩ := vt_op.mp hs
    have hk₀ := hks i k₀ hk
    unfold KidVT at hk₀
    split at hk₀
    · rename_i a ha
      obtain ⟨_, _, _, rfl⟩ := hn
      obtain ⟨k, hck, hsk, hb⟩ := ih hx (covered_kid hc ha) hk₀
      refine ⟨k, hck, hsk, fun hy => vt_op.mpr ⟨⟨_, _, _, rfl⟩, vtL_set hks ?_⟩⟩
      unfold KidVT; rw [ha]; exact hb hy
    · have := plugB_done hk₀ hp
      subst this; rw [hx] at hk₀; cases hk₀
  | @seqd n ty fp e₀ x y e' hp ih =>
    intro e hc hs
    simp only [VT] at hs
    obtain ⟨hn, j, b, hb, hj, hsb⟩ := hs
    obtain ⟨_, _, _, rfl⟩ := hn
    obtain ⟨k, hck, hsk, hbk⟩ := ih hx (covered_kid hc hb) hsb
    exact ⟨k, hck, hsk, fun hy => by simp only [VT]; exact ⟨⟨_, _, _, rfl⟩, j, b, hb, hj, hbk hy⟩⟩
  | pend _ ih =>
    intro e hc hs
    simp only [VT] at hs
    obtain ⟨k, hck, hsk, hb⟩ := ih hx hc hs
    exact ⟨k, hck, hsk, fun hy => by simp only [VT]; exact hb hy⟩

end TreeLemmas

/-! ## Each rule of `C.Red` keeps the decompositions -/

section TreeRed

variable {addr ws : List String}

theorem VT.op_node {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {k : Expr} {n : ExprNode}
    {ty : QualType} {ks : List C.RExpr} (h : VT cs B addr ws k (.op n ty ks)) (hc : Expr.covered k = true) :
    coveredNode n = true := by
  obtain ⟨⟨_, _, _, rfl⟩, _⟩ := vt_op.mp h
  exact Slice.covered_node hc

theorem VT.seqd_node {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {k : Expr} {n : ExprNode}
    {ty : QualType} {fp : C.Footprint} {rest : C.RExpr} (h : VT cs B addr ws k (.seqd n ty fp rest))
    (hc : Expr.covered k = true) : coveredNode n = true := by
  simp only [VT] at h
  obtain ⟨⟨_, _, _, rfl⟩, _⟩ := h
  exact Slice.covered_node hc

theorem VT.src_node {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {k : Expr} {n : ExprNode}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (h : VT cs B addr ws k (.src (.mk n ty cat loc)))
    (hc : Expr.covered k = true) : coveredNode n = true := by
  simp only [VT] at h
  subst h
  exact Slice.covered_node hc

theorem vt_op_dropLast {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {k : Expr} {n : ExprNode}
    {ty : QualType} {ks : List C.RExpr} {r : C.RExpr} (h : VT cs B addr ws k (.op n ty (ks ++ [r]))) :
    VT cs B addr ws k (.op n ty ks) := by
  obtain ⟨hk, hks⟩ := vt_op.mp h
  refine vt_op.mpr ⟨hk, fun i r' hr => hks i r' ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr

theorem VT.seqStart {cs : Array Composite} {B : DRoot → Option (C.BlockId × Nat)} {k : Expr} {n : ExprNode}
    {ty : QualType} {ks : List C.RExpr} {fp : C.Footprint} {j : Nat} {b : Expr}
    (h : VT cs B addr ws k (.op n ty ks)) (hb : (kids n)[j]? = some b) (hj : 0 < j) :
    VT cs B addr ws k (.seqd n ty fp (.src b)) := by
  obtain ⟨hk, _⟩ := vt_op.mp h
  simp only [VT]
  exact ⟨hk, j, b, hb, hj, rfl⟩

theorem compoundLhs_kids2 {n : ExprNode} {l : Expr} (h : C.compoundLhs n = some l) : (kids n)[2]? = none := by
  cases n <;> simp [C.compoundLhs] at h <;> simp [kids, C.kidsOf]

theorem compoundLhs_storeLhs {n : ExprNode} {l : Expr} (h : C.compoundLhs n = some l) :
    ∀ k e c fe rp, n ≠ .conv k e c fe rp := by
  rintro _ _ _ _ _ rfl; simp [C.compoundLhs] at h

theorem storeLhs_conv {n : ExprNode} {l : Expr} (h : C.storeLhs n = some l) :
    ∀ k e c fe rp, n ≠ .conv k e c fe rp := by
  rintro _ _ _ _ _ rfl; simp [C.storeLhs] at h

syntax "plain_tac" : tactic
macro_rules
  | `(tactic| plain_tac) => `(tactic| (refine valOk_plain ?_ ?_ ?_ ?_ <;>
      first
        | (intro _ _ _ _ _ _ h; cases h; done)
        | (intro _ _ _ _ _ _ _ h; cases h; done)
        | (simp [Expr.loadOf?]; done)
        | (intro _; simp [Expr.desigPath]; done)))

theorem VT.red {X : C.Ctx} {pb : String → Option (C.BlockId × Nat)} {x y : C.RExpr} {m m' : C.Mem}
    (h : C.Red X x m y m') :
    ∀ (k : Expr), Expr.covered k = true →
      (∀ n ty ks, x = .op n ty ks → ∀ r ∈ ks, NotAmbR r) →
      (∀ x' lty lcat lloc cst fe rp ty ks v fp b o s,
        x = .op (.conv .lvalue (.mk (.var (.local x')) lty lcat lloc) cst fe rp) ty ks →
        ptrRootOk addr ws x' = true → y = .val v fp → v = .ptr (.blk b o s) → pb x' = some (b, o)) →
      VT (X.L.comps X.act.unit) (rootBase X addr pb) addr ws k x →
      VT (X.L.comps X.act.unit) (rootBase X addr pb) addr ws k y := by
  induction h
  all_goals intro k hc hamb hps hs
  all_goals first
    | (have := hs.op_node hc; simp [coveredNode] at this; done)
    | (have := hs.seqd_node hc; simp [coveredNode] at this; done)
    | (have := hs.src_node hc; simp [coveredNode] at this; done)
    | (simp only [VT] at hs ⊢; subst hs; plain_tac; done)
    | (obtain ⟨⟨_, _, _, rfl⟩, _⟩ := vt_op.mp hs; simp only [VT]; plain_tac; done)
    | (simp only [VT] at hs ⊢; obtain ⟨⟨_, _, _, rfl⟩, _⟩ := hs; plain_tac; done)
    | skip
  case localVar hx => simp only [VT] at hs ⊢; subst hs; exact valOk_localVar hx
  case globalVar hx => simp only [VT] at hs ⊢; subst hs; exact valOk_globalVar hx
  case deref =>
    obtain ⟨⟨_, _, _, rfl⟩, hks⟩ := vt_op.mp hs
    have := hks 0 _ rfl
    simp only [KidVT, kids, C.kidsOf, Option.getD_some, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, VT] at this
    simp only [VT]; exact valOk_deref this
  case arrayDecay =>
    obtain ⟨⟨_, _, _, rfl⟩, hks⟩ := vt_op.mp hs
    have := hks 0 _ rfl
    simp only [KidVT, kids, C.kidsOf, Option.getD_some, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, VT] at this
    simp only [VT]; exact valOk_arrayDecay this
  case member hm _ _ _ ha =>
    obtain ⟨⟨_, _, _, rfl⟩, hks⟩ := vt_op.mp hs
    have := hks 0 _ rfl
    simp only [KidVT, kids, C.kidsOf, Option.getD_some, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, VT] at this
    have hn := hamb _ _ _ rfl _ List.mem_cons_self
    simp only [NotAmbR] at hn
    simp only [VT]; exact valOk_member this hn hm ha
  case ptrAdd ha =>
    obtain ⟨⟨_, _, _, rfl⟩, hks⟩ := vt_op.mp hs
    have := hks 0 _ rfl
    simp only [KidVT, kids, C.kidsOf, Option.getD_some, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, VT] at this
    have hn := hamb _ _ _ rfl _ List.mem_cons_self
    simp only [NotAmbR] at hn
    simp only [VT]; exact valOk_ptrAdd this hn ha
  case load =>
    obtain ⟨⟨_, _, _, rfl⟩, _⟩ := vt_op.mp hs
    simp only [VT]
    exact valOk_load fun x lty lcat lloc b o s hl hok hv => by
      subst hl; exact hps x lty lcat lloc _ _ _ _ _ _ _ b o s rfl hok rfl hv
  case loadAgg | loadNullptr | logR => simp only [VT, ValOk]
  case bfLoad =>
    obtain ⟨⟨_, _, _, rfl⟩, hks⟩ := vt_op.mp hs
    have h0 := hks 0 _ rfl
    simp only [KidVT, kids, C.kidsOf, Option.getD_some, List.cons_append, List.nil_append,
      List.getElem?_cons_zero] at h0
    have := h0.op_node (covered_kid hc (i := 0) (by simp [kids, C.kidsOf]))
    simp [coveredNode] at this
  case unfold n ty cat loc es m hes =>
    simp only [VT] at hs; subst hs
    refine vt_op.mpr ⟨⟨ty, cat, loc, rfl⟩, fun i r hr => ?_⟩
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    have hi : i < nk n := by
      simp only [nk, hes, Option.getD_some]; exact (List.getElem?_eq_some_iff.mp ha).1
    unfold KidVT; rw [kids_getElem?_lt hi, hes]; simp only [Option.getD_some, ha, VT]
  case vmUnfold n ty cat loc es m hes =>
    have := hs.src_node hc; rw [vmKids_uncovered hes] at this; cases this
  case vmStride hsz =>
    have := hs.op_node hc; rw [vmStride_uncovered hsz] at this; cases this
  case logAndL t _ =>
    cases t <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [VT, ValOk]
    · exact hs.seqStart (j := 1) rfl (by omega)
  case logOrL t _ =>
    cases t <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hs.seqStart (j := 1) rfl (by omega)
    · simp only [VT, ValOk]
  case condL b _ =>
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hs.seqStart (j := 2) rfl (by omega)
    · exact hs.seqStart (j := 1) rfl (by omega)
  case commaL => exact hs.seqStart (j := 1) rfl (by omega)
  case pendFire => simp only [VT] at hs; exact hs
  case pendLiftSeqd => simp only [VT] at hs ⊢; exact hs
  case pendLift n ty ks i st k₀ m _ hk =>
    obtain ⟨hk', hks⟩ := vt_op.mp hs
    have hi : KidVT (X.L.comps X.act.unit) (rootBase X addr pb) addr ws n i k₀ := by
      have := hks i _ hk
      unfold KidVT at this ⊢
      split at this
      · simp only [VT] at this; exact this
      · simp [C.RExpr.done] at this
    simp only [VT]
    exact (vt_op (ty := ty)).mpr ⟨hk', vtL_set hks hi⟩
  case defer hsl _ _ _ _ _ _ _ ih =>
    have := ih k hc hamb (fun x' lty lcat lloc cst fe rp ty ks v fp b o s hx => by
      cases hx; exact absurd rfl (storeLhs_conv hsl _ _ _ _ _)) hs
    simp only [VT]; exact this
  case compoundRead hl _ _ _ _ _ _ _ _ _ =>
    obtain ⟨hk', hks⟩ := vt_op.mp hs
    refine vt_op.mpr ⟨hk', fun i r' hr => ?_⟩
    match i, hr with
    | 0, hr => exact hks 0 r' hr
    | 1, hr => exact hks 1 r' hr
    | 2, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr; unfold KidVT; rw [compoundLhs_kids2 hl]; rfl
  case compoundHeld hl _ _ _ _ ih =>
    refine ih k hc (fun n ty ks hx r hr => ?_) (fun x' lty lcat lloc cst fe rp ty ks v fp b o s hx => by
      cases hx; exact absurd rfl (compoundLhs_storeLhs hl _ _ _ _ _)) (vt_op_dropLast (ks := [_, _]) hs)
    cases hx
    exact hamb _ _ _ rfl r (List.mem_append_left _ hr)
  case compoundDrop => exact vt_op_dropLast (ks := [_, _]) hs
  case conv hc' =>
    obtain ⟨⟨_, _, _, rfl⟩, _⟩ := vt_op.mp hs
    obtain ⟨h1, h2⟩ := conv_kind hc'
    simp only [VT]
    refine valOk_plainV (fun _ _ _ _ _ _ h => by cases h) ?_ (fun _ _ _ _ _ _ _ h => by cases h; exact h2 rfl)
    unfold Expr.loadOf?; split
    · rename_i heq; simp only [Expr.mk.injEq, ExprNode.conv.injEq] at heq; exact absurd heq.1.1 h1
    · rfl
  case convEnumFlt hk _ _ =>
    obtain ⟨⟨_, _, _, rfl⟩, _⟩ := vt_op.mp hs
    simp only [VT]
    refine valOk_plainV (fun _ _ _ _ _ _ h => by cases h) ?_ (fun _ _ _ _ _ _ _ h => by
      cases h; rcases hk with h | h | h <;> cases h)
    unfold Expr.loadOf?; split
    · rename_i heq; simp only [Expr.mk.injEq, ExprNode.conv.injEq] at heq
      rcases hk with h | h | h <;> rw [h] at heq <;> cases heq.1.1
    · rfl
  case memberVal | memberValAgg =>
    obtain ⟨⟨_, _, _, rfl⟩, _⟩ := vt_op.mp hs
    simp only [VT]
    exact valOk_plainV (fun _ _ _ _ _ _ h => by cases h) (by simp [Expr.loadOf?])
      (fun _ _ _ _ _ _ _ h => by cases h)
  case valR hn _ =>
    simp only [VT] at hs ⊢
    obtain ⟨⟨_, _, _, rfl⟩, _⟩ := hs
    rcases hn with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact valOk_plainV (fun _ _ _ _ _ _ h => by cases h) (by simp [Expr.loadOf?])
        (fun _ _ _ _ _ _ _ h => by cases h)
  all_goals fail "remaining"

/-- In every state of the run, the finished designators and pointers of
the designated spine nodes decompose where `ValOk` asks (block
pointers, along an extracted path), the `ptr` roots' bases being the
pointers `pb` gives. -/
theorem VT.run {X : C.Ctx} {e : Expr} {addr : List String} {pb : String → Option (C.BlockId × Nat)}
    (hc : Expr.covered e = true)
    {r : C.RExpr} {m : C.Mem} {H : Hist} (h : ExprRun X e (StepOk addr e pb) r m H) :
    VT (X.L.comps X.act.unit) (rootBase X addr pb) addr (Expr.writtenLocals e) e r := by
  induction h with
  | start => simp [VT]
  | red _ hp hred hg ih =>
    obtain ⟨k, hck, hsk, hb⟩ := VT.plugB (PlugB.of_plugRed hp) (red_not_done hred) hc ih
    exact hb (VT.red hred k hck hg.1 hg.2 hsk)
  | call _ hp _ ih =>
    obtain ⟨k, _, hsk, hb⟩ := VT.plugB (PlugB.of_plug hp) rfl hc ih
    obtain ⟨⟨_, _, _, rfl⟩, _⟩ := vt_op.mp hsk
    exact hb ⟨_, _, _, _, _, _, _, rfl⟩
  | ret _ hp ih =>
    obtain ⟨k, _, hsk, hb⟩ := VT.plugB (PlugB.of_plugRet hp) rfl hc ih
    simp only [VT] at hsk
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hsk
    exact hb (valOk_plainV (fun _ _ _ _ _ _ h => by cases h) (by simp [Expr.loadOf?])
      (fun _ _ _ _ _ _ _ h => by cases h))

end TreeRed

end VerifiedCC.Frontend.Slice
