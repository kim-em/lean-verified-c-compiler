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
memory arbitrarily (the callee runs in between). Every `ExprRun` is an
`ExprReachH` (`ExprRun.reachH`), so B2 applies to it.

`b1` concludes `Agrees` for one valuation, under two premises that are
debts PR B's composed theorem must not carry: no designated root's value
is ambiguous (`Ptr.amb`, #1253), and the block of each `ptr` root is not
written during the evaluation (#1255).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-- The states and memories the evaluation of the full expression `e`
passes through in its own activation, with context `X`, and which nodes
made each touch (as `ExprReachH`): each step of a redex is from the
memory the previous step left; a call's start and its return may leave
any memory (the callee runs in between). -/
inductive ExprRun (X : C.Ctx) (e : Expr) : C.RExpr → C.Mem → Hist → Prop
  | start {m} : ExprRun X e (.src e) m fun _ _ => False
  | red {r x y r' m m' H} : ExprRun X e r m H → C.PlugRed r x y r' → C.Red X x m y m' →
      ExprRun X e r' m' fun p t => H p t ∨ (PlugAt x.isBuiltin e r p x y r' ∧ Made x y t)
  | call {r f args fty gen ty kids vs fps r' m m' H} : ExprRun X e r m H →
      C.Plug r (.op (.call f args fty gen) ty kids) (.hole fps.flatten) r' →
      C.valsOf kids = some (vs, fps) → ExprRun X e r' m' H
  | ret {r fp v r' m m' H} : ExprRun X e r m H → C.PlugRet r (.hole fp) (.val v fp.settleCall) r' →
      ExprRun X e r' m' H

/-- An `ExprRun` is an `ExprReachH`: B2 applies to it. -/
theorem ExprRun.reachH {X : C.Ctx} {e : Expr} {r : C.RExpr} {m : C.Mem} {H : Hist}
    (h : ExprRun X e r m H) : ExprReachH X e r H := by
  induction h with
  | start => exact .start
  | red _ hp hr ih => exact .red ih hp hr
  | call _ hp hv ih => exact .call ih hp hv
  | ret _ hp ih => exact .ret ih hp

/-! ## The premises

`SizeAgrees` ties the access sizes the designations use to the
semantics'. `NoAmb` and `PtrStable` are debts (#1253, #1255): PR B's
composed theorem must not carry them. -/

/-- The sizes `size` gives are those of the chunks the semantics
accesses with. -/
def SizeAgrees (X : C.Ctx) (size : QualType → Option Nat) : Prop :=
  ∀ q n c al, size q = some n → C.accessOf X.L.target q = some (c, al) → n = c.size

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

/-- No step of the run applies a rule to an operand that is an
ambiguous pointer (#1253). -/
def NoAmb (X : C.Ctx) (e : Expr) : Prop :=
  ∀ {r x y r' : C.RExpr} {m m' : C.Mem} {H : Hist}, ExprRun X e r m H → C.PlugRed r x y r' →
    C.Red X x m y m' → ∀ n ty ks, x = .op n ty ks → ∀ k ∈ ks, NotAmbR k

/-- Each read of a `ptr` root `x` in the run (an automatic object that
the full expression does not write and whose address is not taken,
`ptrRootOk`) gives the pointer `pb x` (#1255). -/
def PtrStable (X : C.Ctx) (e : Expr) (addr : List String) : Prop :=
  ∃ pb : String → Option (C.BlockId × Nat),
    ∀ {r x y r' : C.RExpr} {m m' : C.Mem} {H : Hist}, ExprRun X e r m H → C.PlugRed r x y r' →
      C.Red X x m y m' → ∀ x' lty lcat lloc cst fe rp ty ks v fp b o,
        x = .op (.conv .lvalue (.mk (.var (.local x')) lty lcat lloc) cst fe rp) ty ks →
        ptrRootOk addr (Expr.writtenLocals e) x' = true → y = .val v fp → v = .ptr (.blk b o) →
        pb x' = some (b, o)

/-! ## Decompositions of designators -/

/-- The bases of the roots that do not depend on an access: a variable's
block at offset 0, and the pointer `pb` gives a `ptr` root. -/
def rootBase (X : C.Ctx) (pb : String → Option (C.BlockId × Nat)) : DRoot → Option (C.BlockId × Nat)
  | .named _ true x => (X.act.locals x).map (·, 0)
  | .named _ false x => (X.L.resolve X.act.unit x).map (·, 0)
  | .ptr x => pb x
  | .opaque _ => none

/-- `σ` gives the roots that do not depend on an access the bases `B`
gives. -/
def Fixes (B : DRoot → Option (C.BlockId × Nat)) (σ : DVal) : Prop :=
  ∀ r, (∀ q, r ≠ .opaque q) → σ.base r = B r

/-- The pointer `p` is the address the root and path `rp` give under
`σ`. -/
def PtrAt (cs : Array Composite) (σ : DVal) (rp : DRoot × List DStep) (p : C.Ptr) : Prop :=
  ∃ b off o k, p = .blk b off ∧ σ.base rp.1 = some (b, o) ∧ pathOff cs σ rp.2 = some k ∧
    (off : Int) = o + k

/-- Where `p` has a block, some valuation that fixes `B` decomposes it
along `rp`. -/
def DecOk (cs : Array Composite) (B : DRoot → Option (C.BlockId × Nat)) (rp : DRoot × List DStep)
    (p : C.Ptr) : Prop :=
  ∀ b off, p = .blk b off → ∃ σ, Fixes B σ ∧ PtrAt cs σ rp p

/-- A finished state of the source node `k`: its designator decomposes
along `k`'s designation path, for every access position; its pointer
value along `k`'s path as the operand of a `*` (`Expr.ptrDesig`), and
the pointer of an array decay along the array's path. -/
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

/-- A root and path that only the access at `pos` names: an opaque root
is `pos`'s, and every slot is `pos`'s, at a place before the path's end. -/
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
  intro b off hp
  refine ⟨⟨fun r => if r = .opaque pos then some (b, off) else B r, fun _ => 0⟩, fun r hr => ?_, ?_⟩
  · simp only [hr pos, ite_false]
  · exact ⟨b, off, off, 0, hp, by simp, rfl, by simp⟩

theorem norm_notAmb {m : C.Mem} {p : C.Ptr} (h : NotAmb p) : m.norm p = p := by
  cases p with
  | amb => exact absurd h id
  | _ => rfl

/-- A local variable's designator is its block. -/
theorem valOk_localVar {X : C.Ctx} {pb : String → Option (C.BlockId × Nat)} {x : String} {b : C.BlockId}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {f : C.Footprint} (hx : X.act.locals x = some b) :
    ValOk cs (rootBase X pb) addr ws (.mk (.var (.local x)) ty cat loc) (.loc (.blk b 0) f) := by
  intro pos rp h b' off hp
  simp only [Expr.desigPath, Option.some.injEq] at h; subst h
  cases hp
  exact ⟨⟨rootBase X pb, fun _ => 0⟩, fun _ _ => rfl, b, 0, 0, 0, rfl, by simp [rootBase, hx], rfl, by simp⟩

/-- A global's designator is its symbol's block. -/
theorem valOk_globalVar {X : C.Ctx} {pb : String → Option (C.BlockId × Nat)} {x : String} {b : C.BlockId}
    {nm : Option String} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {f : C.Footprint}
    (hx : X.L.resolve X.act.unit x = some b) :
    ValOk cs (rootBase X pb) addr ws (.mk (.var (.global x nm)) ty cat loc) (.loc (.blk b 0) f) := by
  intro pos rp h b' off hp
  simp only [Expr.desigPath, Option.some.injEq] at h; subst h
  cases hp
  exact ⟨⟨rootBase X pb, fun _ => 0⟩, fun _ _ => rfl, b, 0, 0, 0, rfl, by simp [rootBase, hx], rfl, by simp⟩

/-- `*q` designates what `q` points to. -/
theorem valOk_deref {q : Expr} {sb : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p : C.Ptr}
    {f f' : C.Footprint} (hq : ValOk cs B addr ws q (.val (.ptr p) f)) :
    ValOk cs B addr ws (.mk (.deref q sb) ty cat loc) (.loc p f') := by
  intro pos rp h
  simp only [Expr.desigPath, Option.some.injEq] at h; subst h
  exact hq.1 pos

/-- A member's designator is its structure's, plus its offset. -/
theorem valOk_member {m : C.Mem} {e : Expr} {c : CompositeId} {i : Nat} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p p' : C.Ptr} {f f' : C.Footprint} {mb : Member} (he : ValOk cs B addr ws e (.loc p f))
    (hn : NotAmb p) (hm : C.memberOf cs c i = some mb) (ha : m.PtrAdd (m.norm p) mb.offset p') :
    ValOk cs B addr ws (.mk (.member e c i) ty cat loc) (.loc p' f') := by
  intro pos rp h b' off' hp'
  simp only [Expr.desigPath, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, pa⟩, hpa, rfl⟩ := h
  rw [norm_notAmb hn] at ha
  generalize hko : (mb.offset : Int) = ko at ha
  cases ha with
  | @blk b off k blk _ _ _ _ h0 _ =>
    obtain ⟨σ, hf, b₁, off₁, o, k₁, hp, hb, hk, ho⟩ := he pos _ hpa b off rfl
    cases hp; cases hp'
    refine ⟨σ, hf, _, _, o, k₁ + mb.offset, rfl, hb, pathOff_snoc_mem hm hk, ?_⟩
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

/-- Pointer arithmetic on a pointer that is not ambiguous stays in its
block. -/
theorem ptrAdd_blk {m : C.Mem} {p p' : C.Ptr} {k : Int} (hn : NotAmb p) (ha : m.PtrAdd (m.norm p) k p') :
    ∃ b off, p = .blk b off ∧ p' = .blk b ((off : Int) + k).toNat ∧ 0 ≤ (off : Int) + k := by
  rw [norm_notAmb hn] at ha
  cases ha with
  | blk _ _ _ _ h0 _ => exact ⟨_, _, rfl, rfl, h0⟩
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
the subscript times the stride, the subscript's value being its slot's.
Other pointer arithmetic gives an opaque root. -/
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
  obtain ⟨b₀, off₀, rfl, rfl, h0⟩ := ptrAdd_blk hn ha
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
      intro b' off' hp'
      cases hp'
      obtain ⟨σ, hf, _, _, o, k, hp, hbase, hk, ho⟩ := hb.2 a c fe rp t₁ c₁ l₁ rfl pos _ hpa b₀ off₀ rfl
      cases hp
      refine ⟨{ σ with idx := fun sl => if sl = (pos, pa.length) then n else σ.idx sl }, hf, _, _, o,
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
        intro b' off' hp'
        cases hp'
        have hq : Expr.ptrDesig addr ws pos b = (.ptr x, []) := by
          rw [ptrDesig_other (fun _ _ _ _ _ _ h => by subst h; simp [Expr.loadOf?] at hx), hx]
          simp [hok]
        have := hb.1 pos b₀ off₀ rfl
        rw [hq] at this
        obtain ⟨σ, hf, _, _, o, k, hp, hbase, hk, ho⟩ := this
        cases hp
        simp only [pathOff, Option.some.injEq] at hk; subst hk
        refine ⟨{ σ with idx := fun sl => if sl = (pos, 0) then n else σ.idx sl }, hf, _, _, o,
          sz * n, rfl, hbase, by simp [pathOff], ?_⟩
        rw [Int.toNat_of_nonneg h0]; rw [Int.mul_comm]; omega
      · exact decOk_opaque
    · exact decOk_opaque

/-- A read: of a `ptr` root, the pointer the run reads there
(`PtrStable`); otherwise an opaque root. -/
theorem valOk_load {l : Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {v : C.Val} {f : C.Footprint} {X : C.Ctx} {pb : String → Option (C.BlockId × Nat)}
    (hs : ∀ x lty lcat lloc b o, l = .mk (.var (.local x)) lty lcat lloc → ptrRootOk addr ws x = true →
      v = .ptr (.blk b o) → pb x = some (b, o)) :
    ValOk cs (rootBase X pb) addr ws (.mk (.conv .lvalue l cst fe rp) ty cat loc) (.val v f) := by
  cases v with
  | ptr p =>
    refine ⟨fun pos => ?_, fun _ _ _ _ _ _ _ h => by simp at h⟩
    rw [ptrDesig_other (fun _ _ _ _ _ _ h => by simp at h)]
    split
    · rename_i x hx
      split
      · rename_i hok
        intro b off hp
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
        exact ⟨⟨rootBase X pb, fun _ => 0⟩, fun _ _ => rfl, b, off, off, 0, rfl,
          by simp [rootBase, hs x lty lcat lloc b off rfl hok rfl], rfl, by simp⟩
      · exact decOk_opaque
    · exact decOk_opaque
  | _ => trivial

end Spine

end VerifiedCC.Frontend.Slice
