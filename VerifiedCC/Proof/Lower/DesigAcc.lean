/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigSyms
import VerifiedCC.Proof.Lower.DesigTyped
import VerifiedCC.Proof.Lower.DesigRed
import VerifiedCC.Proof.Lower.VolAccess
import VerifiedCC.Proof.Lower.VolWhole
import VerifiedCC.Proof.Lower.PathTypedRed
import VerifiedCC.Proof.Lower.ExprInstr
import VerifiedCC.Proof.Lower.SEStep
import VerifiedCC.Proof.Lower.TInvMem

/-!
# `VolAccAt` from the designation invariant (building blocks)

The proof of `VolAccAt` (VolAccess.lean) is by contraposition at each
ordinary access (`OrdAccess`): an access that hits a volatile byte makes
its redex undefined. The C semantics judges the touch by the bits
(`Block.VolBits`, which a hit is) unless the access lies in the object
its lvalue names (`namedObj`), so the bits fallbacks need nothing
(`volTouch_of_hit`, `volTouchAgg_of_hit`); the named in-range branch
needs the root's volatility (D2, `GlobalTys`, `VolDeclOK`, the root
lemma `namedObj_ninv`), and so does a local root's
(`local_root_vol`). A block an activation names is storage of its
object's declared type, which has `TyNoVol` or is `AutoVolTy`
(`LocalBinds`, from `InvAt.localTys` and `ObjsVolOK`, `LocalTys.localVar`).
So a named in-range access with a hit is rooted at a variable with a
volatile part (`namedVol`), and its redex is undefined by the rule its
shape selects. A scalar access (`hN_scalar`, for `RedUB.volObj`) has a
volatile designation, or a non-volatile one that is an array of volatile
elements (a whole-array copy, say), whose one range covers the access;
an aggregate access (`hN_agg`) is covered by its designation's ranges;
otherwise the touch falls back to the bits (`Block.VolBits`,
`Block.VolAggAt`). A cast-away-`volatile` load is an ordinary access of
this kind, undefined at a hit. A member operand rooted at a local with a
volatile part is refused (`LocalMembersOK`), so the member typing is
vacuous there. The entry read of a volatile parameter (`C.EntryRead`),
the C model's silent load for parameter binding, is not an ordinary
access (`OrdAccess.scalar` excludes it); the lowering reads an
`C.EntryRead` conversion (marked, of its shape) by `LoadKind.entry` (`convKind_entry_iff`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem

/-- A hit (`¬ NoVolHit`) is a block's volatile bits. -/
theorem hit_bits {m : C.Mem} {b : C.BlockId} {off n : Nat} (h : ¬ IR.NoVolHit m b off n) :
    ∃ blk, m.blocks b = some blk ∧ blk.VolBits off n (fun _ => 255) := by
  cases hb : m.blocks b with
  | none => exact absurd (fun blk h' => by rw [hb] at h'; cases h') h
  | some blk =>
    exact ⟨blk, rfl, Classical.byContradiction fun hv => h fun blk' h' => by
      rw [hb] at h'; cases h'; exact hv⟩

/-- **`VolTouch` of a hit**: by the bits wherever the designation does
not judge, and by the named in-range branch's premise `hN` otherwise. -/
theorem volTouch_of_hit {X : Ctx} {e : Option Ast.Expr} {blk : C.Block} {off n : Nat}
    (hv : blk.VolBits off n (fun _ => 255))
    (hN : ∀ t v p loc lo hi, e.bind (namedObj X) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout X t = true →
      (v = true ∧ ∃ j k, off ≤ j ∧ j < off + n ∧ ((fun _ => (255 : BitVec 8)) j).getLsbD k = true) ∨
        ∃ r ∈ volRanges X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (hi.getD blk.size - lo) t,
          blk.VolBits (max (r.1 + lo) off) (min (r.2 + lo) (off + n) - max (r.1 + lo) off) (fun _ => 255)) :
    VolTouch X e blk off n (fun _ => 255) := by
  unfold VolTouch
  split
  · next t v p loc he =>
    split
    · next lo hi hl =>
      split
      · next hc => exact hN t v p loc lo hi he hl hc.1 hc.2.1 hc.2.2
      · exact hv
    · exact hv
  · exact hv

/-- **`VolTouchAgg` of an access**: by its candidate referents
(`Block.VolAggAt`, `hA`) wherever the designation does not judge, and
by the named in-range branch's premise `hN` otherwise. -/
theorem volTouchAgg_of {X : Ctx} {e : Option Ast.Expr} {blk : C.Block} {off n : Nat}
    (hA : blk.VolAggAt off n)
    (hN : ∀ t v p loc lo hi, e.bind (namedObj X) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout X t = true → v = true ∨ (arrayQuals t).volatile = true) :
    VolTouchAgg X e blk off n := by
  unfold VolTouchAgg
  split
  · next t v p loc he =>
    split
    · next lo hi hl =>
      split
      · next hc => exact hN t v p loc lo hi he hl hc.1 hc.2.1 hc.2.2
      · exact hA
    · exact hA
  · exact hA

/-- A volatile designation's hit is judged by it: an access of `n > 0`
bytes touches its first byte's bits. -/
theorem volTouch_vol {off n : Nat} (hn : 0 < n) :
    ∃ j k, off ≤ j ∧ j < off + n ∧ ((fun _ => (255 : BitVec 8)) j).getLsbD k = true :=
  ⟨off, 0, Nat.le_refl _, Nat.lt_add_of_pos_right hn, show (255 : BitVec 8).getLsbD 0 = true by decide⟩

/-- `Resolve` of a block pointer lands in its block. -/
theorem resolve_norm_blk {m : C.Mem} {b o n al b' off : Nat} {s : PtrSub} (h : m.Resolve (m.norm (.blk b o s)) n al b' off) :
    b' = b := by
  simp only [Mem.norm] at h
  cases h; rfl

/-- **The blocks an activation names** (c-2a-iii-2d-2b-2): the block of
each name is of the declared type of the activation's object by that
name (`localVar`), which has no volatile part or is an automatic
volatile object. `InvAt.volAcc` gives it from `InvAt.localTys`, the
activation's definition (`ActIn`) and `ObjsVolOK` (`LocalTys.localVar`). -/
def LocalBinds (L : C.Linked) (m : C.Mem) (a : C.Act) : Prop :=
  ∀ x b, a.locals x = some b → ∃ blk lv, m.blocks b = some blk ∧ a.localVar x = some lv ∧
    blk.ty = L.declTy a.unit lv.type ∧ (TyNoVol (L.comps a.unit) lv.type ∨ AutoVolTy lv.type)

/-- `LocalBinds` along a memory that keeps its blocks. -/
theorem LocalBinds.keep {L : C.Linked} {m m' : C.Mem} {a : C.Act} (h : LocalBinds L m a) (hk : TyKeep m m') :
    LocalBinds L m' a := by
  intro x b hb
  obtain ⟨blk, lv, hblk, hlv, hty, hv⟩ := h x b hb
  obtain ⟨blk', hb', he⟩ := hk.fwd_tySize hblk
  simp only [tySize, Prod.mk.injEq] at he
  exact ⟨blk', lv, hb', hlv, he.1.trans hty, hv⟩

/-- **The shapes of an ordinary access** (`accessed` with a designator):
its first operand is the location and its source is the first source
operand, or an overflow builtin's third, pointer, operand, whose
object is `addrObj` of the third argument. -/
theorem accessed_loc {r : C.RExpr} {p : C.Ptr} {t : QualType} {e : Ast.Expr} (h : C.accessed r = some (p, t, some e)) :
    (∃ n ty fp ks es, r = .op n ty (.loc p fp :: ks) ∧ (C.kidsOf n = some (e :: es) ∨ C.vmKids n = some (e :: es))) ∨
    (∃ o args nm fe ty k₁ k₂ fp q, r = .op (.builtin (.overflow o) args nm fe) ty [k₁, k₂, .val (.ptr p) fp] ∧
      args.toList[2]? = some q ∧ C.addrObj q = some e) := by
  unfold C.accessed at h
  split at h <;> (try cases h)
  all_goals first
    | (exact .inl ⟨_, _, _, _, _, rfl, .inl rfl⟩)
    | (exact .inl ⟨_, _, _, _, _, rfl, .inr rfl⟩)
    | skip
  obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, he⟩ := he
  obtain ⟨q, hq, hq'⟩ := Option.bind_eq_some_iff.1 he
  exact .inr ⟨_, _, _, _, _, _, _, _, q, rfl, hq, hq'⟩

/-- **A named lvalue's evaluated location is in its root's block** (D2,
`KidOK`; settled items 17, 27). -/
theorem named_root_block {L : C.Linked} {a : C.Act} {X : Ctx} {e : Ast.Expr} {p : C.Ptr} {fp o}
    (hk : KidOK L a e (.loc p fp)) (hc : ChainL e) (hn : namedObj X e = some o) :
    ∃ r b₀ o₀ w, rootL e = some r ∧ p = .blk b₀ o₀ w ∧ varBlock L a r = some b₀ := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (namedObj_root e hc hn)
  obtain ⟨-, b₀, o₀, _, hb, rfl⟩ := rootAt_blk (hk true (varBlock L a r) ⟨r, by simp [hr], rfl⟩)
  exact ⟨r, b₀, o₀, _, hr, rfl, hb⟩

/-- **A named pointer operand's value is in its root's block** (D2). -/
theorem named_root_block_ptr {L : C.Linked} {a : C.Act} {q : Ast.Expr} {p : C.Ptr} {fp r}
    (hk : KidOK L a q (.val (.ptr p) fp)) (hr : rootP q = some r) :
    ∃ b₀ o₀ w, p = .blk b₀ o₀ w ∧ varBlock L a r = some b₀ := by
  obtain ⟨-, b₀, o₀, _, hb, rfl⟩ := rootAt_ptr (hk false (varBlock L a r) ⟨r, by simp [hr], rfl⟩)
  exact ⟨b₀, o₀, _, rfl, hb⟩


/-! ### Sizes and volatile ranges by `typeSize` -/

/-- **Every byte of a named object with a volatile part is volatile**
(`VolWhole.volRangesWith_whole`, with the size `namedObj` gives it). -/
theorem volRangesWith_typeSize {X : Ctx} {tab : Nat → List (Nat × Nat)} :
    ∀ {t : QualType} {N : Nat}, hasVolatile t = true → typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t = some N →
      volRangesWith X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) tab N t = wholeRange N
  | ⟨.array e len, q, w⟩, N, hv, hs => by
    unfold volRangesWith
    cases hq : q.volatile
    · simp only [Bool.false_eq_true, ite_false]
      have he : hasVolatile e = true := by simpa [hasVolatile, hq] using hv
      cases len with
      | fixed m =>
        obtain ⟨te, qe, we⟩ := e
        simp only [typeSize] at hs
        obtain ⟨sz, hse, rfl⟩ := Option.map_eq_some_iff.1 hs
        rw [hse]
        simp only
        by_cases h0 : sz = 0
        · subst h0; simp [wholeRange]
        · rw [volRangesWith_typeSize (t := ⟨te, qe, we⟩) he hse]
          simp [wholeRange, h0, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0)]
      | _ => simp [typeSize, objSize, scalarSize] at hs
    · simp
  | ⟨.composite c, q, w⟩, _, hv, _ => by
    have hq : q.volatile = true := by simpa [hasVolatile] using hv
    simp [volRangesWith, hq]
  | ⟨.void, q, _⟩, _, hv, _ | ⟨.int _, q, _⟩, _, hv, _ | ⟨.enum _, q, _⟩, _, hv, _
  | ⟨.float _, q, _⟩, _, hv, _ | ⟨.complex _, q, _⟩, _, hv, _ | ⟨.pointer _, q, _⟩, _, hv, _
  | ⟨.function _, q, _⟩, _, hv, _ | ⟨.nullptr, q, _⟩, _, hv, _ | ⟨.atomic .., q, _⟩, _, hv, _ => by
    have hq : q.volatile = true := by simpa [hasVolatile] using hv
    simp [volRangesWith, hq]

/-! ### A global root -/

mutual
/-- A global root is among the symbols an lvalue refers to. -/
theorem refs_of_rootL : ∀ (e : Ast.Expr) {s o}, rootL e = some (.global s o) → s ∈ exprRefs e
  | ⟨n, ty, c, l⟩, s, o, h => by
    cases n
    case var r => simp only [rootL, Option.some.injEq] at h; subst h; simp [exprRefs, nodeRefs]
    case member e _ _ => simp only [rootL] at h; simpa [exprRefs, nodeRefs] using refs_of_rootL e h
    case deref p _ => simp only [rootL] at h; simpa [exprRefs, nodeRefs] using refs_of_rootP p h
    all_goals simp [rootL] at h

/-- A global root is among the symbols a pointer expression refers to. -/
theorem refs_of_rootP : ∀ (p : Ast.Expr) {s o}, rootP p = some (.global s o) → s ∈ exprRefs p
  | ⟨n, ty, c, l⟩, s, o, h => by
    cases n
    case conv k a _ _ _ =>
      cases k
      case arrayDecay => simp only [rootP] at h; simpa [exprRefs, nodeRefs] using refs_of_rootL a h
      all_goals
        simp only [rootP] at h; split at h
        · simpa [exprRefs, nodeRefs] using refs_of_rootP a h
        · cases h
    case ptrAdd q j _ _ => simp only [rootP] at h; simp [exprRefs, nodeRefs, refs_of_rootP q h]
    case addrOf e =>
      rcases e with ⟨en, ety, ec, el⟩
      cases en
      case deref q _ => simp only [rootP] at h; simpa [exprRefs, nodeRefs] using refs_of_rootP q h
      all_goals simp only [rootP] at h; simpa [exprRefs, nodeRefs] using refs_of_rootL _ h
    case comma a b => simp only [rootP] at h; simp [exprRefs, nodeRefs, refs_of_rootP b h]
    case vlaBoundExpr x a b => simp only [rootP] at h; simp [exprRefs, nodeRefs, refs_of_rootP b h]
    all_goals simp [rootP] at h
end

/-- **The member typing of a global root** (`MemsC`), from `PathTyped`
(`MemberTyped`) of the root path's member operands and the root being
used by its unit. -/
theorem memsC_of_pt {L : C.Linked} {a : C.Act} {e : Ast.Expr} {s : String} {o} {P : Program}
    (hpt : ∀ e' ∈ exprMems e, MemberTyped L a.unit e') (hP : L.units[a.unit]? = some P) (hu : s ∈ usedSyms P) :
    MemsC ⟨L, a⟩ (.global s o) e := by
  intro e' he' hr T hT hv ob hn
  simp only [rootTy, hP] at hT
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hT
  exact hpt e' he' s o P g hr hP (by simp [hu]) hg hv a rfl ob hn

open VolFree VolWhole in
/-- **A global root whose block has a volatile bit is of a type with a
volatile part, sized in its unit** (task 1 of handoff 10): the block
keeps the declared type of one of the symbol's declarations
(`GlobalTys`), which has a volatile part (D1, `VolDeclOK`), so the
unit's own compatible declaration has one (`Linked.WF.sameObjType`),
and is sized, being used (`used_sized_of_volatile'`). -/
theorem global_root_vol {L : C.Linked} {a : C.Act} {m : C.Mem} {s : String} {b₀ : C.BlockId} {blk : C.Block}
    {T : QualType} {P : Program} {j k : Nat} (hwf : L.WF) (hG : GlobalTys L m) (hD : VolDeclOK m)
    (hb : L.resolve a.unit s = some b₀) (hblk : m.blocks b₀ = some blk) (hv : blk.VolatileAt j k)
    (hr : rootTy ⟨L, a⟩ (.global s none) = some T) (hP : L.units[a.unit]? = some P) (hu : s ∈ usedSyms P) :
    hasVolatile T = true ∧ (typeSize L.target (L.comps a.unit) (L.enums a.unit) T).isSome = true := by
  simp only [rootTy, hP] at hr
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hr
  have hgs : g.symbol = s := by simpa using List.find?_some hg
  have hgm : g ∈ P.globals.toList := List.mem_of_find?_eq_some hg
  have hl : declLinkage P s = some g.linkage := by simp [declLinkage, hg]
  simp only [Linked.resolve, hP, hl, Linked.blockOf] at hb
  split at hb
  · rename_i hsym
    cases hb
    have hsb : L.syms[L.syms.idxOf (symOf a.unit s g.linkage)]? = some (symOf a.unit s g.linkage) := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hsym), List.getElem_idxOf]
    obtain ⟨blk', hb', blk₀, hib, hty⟩ := hG _ _ hsb
    rw [hblk] at hb'; cases hb'
    have hd : (a.unit, g) ∈ L.objDecls (symOf a.unit s g.linkage) := hgs ▸ mem_objDecls hP hgm
    have key : ∃ d ∈ L.objDecls (symOf a.unit s g.linkage), blk.ty = L.declTy d.1 d.2.type := by
      cases hib with
      | fnUnit _ _ _ _ _ h => rw [h] at hty; simp [Block.VolatileAt, hty] at hv
      | fnEnv _ _ _ _ _ _ h => rw [h] at hty; simp [Block.VolatileAt, hty] at hv
      | @objUnit u g₀ n bs _ hd₀ _ _ _ _ _ _ _ h =>
        have hmem : (u, g₀) ∈ L.objDefs (symOf a.unit s g.linkage) := by rw [hd₀]; exact List.mem_singleton_self _
        exact ⟨_, (List.mem_filter.1 (VerifiedCC.C.mem_keepFirstCommon hmem)).1, hty.trans h⟩
      | objEnv _ _ _ _ _ _ _ _ hdt =>
        obtain ⟨d, hdm, hdty, -⟩ := hdt
        exact ⟨d, hdm, hty.trans hdty⟩
    obtain ⟨d, hdm, hO⟩ := key
    have hvT : hasVolatile g.type = true := by
      rcases hD _ _ _ hblk hO with hn | hvO
      · exact absurd hv (hn j k)
      · obtain ⟨hcvr, R, -, -, hty'⟩ := hwf.sameObjType _ hsym d hdm _ hd
        have hq : d.2.type.quals.volatile = g.type.quals.volatile := by
          simpa [Quals.cvr] using congrArg Quals.volatile hcvr
        exact hasVolatile_of_compat hq hty' hvO
    refine ⟨hvT, ?_⟩
    obtain ⟨n, hn⟩ := hwf.used_sized_of_volatile' hsym hd (.inr ⟨P, hP, hgs ▸ hu⟩) hvT
    exact Option.isSome_iff_exists.2 ⟨n, typeSize_of_objSize hn⟩
  · cases hb


/-! ### A local root -/

/-- **A local root whose block has a volatile bit is of a type with a
volatile part, sized in its unit** (c-2a-iii-2d-2b-2): the block is of
its object's declared type (`LocalBinds`), which has a volatile bit, so
it is not `TyNoVol` and is an automatic volatile object (`AutoVolTy`),
with a volatile part; its size is the block's declared type's
(`VolSyms`), which is its `objSize` (`AutoVolTy.typedSize_eq`). A
member operand rooted there would need `C.hasVolatile lv.type = false`
(`LocalMembersOK`), against the volatile automatic type of this branch,
so the root lemma's member typing (`MemsC`) holds vacuously. -/
theorem local_root_vol {L : C.Linked} {a : C.Act} {m : C.Mem} {e : Ast.Expr} {x : String} {b : C.BlockId}
    {blk : C.Block} {j k : Nat} (hA : LocalBinds L m a) (hS : VolSyms L m)
    (hb : a.locals x = some b) (hblk : m.blocks b = some blk) (hv : blk.VolatileAt j k)
    (hpt : SrcPT L a.unit a.body (exprMems e) (exprRefs e)) (hro : rootL e = some (.local x))
    {o} (hn : namedObj ⟨L, a⟩ e = some o) :
    ∃ T, NInv ⟨L, a⟩ T o ∧ hasVolatile T = true ∧ (typeSize L.target (L.comps a.unit) (L.enums a.unit) T).isSome = true := by
  obtain ⟨blk', lv, hblk', hlv, hty, hnv⟩ := hA x b hb
  rw [hblk] at hblk'; cases hblk'
  have hAV : AutoVolTy lv.type := hnv.resolve_left fun h => IR.NoVolTy.block (by rw [hty]; exact h _ _ _) j k hv
  have hmem : lv ∈ a.body.params.toList.map (·.var) ++ a.body.locals.toList ∧ lv.name = x := by
    have h := hlv
    simp only [C.Act.localVar] at h
    exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  have hmc : MemsC ⟨L, a⟩ (.local x) e := by
    intro e' he' hr T hT hvT _ _
    simp only [rootTy, hlv, Option.map_some, Option.some.injEq] at hT
    subst hT
    have := (hpt.1 e' he').2 x hr lv hmem.1 hmem.2
    rw [hvT] at this; cases this
  obtain ⟨T, hT, hi⟩ := namedObj_ninv e hmc hro hn
  simp only [rootTy, hlv, Option.map_some, Option.some.injEq] at hT
  subst hT
  refine ⟨lv.type, hi, hAV.hasVolatile, ?_⟩
  obtain ⟨-, O, hO, N, hN, -⟩ := hS b blk hblk ⟨j, k, hv⟩
  rw [hty] at hO
  simp only [Linked.declTy, DeclTy.declared.injEq] at hO
  subst hO
  simp only [C.ObjType.size, hAV.typedSize_eq] at hN
  exact Option.isSome_iff_exists.2 ⟨N, VolWhole.typeSize_of_objSize hN⟩

/-! ### The named in-range branch -/

/-- **A named access in a block with a volatile bit is rooted at a
variable with a volatile part, sized in its unit**: D2 places it in its
root's block (`hR`); a local root's is of a type with one
(`local_root_vol`), and so is a global's (`global_root_vol`), whose
designation keeps it (`namedObj_ninv`, with `PathTyped`'s member
typing). -/
theorem namedVol {L : C.Linked} {a : C.Act} {m : C.Mem} {e : Ast.Expr} {b : C.BlockId} {blk : C.Block}
    {off n : Nat} (hwf : L.WF) (hG : GlobalTys L m) (hD : VolDeclOK m) (hS : VolSyms L m) (hA : LocalBinds L m a)
    (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255))
    (hpt : SrcPT L a.unit a.body (exprMems e) (exprRefs e))
    (hR : ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r, rootL e = some r ∧ varBlock L a r = some b)
    {o} (hn : namedObj ⟨L, a⟩ e = some o) :
    ∃ T, NInv ⟨L, a⟩ T o ∧ hasVolatile T = true ∧ (typeSize L.target (L.comps a.unit) (L.enums a.unit) T).isSome = true := by
  obtain ⟨r, hro, hb⟩ := hR o hn
  obtain ⟨j, k, -, -, -, hvj⟩ := hv
  cases r with
  | «local» x => exact local_root_vol hA hS hb hblk hvj hpt hro hn
  | «global» s so =>
    cases so with
    | some _ => cases hb
    | none =>
      obtain ⟨P, hP, hu⟩ := hpt.2 s (refs_of_rootL e hro)
      obtain ⟨T, hT, hi⟩ := namedObj_ninv e (memsC_of_pt (fun e' he' => (hpt.1 e' he').1) hP hu) hro hn
      obtain ⟨hvT, hsz⟩ := global_root_vol hwf hG hD hb hblk hvj hT hP hu
      exact ⟨T, hi, hvT, hsz⟩

/-- **`VolTouch`'s named in-range premise at a hit** (`volTouch_of_hit`):
a volatile designation touches the access's first byte; a non-volatile
one is an array of volatile elements filling its instance
(`NInv`'s position fact), all of whose bytes are volatile
(`volRangesWith_typeSize`), so its one range covers the access, whose
bits are the hit. -/
theorem hN_scalar {L : C.Linked} {a : C.Act} {m : C.Mem} {e : Ast.Expr} {b : C.BlockId} {blk : C.Block}
    {off n : Nat} (hn0 : 0 < n) (hwf : L.WF) (hG : GlobalTys L m) (hD : VolDeclOK m) (hS : VolSyms L m) (hA : LocalBinds L m a)
    (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255))
    (hpt : SrcPT L a.unit a.body (exprMems e) (exprRefs e))
    (hR : ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r, rootL e = some r ∧ varBlock L a r = some b) :
    ∀ t v p loc lo hi, (some e).bind (namedObj ⟨L, a⟩) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout ⟨L, a⟩ t = true →
      (v = true ∧ ∃ j k, off ≤ j ∧ j < off + n ∧ ((fun _ => (255 : BitVec 8)) j).getLsbD k = true) ∨
        ∃ r ∈ volRanges L.target (L.comps a.unit) (L.enums a.unit) (hi.getD blk.size - lo) t,
          blk.VolBits (max (r.1 + lo) off) (min (r.2 + lo) (off + n) - max (r.1 + lo) off) (fun _ => 255) := by
  intro t v p loc lo hi hn hl hlo hhi _
  obtain ⟨T, hi', hvT, hsz⟩ := namedVol hwf hG hD hS hA hblk hv hpt hR (o := (t, v, p, loc)) (by simpa using hn)
  cases hvv : v
  · obtain ⟨h, rfl, -, hN⟩ := hi'.2.2 hvT hsz hvv off lo hi hl
    have ht : hasVolatile t = true := by
      rcases hi'.2.1 hvT with h1 | h1
      · rw [hvv] at h1; cases h1
      · rw [hasVolatile_arrayQuals]; exact h1
    simp only [Option.getD_some] at hhi ⊢
    have hw := volRangesWith_typeSize (X := ⟨L, a⟩) (tab := volTable L.target (L.comps a.unit) (L.enums a.unit) t) ht hN
    refine .inr ⟨(0, h - lo), ?_, ?_⟩
    · simp only [volRanges]; rw [hw]; simp [wholeRange]; omega
    · rw [show max (0 + lo) off = off by omega, show min (h - lo + lo) (off + n) = off + n by omega,
        Nat.add_sub_cancel_left]
      exact hv
  · exact .inl ⟨rfl, volTouch_vol hn0⟩

/-- **`VolTouchAgg`'s named in-range premise at a hit**
(`volTouchAgg_of`). -/
theorem hN_agg {L : C.Linked} {a : C.Act} {m : C.Mem} {e : Ast.Expr} {b : C.BlockId} {blk : C.Block}
    {off n : Nat} (hwf : L.WF) (hG : GlobalTys L m) (hD : VolDeclOK m) (hS : VolSyms L m) (hA : LocalBinds L m a)
    (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255))
    (hpt : SrcPT L a.unit a.body (exprMems e) (exprRefs e))
    (hR : ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r, rootL e = some r ∧ varBlock L a r = some b) :
    ∀ t v p loc lo hi, (some e).bind (namedObj ⟨L, a⟩) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout ⟨L, a⟩ t = true → v = true ∨ (arrayQuals t).volatile = true := by
  intro t v p loc lo hi hn _ _ _ _
  obtain ⟨T, hi', hvT, -⟩ := namedVol hwf hG hD hS hA hblk hv hpt hR (o := (t, v, p, loc)) (by simpa using hn)
  exact hi'.2.1 hvT

/-- An access a pointer resolves for lies in its block. -/
theorem resolve_le {m : C.Mem} {q : C.Ptr} {n al b off : Nat} {blk : C.Block} (h : m.Resolve q n al b off)
    (hb : m.blocks b = some blk) : off + n ≤ blk.size := by
  cases h with
  | blk hb' _ _ hle _ => rw [hb] at hb'; cases hb'; exact hle
  | amb hb' _ _ hle _ => rw [hb] at hb'; cases hb'; simpa using hle

/-- **`Block.VolAggAt` at a hit**: the block has a declared type with a
volatile part whose extent covers it (`VolSyms`, a symbol's block or an
`AutoVolBlk`; D1), so every candidate referent is volatile
(`VolWhole.sub_volatile`), and the whole object contains the access.
The proof reads only the declared type's extent and D1, not whose block
it is. -/
theorem volAggAt_of_hit {L : C.Linked} {m : C.Mem} {b : C.BlockId} {blk : C.Block} {off n : Nat}
    (hS : VolSyms L m) (hD : VolDeclOK m) (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255))
    (hle : off + n ≤ blk.size) : blk.VolAggAt off n := by
  obtain ⟨j, k, -, -, -, hvj⟩ := hv
  obtain ⟨-, O, hO, N, hN, hsz⟩ := hS b blk hblk ⟨j, k, hvj⟩
  have hvO : hasVolatile O.type = true := (hD b blk O hblk hO).resolve_left (fun h => h j k hvj)
  have hall : ∀ p o t' q, C.Sub .empty O blk.size p o t' q → q.volatile = true ∨ (arrayQuals t').volatile = true :=
    fun p o t' q hs => (VolWhole.sub_volatile hvO hs).imp id (fun h => by rw [← hasVolatile_arrayQuals]; exact h.2)
  unfold Block.VolAggAt; rw [hO]
  by_cases hc : ∃ p q t' c, C.Sub .empty O blk.size p off t' q ∧ t'.ty = .composite c ∧ O.size t'.ty = some n
  · refine .inl ⟨hc, fun p q t' c hs ht _ => ?_⟩
    rcases hall _ _ _ _ hs with h | h
    · exact h
    · rcases t' with ⟨ty, q', w⟩
      simp only [QualType.ty] at ht; subst ht
      simp only [arrayQuals] at h
      exact VolWhole.sub_quals_volatile hs h
  · exact .inr ⟨hc, ⟨[], 0, _, _, N, .self, hN, Nat.zero_le _, by omega⟩,
      fun p o q t' s hs _ _ _ => hall _ _ _ _ hs⟩

/-- An ordinary scalar access's chunk is its volatile access's. -/
theorem volAccessOf_of_accessOf {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {t : QualType} {c al} (h : C.accessOf T es t = some (c, al)) :
    C.volAccessOf T es t = some (c, al) := by
  unfold C.volAccessOf; split
  · rename_i hn; simp [C.accessOf, hn, C.chunkOf] at h
  · exact h

/-- The typing facts of a redex in a context. -/
theorem TRAt.of_plug {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Frontend.Typed.Ctx} {e r r' e' : C.RExpr} (hp : Plug e r r' e') (h : TRAt Y ⟨fl, vo, false, am, mem⟩ e) :
    TRAt Y ⟨fl, vo, false, am, mem⟩ r := by
  induction hp with
  | here => exact h
  | kid hi _ ih => cases h with | op _ hk => exact ih (hk _ (List.mem_of_getElem? hi))
  | seqd _ ih => cases h with | seqd _ hr => exact ih hr
  | pend _ ih => cases h with | pend _ hr => exact ih hr

/-- **The object a pointer operand names is a part of it**, with its
root path's `ChainL`. -/
theorem addrObjP_sub : ∀ (q : Ast.Expr) {pd : Option QualType} {e : Ast.Expr}, ChainP q → addrObjP pd q = some e →
    ChainL e ∧ exprMems e ⊆ exprMems q ∧ exprRefs e ⊆ exprRefs q
  | ⟨n, ty, cat, loc⟩, pd, e, hc, h => by
    cases n
    case addrOf x =>
      rcases x with ⟨xn, xty, xcat, xloc⟩
      cases xn
      case deref p s =>
        simp only [ChainP] at hc
        have hp : ∀ {pd'}, addrObjP pd' p = some e → ChainL e ∧ exprMems e ⊆ exprMems ⟨.addrOf ⟨.deref p s, xty, xcat, xloc⟩, ty, cat, loc⟩ ∧
            exprRefs e ⊆ exprRefs ⟨.addrOf ⟨.deref p s, xty, xcat, xloc⟩, ty, cat, loc⟩ := fun h' => by
          obtain ⟨h1, h2, h3⟩ := addrObjP_sub p hc h'
          exact ⟨h1, by simpa [exprMems, nodeMems] using h2, by simpa [exprRefs, nodeRefs] using h3⟩
        simp only [addrObjP] at h
        split at h
        · exact hp h
        · split at h
          · cases hx : addrObjP none p with
            | some x => rw [hx] at h; cases h; exact hp hx
            | none => rw [hx] at h; cases h; exact ⟨hc, fun x hx => hx, fun x hx => hx⟩
          · exact hp h
      all_goals
        simp only [addrObjP] at h; split at h
        · cases h; simp only [ChainP] at hc
          exact ⟨hc, by simp [exprMems, nodeMems], by simp [exprRefs, nodeRefs]⟩
        · cases h
    case conv k x fc fe rp =>
      cases k
      case arrayDecay =>
        simp only [addrObjP] at h; split at h
        · cases h; simp only [ChainP] at hc
          exact ⟨hc, by simp [exprMems, nodeMems], by simp [exprRefs, nodeRefs]⟩
        · cases h
      all_goals
        simp only [ChainP] at hc
        obtain ⟨pd', h'⟩ : ∃ pd', addrObjP pd' x = some e := by
          simp only [addrObjP] at h
          split at h
          · exact ⟨_, h⟩
          · split at h
            · exact ⟨_, h⟩
            · split at h
              · exact ⟨_, h⟩
              · split at h
                · exact ⟨_, h⟩
                · cases h
        obtain ⟨h1, h2, h3⟩ := addrObjP_sub x hc.2 h'
        exact ⟨h1, by simpa [exprMems, nodeMems] using h2, by simpa [exprRefs, nodeRefs] using h3⟩
    case ptrAdd p j el sub =>
      simp only [ChainP] at hc
      obtain ⟨pd', h'⟩ : ∃ pd', addrObjP pd' p = some e := by
        simp only [addrObjP] at h
        split at h
        · exact ⟨_, h⟩
        · split at h
          · exact ⟨_, h⟩
          · cases h
      obtain ⟨h1, h2, h3⟩ := addrObjP_sub p hc h'
      exact ⟨h1, fun x hx => by simp [exprMems, nodeMems, h2 hx], fun x hx => by simp [exprRefs, nodeRefs, h3 hx]⟩
    case comma x b =>
      simp only [ChainP] at hc; simp only [addrObjP] at h
      obtain ⟨h1, h2, h3⟩ := addrObjP_sub b hc h
      exact ⟨h1, fun y hy => by simp [exprMems, nodeMems, h2 hy], fun y hy => by simp [exprRefs, nodeRefs, h3 hy]⟩
    case vlaBoundExpr x sz b =>
      simp only [ChainP] at hc; simp only [addrObjP] at h
      obtain ⟨h1, h2, h3⟩ := addrObjP_sub b hc h
      exact ⟨h1, fun y hy => by simp [exprMems, nodeMems, h2 hy], fun y hy => by simp [exprRefs, nodeRefs, h3 hy]⟩
    all_goals simp [addrObjP] at h

/-! ### The pointer operands' typing, and `VolAccAt` -/

section
open VerifiedCC.Frontend VerifiedCC.Proof.CStep

theorem node'_builtin {bf : Bool} {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {o args nm fe ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.builtin (.overflow o) args nm fe) ty c l) bf) :
    Typed.node' Y ty (.builtin (.overflow o) args nm fe) fl false vo am bf = true := by
  rcases h with h | h | h | h | ⟨-, h⟩
  · cases fl
    · simpa [Typed.expr] using h
    · simp only [Typed.expr] at h; split at h
      · simp [Typed.nodeF] at h
      · exact h
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he
  · rw [bfLvalue_nb rfl] at h; cases h

theorem srcT_ovf_ptr {bf : Bool} {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {o args nm fe ty c l q}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.builtin (.overflow o) args nm fe) ty c l) bf) (hq : args.toList[2]? = some q) :
    isPtrTy q.ty = true := by
  have h' := node'_builtin h
  rcases args with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨p, _ | ⟨x, xs⟩⟩⟩⟩⟩
  all_goals simp at hq
  · subst hq
    simp only [Typed.node', Bool.and_eq_true] at h'
    exact isPtrTy_of_isPtr h'.1.1.2
  · simp [Typed.node'] at h'

theorem fromVoidPtr_ptr : ∀ {ty : QualType}, C.fromVoidPtr ty.ty = true → isPtrTy ty = true
  | ⟨t, _, _⟩, h => by cases t <;> first | rfl | (simp only [QualType.ty] at h; cases h)

theorem memcpyPtrOk_ptr {es : Array EnumInfo} {d : Ast.Expr} (h : Typed.memcpyPtrOk es d = true) : isPtrTy d.ty = true := by
  unfold Typed.memcpyPtrOk at h
  split at h
  · simp only [Typed.qIsVoidPtr, Bool.and_eq_true] at h; exact fromVoidPtr_ptr h.1.2
  · cases h

theorem node'_memcpy {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {args nm fe ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.builtin .memcpy args nm fe) ty c l)) :
    Typed.node' Y ty (.builtin .memcpy args nm fe) fl false vo am = true := by
  rcases h with h | h | h | h | ⟨⟨⟩, -⟩
  · cases fl
    · simpa [Typed.expr] using h
    · simp only [Typed.expr] at h; split at h
      · simp [Typed.nodeF] at h
      · exact h
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he

theorem srcT_memcpy_ptr {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {args nm fe ty c l q} {i : Nat}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.builtin .memcpy args nm fe) ty c l)) (hi : i < 2) (hq : args.toList[i]? = some q) :
    isPtrTy q.ty = true := by
  have h' := node'_memcpy h
  obtain ⟨as⟩ := args
  match as, h', hq with
  | [a, b, p], h', hq =>
    simp only [Typed.node', Bool.and_eq_true] at h'
    rcases i with _ | _ | i
    · obtain rfl : a = q := by simpa using hq
      exact memcpyPtrOk_ptr h'.1.1.1.2
    · obtain rfl : b = q := by simpa using hq
      exact memcpyPtrOk_ptr h'.1.1.2
    · omega
  | [], h', _ => simp [Typed.node'] at h'; exact absurd h'.1 (by decide)
  | [_], h', _ => simp [Typed.node', Typed.bitBuiltinOk] at h'
  | [_, _], h', _ => simp [Typed.node'] at h'
  | _ :: _ :: _ :: _ :: _, h', _ => simp [Typed.node'] at h'

theorem node'_vaCopy {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {args nm fe ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.builtin .vaCopy args nm fe) ty c l)) :
    Typed.node' Y ty (.builtin .vaCopy args nm fe) fl false vo am = true := by
  rcases h with h | h | h | h | ⟨⟨⟩, -⟩
  · cases fl
    · simpa [Typed.expr] using h
    · simp only [Typed.expr] at h; split at h
      · simp [Typed.nodeF] at h
      · exact h
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he

/-- `va_copy`'s two operands are pointers. -/
theorem srcT_vaCopy_ptr {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {args nm fe ty c l q} {i : Nat}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.builtin .vaCopy args nm fe) ty c l)) (hi : i < 2) (hq : args.toList[i]? = some q) :
    isPtrTy q.ty = true := by
  have h' := node'_vaCopy h
  obtain ⟨as⟩ := args
  match as, h', hq with
  | [a, b], h', hq =>
    simp only [Typed.node', Bool.and_eq_true] at h'
    rcases i with _ | _ | i
    · obtain rfl : a = q := by simpa using hq
      exact isPtrTy_of_isPtr h'.1.1.1.2
    · obtain rfl : b = q := by simpa using hq
      exact isPtrTy_of_isPtr h'.1.2
    · omega
  | [], h', _ => simp [Typed.node'] at h'; exact absurd h'.1 (by decide)
  | [_], h', _ => simp [Typed.node', Typed.bitBuiltinOk] at h'
  | _ :: _ :: _ :: _, h', _ => simp [Typed.node'] at h'

/-- `va_start`'s and `va_end`'s operand is a pointer. -/
-- vol := false: generalised by c-2a-iii-2 M3
theorem srcT_va_ptr {am mem : Bool} {vo fl : Bool} {Y : Typed.Ctx} {b nm fe ty c l} {e : Ast.Expr} (hb : b = .vaStart ∨ b = .vaEnd)
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.builtin b ⟨[e]⟩ nm fe) ty c l)) : isPtrTy e.ty = true := by
  have h' : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) fl false vo am = true := by
    rcases h with h | h | h | h | ⟨⟨⟩, -⟩
    · cases fl
      · simpa [Typed.expr] using h
      · simp only [Typed.expr] at h; split at h
        · rcases hb with rfl | rfl <;> simp [Typed.nodeF] at h
        · exact h
    · rcases hb with rfl | rfl <;> simp [Typed.lvalue] at h
    · rcases hb with rfl | rfl <;> simp [Typed.callee] at h
    · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he
  rcases hb with rfl | rfl <;>
  · simp only [Typed.node', Bool.and_eq_true] at h'
    exact isPtrTy_of_isPtr h'.1.2

/-- `va_arg`'s operand is a pointer (`Typed.node'`, `Typed.nodeF`). -/
theorem srcT_vaArg_ptr {am mem : Bool} {vo fl : Bool} {Y : Typed.Ctx} {ty c l} {e : Ast.Expr}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.vaArg e) ty c l)) : isPtrTy e.ty = true := by
  rcases h with h | h | h | h | ⟨⟨⟩, -⟩
  · cases fl
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h; exact isPtrTy_of_isPtr h.1.1.2
    · simp only [Typed.expr] at h; split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h; exact isPtrTy_of_isPtr h.1.2
      · simp only [Typed.node', Bool.and_eq_true] at h; exact isPtrTy_of_isPtr h.1.1.2
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he

theorem srcT_vmKids {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {n ty c l es} (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk n ty c l))
    (hk : C.vmKids n = some es) : False := by
  cases n <;> simp [C.vmKids] at hk <;>
    rcases h with h | h | h | h <;> cases fl <;>
      simp [Typed.expr, Typed.node', Typed.fltNode, Typed.lvalue, Typed.callee, AggSrcT] at h

/-- **The designator of a pointer operand**: its object (`addrObj`)
is rooted where the operand is (`addrObj_root`), so in the operand's
value's block (D2). -/
theorem ptr_facts {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {L : C.Linked} {a : C.Act} {m : C.Mem} {q e : Ast.Expr}
    {p : C.Ptr} {fp n al b off} (hK : KidOK L a q (.val (.ptr p) fp)) (hsq : SrcTAt Y ⟨fl, vo, false, am, mem⟩ q)
    (hpq : isPtrTy q.ty = true) (hptq : ExprPT L a.unit a.body q) (hq' : addrObj q = some e)
    (hres : m.Resolve (m.norm p) n al b off) :
    SrcPT L a.unit a.body (exprMems e) (exprRefs e) ∧ ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r₀, rootL e = some r₀ ∧ varBlock L a r₀ = some b := by
  have hcq := chainP_of_srcT q hsq
  have hroot := addrObj_root hcq (ptrAt_of_srcT q hsq) hpq hq'
  obtain ⟨hce, hm, hrf⟩ := addrObjP_sub q hcq hq'
  refine ⟨⟨fun x hx => hptq.1 x (hm hx), fun x hx => hptq.2 x (hrf hx)⟩, fun o hn => ?_⟩
  obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.1 (namedObj_root e hce hn)
  obtain ⟨b₀, o₀, _, rfl, hb₀⟩ := named_root_block_ptr hK (hroot ▸ hr₀)
  exact ⟨r₀, hr₀, by rw [resolve_norm_blk hres]; exact hb₀⟩

/-- **The designator of an ordinary access**, at a redex with D2,
`PathTyped` and the typing facts: its `PathTyped`, and its root's block
is the accessed one. -/
theorem accessed_facts {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {L : C.Linked} {a : C.Act} {m : C.Mem} {r : C.RExpr}
    {p : C.Ptr} {t : QualType} {e : Ast.Expr} {n al b off}
    (hd : DesigOK L a r) (hpt : RPT L a.unit a.body r) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ r) (hacc : C.accessed r = some (p, t, some e))
    (hres : m.Resolve (m.norm p) n al b off) :
    SrcPT L a.unit a.body (exprMems e) (exprRefs e) ∧ ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r₀, rootL e = some r₀ ∧ varBlock L a r₀ = some b := by
  rcases accessed_loc hacc with ⟨n', ty, fp, ks, es, rfl, hk⟩ | ⟨o, args, nm, fe, ty, k₁, k₂, fp, q, rfl, hq, hq'⟩
  · cases ht with
    | op hn _ =>
    obtain ⟨c, l, hs⟩ := hn
    replace hk := hk.resolve_right fun h => (srcT_vmKids hs h).elim
    have hK : KidOK L a e (.loc p fp) := hd.1 (e :: es) (.inl hk) 0 e _ rfl rfl
    have hc : ChainL e := chainL_of_srcT e (srcT_kids hs hk e (List.mem_cons_self ..))
    refine ⟨((rpt_op.1 hpt).1.sub (kidsOf_sub hk (List.mem_cons_self ..))).mono (fun _ h => h) (fun _ h => h),
      fun o hn => ?_⟩
    obtain ⟨r₀, b₀, o₀, _, hr₀, rfl, hb₀⟩ := named_root_block hK hc hn
    exact ⟨r₀, hr₀, by rw [resolve_norm_blk hres]; exact hb₀⟩
  · cases ht with
    | op hn _ =>
    obtain ⟨c, l, hs⟩ := hn
    have hk : C.kidsOf (.builtin (.overflow o) args nm fe) = some args.toList := rfl
    have hK : KidOK L a q (.val (.ptr p) fp) := hd.1 _ (.inl hk) 2 q _ hq rfl
    have hsq := srcT_kids hs hk q (List.mem_of_getElem? hq)
    exact ptr_facts hK hsq (srcT_ovf_ptr hs hq) ((rpt_op.1 hpt).1.sub (kidsOf_sub hk (List.mem_of_getElem? hq)))
      hq' hres

theorem accessed_assign_ty {l q : Ast.Expr} {ty kids p t e} (h : C.accessed (.op (.assign l q) ty kids) = some (p, t, e)) :
    t = l.ty := by
  rcases kids with _ | ⟨k₁, _ | ⟨k₂, _ | ⟨k₃, ks⟩⟩⟩ <;> try (simp [C.accessed] at h; done)
  cases k₁ <;> cases k₂ <;> simp [C.accessed] at h <;> first | exact h.2.1.symm | (rename_i v _; cases v <;> simp [C.accessed] at h)

/-- **`VolAccAt` at a redex** (contrapositive per `OrdAccess`): an
ordinary access that hits a volatile byte touches an object defined
`volatile`, by the bits where the designation does not judge
(`volTouch_of_hit`, `volTouchAgg_of`, with `volAggAt_of_hit`), and by
the designation where it does (`hN_scalar`, `hN_agg`), so its redex is
undefined (`RedUB.volObj`, `volAgg`, `volCopy`). -/
theorem volAcc_redex {am mem : Bool} {vo : Bool} {fl : Bool} {ps : List Program} [Profiles ps] {a : C.Act} {r : C.RExpr} {m : C.Mem}
    {P : Program} (hwf : (srcL ps).WF) (hD : VolDeclOK m) (hG : GlobalTys (srcL ps) m) (hS : VolSyms (srcL ps) m)
    (hA : LocalBinds (srcL ps) m a) (hd : DesigOK (srcL ps) a r) (hpt : RPT (srcL ps) a.unit a.body r)
    (hP : ps[a.unit]? = some P)
    (ht : TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ r) {b off n} (ho : OrdAccess ⟨srcL ps, a⟩ r m b off n)
    (hu : ¬ C.RedUB ⟨srcL ps, a⟩ r m) : IR.NoVolHit m b off n := by
  refine Classical.byContradiction fun hh => hu ?_
  obtain ⟨blk, hblk, hv⟩ := hit_bits hh
  have hn0 : 0 < n := by obtain ⟨j, _, h1, h2, _⟩ := hv; omega
  cases ho with
  | @scalar p t eo c al _ _ hacc hvol hne hacc' hres hsl =>
    refine .volObj hacc hvol hne (volAccessOf_of_accessOf hacc') hres hblk ?_ (.inl hsl)
    cases eo with
    | none => exact volTouch_of_hit hv (by intro _ _ _ _ _ _ h; cases h)
    | some e =>
      obtain ⟨hpe, hR⟩ := accessed_facts hd hpt ht hacc hres
      exact volTouch_of_hit hv (hN_scalar hn0 hwf hG hD hS hA hblk hv hpe hR)
  | @agg p t eo k _ al _ _ hacc hvol hvin hc hsz hal hres =>
    refine .volAgg hacc hvol hvin hc hsz hal hres ?_ hblk
      (volTouchAgg_of (volAggAt_of_hit hS hD hblk hv (resolve_le hres hblk)) ?_)
    · rintro l q ty kids rfl
      have htl := accessed_assign_ty hacc
      subst htl
      cases ht with
      | op hn _ =>
      obtain ⟨c, lc, hs⟩ := hn
      have := srcT_assign_laidOut hs hc
      rwa [CStep.comps_of_unit (L := srcL ps) hP, CStep.enums_of_unit (L := srcL ps) hP]
    · cases eo with
      | none => intro _ _ _ _ _ _ h; cases h
      | some e =>
        obtain ⟨hpe, hR⟩ := accessed_facts hd hpt ht hacc hres
        exact hN_agg hwf hG hD hS hA hblk hv hpe hR
  | @copy args nm fe ty d s fd fs fn q _ _ n' hr hn' hq hres =>
    subst hr
    have hk : C.kidsOf (.builtin .memcpy args nm fe) = some args.toList := rfl
    cases ht with
    | op hns _ =>
    obtain ⟨c, l, hs⟩ := hns
    have hT : ∀ (i : Nat) (qi : C.Ptr) fi, i < 2 → [RExpr.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n') fn][i]? =
        some (.val (.ptr qi) fi) → m.Resolve (m.norm qi) n'.toNat 1 b off →
        VolTouch ⟨srcL ps, a⟩ ((args.toList[i]?).bind addrObj) blk off n'.toNat (fun _ => 255) := by
      intro i qi fi hi hki hresi
      cases hai : args.toList[i]? with
      | none => exact volTouch_of_hit hv (by intro _ _ _ _ _ _ h; simp at h)
      | some qa =>
        cases hqa : addrObj qa with
        | none => exact volTouch_of_hit hv (by intro _ _ _ _ _ _ h; simp [hqa] at h)
        | some e =>
          have hK : KidOK (srcL ps) a qa (.val (.ptr qi) fi) := hd.1 _ (.inl hk) i qa _ hai hki
          have hsq := srcT_kids hs hk qa (List.mem_of_getElem? hai)
          obtain ⟨hpe, hR⟩ := ptr_facts hK hsq (srcT_memcpy_ptr hs hi hai)
            ((rpt_op.1 hpt).1.sub (kidsOf_sub hk (List.mem_of_getElem? hai))) hqa hresi
          simpa [hqa] using volTouch_of_hit hv (hN_scalar hn0 hwf hG hD hS hA hblk hv hpe hR)
    rcases hq with rfl | rfl
    · exact .volCopy hn' (.inl ⟨rfl, rfl⟩) hres hblk (hT 0 _ _ (by decide) rfl hres)
    · exact .volCopy hn' (.inr ⟨rfl, rfl⟩) hres hblk (hT 1 _ _ (by decide) rfl hres)
  | @va args nm fe ty q fq _ _ hr hres hin =>
    subst hr
    obtain ⟨as⟩ := args
    cases ht with
    | op hns _ =>
    obtain ⟨c, l, hs⟩ := hns
    -- No operand: the touch is the bytes'. `Typed` gives the node at most one.
    rcases as with _ | ⟨qa, _ | ⟨_, _⟩⟩
    · exact .volVa (a := none) (by simp [C.vaAccessed]) hres hblk
        (volTouch_of_hit hv (by intro _ _ _ _ _ _ h; cases h)) hin
    rotate_left
    · rcases hs with h | h | h | h <;> cases fl <;>
        simp [Typed.expr, Typed.node', Typed.fltNode, Typed.nodeF, Typed.lvalue, Typed.callee, AggSrcT] at h
    have hk : C.kidsOf (.builtin .vaStart ⟨[qa]⟩ nm fe) = some [qa] := rfl
    refine .volVa (a := some qa) (by simp [C.vaAccessed]) hres hblk ?_ hin
    cases hqa : addrObj qa with
    | none => simpa [hqa] using volTouch_of_hit hv (X := ⟨srcL ps, a⟩) (e := none) (by intro _ _ _ _ _ _ h; cases h)
    | some e =>
      have hK : KidOK (srcL ps) a qa (.val (.ptr q) fq) := hd.1 _ (.inl hk) 0 qa _ rfl rfl
      have hsq := srcT_kids hs hk qa (List.mem_singleton_self _)
      obtain ⟨hpe, hR⟩ := ptr_facts hK hsq (srcT_va_ptr (.inl rfl) hs)
        ((rpt_op.1 hpt).1.sub (kidsOf_sub hk (List.mem_singleton_self _))) hqa hres
      simpa [hqa] using volTouch_of_hit hv (hN_scalar hn0 hwf hG hD hS hA hblk hv hpe hR)
  | @vaCopy args nm fe ty d s fd fs q _ _ hr hq hres hin =>
    subst hr
    have hk : C.kidsOf (.builtin .vaCopy args nm fe) = some args.toList := rfl
    cases ht with
    | op hns _ =>
    obtain ⟨c, l, hs⟩ := hns
    have hT : ∀ (i : Nat) (qi : C.Ptr) fi, i < 2 → [RExpr.val (.ptr d) fd, .val (.ptr s) fs][i]? =
        some (.val (.ptr qi) fi) → m.Resolve (m.norm qi) vaListSize 8 b off →
        VolTouch ⟨srcL ps, a⟩ ((args.toList[i]?).bind addrObj) blk off vaListSize (fun _ => 255) := by
      intro i qi fi hi hki hresi
      cases hai : args.toList[i]? with
      | none => exact volTouch_of_hit hv (by intro _ _ _ _ _ _ h; simp at h)
      | some qa =>
        cases hqa : addrObj qa with
        | none => exact volTouch_of_hit hv (by intro _ _ _ _ _ _ h; simp [hqa] at h)
        | some e =>
          have hK : KidOK (srcL ps) a qa (.val (.ptr qi) fi) := hd.1 _ (.inl hk) i qa _ hai hki
          have hsq := srcT_kids hs hk qa (List.mem_of_getElem? hai)
          obtain ⟨hpe, hR⟩ := ptr_facts hK hsq (srcT_vaCopy_ptr hs hi hai)
            ((rpt_op.1 hpt).1.sub (kidsOf_sub hk (List.mem_of_getElem? hai))) hqa hresi
          simpa [hqa] using volTouch_of_hit hv (hN_scalar hn0 hwf hG hD hS hA hblk hv hpe hR)
    rcases hq with rfl | rfl
    · exact .volVa (a := args.toList[0]?) (by simp [C.vaAccessed]) hres hblk (hT 0 _ _ (by decide) rfl hres) hin
    · exact .volVa (a := args.toList[1]?) (by simp [C.vaAccessed]) hres hblk (hT 1 _ _ (by decide) rfl hres) hin
  | @vaArg ap ty q fq _ _ hr hres hin =>
    subst hr
    cases ht with
    | op hns _ =>
    obtain ⟨c, l, hs⟩ := hns
    have hk : C.kidsOf (.vaArg ap) = some [ap] := rfl
    refine .volVa (a := some ap) (by simp [C.vaAccessed]) hres hblk ?_ hin
    cases hqa : addrObj ap with
    | none => simpa [hqa] using volTouch_of_hit hv (X := ⟨srcL ps, a⟩) (e := none) (by intro _ _ _ _ _ _ h; cases h)
    | some e =>
      have hK : KidOK (srcL ps) a ap (.val (.ptr q) fq) := hd.1 _ (.inl hk) 0 ap _ rfl rfl
      have hsq := srcT_kids hs hk ap (List.mem_singleton_self _)
      obtain ⟨hpe, hR⟩ := ptr_facts hK hsq (srcT_vaArg_ptr hs)
        ((rpt_op.1 hpt).1.sub (kidsOf_sub hk (List.mem_singleton_self _))) hqa hres
      simpa [hqa] using volTouch_of_hit hv (hN_scalar hn0 hwf hG hD hS hA hblk hv hpe hR)

/-- The facts `accessed_facts` gives, at the copy of a memory
statement's assignment (`MemRAt.assignOp`), whose designator `l` is a
chain (`ChainL`) rather than typed through the node. -/
theorem accessed_assign_facts {L : C.Linked} {a : C.Act} {m : C.Mem} {l q : Ast.Expr} {ty kl kc}
    {p : C.Ptr} {t : QualType} {e : Ast.Expr} {n al b off}
    (hd : DesigOK L a (.op (.assign l q) ty [kl, kc])) (hpt : RPT L a.unit a.body (.op (.assign l q) ty [kl, kc]))
    (hc : ChainL l) (hacc : C.accessed (.op (.assign l q) ty [kl, kc]) = some (p, t, some e))
    (hres : m.Resolve (m.norm p) n al b off) :
    SrcPT L a.unit a.body (exprMems e) (exprRefs e) ∧ ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r₀, rootL e = some r₀ ∧ varBlock L a r₀ = some b := by
  rcases accessed_loc hacc with ⟨n', ty', fp, ks, es, h, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩
  · cases h
    have hk' : C.kidsOf (.assign l q) = some (e :: es) := hk.resolve_right fun h => by simp [C.vmKids] at h
    have he : e = l := by simp [C.kidsOf] at hk'; exact hk'.1.symm
    subst he
    have hK : KidOK L a e (.loc p fp) := hd.1 (e :: es) (.inl hk') 0 e _ rfl rfl
    refine ⟨((rpt_op.1 hpt).1.sub (kidsOf_sub hk' (List.mem_cons_self ..))).mono (fun _ h => h) (fun _ h => h),
      fun o hn => ?_⟩
    obtain ⟨r₀, b₀, o₀, _, hr₀, rfl, hb₀⟩ := named_root_block hK hc hn
    exact ⟨r₀, hr₀, by rw [resolve_norm_blk hres]; exact hb₀⟩
  · cases h

/-- **`VolAccAt` at the copy of a memory statement's assignment**
(`Red.assignAgg` of `MemRAt.assignOp`): as `volAcc_redex`'s aggregate
case, with the layout from the statement's `Slice.copyOk` and the
designator's chain from its typing. -/
theorem volAcc_memAssign {am : Bool} {vo : Bool} {fl : Bool} {ps : List Program} [Profiles ps] {a : C.Act} {m : C.Mem}
    {P : Program} (hwf : (srcL ps).WF) (hD : VolDeclOK m) (hG : GlobalTys (srcL ps) m) (hS : VolSyms (srcL ps) m)
    (hA : LocalBinds (srcL ps) m a) {l q : Ast.Expr} {ty kl kc}
    (hd : DesigOK (srcL ps) a (.op (.assign l q) ty [kl, kc]))
    (hpt : RPT (srcL ps) a.unit a.body (.op (.assign l q) ty [kl, kc])) (hP : ps[a.unit]? = some P)
    (hc : ∃ k, l.ty.ty = .composite k ∧ Slice.copyOk (actY P a).P.composites (actY P a).P.enums k = true)
    (hl : SrcTAt (actY P a) ⟨fl, vo, false, am, true⟩ l) {b off n}
    (ho : OrdAccess ⟨srcL ps, a⟩ (.op (.assign l q) ty [kl, kc]) m b off n)
    (hu : ¬ C.RedUB ⟨srcL ps, a⟩ (.op (.assign l q) ty [kl, kc]) m) : IR.NoVolHit m b off n := by
  refine Classical.byContradiction fun hh => hu ?_
  obtain ⟨blk, hblk, hv⟩ := hit_bits hh
  obtain ⟨k, hk, hcp⟩ := hc
  cases ho with
  | @scalar p t eo c al _ _ hacc hvol hne hacc' hres hsl =>
    have htl := accessed_assign_ty hacc
    subst htl
    rw [Progress.accessOf_composite hk] at hacc'
    cases hacc'
  | @agg p t eo k' _ al _ _ hacc hvol hvin hc' hsz hal hres =>
    refine .volAgg hacc hvol hvin hc' hsz hal hres ?_ hblk
      (volTouchAgg_of (volAggAt_of_hit hS hD hblk hv (resolve_le hres hblk)) ?_)
    · rintro l' q' ty' kids h
      cases h
      have htl := accessed_assign_ty hacc
      subst htl
      have hlo : LaidOut Target.x86_64_linux (actY P a).P.composites (actY P a).P.enums l.ty.ty := by
        rw [hk]; exact copyTyOk_laidOut _ _ (by simp only [Slice.copyOk, Bool.and_eq_true] at hcp; exact hcp.2)
      rwa [CStep.comps_of_unit (L := srcL ps) hP, CStep.enums_of_unit (L := srcL ps) hP]
    · cases eo with
      | none => intro _ _ _ _ _ _ h; cases h
      | some e =>
        obtain ⟨hpe, hR⟩ := accessed_assign_facts hd hpt (chainL_of_srcT l hl) hacc hres
        exact hN_agg hwf hG hD hS hA hblk hv hpe hR
  | copy hr => cases hr
  | va hr => cases hr
  | vaCopy hr => cases hr
  | vaArg hr => cases hr

/-- **`VolAccAt` at a redex of a memory statement's full expression**
(`MemRAt`): a redex of one of its typed parts (`volAcc_redex`), the copy
of its assignment (`volAcc_memAssign`), or a stage that accesses nothing
(the unstarted `.src` stages, the call, a pending store). -/
theorem volAcc_memR {am : Bool} {vo : Bool} {fl : Bool} {ps : List Program} [Profiles ps] {a : C.Act} {r : C.RExpr} {m : C.Mem}
    {P : Program} (hwf : (srcL ps).WF) (hD : VolDeclOK m) (hG : GlobalTys (srcL ps) m) (hS : VolSyms (srcL ps) m)
    (hA : LocalBinds (srcL ps) m a) (hd : DesigOK (srcL ps) a r) (hpt : RPT (srcL ps) a.unit a.body r)
    (hP : ps[a.unit]? = some P)
    (ht : MemRAt (actY P a) fl vo am r) {b off n} (ho : OrdAccess ⟨srcL ps, a⟩ r m b off n)
    (hu : ¬ C.RedUB ⟨srcL ps, a⟩ r m) : IR.NoVolHit m b off n := by
  cases ht with
  | tr ht _ => exact volAcc_redex hwf hD hG hS hA hd hpt hP ht ho hu
  | assignOp _ hc hl _ _ _ => exact volAcc_memAssign hwf hD hG hS hA hd hpt hP hc hl ho hu
  | callSrc | assignSrc | callOp | pend =>
    exfalso
    cases ho <;> simp_all [C.accessed]

theorem memR_rstar {Y : Typed.Ctx} {fl vo am : Bool} {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem}
    (h : RStar L a x m x' m') (hx : MemRAt Y fl vo am x) : MemRAt Y fl vo am x' := by
  induction h with
  | refl => exact hx
  | step hs _ ih =>
    obtain ⟨r, r', hp, hr⟩ := RStep.toA hs
    exact ih (memR_plugRed hp hr hx)

/-- The full expressions of a statement expression at statement position
(`SETAt`), along their redex steps. -/
def SEForm (x : C.RExpr) : Prop :=
  (∃ E body, Progress.SEPre E x ∧ Stmt.voidStmtExpr? (.expr E) = some body) ∨ SEPost x ∨ ∃ fp, x = .val .void fp

theorem SEForm.ok {x : C.RExpr} (h : SEForm x) : SEOk x := by
  rcases h with ⟨_, _, hp, -⟩ | hp | ⟨_, rfl⟩
  · exact hp.ok
  · exact hp.ok
  · exact .val

theorem SEForm.rstar {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStar L a x m x' m')
    (hx : SEForm x) : SEForm x' := by
  induction h with
  | refl => exact hx
  | step hs _ ih =>
    obtain ⟨r₀, r₀', hpl, -, hr⟩ := hs
    apply ih
    rcases hx with ⟨E, body, hp, hv⟩ | hp | ⟨fp, rfl⟩
    · exact .inl ⟨E, body, (sePre_red hp hv hpl hr).2.1, hv⟩
    · obtain ⟨-, fp, rfl⟩ := sePost_red hp hpl hr
      exact .inr (.inr ⟨fp, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := plug_val_inv hpl
      cases hr

/-- **`VolAccAt` from the designation invariant** (c-2a-ii): at a full
expression with D2 (`DesigOK`), `PathTyped`, the typing facts or a
statement expression's form, in a memory with D1, `GlobalTys`,
`VolSyms` and the activation's locals bound to storage of their declared
types, each `TyNoVol` or `AutoVolTy` (`LocalBinds`), of a well-formed
link. The facts hold at each redex C reaches
(`desig_redex`, `pt_rstar`, `RStar.tr`, `TyKeep.rstar`); a statement
expression's redexes access nothing (`SEOk`). -/
theorem volAccAt_of {am mem : Bool} {vo : Bool} {fl : Bool} {ps : List Program} [Profiles ps] {a : C.Act} {e : C.RExpr} {m : C.Mem}
    (hwf : (srcL ps).WF) (hD : VolDeclOK m) (hG : GlobalTys (srcL ps) m) (hS : VolSyms (srcL ps) m)
    (hA : LocalBinds (srcL ps) m a) (hd : DesigOK (srcL ps) a e) (hpt : RPT (srcL ps) a.unit a.body e)
    (ht : (∃ P, ps[a.unit]? = some P ∧ TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ e) ∨ SEForm e ∨
      ∃ P, ps[a.unit]? = some P ∧ MemRAt (actY P a) fl vo am e) : VolAccAt (srcL ps) a e m := by
  intro K r m' hK hs b off n ho hu
  have hk := TyKeep.rstar hs
  rcases ht with ⟨P, hP, ht⟩ | hse | ⟨P, hP, ht⟩
  · exact volAcc_redex hwf (hD.keep hk) (hG.grow hk.grow) (hS.back hk.nvBack)
      (hA.keep hk) (desig_redex hK hs hd) ((pt_rstar hs hpt).of_plug (hK r r)) hP
      ((RStar.tr hs ht).of_plug (hK r r)) ho hu
  rotate_left
  · rcases memR_plug (hK r r) (memR_rstar hs ht) with ⟨h, -⟩ | ⟨h, -⟩
    · exact volAcc_redex hwf (hD.keep hk) (hG.grow hk.grow) (hS.back hk.nvBack)
        (hA.keep hk) (desig_redex hK hs hd) ((pt_rstar hs hpt).of_plug (hK r r)) hP h ho hu
    · exact volAcc_memR hwf (hD.keep hk) (hG.grow hk.grow) (hS.back hk.nvBack)
        (hA.keep hk) (desig_redex hK hs hd) ((pt_rstar hs hpt).of_plug (hK r r)) hP h ho hu
  · have hok := (hse.rstar hs).ok.plug (hK r r)
    exfalso
    cases hok <;> cases ho <;> simp_all [C.accessed]

end

end VerifiedCC.Proof.Lower
