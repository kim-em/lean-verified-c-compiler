/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigSyms
import VerifiedCC.Proof.Lower.DesigTyped
import VerifiedCC.Proof.Lower.DesigRed
import VerifiedCC.Proof.Lower.VolAccess
import VerifiedCC.Proof.Lower.VolWhole

/-!
# `VolAccAt` from the designation invariant (building blocks)

The proof of `VolAccAt` (VolAccess.lean) is by contraposition at each
ordinary access (`OrdAccess`): an access that hits a volatile byte makes
its redex undefined. The C semantics judges the touch by the bits
(`Block.VolBits`, which a hit is) unless the access lies in the object
its lvalue names (`namedObj`), so the bits fallbacks need nothing
(`volTouch_of_hit`, `volTouchAgg_of_hit`); the named in-range branch
needs the root's volatility (D2, `GlobalTys`, `VolDeclOK`, the root
lemma `namedObj_ninv`), and a local root has no volatile bit
(`StateLocals`, `ActNoVol`: `hit_local`).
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
        ∃ r ∈ volRanges X.L.target (X.L.comps X.act.unit) (hi.getD blk.size - lo) t,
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
theorem resolve_norm_blk {m : C.Mem} {b o n al b' off : Nat} (h : m.Resolve (m.norm (.blk b o)) n al b' off) :
    b' = b := by
  simp only [Mem.norm] at h
  cases h; rfl

/-- **A local root's block has no volatile bit**, so an access there
hits none (`ActNoVol`). -/
theorem noHit_local {L : C.Linked} {a : C.Act} {m : C.Mem} {x : String} {b : C.BlockId} {off n : Nat}
    (hA : ActNoVol m a) (hx : varBlock L a (.local x) = some b) : IR.NoVolHit m b off n :=
  IR.NoVolHit.of_none fun blk hb => hA x b hx blk hb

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
    ∃ r b₀ o₀, rootL e = some r ∧ p = .blk b₀ o₀ ∧ varBlock L a r = some b₀ := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (namedObj_root e hc hn)
  obtain ⟨-, b₀, o₀, hb, rfl⟩ := rootAt_blk (hk true (varBlock L a r) ⟨r, by simp [hr], rfl⟩)
  exact ⟨r, b₀, o₀, hr, rfl, hb⟩

/-- **A named pointer operand's value is in its root's block** (D2). -/
theorem named_root_block_ptr {L : C.Linked} {a : C.Act} {q : Ast.Expr} {p : C.Ptr} {fp r}
    (hk : KidOK L a q (.val (.ptr p) fp)) (hr : rootP q = some r) :
    ∃ b₀ o₀, p = .blk b₀ o₀ ∧ varBlock L a r = some b₀ := by
  obtain ⟨-, b₀, o₀, hb, rfl⟩ := rootAt_ptr (hk false (varBlock L a r) ⟨r, by simp [hr], rfl⟩)
  exact ⟨b₀, o₀, rfl, hb⟩


/-! ### Sizes and volatile ranges by `nameSize` -/

/-- `nameSize` agrees with `typeSize` where the latter is defined. -/
theorem nameSize_of_typeSize {X : Ctx} : ∀ {t : QualType} {n : Nat},
    typeSize X.L.target (X.L.comps X.act.unit) t = some n → nameSize X t = some n
  | ⟨.array e (.fixed k), q, w⟩, n, h => by
    obtain ⟨te, qe, we⟩ := e
    simp only [typeSize] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [nameSize, nameSize_of_typeSize (t := ⟨te, qe, we⟩) hm]
  | ⟨.array _ .incomplete, _, _⟩, _, h | ⟨.array _ (.variable _), _, _⟩, _, h | ⟨.array _ .unspecified, _, _⟩, _, h
  | ⟨.enum _, _, _⟩, _, h => by simp [typeSize, objSize, scalarSize] at h
  | ⟨.void, _, _⟩, _, h | ⟨.int _, _, _⟩, _, h | ⟨.float _, _, _⟩, _, h | ⟨.complex _, _, _⟩, _, h
  | ⟨.pointer _, _, _⟩, _, h | ⟨.function _, _, _⟩, _, h | ⟨.composite _, _, _⟩, _, h | ⟨.atomic .., _, _⟩, _, h
  | ⟨.nullptr, _, _⟩, _, h => by simpa [nameSize] using h

/-- **Every byte of a named object with a volatile part is volatile**
(`VolWhole.volRangesWith_whole`, with the size `namedObj` gives it). -/
theorem volRangesWith_nameSize {X : Ctx} {tab : Nat → List (Nat × Nat)} :
    ∀ {t : QualType} {N : Nat}, hasVolatile t = true → nameSize X t = some N →
      volRangesWith X.L.target (X.L.comps X.act.unit) tab N t = wholeRange N
  | ⟨.array e len, q, w⟩, N, hv, hs => by
    unfold volRangesWith
    cases hq : q.volatile
    · simp only [Bool.false_eq_true, ite_false]
      have he : hasVolatile e = true := by simpa [hasVolatile, hq] using hv
      cases len with
      | fixed m =>
        obtain ⟨te, qe, we⟩ := e
        simp only [nameSize] at hs
        obtain ⟨sz, hse, rfl⟩ := Option.map_eq_some_iff.1 hs
        cases ht : typeSize X.L.target (X.L.comps X.act.unit) ⟨te, qe, we⟩ with
        | none => simp [he]
        | some sz' =>
          have : sz' = sz := by rw [nameSize_of_typeSize ht] at hse; cases hse; rfl
          subst this
          simp only
          by_cases h0 : sz' = 0
          · subst h0; simp [wholeRange]
          · rw [volRangesWith_nameSize (t := ⟨te, qe, we⟩) he hse]
            simp [wholeRange, h0, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0)]
      | _ => simp [nameSize, typeSize, objSize, scalarSize] at hs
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
    hasVolatile T = true ∧ (nameSize ⟨L, a⟩ T).isSome = true := by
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
    exact Option.isSome_iff_exists.2 ⟨n, nameSize_of_typeSize (typeSize_of_objSize hn)⟩
  · cases hb

end VerifiedCC.Proof.Lower
