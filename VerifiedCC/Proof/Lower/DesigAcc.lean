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
import VerifiedCC.Proof.Lower.TInv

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


/-! ### The named in-range branch -/

/-- **A named access in a block with a volatile bit is rooted at a
global with a volatile part, sized in its unit**: D2 places it in its
root's block (`hR`); a local root's block has no volatile bit
(`ActNoVol`), a global's is of a type with one (`global_root_vol`), whose
designation keeps it (`namedObj_ninv`, with `PathTyped`'s member
typing). -/
theorem namedVol {L : C.Linked} {a : C.Act} {m : C.Mem} {e : Ast.Expr} {b : C.BlockId} {blk : C.Block}
    {off n : Nat} (hwf : L.WF) (hG : GlobalTys L m) (hD : VolDeclOK m) (hA : ActNoVol m a)
    (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255)) (hpt : ExprPT L a.unit e)
    (hR : ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r, rootL e = some r ∧ varBlock L a r = some b)
    {o} (hn : namedObj ⟨L, a⟩ e = some o) :
    ∃ T, NInv ⟨L, a⟩ T o ∧ hasVolatile T = true ∧ (nameSize ⟨L, a⟩ T).isSome = true := by
  obtain ⟨r, hro, hb⟩ := hR o hn
  obtain ⟨j, k, -, -, -, hvj⟩ := hv
  cases r with
  | «local» x => exact absurd hvj (hA x b hb blk hblk j k)
  | «global» s so =>
    cases so with
    | some _ => cases hb
    | none =>
      obtain ⟨P, hP, hu⟩ := hpt.2 s (refs_of_rootL e hro)
      obtain ⟨T, hT, hi⟩ := namedObj_ninv e (memsC_of_pt hpt.1 hP hu) hro hn
      obtain ⟨hvT, hsz⟩ := global_root_vol hwf hG hD hb hblk hvj hT hP hu
      exact ⟨T, hi, hvT, hsz⟩

/-- **`VolTouch`'s named in-range premise at a hit** (`volTouch_of_hit`):
a volatile designation touches the access's first byte; a non-volatile
one is an array of volatile elements filling its instance
(`NInv`'s position fact), all of whose bytes are volatile
(`volRangesWith_nameSize`), so its one range covers the access, whose
bits are the hit. -/
theorem hN_scalar {L : C.Linked} {a : C.Act} {m : C.Mem} {e : Ast.Expr} {b : C.BlockId} {blk : C.Block}
    {off n : Nat} (hn0 : 0 < n) (hwf : L.WF) (hG : GlobalTys L m) (hD : VolDeclOK m) (hA : ActNoVol m a)
    (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255)) (hpt : ExprPT L a.unit e)
    (hR : ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r, rootL e = some r ∧ varBlock L a r = some b) :
    ∀ t v p loc lo hi, (some e).bind (namedObj ⟨L, a⟩) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout ⟨L, a⟩ t = true →
      (v = true ∧ ∃ j k, off ≤ j ∧ j < off + n ∧ ((fun _ => (255 : BitVec 8)) j).getLsbD k = true) ∨
        ∃ r ∈ volRanges L.target (L.comps a.unit) (hi.getD blk.size - lo) t,
          blk.VolBits (max (r.1 + lo) off) (min (r.2 + lo) (off + n) - max (r.1 + lo) off) (fun _ => 255) := by
  intro t v p loc lo hi hn hl hlo hhi _
  obtain ⟨T, hi', hvT, hsz⟩ := namedVol hwf hG hD hA hblk hv hpt hR (o := (t, v, p, loc)) (by simpa using hn)
  cases hvv : v
  · obtain ⟨h, rfl, -, hN⟩ := hi'.2.2 hvT hsz hvv off lo hi hl
    have ht : hasVolatile t = true := by
      rcases hi'.2.1 hvT with h1 | h1
      · rw [hvv] at h1; cases h1
      · rw [hasVolatile_arrayQuals]; exact h1
    simp only [Option.getD_some] at hhi ⊢
    have hw := volRangesWith_nameSize (X := ⟨L, a⟩) (tab := volTable L.target (L.comps a.unit) t) ht hN
    refine .inr ⟨(0, h - lo), ?_, ?_⟩
    · simp only [volRanges]; rw [hw]; simp [wholeRange]; omega
    · rw [show max (0 + lo) off = off by omega, show min (h - lo + lo) (off + n) = off + n by omega,
        Nat.add_sub_cancel_left]
      exact hv
  · exact .inl ⟨rfl, volTouch_vol hn0⟩

/-- **`VolTouchAgg`'s named in-range premise at a hit**
(`volTouchAgg_of`). -/
theorem hN_agg {L : C.Linked} {a : C.Act} {m : C.Mem} {e : Ast.Expr} {b : C.BlockId} {blk : C.Block}
    {off n : Nat} (hwf : L.WF) (hG : GlobalTys L m) (hD : VolDeclOK m) (hA : ActNoVol m a)
    (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255)) (hpt : ExprPT L a.unit e)
    (hR : ∀ o, namedObj ⟨L, a⟩ e = some o → ∃ r, rootL e = some r ∧ varBlock L a r = some b) :
    ∀ t v p loc lo hi, (some e).bind (namedObj ⟨L, a⟩) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout ⟨L, a⟩ t = true → v = true ∨ (arrayQuals t).volatile = true := by
  intro t v p loc lo hi hn _ _ _ _
  obtain ⟨T, hi', hvT, -⟩ := namedVol hwf hG hD hA hblk hv hpt hR (o := (t, v, p, loc)) (by simpa using hn)
  exact hi'.2.1 hvT

/-- An access a pointer resolves for lies in its block. -/
theorem resolve_le {m : C.Mem} {q : C.Ptr} {n al b off : Nat} {blk : C.Block} (h : m.Resolve q n al b off)
    (hb : m.blocks b = some blk) : off + n ≤ blk.size := by
  cases h with
  | blk hb' _ _ hle _ => rw [hb] at hb'; cases hb'; exact hle
  | amb hb' _ _ hle _ => rw [hb] at hb'; cases hb'; simpa using hle

/-- **`Block.VolAggAt` at a hit**: the block is a symbol's of a declared
type with a volatile part covering it (`VolSyms`, D1), so every
candidate referent is volatile (`VolWhole.sub_volatile`), and the
whole object contains the access. -/
theorem volAggAt_of_hit {L : C.Linked} {m : C.Mem} {b : C.BlockId} {blk : C.Block} {off n : Nat}
    (hS : VolSyms L m) (hD : VolDeclOK m) (hblk : m.blocks b = some blk) (hv : blk.VolBits off n (fun _ => 255))
    (hle : off + n ≤ blk.size) : blk.VolAggAt off n := by
  obtain ⟨j, k, -, -, -, hvj⟩ := hv
  obtain ⟨-, O, hO, N, hN, hsz⟩ := hS b blk hblk ⟨j, k, hvj⟩
  have hvO : hasVolatile O.type = true := (hD b blk O hblk hO).resolve_left (fun h => h j k hvj)
  have hall : ∀ p o t' q, C.Sub O blk.size p o t' q → q.volatile = true ∨ (arrayQuals t').volatile = true :=
    fun p o t' q hs => (VolWhole.sub_volatile hvO hs).imp id (fun h => by rw [← hasVolatile_arrayQuals]; exact h.2)
  unfold Block.VolAggAt; rw [hO]
  by_cases hc : ∃ p q t' c, C.Sub O blk.size p off t' q ∧ t'.ty = .composite c ∧ O.size t'.ty = some n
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
theorem volAccessOf_of_accessOf {T : Target} {t : QualType} {c al} (h : C.accessOf T t = some (c, al)) :
    C.volAccessOf T t = some (c, al) := by
  unfold C.volAccessOf; split
  · rename_i hn; simp [C.accessOf, hn, C.chunkOf] at h
  · exact h

/-- The typing facts of a redex in a context. -/
theorem TRAt.of_plug {fl : Bool} {Y : Frontend.Typed.Ctx} {e r r' e' : C.RExpr} (hp : Plug e r r' e') (h : TRAt Y fl e) :
    TRAt Y fl r := by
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

end VerifiedCC.Proof.Lower
