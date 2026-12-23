/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Stmt
import VerifiedCC.Proof.Lower.CodeFunc
import VerifiedCC.Proof.Lower.TInv
import VerifiedCC.Proof.Lower.Syms
import VerifiedCCSpec.Frontend.Bounds
import VerifiedCC.Frontend.TypedFacts
import VerifiedCC.Proof.CStep.Size
import VerifiedCC.Proof.Lower.SliceFactsCheck
import VerifiedCC.Proof.Lower.SliceRefs

/-!
# The lowering succeeds on the source domain

`total`, `Lower.total` (`docs/design/COMPILER-ARCH.md`, *Lowering*,
*Totality*), and its success half `lower_succeeds`, at either value of
the lowering's flag `fl`: `lowerAt fl` succeeds, with a well-formed
`Lc` unit (`Lc.Ok`), on every unit in the slice at `fl`
(`Slice.InSliceAt fl`), within the bounds of `Bounds`, with the symbol
names of `Names` and the facts of `TypedAt fl` and `Scoped`. At `true`
these are `InSlice`, `Typed` and `lower` (`lowerAt_true`), with the
floats slice; at `false` they leave it out.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-! ### `Except` lists -/

theorem ex_mapM {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨bs, hbs⟩ := ex_mapM (l := l) fun a' ha' => h a' (by simp [ha'])
    exact ⟨b :: bs, by rw [List.mapM_cons, hb]; show (do let bs ← l.mapM f; pure (b :: bs)) = _; rw [hbs]; rfl⟩

theorem ex_filterMapM {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ o, f a = .ok o) → ∃ bs, l.filterMapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨o, ho⟩ := h a (by simp)
    obtain ⟨bs, hbs⟩ := ex_filterMapM (l := l) fun a' ha' => h a' (by simp [ha'])
    rw [List.filterMapM_cons, ho]
    cases o with
    | none => exact ⟨bs, hbs⟩
    | some b => exact ⟨b :: bs, by show (do let bs ← l.filterMapM f; pure (b :: bs)) = _; rw [hbs]; rfl⟩

theorem fst_mem_of_mem_zipIdx {α : Type} {l : List α} {x : α × Nat} (h : x ∈ l.zipIdx) : x.1 ∈ l :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

/-! ### Functions -/

theorem map_zipIdx_fst {α γ : Type} (k : α → γ) (l : List α) : (l.zipIdx).map (fun x => k x.1) = l.map k :=
  calc (l.zipIdx).map (fun x => k x.1) = ((l.zipIdx).map Prod.fst).map k := by rw [List.map_map]; rfl
    _ = l.map k := by rw [List.zipIdx_map_fst]

theorem sigOf?_void {T : Target} {f : FunType} {sig : Sig} {fl : Bool} (h : sigOf? T f fl = some sig)
    (hv : Slice.isVoidTy f.ret = true) : sig.ret = none := by
  have key : ∀ r : QualType, Slice.isVoidTy r = true → r.ty = .void := by
    intro r; cases r with | mk t q w => cases t <;> simp [Slice.isVoidTy, QualType.ty]
  have hty := key _ hv
  unfold sigOf? at h
  rw [hty] at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps => rw [hm] at h; cases h; rfl

/-- The lowered result type of a function type passes the slice's
guarded return checks (`RetOk`). -/
theorem retOk_sig {f : FunType} {sig : Sig} {fl vo : Bool} (h : sigOf? Target.x86_64_linux f fl = some sig) :
    RetOk vo fl f.ret sig.ret := by
  refine ⟨fun τ hτ => ?_, sigOf?_void h, fun _ k hk => ?_, sigOf?_notComp h⟩
  · have hv : f.ret.ty ≠ .void := fun hv => by rw [sliceAt_voidTy hv] at hτ; cases hτ
    rw [sigOf?_ret_of h hv, styOf?_sliceAtFl hτ]
  · have hv : f.ret.ty ≠ .void := by rw [flt?_ty hk]; nofun
    subst_vars
    rw [sigOf?_ret_of h hv, (flt_sty hk).1]

theorem ex_mapM_map {α β γ ε : Type} {f : α → Except ε β} {g : β → γ} {k : α → γ} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b ∧ g b = k a) → ∃ bs, l.mapM f = .ok bs ∧ bs.map g = l.map k
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb, hg⟩ := h a (by simp)
    obtain ⟨bs, hbs, hgs⟩ := ex_mapM_map (l := l) fun a' ha' => h a' (by simp [ha'])
    refine ⟨b :: bs, ?_, by simp [hg, hgs]⟩
    rw [List.mapM_cons, hb]; show (do let bs ← l.mapM f; pure (b :: bs)) = _; rw [hbs]; rfl

theorem ex_filterMapM_map {α β γ ε : Type} {f : α → Except ε (Option β)} {g : β → γ} {k : α → Option γ}
    {R : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ o, f a = .ok o ∧ (∀ b ∈ o, R b) ∧ o.map g = k a) →
      ∃ bs, l.filterMapM f = .ok bs ∧ (∀ b ∈ bs, R b) ∧ bs.map g = l.filterMap k
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | a :: l, h => by
    obtain ⟨o, ho, hR, hg⟩ := h a (by simp)
    obtain ⟨bs, hbs, hRs, hgs⟩ := ex_filterMapM_map (l := l) fun a' ha' => h a' (by simp [ha'])
    rw [List.filterMapM_cons, ho]
    cases o with
    | none => exact ⟨bs, hbs, hRs, by simp [List.filterMap_cons, ← hg, hgs]⟩
    | some b =>
      refine ⟨b :: bs, by show (do let bs ← l.filterMapM f; pure (b :: bs)) = _; rw [hbs]; rfl, ?_, ?_⟩
      · intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hR b rfl) (hRs x)
      · simp [List.filterMap_cons, ← hg, hgs]

/-! ### Functions -/

/-- The lowered parameter types, from the slice types (and, with the
flag, the floating types). -/
theorem params_mapM {fl vo : Bool} : ∀ (l₁ l₂ : List QualType),
    (∀ q ∈ l₁, (Slice.QualType.sliceAt? vo q).isSome = true ∨ (fl = true ∧ (Slice.QualType.flt? q).isSome = true)) →
    l₁.map (Slice.QualType.sliceAt? vo) = l₂.map (Slice.QualType.sliceAt? vo) →
    (fl = true → l₁.map Slice.QualType.flt? = l₂.map Slice.QualType.flt?) →
    l₂.mapM (fun q => styOf? Target.x86_64_linux q.ty fl) =
      some (l₁.map fun q => (styOf? Target.x86_64_linux q.ty fl).getD .cint)
  | [], [], _, _, _ => rfl
  | q :: l₁, q' :: l₂, h, he, hf => by
    simp only [List.map_cons, List.cons.injEq] at he hf
    have ih := params_mapM (fl := fl) (vo := vo) l₁ l₂ (fun x hx => h x (by simp [hx])) he.2 fun h1 => (hf h1).2
    rcases h q (by simp) with hs | ⟨rfl, hk⟩
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      have hτ' : Slice.QualType.sliceAt? vo q' = some τ := he.1 ▸ hτ
      rw [List.mapM_cons, styOf?_sliceAtFl hτ', ih]
      simp [styOf?_sliceAtFl hτ]
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
      have hk' : Slice.QualType.flt? q' = some k := (hf rfl).1 ▸ hk
      rw [List.mapM_cons, (flt_sty hk').1, ih]
      simp [(flt_sty hk).1]
  | [], _ :: _, _, he, _ => by simp at he
  | _ :: _, [], _, he, _ => by simp at he

/-- The slots the scopes of a body bind are distinct, given distinct
names. -/
theorem nodup_filterMap_findIdx {vars : List LocalVar} :
    ∀ {B : List String}, B.Nodup → (B.filterMap fun y => vars.findIdx? (·.name == y)).Nodup
  | [], _ => List.nodup_nil
  | y :: B, h => by
    rw [List.nodup_cons] at h
    have ih := nodup_filterMap_findIdx (vars := vars) h.2
    rw [List.filterMap_cons]
    split
    · exact ih
    · rename_i i hi
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      obtain ⟨y', hy', hi'⟩ := List.mem_filterMap.mp hm
      obtain ⟨hl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      obtain ⟨hl', hp', -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi'
      simp only [beq_iff_eq] at hp hp'
      exact h.1 (hp.symm.trans hp' ▸ hy')

theorem findIdx?_lt {vars : List LocalVar} {y : String} {i : Nat} (h : vars.findIdx? (·.name == y) = some i) :
    i < vars.length :=
  (List.findIdx?_eq_some_iff_getElem.mp h).1

/-- A function type's signature does not depend on its `...`
(`sigOf?` reads its parameters and result only). -/
theorem sigOf?_namedType {T : Target} {fl : Bool} (f : FunType) :
    sigOf? T (Slice.namedType f) fl = sigOf? T f fl := by
  cases f; rfl

/-- A received type that is, up to typedef names (`CType.erase`), a
declared type of the slice at the flag `vo` or (at the flag `fl`) a
floating one has a psABI class. -/
theorem va_of_erase {fl vo : Bool} {q v : QualType} (he : q.ty.erase = v.ty.erase)
    (hv : (Slice.QualType.sliceAt? vo v).isSome = true ∨ (fl = true ∧ (Slice.QualType.flt? v).isSome = true)) :
    (C.vaClass Target.x86_64_linux q.ty.nonAtomic).isSome = true := by
  obtain ⟨t, qs, w⟩ := q
  change t.erase = v.ty.erase at he
  change (C.vaClass Target.x86_64_linux t.nonAtomic).isSome = true
  rcases hv with hv | ⟨-, hv⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨t', qs', w', rfl, ⟨k, hk, rfl, -⟩ | ⟨q', τ', rfl, -⟩⟩ := sliceAt_shape hτ
    · revert hk
      cases t <;> simp [CType.erase, QualType.ty] at he
      subst he
      intro hk
      cases ‹IntKind› <;> simp [Slice.intKindOk] at hk <;> rfl
    · cases t <;> simp [CType.erase, QualType.ty] at he
      rename_i p
      obtain ⟨t'', qs'', w''⟩ := p
      cases t'' <;> rfl
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨ht, hk', -⟩ := Progress.flt?_inv hk
    rw [ht] at he
    cases t <;> simp [CType.erase] at he
    subst he
    rcases hk' with rfl | rfl <;> rfl

/-- **A definition's named parameters have a `va_list` layout**
(`C.vaFixed`): their received types are, up to typedef names
(`Slice.checkFunction`, `herase`), their declared types, of slice or, at
the flag, floating types, all of a psABI class. -/
theorem vaFixed_typed {T : Target} {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl vo : Bool}
    (h : Typed.func T P f b fl false vo = true)
    (herase : ∀ p ∈ b.params.toList, p.incoming.ty.erase = p.var.type.ty.erase) :
    (C.vaFixed Target.x86_64_linux 0 C.vaGpEnd 0 (b.params.toList.map (·.incoming.ty.nonAtomic))).isSome = true := by
  have hp : ∀ p ∈ b.params.toList, (C.vaClass Target.x86_64_linux p.incoming.ty.nonAtomic).isSome = true := by
    intro p hp
    refine va_of_erase (fl := fl) (vo := vo) (herase p hp) ?_
    cases fl with
    | false =>
      simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
      exact .inl (h.1.1.1.1.1.1.1.2 p hp)
    | true =>
      simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      rcases h.1.1.1.1.1.1.1.1.2 p hp with h | h
      · exact .inl h
      · exact .inr ⟨rfl, h⟩
  have gen : ∀ (ts : List CType), (∀ t ∈ ts, (C.vaClass Target.x86_64_linux t).isSome = true) →
      ∀ gp fp o, (C.vaFixed Target.x86_64_linux gp fp o ts).isSome = true := by
    intro ts
    induction ts with
    | nil => intro _ _ _ _; rfl
    | cons t ts ih =>
      intro ht gp fp o
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (ht t (List.mem_cons_self ..))
      simp only [C.vaFixed, hk]
      exact ih (fun t' h' => ht t' (List.mem_cons_of_mem _ h')) _ _ _
  exact gen _ (by simpa using hp) _ _ _

/-! ### The entry statement -/

/-- `SOk` looks at no load's kind, so the entry marking keeps it
(`markInits_congr`). -/
theorem SOk.markInits {sret : Option Sty} {X : SCtx} {s : Ast.Stmt} {st : Lc.Stmt} (h : SOk sret X s st) (k : Nat) :
    SOk sret X s (Lower.markInits k st) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 := markInits_congr (fun s => fun d => s.check sret d) (fun _ _ _ _ => rfl)
    (fun a b a' b' ha hb => funext fun d => by simp only [Lc.Stmt.check, congrFun ha d, congrFun hb d])
    (fun ss t t' ht => funext fun d => by simp only [Lc.Stmt.check, congrFun ht d]) k st
  refine ⟨fun d hd => by rw [congrFun e1 d]; exact h1 d hd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [markInits_congr Lc.Stmt.binders (fun _ _ _ _ => rfl)
      (fun a b a' b' ha hb => by simp only [Lc.Stmt.binders, ha, hb]) (fun ss t t' ht => by simp only [Lc.Stmt.binders, ht])]
    exact h2
  · rw [markInits_congr Lc.Stmt.labels (fun _ _ _ _ => rfl)
      (fun a b a' b' ha hb => by simp only [Lc.Stmt.labels, ha, hb]) (fun ss t t' ht => by simp only [Lc.Stmt.labels, ht])]
    exact h3
  · rw [markInits_congr gotoTargets (fun _ _ _ _ => rfl)
      (fun a b a' b' ha hb => by simp only [gotoTargets, ha, hb]) (fun ss t t' ht => by simp only [gotoTargets, ht])]
    exact h4
  · rw [markInits_congr caseRangesLc (fun _ _ _ _ => rfl)
      (fun a b a' b' ha hb => by simp only [caseRangesLc, ha, hb]) (fun ss t t' ht => by simp only [caseRangesLc, ht])]
    exact h5
  · rw [markInits_congr Lc.Stmt.isStatic (fun _ _ _ _ => rfl)
      (fun a b a' b' ha hb => by simp only [Lc.Stmt.isStatic, ha, hb]) (fun ss t t' ht => by simp only [Lc.Stmt.isStatic, ht])]
    exact h6

/-- **The entry statement lowers** (`Lower.entryStmt`): the body's
lowering (`stmt_succ`), or, for a definition with a volatile parameter,
`C.volEntry`'s, marked (`SOk.markInits`), whose source facts are the
body's (`labs_volEntry` and the rest). -/
theorem entryStmt_succ {Y : Typed.Ctx} {ret : QualType} {sret : Option Sty} {fl vo : Bool} (hr : RetKind Y vo fl ret sret)
    (X : SCtx) (b : FunctionBody) (hc : SCompat X Y) (hjo : JumpOk X false false)
    (h : Typed.stmt Y ret b.body fl false vo = true)
    (hv : C.hasVolParam b = true → Typed.stmt Y ret (C.volEntry b) fl false vo = true)
    (hj : Typed.jumps false false b.body = true) (hla : LabAt X (labs b.body))
    (hgo : ∀ x ∈ Typed.gotoNames b.body, (X.lab x).isSome) :
    Succ (entryStmt X b fl) (SOk sret X b.body) := by
  unfold entryStmt
  split
  · rename_i hvp
    have := stmt_succ hr X (C.volEntry b) false false hc hjo (hv hvp) (by rw [jumps_volEntry]; exact hj)
      (by rw [labs_volEntry]; exact hla) (by rw [gotoNames_volEntry]; exact hgo)
    refine Succ.bind this fun S hS => Succ.pure ?_
    have hS' := hS.markInits (entryInits b).length
    unfold SOk at hS' ⊢
    rwa [blockVars_volEntry, nlabels_volEntry, gotoNames_volEntry, caseRanges_volEntry] at hS'
  · exact stmt_succ hr X b.body false false hc hjo h hj hla hgo

/-- A definition `Typed.func` accepts lowers its variadic entry (`Lower.vaOf`). -/
theorem vaOf_typed {T : Target} {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl vo : Bool}
    (h : Typed.func T P f b fl false vo = true)
    (herase : ∀ p ∈ b.params.toList, p.incoming.ty.erase = p.var.type.ty.erase) :
    ∃ va, Lower.vaOf f b = .ok va := by
  unfold Lower.vaOf
  split
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (vaFixed_typed h herase)
    exact ⟨some x, by rw [hx]; rfl⟩
  · exact ⟨none, rfl⟩

/-- **A `Typed` definition whose result is not returned in memory
lowers** (`Lower.funcScalar`), given that its parameters' received types
erase to their declared ones (`Slice.checkFunction`). -/
theorem funcScalar_ok {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl vo : Bool}
    (h : Typed.func Target.x86_64_linux P f b fl false vo = true)
    (hns : C.retInMem Target.x86_64_linux P.composites P.enums f.type.ret.ty = false)
    (herase : ∀ p ∈ b.params.toList, p.incoming.ty.erase = p.var.type.ty.erase) :
    ∃ fn, Lower.func Target.x86_64_linux P.view f b fl = .ok fn ∧ fn.check = true ∧ fn.name = refOf f.symbol f.linkage := by
  -- The typing facts at either flag: with the flag, a parameter may be
  -- floating, of the function type's floating type.
  obtain ⟨hsz, hps, hpty, hpflt, hft, hbnd, hst, hj, hlabs⟩ :
      (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).all (fun v =>
        (C.objSize Target.x86_64_linux P.composites P.enums v.type.ty).isSome && 0 < v.align &&
        (decide (16 % v.align = 0) && (C.objSize Target.x86_64_linux P.composites P.enums v.type.ty).all (0 < ·))) = true ∧
      (∀ p ∈ b.params.toList, (Slice.QualType.sliceAt? vo p.var.type).isSome = true ∨
        (fl = true ∧ (Slice.QualType.flt? p.var.type).isSome = true)) ∧
      b.params.toList.map (fun p => Slice.QualType.sliceAt? vo p.var.type) =
        (Slice.defType f b).params.map (Slice.QualType.sliceAt? vo) ∧
      (fl = true → b.params.toList.map (fun p => Slice.QualType.flt? p.var.type) =
        (Slice.defType f b).params.map Slice.QualType.flt?) ∧
      Typed.funTypeOk (Slice.namedType (Slice.defType f b)) fl vo = true ∧
      (b.params.toList.map (·.var.name) ++ Typed.blockVars b.body).Nodup ∧
      Typed.stmt { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
        f.type.ret b.body fl false vo = true ∧
      Typed.jumps false false b.body = true ∧ Typed.labelsOk b.body = true := by
    cases fl <;> simp only [Typed.func, Typed.defRetMemOk, hns, Bool.false_and, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq] at h
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsz⟩, hps⟩, hpty⟩, ⟨hft, -⟩⟩, hbnd⟩, hst⟩, -⟩, hj⟩, hlabs⟩ := h
      exact ⟨hsz, fun p hp => .inl (List.all_eq_true.mp hps p hp), beq_iff_eq.mp hpty, nofun, hft, hbnd, hst, hj,
        hlabs⟩
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsz⟩, hps⟩, hpty⟩, hpflt⟩, ⟨hft, -⟩⟩, hbnd⟩, hst⟩, -⟩, hj⟩, hlabs⟩ := h
      refine ⟨hsz, fun p hp => ?_, beq_iff_eq.mp hpty, fun _ => fltList_beq hpflt, hft, hbnd, hst, hj, hlabs⟩
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hps p hp) with h | h
      · exact .inl h
      · exact .inr ⟨rfl, h⟩
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsz
  simp only [Typed.labelsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlabs
  have hnd : ((labs b.body).filterMap id).Nodup := by rw [← labelNames_eq]; exact hlabs.1
  rw [func_eq_scalar hns]; unfold Lower.funcScalar
  dsimp only
  simp only [Program.view_composites, Program.view_enums]
  obtain ⟨slots, hslots, hsm⟩ := ex_mapM_map (g := fun d : SlotDecl => (d.id, d.align))
    (k := fun x : LocalVar × Nat => (x.2, C.localAlign Target.x86_64_linux P.composites P.enums x.1)) (f := fun (x : LocalVar × Nat) => do
      let size ← liftOpt (toString "the object '" ++ toString x.fst.name ++ toString "' has a type of no size")
          (VerifiedCC.C.objSize Target.x86_64_linux P.composites P.enums x.fst.type.ty)
      pure ({ id := x.snd, size := size, align := C.localAlign Target.x86_64_linux P.composites P.enums x.fst, regLike := C.regLikeIn b x.fst,
               type := x.fst.type } : SlotDecl))
    (l := (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).zipIdx) fun x hx => by
      obtain ⟨sz, hsz'⟩ := Option.isSome_iff_exists.mp (hsz x.1 (fst_mem_of_mem_zipIdx hx)).1.1
      exact ⟨_, by rw [hsz']; rfl, rfl⟩
  rw [hslots]
  obtain ⟨params, hparams, hpm⟩ := ex_mapM_map (g := id)
    (k := fun x : Param × Nat => (x.2, (styOf? Target.x86_64_linux x.1.var.type.ty fl).getD .cint))
    (f := fun (x : Param × Nat) => do
      let t ← liftOpt (toString "the parameter '" ++ toString x.fst.var.name ++
            toString "' has a type outside the lowering's") (styOf? Target.x86_64_linux x.fst.var.type.ty fl)
      pure (x.snd, t))
    (l := b.params.toList.zipIdx) fun x hx => by
      have ht : ∃ t, styOf? Target.x86_64_linux x.1.var.type.ty fl = some t := by
        rcases hps x.1 (fst_mem_of_mem_zipIdx hx) with hs | ⟨rfl, hk⟩
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs; exact ⟨_, styOf?_sliceAtFl hτ⟩
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk; exact ⟨_, (flt_sty hk).1⟩
      obtain ⟨t, ht⟩ := ht
      exact ⟨_, by rw [ht]; rfl, by simp [ht]⟩
  rw [hparams]
  obtain ⟨sig, hsig⟩ := sigOf?_okAt hft
  rw [sigOf?_namedType] at hsig
  obtain ⟨va, hva⟩ := vaOf_typed h herase
  rw [hsig, hva]
  -- A volatile parameter: the entry is `C.volEntry`, typed at `vol := true`
  -- (`volEntry_typed`); at `vol := false` there is none (`Typed.func_noVolParamAt`).
  have hvt : Typed.func Target.x86_64_linux P f b fl false vo = true → C.hasVolParam b = true →
      Typed.stmt { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
        f.type.ret (C.volEntry b) fl false vo = true := fun h hv => by
    cases vo
    · rw [Typed.func_noVolParamAt h] at hv; cases hv
    · exact volEntry_typed h
  have hc : SCompat
      { E := { T := Target.x86_64_linux, P := P.view, slotOf := fun x => List.findIdx? (fun y => y.name == x) (List.map (fun x => x.var) b.params.toList ++ b.locals.toList), lab := fun x => (labs b.body).idxOf? (some x) }, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
      { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList } := by
    refine ⟨⟨rfl, rfl, fun x hx => ?_⟩, rfl, rfl⟩
    simp only [Typed.Ctx.varTy, Option.isSome_map] at hx
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact List.find?_isSome.mp hx
  have hr : RetOk vo fl f.type.ret sig.ret := Frontend.Slice.defType_ret f b ▸ retOk_sig hsig
  obtain ⟨body, s', hrun, -, hbody⟩ :=
    entryStmt_succ (.inl hr) _ b hc ⟨(fun h => by cases h), (fun h => by cases h)⟩ hst (hvt h) hj
      (labAt_func rfl rfl hnd) (fun x hx => by
        show ((labs b.body).idxOf? (some x)).isSome
        rw [List.isSome_idxOf?]
        have := hlabs.2 x hx
        rw [labelNames_eq] at this
        obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 this
        cases e; exact ha) {} (by simp [OutOk])
  refine ⟨_, by simp only [run, hrun]; rfl, ?_, rfl⟩
  -- The checks.
  have hN := List.zipIdx_map_snd 0 (List.map (fun x => x.var) b.params.toList ++ b.locals.toList)
  have hids : slots.map (·.id) = List.range' 0
      (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).length := by
    have := congrArg (List.map Prod.fst) hsm
    simp only [List.map_map] at this
    rw [← hN]; exact this
  have hpids : params.map (·.1) = List.range' 0 b.params.toList.length := by
    have := congrArg (List.map Prod.fst) hpm
    simp only [List.map_map, List.map_id] at this
    rw [← List.zipIdx_map_snd 0]; exact this
  -- The `goto`s' paths: every `goto`'s label is found, in C and so in the lowering.
  have hbnd' : body.binders.Nodup := by
    rw [hbody.2.1]; exact nodup_filterMap_findIdx (List.nodup_append.mp hbnd).2.1
  have hg : ∀ l ∈ gotoTargets body, (Lc.seek (.label l) body).isSome := by
    intro l hl
    obtain ⟨x, hx, hxl⟩ := hbody.2.2.2.1 l hl
    obtain ⟨s₀, S₀, hlow, hls, hsk⟩ := (entryStmt_inv hrun).seekS
    have hc' := c_seek_label s₀ (by rw [labelNames_eq, hls, ← labelNames_eq]; exact hlabs.2 x hx)
    have hs := lowS_seek (swJ_label (L := labs b.body) rfl hxl) hlow rfl
    have hk := hsk (.label l)
    simp only [seekScopes] at hk
    revert hs hc' hk
    cases C.seek (.label x) s₀ <;> cases Lc.seek (.label l) S₀ <;> cases Lc.seek (.label l) body <;>
      simp [SeekRAt]
  simp only [Lc.Func.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    binders_setPaths, labels_setPaths, check_setPaths]
  have hlab := hbody.2.2.1
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hbody.1 0 (by refine ⟨?_, ?_⟩ <;> intro n h <;> cases h)⟩,
    by rw [hlab]; exact List.nodup_range'⟩, by simp [hlab, List.mem_range'_1]⟩,
    by simp [hlab, List.mem_range'_1]⟩, setPaths_gotosOk hbnd' hg⟩, rfl⟩
  · -- No dynamic slot, and the body is static (`SOk`).
    simp only [Lc.Func.dynDeclsOk, List.map_nil, List.append_nil, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨by rw [hids]; exact List.nodup_range', fun x hx => ?_⟩
    rw [Lc.Stmt.dynSlots_of_static (by rw [isStatic_setPaths]; exact hbody.2.2.2.2.2)] at hx
    cases hx
  · intro d hd
    have : (d.id, d.align) ∈ slots.map (fun d : SlotDecl => (d.id, d.align)) := List.mem_map_of_mem hd
    rw [hsm] at this
    obtain ⟨x, hx, he⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    have h := hsz x.1 (fst_mem_of_mem_zipIdx hx)
    exact (VerifiedCC.Proof.CStep.localAlign_ok h.1.2 h.2.1).1
  · rw [hpids, hbody.2.1]
    refine List.nodup_append.mpr ⟨List.nodup_range', nodup_filterMap_findIdx (List.nodup_append.mp hbnd).2.1, ?_⟩
    intro a ha c hc' hac
    subst hac
    simp only [List.mem_range'_1] at ha
    obtain ⟨y, hy, hi⟩ := List.mem_filterMap.mp hc'
    obtain ⟨hl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    simp only [beq_iff_eq] at hp
    rw [List.getElem_append_left (by simpa using ha.2)] at hp
    simp only [List.getElem_map] at hp
    refine (List.nodup_append.mp hbnd).2.2 _ ?_ y hy hp
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  · intro a ha
    rw [hids, List.mem_range'_1]
    rw [List.mem_append, hpids, hbody.2.1] at ha
    rcases ha with ha | ha
    · simp only [List.mem_range'_1] at ha
      simp only [List.length_append, List.length_map]; omega
    · obtain ⟨y, -, hi⟩ := List.mem_filterMap.mp ha
      exact ⟨Nat.zero_le _, by simpa using findIdx?_lt hi⟩
  · have h2 := congrArg (List.map Prod.snd) hpm
    simp only [List.map_map, List.map_id] at h2
    simp only [Lc.Func.paramTys, resTys_none, List.nil_append]
    rw [h2]
    have hp := sigOf?_params hsig
    rw [params_mapM (b.params.toList.map (·.var.type)) (Slice.defType f b).params (by simpa using hps)
      (by rw [List.map_map]; exact hpty) (fun h1 => by rw [List.map_map]; exact hpflt h1)] at hp
    have := Option.some.inj hp
    rw [← this]
    rw [List.map_map]
    exact map_zipIdx_fst (fun p : Param => (styOf? Target.x86_64_linux p.var.type.ty fl).getD .cint) _

/-- A result returned in memory is a complete structure, so it has a
size (`C.retInMem`). -/
theorem objSize_of_retInMem {T : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType} (h : C.retInMem T cs es t = true) :
    (C.objSize T cs es t).isSome := by
  cases t with
  | composite c =>
    simp only [C.retInMem, Bool.and_eq_true] at h
    simp only [C.objSize, C.compSize]
    revert h
    cases cs[c]? with
    | none => simp
    | some d =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      intro h; simp [h.2.1.2]
  | _ => simp [C.retInMem] at h

/-- **A `Typed` definition whose result is returned in memory lowers**
(`Lower.funcMem`; `Typed.func`, whose signature arm is then
`Typed.defRetMemOk`, and `C.retInMem`): as `funcScalar_ok`'s, with the
result slot after the objects, as the first parameter, the entry's load
of it into `resTemp`, and the body lowered from temporary 1, its
`return x;`s by `Lower.retMem` (`RetMemOk`). -/
theorem funcMem_ok {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl vo : Bool}
    (h : Typed.func Target.x86_64_linux P f b fl false vo = true)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums f.type.ret.ty = true) :
    ∃ fn, Lower.funcMem Target.x86_64_linux P.view f b fl = .ok fn ∧ fn.check = true ∧ fn.name = refOf f.symbol f.linkage := by
  -- The typing facts at either flag, with `Typed.defRetMemOk`'s arm (the
  -- other needs a result type of the slices).
  obtain ⟨hsz, hps, hpty, hpflt, hdm, hbnd, hst, hj, hlabs⟩ :
      (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).all (fun v =>
        (C.objSize Target.x86_64_linux P.composites P.enums v.type.ty).isSome && 0 < v.align &&
        (decide (16 % v.align = 0) && (C.objSize Target.x86_64_linux P.composites P.enums v.type.ty).all (0 < ·))) = true ∧
      (∀ p ∈ b.params.toList, (Slice.QualType.sliceAt? vo p.var.type).isSome = true ∨
        (fl = true ∧ (Slice.QualType.flt? p.var.type).isSome = true)) ∧
      b.params.toList.map (fun p => Slice.QualType.sliceAt? vo p.var.type) =
        (Slice.defType f b).params.map (Slice.QualType.sliceAt? vo) ∧
      (fl = true → b.params.toList.map (fun p => Slice.QualType.flt? p.var.type) =
        (Slice.defType f b).params.map Slice.QualType.flt?) ∧
      Typed.defRetMemOk Target.x86_64_linux P f b fl vo = true ∧
      (b.params.toList.map (·.var.name) ++ Typed.blockVars b.body).Nodup ∧
      Typed.stmt { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
        f.type.ret b.body fl false vo = true ∧
      Typed.jumps false false b.body = true ∧ Typed.labelsOk b.body = true := by
    have hnf : ∀ fl', Typed.funTypeOk (Slice.namedType (Slice.defType f b)) fl' vo = false := fun fl' => by
      cases hf : Typed.funTypeOk (Slice.namedType (Slice.defType f b)) fl' vo
      · rfl
      · obtain ⟨c, hc⟩ : ∃ c, f.type.ret.ty = .composite c := by
          revert hm; cases f.type.ret.ty <;> simp [C.retInMem]
        have := Progress.funType_retNotCompNA hf c
        simp only [Slice.namedType, Frontend.Slice.defType_ret] at this
        exact absurd (by show f.type.ret.ty.nonAtomic = _; rw [hc]; rfl) this
    cases fl <;> simp only [Typed.func, hnf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsz⟩, hps⟩, hpty⟩, ⟨hdm, -⟩⟩, hbnd⟩, hst⟩, -⟩, hj⟩, hlabs⟩ := h
      exact ⟨hsz, fun p hp => .inl (List.all_eq_true.mp hps p hp), beq_iff_eq.mp hpty, nofun, hdm, hbnd, hst, hj,
        hlabs⟩
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsz⟩, hps⟩, hpty⟩, hpflt⟩, ⟨hdm, -⟩⟩, hbnd⟩, hst⟩, -⟩, hj⟩, hlabs⟩ := h
      refine ⟨hsz, fun p hp => ?_, beq_iff_eq.mp hpty, fun _ => fltList_beq hpflt, hdm, hbnd, hst, hj, hlabs⟩
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hps p hp) with h | h
      · exact .inl h
      · exact .inr ⟨rfl, h⟩
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsz
  simp only [Typed.labelsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlabs
  have hnd : ((labs b.body).filterMap id).Nodup := by rw [← labelNames_eq]; exact hlabs.1
  -- Not variadic, and the parameters of lowered types (`defRetMemOk`).
  have hdm' : f.type.variadic = false ∧
      ∀ q ∈ (Slice.defType f b).params, ∃ t, styOf? Target.x86_64_linux q.ty fl = some t := by
    have hs : ∀ q : QualType, Typed.sigTyOk q vo = true → ∃ t, styOf? Target.x86_64_linux q.ty fl = some t :=
      fun q hq => by
        obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (sigTyOk_sliceAt hq); exact ⟨_, styOf?_sliceAtFl hτ⟩
    cases fl <;> simp only [Typed.defRetMemOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      Bool.or_eq_true] at hdm
    · exact ⟨hdm.1.2, fun q hq => hs q (hdm.2 q hq)⟩
    · refine ⟨hdm.1.2, fun q hq => (hdm.2 q hq).elim (hs q) fun hk => ?_⟩
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk; exact ⟨_, (flt_sty hk).1⟩
  unfold Lower.funcMem
  dsimp only
  simp only [Program.view_composites, Program.view_enums]
  obtain ⟨slots, hslots, hsm⟩ := ex_mapM_map (g := fun d : SlotDecl => (d.id, d.align))
    (k := fun x : LocalVar × Nat => (x.2, C.localAlign Target.x86_64_linux P.composites P.enums x.1)) (f := fun (x : LocalVar × Nat) => do
      let size ← liftOpt (toString "the object '" ++ toString x.fst.name ++ toString "' has a type of no size")
          (VerifiedCC.C.objSize Target.x86_64_linux P.composites P.enums x.fst.type.ty)
      pure ({ id := x.snd, size := size, align := C.localAlign Target.x86_64_linux P.composites P.enums x.fst, regLike := C.regLikeIn b x.fst,
               type := x.fst.type } : SlotDecl))
    (l := (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).zipIdx) fun x hx => by
      obtain ⟨sz, hsz'⟩ := Option.isSome_iff_exists.mp (hsz x.1 (fst_mem_of_mem_zipIdx hx)).1.1
      exact ⟨_, by rw [hsz']; rfl, rfl⟩
  rw [hslots]
  obtain ⟨params, hparams, hpm⟩ := ex_mapM_map (g := id)
    (k := fun x : Param × Nat => (x.2, (styOf? Target.x86_64_linux x.1.var.type.ty fl).getD .cint))
    (f := fun (x : Param × Nat) => do
      let t ← liftOpt (toString "the parameter '" ++ toString x.fst.var.name ++
            toString "' has a type outside the lowering's") (styOf? Target.x86_64_linux x.fst.var.type.ty fl)
      pure (x.snd, t))
    (l := b.params.toList.zipIdx) fun x hx => by
      have ht : ∃ t, styOf? Target.x86_64_linux x.1.var.type.ty fl = some t := by
        rcases hps x.1 (fst_mem_of_mem_zipIdx hx) with hs | ⟨rfl, hk⟩
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs; exact ⟨_, styOf?_sliceAtFl hτ⟩
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk; exact ⟨_, (flt_sty hk).1⟩
      obtain ⟨t, ht⟩ := ht
      exact ⟨_, by rw [ht]; rfl, by simp [ht]⟩
  rw [hparams]
  -- The entry type: the pointer to the result object as the result and
  -- the first parameter (`Lower.entryType`).
  obtain ⟨sig, hsig⟩ : ∃ sig, sigOf? Target.x86_64_linux (entryType Target.x86_64_linux P.view f b) fl = some sig := by
    have hp := hdm'.2
    unfold entryType; rw [Program.view_composites, Program.view_enums, if_pos hm]
    rcases hd : Slice.defType f b with ⟨r, ps, v, pr⟩
    rw [hd] at hp
    have hptr : styOf? Target.x86_64_linux (C.resSlotTy f).ty fl = some .ptr := by cases fl <;> rfl
    refine sigOf?_of (fun q hq => ?_) (.inl ⟨_, hptr⟩)
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨_, hptr⟩
    · exact hp q hq
  have hsr : sig.ret = some .ptr := by
    rw [sigOf?_ret_of hsig (by unfold entryType; rw [Program.view_composites, Program.view_enums, if_pos hm]; split; nofun)]
    unfold entryType; rw [Program.view_composites, Program.view_enums, if_pos hm]; split; cases fl <;> rfl
  rw [hsig]
  -- The result slot, after the objects: a pointer's size and alignment.
  obtain ⟨rs, hrs, hrsid, hrsal⟩ : ∃ rs, resSlot Target.x86_64_linux P.enums f
      (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).length = .ok rs ∧
      rs.id = (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).length ∧ 0 < rs.align :=
    ⟨_, rfl, rfl, by show 0 < Target.x86_64_linux.pointer.align; decide⟩
  -- A volatile parameter: the entry is `C.volEntry`, typed at `vol := true`
  -- (`volEntry_typed`); at `vol := false` there is none (`Typed.func_noVolParamAt`).
  have hvt : Typed.func Target.x86_64_linux P f b fl false vo = true → C.hasVolParam b = true →
      Typed.stmt { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
        f.type.ret (C.volEntry b) fl false vo = true := fun h hv => by
    cases vo
    · rw [Typed.func_noVolParamAt h] at hv; cases hv
    · exact volEntry_typed h
  have hc : SCompat
      { E := { T := Target.x86_64_linux, P := P.view, slotOf := fun x => List.findIdx? (fun y => y.name == x) (List.map (fun x => x.var) b.params.toList ++ b.locals.toList), lab := fun x => (labs b.body).idxOf? (some x) }, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
      { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList } := by
    refine ⟨⟨rfl, rfl, fun x hx => ?_⟩, rfl, rfl⟩
    simp only [Typed.Ctx.varTy, Option.isSome_map] at hx
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact List.find?_isSome.mp hx
  -- The result type has a size: a complete structure (`C.retInMem`).
  have hrsz := objSize_of_retInMem hm
  obtain ⟨body, s', hrun, -, hbody⟩ :=
    entryStmt_succ (.inr ⟨hm, hrsz, hsr⟩) _ b hc ⟨(fun h => by cases h), (fun h => by cases h)⟩ hst (hvt h) hj
      (labAt_func rfl rfl hnd) (fun x hx => by
        show ((labs b.body).idxOf? (some x)).isSome
        rw [List.isSome_idxOf?]
        have := hlabs.2 x hx
        rw [labelNames_eq] at this
        obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 this
        cases e; exact ha) { next := 1 } (by simp [OutOk])
  refine ⟨_, by simp only [liftOpt, hdm'.1, Bool.false_eq_true, ↓reduceIte, hrs, runFrom, hrun]; rfl, ?_, rfl⟩
  -- The checks, as `func_ok`'s, with the result slot `N` and the entry's
  -- load, which binds, labels and jumps nowhere.
  dsimp only
  generalize hN' : (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).length = N at hrsid
  have hN := List.zipIdx_map_snd 0 (List.map (fun x => x.var) b.params.toList ++ b.locals.toList)
  have hids : slots.map (·.id) = List.range' 0 N := by
    have := congrArg (List.map Prod.fst) hsm
    simp only [List.map_map] at this
    rw [← hN', ← hN]; exact this
  have hpids : params.map (·.1) = List.range' 0 b.params.toList.length := by
    have := congrArg (List.map Prod.fst) hpm
    simp only [List.map_map, List.map_id] at this
    rw [← List.zipIdx_map_snd 0]; exact this
  have hpN : b.params.toList.length ≤ N := by rw [← hN']; simp
  have hbnd' : body.binders.Nodup := by
    rw [hbody.2.1]; exact nodup_filterMap_findIdx (List.nodup_append.mp hbnd).2.1
  have hblt : ∀ a ∈ body.binders, a < N := by
    intro a ha
    rw [hbody.2.1] at ha
    obtain ⟨y, -, hi⟩ := List.mem_filterMap.mp ha
    rw [← hN']; simpa using findIdx?_lt hi
  have hg : ∀ l ∈ gotoTargets body, (Lc.seek (.label l) body).isSome := by
    intro l hl
    obtain ⟨x, hx, hxl⟩ := hbody.2.2.2.1 l hl
    obtain ⟨s₀, S₀, hlow, hls, hsk⟩ := (entryStmt_inv hrun).seekS
    have hc' := c_seek_label s₀ (by rw [labelNames_eq, hls, ← labelNames_eq]; exact hlabs.2 x hx)
    have hs := lowS_seek (swJ_label (L := labs b.body) rfl hxl) hlow rfl
    have hk := hsk (.label l)
    simp only [seekScopes] at hk
    revert hs hc' hk
    cases C.seek (.label x) s₀ <;> cases Lc.seek (.label l) S₀ <;> cases Lc.seek (.label l) body <;>
      simp [SeekRAt]
  have hgB := setPaths_gotosOk (b := .seq (.instr (.load resTemp (.slot rs.id) rs.align .plain)) body)
    (by simpa [Lc.Stmt.binders] using hbnd') (by
      intro l hl
      simp only [gotoTargets, List.nil_append] at hl
      simpa [Lc.seek] using hg l hl)
  simp only [Lc.Func.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    binders_setPaths, labels_setPaths, check_setPaths]
  simp only [Lc.Stmt.binders, Lc.Stmt.labels, Lc.Stmt.check, List.nil_append, Bool.and_eq_true]
  have hlab := hbody.2.2.1
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ⟨rfl, hbody.1 0 (by refine ⟨?_, ?_⟩ <;> intro n h <;> cases h)⟩⟩,
    by rw [hlab]; exact List.nodup_range'⟩, by simp [hlab, List.mem_range'_1]⟩,
    by simp [hlab, List.mem_range'_1]⟩, hgB⟩, rfl⟩
  · -- No dynamic slot, and the body is static (`SOk`).
    simp only [Lc.Func.dynDeclsOk, List.map_nil, List.append_nil, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨by simp only [List.map_append, List.map_cons, List.map_nil, hids, hrsid]; exact List.nodup_append.mpr ⟨List.nodup_range', by simp,
      by intro a ha c hc; simp only [List.mem_range'_1, List.mem_singleton] at ha hc; subst hc; exact Nat.ne_of_lt (by simpa using ha.2)⟩, fun x hx => ?_⟩
    rw [Lc.Stmt.dynSlots_of_static (by rw [isStatic_setPaths]; simpa [Lc.Stmt.isStatic] using hbody.2.2.2.2.2)] at hx
    cases hx
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · have : (d.id, d.align) ∈ slots.map (fun d : SlotDecl => (d.id, d.align)) := List.mem_map_of_mem hd
      rw [hsm] at this
      obtain ⟨x, hx, he⟩ := List.mem_map.mp this
      simp only [Prod.mk.injEq] at he
      rw [← he.2]
      have h := hsz x.1 (fst_mem_of_mem_zipIdx hx)
      exact (VerifiedCC.Proof.CStep.localAlign_ok h.1.2 h.2.1).1
    · rw [List.mem_singleton.1 hd]; exact hrsal
  · simp only [List.map_cons, List.cons_append, hpids, hrsid]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm'
      rcases List.mem_append.1 hm' with h | h
      · simp only [List.mem_range'_1] at h; omega
      · exact absurd (hblt N h) (Nat.lt_irrefl N)
    rw [hbody.2.1]
    refine List.nodup_append.mpr ⟨List.nodup_range', nodup_filterMap_findIdx (List.nodup_append.mp hbnd).2.1, ?_⟩
    intro a ha c hc' hac
    subst hac
    simp only [List.mem_range'_1] at ha
    obtain ⟨y, hy, hi⟩ := List.mem_filterMap.mp hc'
    obtain ⟨hl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    simp only [beq_iff_eq] at hp
    rw [List.getElem_append_left (by simpa using ha.2)] at hp
    simp only [List.getElem_map] at hp
    refine (List.nodup_append.mp hbnd).2.2 _ ?_ y hy hp
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  · intro a ha
    simp only [List.map_append, List.map_cons, List.map_nil, hids, hrsid, List.mem_append, List.mem_range'_1,
      List.mem_singleton]
    simp only [List.map_cons, List.cons_append] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr hrsid
    rw [List.mem_append, hpids] at ha
    rcases ha with ha | ha
    · simp only [List.mem_range'_1] at ha
      exact .inl ⟨Nat.zero_le _, by omega⟩
    · exact .inl ⟨Nat.zero_le _, by simpa using hblt a ha⟩
  · -- The pointer to the result object, then the parameters' types.
    have h2 := congrArg (List.map Prod.snd) hpm
    simp only [List.map_map, List.map_id] at h2
    simp only [Lc.Func.paramTys, resTys_none, List.nil_append, List.map_cons]
    rw [h2]
    have hp := sigOf?_params hsig
    have hE : (entryType Target.x86_64_linux P.view f b).params = C.resSlotTy f :: (Slice.defType f b).params := by
      unfold entryType; rw [Program.view_composites, Program.view_enums, if_pos hm]; split; rename_i hd; rw [hd]; rfl
    rw [hE, List.mapM_cons, params_mapM (b.params.toList.map (·.var.type)) (Slice.defType f b).params
      (by simpa using hps) (by rw [List.map_map]; exact hpty) (fun h1 => by rw [List.map_map]; exact hpflt h1)] at hp
    have hptr : styOf? Target.x86_64_linux (C.resSlotTy f).ty fl = some .ptr := by cases fl <;> rfl
    rw [hptr] at hp
    have := Option.some.inj hp
    rw [← this, List.map_map]
    exact congrArg _ (map_zipIdx_fst (fun p : Param => (styOf? Target.x86_64_linux p.var.type.ty fl).getD .cint) _)

/-- **A `Typed` definition lowers** (`Lower.func`), by `funcScalar` or,
for a result returned in memory, `funcMem`, with a well-formed result,
given that its parameters' received types erase to their declared ones
(`Slice.checkFunction` gives it at the shipped entry point). -/
theorem func_ok {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl vo : Bool}
    (h : Typed.func Target.x86_64_linux P f b fl false vo = true)
    (herase : ∀ p ∈ b.params.toList, p.incoming.ty.erase = p.var.type.ty.erase) :
    ∃ fn, Lower.func Target.x86_64_linux P.view f b fl = .ok fn ∧ fn.check = true ∧ fn.name = refOf f.symbol f.linkage := by
  cases hm : C.retInMem Target.x86_64_linux P.composites P.enums f.type.ret.ty
  · exact funcScalar_ok h hm herase
  · rw [func_eq_mem hm]; exact funcMem_ok h hm

/-! ### Units -/

theorem ex_bind {ε α β : Type} {x : Except ε α} {g : α → Except ε β} (hx : ∃ a, x = .ok a)
    (hg : ∀ a, ∃ b, g a = .ok b) : ∃ b, (x >>= g) = .ok b := by
  obtain ⟨a, rfl⟩ := hx
  exact hg a

theorem nodup_of_map' {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map' f h.2⟩

theorem ex_bind_prop {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {Q : α → Prop} {R : β → Prop}
    (hx : ∃ a, x = .ok a ∧ Q a) (hg : ∀ a, Q a → ∃ b, g a = .ok b ∧ R b) : ∃ b, (x >>= g) = .ok b ∧ R b := by
  obtain ⟨a, rfl, ha⟩ := hx
  exact hg a ha

theorem option_any {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem foldl_append_size {α β : Type} (r : α → Array β) :
    ∀ (l : List α) (init : Array β), (l.foldl (fun acc x => acc ++ r x) init).size = 0 →
      init.size = 0 ∧ ∀ x ∈ l, (r x).size = 0
  | [], _, h => ⟨h, by simp⟩
  | x :: l, init, h => by
    obtain ⟨h1, h2⟩ := foldl_append_size r l (init ++ r x) h
    rw [Array.size_append] at h1
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · exact h2 y hy

/-- **The intake's shapes of volatile objects are the lowering's**
(`Bounds.volShape`, `Compile.volScopeB`: the same recursion), at the same
fuel. -/
theorem volShape_eq_volScopeB : ∀ (f : Nat) (q : QualType), Frontend.Bounds.volShape f q = Compile.volScopeB f q
  | 0, _ => rfl
  | f + 1, .mk t _ _ => by
    cases t with
    | array e len => cases len <;> simp [Frontend.Bounds.volShape, Compile.volScopeB, volShape_eq_volScopeB f e]
    | _ => simp [Frontend.Bounds.volShape, Compile.volScopeB]

theorem volShapeFuel_eq : Frontend.Bounds.volShapeFuel = Compile.constCoverFuel := rfl

/-- **`Bounds` keeps an object with a volatile part only of the
lowering's shapes** (`Bounds.checkGlobal`, `Bounds.volShape`; c-2c). -/
theorem bounds_volScope {p : Program} (h : Frontend.Bounds p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hk : (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true) :
    C.hasVolatile g.type = true → Compile.volScopeB Compile.constCoverFuel g.type = true := by
  unfold Frontend.Bounds Frontend.Bounds.check at h
  rw [Array.isEmpty_iff_size_eq_zero, Array.size_append, Array.size_append] at h
  have hsz : (p.globals.toList.foldl (fun acc g => acc ++ Frontend.Bounds.checkGlobal p g) #[]).size = 0 := by
    omega
  have h2 := (foldl_append_size (Frontend.Bounds.checkGlobal p) _ _ hsz).2 g hg
  unfold Frontend.Bounds.checkGlobal at h2
  rw [if_pos hk, Array.size_append, Array.size_append] at h2
  intro hv
  rw [← volShapeFuel_eq, ← volShape_eq_volScopeB]
  cases hs : Frontend.Bounds.volShape Frontend.Bounds.volShapeFuel g.type
  · rw [hv, hs] at h2; simp at h2
  · rfl

/-- **`Lower.total` on units**: lowering a unit with the typing facts at
the flags whose kept objects with a volatile part are of the lowering's
shapes (`Compile.volScopeB`) succeeds, with a well-formed result. -/
theorem unit_ok {p : Program} {fl vo : Bool} (h : Typed.checkAt fl p false vo = true)
    (hv : ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      C.hasVolatile g.type = true → Compile.volScopeB Compile.constCoverFuel g.type = true)
    (herase : ∀ d ∈ p.functions.toList, ∀ b, d.body = some b → ∀ q ∈ b.params.toList,
      q.incoming.ty.erase = q.var.type.ty.erase)
    (hcc : ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      Lower.constCommonCheck g = .ok ()) :
    ∃ q, Lower.unit Target.x86_64_linux p fl = .ok q ∧ Lc.Ok q := by
  have hnd := Typed.checkAt_defsNodup h
  have hg := Typed.checkAt_globalSize h
  have hf := Typed.checkAt_funcs h
  unfold Lower.unit
  dsimp only
  simp only [List.contains_nil, Bool.or_false]
  obtain ⟨gs, hgs⟩ := ex_mapM (f := Lower.global Target.x86_64_linux p.composites p.enums)
    (l := p.globals.toList.filter fun g => g.status != .declaration || (C.usedSyms p).contains g.symbol) fun g hg' => by
    obtain ⟨sz, hsz, -⟩ := option_any (hg g (List.mem_filter.1 hg').1 (List.mem_filter.1 hg').2)
    have hvg := hv g (List.mem_filter.1 hg').1 (List.mem_filter.1 hg').2
    have hcg := hcc g (List.mem_filter.1 hg').1 (List.mem_filter.1 hg').2
    cases hc : C.hasVolatile g.type
    · exact ⟨_, by unfold Lower.global; rw [hc, hsz]; simp only [Lower.liftOpt, bind, Except.bind, hcg]; rfl⟩
    · exact ⟨_, by unfold Lower.global; rw [hc, hvg hc, hsz]; simp only [Lower.liftOpt, bind, Except.bind, hcg]; rfl⟩
  refine ex_bind_prop (Q := fun _ => True) ⟨gs, hgs, trivial⟩ fun _ _ => ?_
  refine ex_bind_prop (ex_filterMapM_map (l := p.functions.toList) (g := fun fn : Lc.Func => fn.name.name)
    (k := fun f => if f.body.isSome then some f.symbol else none) (R := fun fn => fn.check = true)
    fun f hf' => ?_) fun fs ⟨hok, hnames⟩ => ⟨_, rfl, ?_⟩
  · have := hf f hf'
    split at this
    · rename_i b hb
      obtain ⟨fn, hfn, hck, hnm⟩ := func_ok this (herase f hf' b hb)
      exact ⟨some fn, by simp only [hb, hfn]; rfl, by simpa using hck, by simp [hb, hnm, refOf]⟩
    · rename_i hb
      exact ⟨none, by simp only [hb]; rfl, by simp, by simp [hb]⟩
  simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, hok⟩
  have : (fs.map (·.name.name)).Nodup := hnames ▸ hnd
  exact nodup_of_map' (fun r : SymRef => r.name) (by rw [List.map_map]; exact this)

/-- **`Lower.total`**, at either flag (`lowerAt`; at `true`, `lower`):
on every unit in the first slice (with the flag, the floats slice),
within `Bounds` and `Names`, with the typing facts of `Typed` at the flag
and `Scoped`, the lowering succeeds with a well-formed `Lc` unit. -/
theorem total {p : Program} {fl vo : Bool} (h1 : Slice.InSliceAt fl p) (h2 : Frontend.Bounds p)
    (hn : Frontend.Names p) (h3 : Typed.checkAt fl p false vo = true) (h4 : Proof.Progress.Scoped p) :
    ∃ q, lowerAt fl p vo = .ok q ∧ Lc.Ok q := by
  have hc : (Slice.checkAt fl p).isEmpty = true := by
    simpa only [Slice.InSliceAt, Array.isEmpty_iff_size_eq_zero] using h1
  have herase : ∀ d ∈ p.functions.toList, ∀ b, d.body = some b → ∀ q ∈ b.params.toList,
      q.incoming.ty.erase = q.var.type.ty.erase := by
    exact fun d hd b hb q hq =>
      SliceCheck.checkFunction_paramsErase hb (SliceCheck.check_functionAt hc hd (by simp [hb])) q hq
  have he : (sourceRejectionsAt fl p).isEmpty = true := by
    simp only [Slice.InSliceAt, Frontend.Bounds, Frontend.Names, Array.isEmpty_iff_size_eq_zero] at h1 h2 hn
    simp only [sourceRejectionsAt, Array.isEmpty_iff_size_eq_zero, Array.size_append, h1, h2, hn]
  unfold lowerAt lowerKAt
  rw [sourceCheckAt_of he h3 h4]
  refine unit_ok h3 (fun g hg hk => bounds_volScope h2 hg hk) herase fun g hg _ => ?_
  -- The slice refuses a `const` common definition (`slice_noConstCommon`),
  -- so `constCommonCheck` passes.
  have hnc : (g.isCommonDef && C.constObj g.type) = false := by
    by_cases hd : g.status = .declaration
    · unfold GlobalVar.isCommonDef
      rw [hd, show (DefStatus.declaration == DefStatus.tentative) = false from rfl]
      simp only [Bool.and_false, Bool.false_and]
    · exact SliceRefs.slice_noConstCommon h1 hg hd
  simp [Lower.constCommonCheck, hnc]

/-- The success half of `Lower.total`. -/
theorem lower_succeeds {p : Program} {fl vo : Bool} (h1 : Slice.InSliceAt fl p) (h2 : Frontend.Bounds p)
    (hn : Frontend.Names p) (h3 : Typed.checkAt fl p false vo = true) (h4 : Proof.Progress.Scoped p) :
    ∃ q, lowerAt fl p vo = .ok q :=
  (total h1 h2 hn h3 h4).imp fun _ h => h.1

end VerifiedCC.Proof.Lower
