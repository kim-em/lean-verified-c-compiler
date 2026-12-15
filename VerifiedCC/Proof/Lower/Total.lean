/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Stmt
import VerifiedCC.Proof.Lower.Syms
import VerifiedCCSpec.Frontend.Bounds1
import VerifiedCC.Frontend.Typed1Facts
import VerifiedCC.Proof.CStep.Size

/-!
# The lowering succeeds on the source domain

`lower_succeeds`: the success half of `Lower.total`
(`docs/design/COMPILER-ARCH.md`, *Lowering*, *Totality*): `lower`
succeeds on every unit in the first slice (`Slice1.InSlice1`), within the
bounds of `Bounds1`, with the symbol names of `Names1` and the typing
facts of `Typed1`.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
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

theorem sigOf?_void {T : Target} {f : FunType} {sig : Sig} (h : sigOf? T f = some sig)
    (hv : Slice1.isVoidTy f.ret = true) : sig.ret = none := by
  have key : ∀ r : QualType, Slice1.isVoidTy r = true → r.ty = .void := by
    intro r; cases r with | mk t q w => cases t <;> simp [Slice1.isVoidTy, QualType.ty]
  have hty := key _ hv
  unfold sigOf? at h
  rw [hty] at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty) with
  | none => rw [hm] at h; cases h
  | some ps => rw [hm] at h; cases h; rfl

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

/-- The lowered parameter types, from the slice types. -/
theorem params_mapM : ∀ (l₁ l₂ : List QualType), (∀ q ∈ l₁, (Slice1.QualType.slice? q).isSome = true) →
    l₁.map Slice1.QualType.slice? = l₂.map Slice1.QualType.slice? →
    l₂.mapM (fun q => styOf? Target.x86_64_linux q.ty) =
      some (l₁.map fun q => (styOf? Target.x86_64_linux q.ty).getD .cint)
  | [], [], _, _ => rfl
  | q :: l₁, q' :: l₂, h, he => by
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (h q (by simp))
    have hτ' : Slice1.QualType.slice? q' = some τ := he.1 ▸ hτ
    rw [List.mapM_cons, styOf?_slice hτ', params_mapM l₁ l₂ (fun x hx => h x (by simp [hx])) he.2]
    simp [styOf?_slice hτ]
  | [], _ :: _, _, he => by simp at he
  | _ :: _, [], _, he => by simp at he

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

/-- A slice type is no pointer to a function. -/
theorem retFnPtr_slice {q : QualType} {τ : Slice1.Ty} (h : Slice1.QualType.slice? q = some τ) :
    retFnPtr q = false := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  unfold retFnPtr
  split
  · rename_i heq
    simp only [QualType.ty] at heq; subst heq
    simp [Slice1.CType.slice?, Slice1.QualType.slice?] at ht
  · rfl

/-- The result type of a function type of the slice is no pointer to a
function. -/
theorem retFnPtr_ok {f : FunType} (h : Typed1.funTypeOk f = true) : retFnPtr f.ret = false := by
  simp only [Typed1.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
    exact retFnPtr_slice hτ
  · cases hr : f.ret with
    | mk t q w => rw [hr] at h; cases t <;> simp_all [Slice1.isVoidTy, retFnPtr, QualType.ty]

theorem func_ok {P : Program} {f : FunctionDecl} {b : FunctionBody}
    (h : Typed1.func Target.x86_64_linux P f b = true) :
    ∃ fn, Lower.func Target.x86_64_linux P f b = .ok fn ∧ fn.check = true ∧ fn.name = refOf f.symbol f.linkage := by
  simp only [Typed1.func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnames, hsz⟩, hps⟩, hpty⟩, hft⟩, hbnd⟩, hst⟩, -⟩, hj⟩, hlabs⟩ := h
  simp only [Typed1.labelsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlabs
  have hnd : ((labs b.body).filterMap id).Nodup := by rw [← labelNames_eq]; exact hlabs.1
  unfold Lower.func
  dsimp only
  obtain ⟨slots, hslots, hsm⟩ := ex_mapM_map (g := fun d : SlotDecl => (d.id, d.align))
    (k := fun x : LocalVar × Nat => (x.2, C.localAlign Target.x86_64_linux P.composites x.1)) (f := fun (x : LocalVar × Nat) => do
      let size ← liftOpt (toString "the object '" ++ toString x.fst.name ++ toString "' has a type of no size")
          (VerifiedCC.C.objSize Target.x86_64_linux P.composites x.fst.type.ty)
      pure ({ id := x.snd, size := size, align := C.localAlign Target.x86_64_linux P.composites x.fst, writable := !C.constObj x.fst.type } : SlotDecl))
    (l := (List.map (fun x => x.var) b.params.toList ++ b.locals.toList).zipIdx) fun x hx => by
      obtain ⟨sz, hsz'⟩ := Option.isSome_iff_exists.mp (hsz x.1 (fst_mem_of_mem_zipIdx hx)).1.1
      exact ⟨_, by rw [hsz']; rfl, rfl⟩
  rw [hslots]
  obtain ⟨params, hparams, hpm⟩ := ex_mapM_map (g := id)
    (k := fun x : Param × Nat => (x.2, (styOf? Target.x86_64_linux x.1.var.type.ty).getD .cint))
    (f := fun (x : Param × Nat) => do
      let t ← liftOpt (toString "the parameter '" ++ toString x.fst.var.name ++
            toString "' has a type outside the lowering's") (styOf? Target.x86_64_linux x.fst.var.type.ty)
      pure (x.snd, t))
    (l := b.params.toList.zipIdx) fun x hx => by
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (hps x.1 (fst_mem_of_mem_zipIdx hx))
      exact ⟨_, by rw [styOf?_slice hτ]; rfl, by simp [styOf?_slice hτ]⟩
  rw [hparams]
  obtain ⟨sig, hsig, hret⟩ := sigOf?_ok hft
  rw [retFnPtr_ok hft]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsig]
  have hc : SCompat
      { E := { T := Target.x86_64_linux, P := P, slotOf := fun x => List.findIdx? (fun y => y.name == x) (List.map (fun x => x.var) b.params.toList ++ b.locals.toList), lab := fun x => (labs b.body).idxOf? (some x) }, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList }
      { T := Target.x86_64_linux, P := P, vars := List.map (fun x => x.var) b.params.toList ++ b.locals.toList } := by
    refine ⟨⟨rfl, rfl, fun x hx => ?_⟩, rfl, rfl⟩
    simp only [Typed1.Ctx.varTy, Option.isSome_map] at hx
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact List.find?_isSome.mp hx
  have hr : RetOk f.type.ret sig.ret := ⟨hret, sigOf?_void hsig⟩
  obtain ⟨body, s', hrun, -, hbody⟩ :=
    stmt_succ hr _ b.body false false hc ⟨(fun h => by cases h), (fun h => by cases h)⟩ hst hj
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
    have hc' := c_seek_label b.body (hlabs.2 x hx)
    obtain ⟨hlow, -⟩ := stmt_inv _ _ _ _ _ hrun
    have hs := lowS_seek (swJ_label (L := labs b.body) rfl hxl) hlow rfl
    revert hs hc'
    cases C.seek (.label x) b.body <;> cases Lc.seek (.label l) body <;> simp [SeekR]
  simp only [Lc.Func.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    binders_setPaths, labels_setPaths, check_setPaths]
  have hlab := hbody.2.2.1
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hbody.1 0 (by refine ⟨?_, ?_⟩ <;> intro n h <;> cases h)⟩,
    by rw [hlab]; exact List.nodup_range'⟩, by simp [hlab, List.mem_range'_1]⟩,
    by simp [hlab, List.mem_range'_1]⟩, setPaths_gotosOk hbnd' hg⟩
  · rw [hids]; exact List.nodup_range'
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
    rw [h2]
    have hp := sigOf?_params hsig
    rw [params_mapM (b.params.toList.map (·.var.type)) f.type.params (by simpa using hps)
      (by rw [List.map_map]; exact hpty)] at hp
    have := Option.some.inj hp
    rw [← this]
    rw [List.map_map]
    exact map_zipIdx_fst (fun p : Param => (styOf? Target.x86_64_linux p.var.type.ty).getD .cint) _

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

/-- **`Lower.total` on units**: lowering a `Typed1` unit succeeds, with
a well-formed result. -/
theorem unit_ok {p : Program} (h : Frontend.Typed1 p) :
    ∃ q, Lower.unit Target.x86_64_linux p = .ok q ∧ Lc.Ok q := by
  have hnd := h.defsNodup
  have hg := h.globalSize
  have hf := h.funcs
  unfold Lower.unit
  dsimp only
  obtain ⟨gs, hgs⟩ := ex_mapM (f := Lower.global Target.x86_64_linux p.composites)
    (l := p.globals.toList.filter fun g => g.status != .declaration || (C.usedSyms p).contains g.symbol) fun g hg' => by
    obtain ⟨sz, hsz, -⟩ := option_any (hg g (List.mem_filter.1 hg').1 (List.mem_filter.1 hg').2)
    exact ⟨_, by unfold Lower.global; rw [hsz]; rfl⟩
  refine ex_bind_prop (Q := fun _ => True) ⟨gs, hgs, trivial⟩ fun _ _ => ?_
  refine ex_bind_prop (ex_filterMapM_map (l := p.functions.toList) (g := fun fn : Lc.Func => fn.name.name)
    (k := fun f => if f.body.isSome then some f.symbol else none) (R := fun fn => fn.check = true)
    fun f hf' => ?_) fun fs ⟨hok, hnames⟩ => ⟨_, rfl, ?_⟩
  · have := hf f hf'
    split at this
    · rename_i b hb
      obtain ⟨fn, hfn, hck, hnm⟩ := func_ok this
      exact ⟨some fn, by simp only [hb, hfn]; rfl, by simpa using hck, by simp [hb, hnm, refOf]⟩
    · rename_i hb
      exact ⟨none, by simp only [hb]; rfl, by simp, by simp [hb]⟩
  simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, hok⟩
  have : (fs.map (·.name.name)).Nodup := hnames ▸ hnd
  exact nodup_of_map' (fun r : SymRef => r.name) (by rw [List.map_map]; exact this)

/-- **`Lower.total`**: on every unit in the first slice, within
`Bounds1` and `Names1`, with the typing facts of `Typed1` and `Scoped1`, `lower` succeeds with a
well-formed `Lc` unit. -/
theorem total {p : Program} (h1 : Slice1.InSlice1 p) (h2 : Frontend.Bounds1 p) (hn : Frontend.Names1 p)
    (h3 : Frontend.Typed1 p) (h4 : Proof.Progress.Scoped1 p) : ∃ q, lower p = .ok q ∧ Lc.Ok q := by
  have he : (sourceRejections p).isEmpty = true := by
    simp only [Slice1.InSlice1, Frontend.Bounds1, Frontend.Names1, Array.isEmpty_iff_size_eq_zero] at h1 h2 hn
    simp only [sourceRejections, Array.isEmpty_iff_size_eq_zero, Array.size_append, h1, h2, hn]
  unfold lower
  rw [sourceCheck_of he h3 h4]
  exact unit_ok h3

/-- The success half of `Lower.total`. -/
theorem lower_succeeds {p : Program} (h1 : Slice1.InSlice1 p) (h2 : Frontend.Bounds1 p) (hn : Frontend.Names1 p)
    (h3 : Frontend.Typed1 p) (h4 : Proof.Progress.Scoped1 p) : ∃ q, lower p = .ok q :=
  (total h1 h2 hn h3 h4).imp fun _ h => h.1

end VerifiedCC.Proof.Lower
