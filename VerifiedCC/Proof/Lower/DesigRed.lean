/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigRoot
import VerifiedCC.Proof.CStep.SimPlug

/-!
# D2 along the redex steps

Every redex step keeps `DesigOK`, and an operand at a root's block stays
there (`desig_red`); so does every step in a context (`desig_plug`) and
every evaluation (`desig_rstar`). No typing is used (c-2a-ii settled
item 20).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

theorem DesigOK.kid {L : C.Linked} {a : C.Act} {n ty kids} (hd : DesigOK L a (.op n ty kids)) {es}
    (hk : kidsOf n = some es) {i : Nat} {e k} (he : es[i]? = some e) (hk' : kids[i]? = some k) : KidOK L a e k :=
  hd.1 es (.inl hk) i e k he hk'

theorem kids_eq {n : ExprNode} {es es' : List Ast.Expr} (h : kidsOf n = some es ∨ vmKids n = some es)
    (h' : kidsOf n = some es' ∨ vmKids n = some es') : es = es' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · rw [h] at h'; exact Option.some.inj h'
  · cases n <;> simp_all [kidsOf, vmKids]
  · cases n <;> simp_all [kidsOf, vmKids]
  · rw [h] at h'; exact Option.some.inj h'

/-- A node whose operands are all unevaluated keeps `DesigOK`. -/
theorem desig_srcs {L : C.Linked} {a : C.Act} {n : ExprNode} {ty es} (hk : kidsOf n = some es ∨ vmKids n = some es) :
    DesigOK L a (.op n ty (es.map .src)) := by
  refine ⟨fun es' hes i e k he hk' => ?_, ?_⟩
  · obtain rfl := kids_eq hes hk
    rw [List.getElem?_map, he] at hk'; cases hk'
    exact fun lv b h => h
  · clear hk; induction es with
    | nil => trivial
    | cons e es ih => exact ⟨trivial, ih⟩

theorem not_rootAt_loc {L : C.Linked} {a : C.Act} {b p fp} : ¬ RootAt L a false b (.loc p fp) := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp [RootAt]

theorem not_rootAt_ptr {L : C.Linked} {a : C.Act} {b p fp} : ¬ RootAt L a true b (.val (.ptr p) fp) := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp [RootAt]

macro "desig_close" : tactic => `(tactic| first
  | (exact absurd this not_rootAt_loc)
  | (exact absurd this not_rootAt_ptr)
  | (simp_all [RootAt]; done))

theorem rootAt_val_fp {L : C.Linked} {a : C.Act} {lv b v fp fp'} (h : RootAt L a lv b (.val v fp)) :
    RootAt L a lv b (.val v fp') := by
  rcases v with _ | _ | ⟨⟨b', o⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [RootAt]

theorem isPtrTy_ty {t : QualType} (h : isPtrTy t = true) : ∃ q, t.ty = .pointer q := by
  rcases t with ⟨t, _, _⟩
  cases t
  case pointer q => exact ⟨q, rfl⟩
  all_goals simp [isPtrTy] at h

theorem ptrAdd_blk {m : C.Mem} {b o k q} (h : m.PtrAdd (.blk b o .whole) k q) : ∃ o', q = .blk b o' .whole := by
  cases h; exact ⟨_, rfl⟩

theorem rootAt_blk {L : C.Linked} {a : C.Act} {lv b p fp} (h : RootAt L a lv b (.loc p fp)) :
    lv = true ∧ ∃ b' o, b = some b' ∧ p = .blk b' o .whole := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp_all [RootAt]

theorem rootAt_ptr {L : C.Linked} {a : C.Act} {lv b p fp} (h : RootAt L a lv b (.val (.ptr p) fp)) :
    lv = false ∧ ∃ b' o, b = some b' ∧ p = .blk b' o .whole := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp_all [RootAt]

/-- Settled item 27: an evaluated location operand of a source with an
lvalue root is in that root's block, which exists. -/
theorem KidOK.loc_blk {L : C.Linked} {a : C.Act} {e r b o fp} (h : KidOK L a e (.loc (.blk b o .whole) fp))
    (hr : rootL e = some r) : varBlock L a r = some b :=
  (h true _ ⟨r, by simpa using hr, rfl⟩).2

/-- Settled item 27: an evaluated pointer operand of a source with a
pointer root is in that root's block, which exists. -/
theorem KidOK.ptr_blk {L : C.Linked} {a : C.Act} {e r b o fp} (h : KidOK L a e (.val (.ptr (.blk b o .whole)) fp))
    (hr : rootP e = some r) : varBlock L a r = some b :=
  (h false _ ⟨r, by simpa using hr, rfl⟩).2

theorem desigOKs_iff {L : C.Linked} {a : C.Act} {ks : List C.RExpr} :
    DesigOK.DesigOKs L a ks ↔ ∀ k ∈ ks, DesigOK L a k := by
  induction ks with
  | nil => simp [DesigOK.DesigOKs]
  | cons k ks ih => simp [DesigOK.DesigOKs, ih]

/-- A node whose operands at the source positions are at least as rooted
as before, and all of whose operands keep `DesigOK`, keeps `DesigOK`. -/
theorem DesigOK.mono {L : C.Linked} {a : C.Act} {n ty ks ks'} (hd : DesigOK L a (.op n ty ks))
    (hk : ∀ es, (kidsOf n = some es ∨ vmKids n = some es) → ∀ i < es.length, ∀ k', ks'[i]? = some k' →
      ∃ k, ks[i]? = some k ∧ ∀ lv b, RootAt L a lv b k → RootAt L a lv b k')
    (ho : ∀ k ∈ ks', DesigOK L a k) : DesigOK L a (.op n ty ks') := by
  refine ⟨fun es hes i e k' he hk' => ?_, desigOKs_iff.2 ho⟩
  obtain ⟨k, hk0, hr⟩ := hk es hes i (List.getElem?_eq_some_iff.1 he).1 k' hk'
  exact fun lv b h => hr lv b (hd.1 es hes i e k he hk0 lv b h)

theorem DesigOK.mem {L : C.Linked} {a : C.Act} {n ty ks} (hd : DesigOK L a (.op n ty ks)) {k} (hk : k ∈ ks) :
    DesigOK L a k := desigOKs_iff.1 hd.2 k hk

/-- Operands appended past the source positions. -/
theorem DesigOK.append {L : C.Linked} {a : C.Act} {n ty ks extra} (hd : DesigOK L a (.op n ty ks))
    (hl : ∀ es, (kidsOf n = some es ∨ vmKids n = some es) → es.length ≤ ks.length)
    (he : ∀ k ∈ extra, DesigOK L a k) : DesigOK L a (.op n ty (ks ++ extra)) := by
  refine hd.mono (fun es hes i hi k' hk' => ⟨k', ?_, fun _ _ h => h⟩) (fun k hk => ?_)
  · rw [List.getElem?_append_left (by have := hl es hes; omega)] at hk'; exact hk'
  · rcases List.mem_append.1 hk with hk | hk
    · exact hd.mem hk
    · exact he k hk

theorem DesigOK.prefix {L : C.Linked} {a : C.Act} {n ty ks extra} (hd : DesigOK L a (.op n ty (ks ++ extra))) :
    DesigOK L a (.op n ty ks) :=
  hd.mono (fun _ _ _ _ k' hk' => ⟨k', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk').1]; exact hk',
    fun _ _ h => h⟩) (fun _ hk => hd.mem (List.mem_append_left _ hk))

theorem desigOK_lit {L : C.Linked} {a : C.Act} {x steps ty kids} (h : ∀ k ∈ kids, DesigOK L a k) :
    DesigOK L a (.op (.compoundLit x steps) ty kids) :=
  ⟨fun es hes => by simp [kidsOf, vmKids] at hes, desigOKs_iff.2 h⟩

theorem desigOK_slots {L : C.Linked} {a : C.Act} {x ty hs} (h : LitSlots x ty hs) : ∀ k ∈ hs, DesigOK L a k := by
  intro k hk
  rcases h k hk with rfl | ⟨v, rfl⟩
  · exact desigOK_lit (by simp)
  · trivial

theorem mem_litHold {v : Val} {e : Ast.Expr} {sts : List InitStep} {hs : List C.RExpr} {k}
    (h : k ∈ litHold v e sts hs) : k ∈ hs ∨ k = .val v [] := by
  induction sts generalizing hs with
  | nil => exact .inl (by simpa [litHold] using h)
  | cons st sts ih =>
    rcases hs with _ | ⟨h₀, hs⟩
    · simp [litHold] at h
    · rcases st with ⟨_, e'⟩ | _ | _ <;> simp only [litHold, List.mem_cons] at h
      all_goals first
        | (rcases h with rfl | h
           · split <;> simp_all
           · rcases ih h with h | h <;> simp_all)
        | (rcases h with rfl | h
           · simp
           · rcases ih h with h | h <;> simp_all)

theorem not_rootAt_lit {L : C.Linked} {a : C.Act} {lv b x steps ty kids} :
    ¬ RootAt L a lv b (.op (.compoundLit x steps) ty kids) := by
  rintro ⟨c, l, r, hr, -⟩; cases lv <;> simp [rootL, rootP] at hr

theorem enumFlt_not_ptr {es s d p} (h : enumFltConvTys es s d = some p) (q : QualType) (hq : q.ty = d) :
    isPtrTy q = false := by
  cases hp : isPtrTy q
  · rfl
  · obtain ⟨t, ht⟩ := isPtrTy_ty hp
    rw [ht] at hq; subst hq
    cases s <;> simp [enumFltConvTys] at h

theorem desigOK_val {L : C.Linked} {a : C.Act} {v fp} : DesigOK L a (.val v fp) := trivial
theorem desigOK_src {L : C.Linked} {a : C.Act} {e} : DesigOK L a (.src e) := trivial
theorem desigOK_loc {L : C.Linked} {a : C.Act} {p fp} : DesigOK L a (.loc p fp) := trivial

theorem compoundLhs_kids {n : ExprNode} {l} (h : compoundLhs n = some l) :
    ∀ es, (kidsOf n = some es ∨ vmKids n = some es) → es.length ≤ 2 := by
  intro es hes; cases n <;> simp_all [compoundLhs, kidsOf, vmKids] <;> (rcases hes with rfl <;> simp)

theorem vmStride_kids {n : ExprNode} {sz} (h : vmStride n = some sz) :
    ∀ es, (kidsOf n = some es ∨ vmKids n = some es) → es.length ≤ 2 := by
  intro es hes; cases n <;> simp_all [vmStride, kidsOf, vmKids] <;> (rcases hes with rfl <;> simp)

set_option maxHeartbeats 4000000 in
theorem desig_red {L : C.Linked} {a : C.Act} {r r' : C.RExpr} {m m' : C.Mem} (h : Red ⟨L, a⟩ r m r' m')
    (hd : DesigOK L a r) : DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r' := by
  induction h
  case localVar | globalVar =>
    refine ⟨trivial, ?_⟩
    rintro (_|_) b' ⟨r, hr, hb⟩ <;> simp [rootL, rootP] at hr
    subst hr; simp only [varBlock] at hb; simp_all [RootAt]
  case load | funDecay | loadNullptr | loadAgg =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    have hk := hd.kid (i := 0) rfl rfl rfl
    cases lv <;> simp only [rootL, rootP, Bool.false_eq_true, ↓reduceIte] at hr
    · split at hr
      · have := hk false b ⟨r, by simpa using hr, hv⟩
        exact absurd this not_rootAt_loc
      · cases hr
    · cases hr
  case conv k e cst fe ty v fp m m' v' rp hc =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    have hk := hd.kid (i := 0) rfl rfl rfl
    cases lv
    · cases k
      case arrayDecay =>
        have := hk true b ⟨r, by simpa [rootP] using hr, hv⟩
        cases hc <;> first | (simp_all [RootAt]; done) | exact absurd this not_rootAt_ptr
      all_goals
        simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
        split at hr
        · rename_i hpt
          have hv0 := hk false b ⟨r, by simpa using hr, hv⟩
          simp only [Bool.and_eq_true] at hpt
          obtain ⟨q, hq⟩ := isPtrTy_ty hpt.1
          cases hc <;> first
            | exact hv0
            | exact absurd hpt.2 (by decide)
            | (simp_all; done)
            | (simp_all [RootAt]; done)
        · cases hr
    · cases k <;> simp [rootL] at hr
  case commaL a' b' ty k fp m _ =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
      exact ⟨⟨c, l, r, by simpa [rootP] using hr, hv⟩, r, by simpa using hr, hv⟩
    · simp [rootL] at hr
  case vlaBoundL x size rest ty n fp m b₀ lv₀ kb c₀ al m' _ _ _ _ _ _ _ =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
      exact ⟨⟨c, l, r, by simpa [rootP] using hr, hv⟩, r, by simpa using hr, hv⟩
    · simp [rootL] at hr
  case valR | vlaBoundR => exact ⟨trivial, fun lv b hb => rootAt_val_fp hb.2⟩
  case logR n ty fp v fp' m t hn _ =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨⟨c, l, r, hr, hv⟩, -⟩ := hb
    rcases hn with ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ <;> cases lv <;> simp [rootL, rootP] at hr
  case logAndL | logOrL =>
    refine ⟨by split <;> trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv <;> simp [rootL, rootP] at hr
  case unfold hk => exact ⟨desig_srcs (.inl hk), fun lv b hb => ⟨_, _, hb⟩⟩
  case vmUnfold hk => exact ⟨desig_srcs (.inr hk), fun lv b hb => ⟨_, _, hb⟩⟩
  case addrOf e ty p fp m =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      rcases e with ⟨en, ety, ec, el⟩
      cases en
      case deref q s =>
        simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨-, b', o, rfl, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa [rootL] using hr, hv⟩)
        simp [RootAt]
      all_goals
        simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨-, b', o, rfl, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa using hr, hv⟩)
        simp [RootAt]
    · simp [rootL] at hr
  case deref e sb ty p fp m =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · simp [rootP] at hr
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      simp only [rootL, ↓reduceIte] at hr
      obtain ⟨-, b', o, rfl, rfl⟩ := rootAt_ptr (hk false b ⟨r, by simpa using hr, hv⟩)
      simp [RootAt]
  case member e c i ty p fp m mb p' sz q _ _ _ _ hp' =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c', l, r, hr, hv⟩ := hb
    cases lv
    · simp [rootP] at hr
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      simp only [rootL, ↓reduceIte] at hr
      obtain ⟨-, b', o, rfl, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa using hr, hv⟩)
      obtain ⟨o', rfl⟩ := ptrAdd_blk hp'
      simp [RootAt]
  case arrayDecay e cst fe ty p fp m n al b₀ off rp _ _ =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨-, b', o, rfl, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa using hr, hv⟩)
      simp [RootAt]
    · simp [rootL] at hr
  case ptrAdd a' i sz sub ty p n f₁ f₂ m p' _ hp' =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · have hk := hd.kid (e := a') (i := 0) rfl rfl rfl
      simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨-, b', o, rfl, rfl⟩ := rootAt_ptr (hk false b ⟨r, by simpa using hr, hv⟩)
      obtain ⟨o', rfl⟩ := ptrAdd_blk hp'
      simp [RootAt]
    · simp [rootL] at hr
  case litStart =>
    refine ⟨desigOK_lit fun k hk => ?_, fun lv b hb => ?_⟩
    · rcases List.mem_cons.1 hk with rfl | hk
      · trivial
      · simp only [litSlots, List.mem_map] at hk; obtain ⟨_, -, rfl⟩ := hk; exact desigOK_lit (by simp)
    · obtain ⟨r, hr, -⟩ := hb; cases lv <;> simp [rootL, rootP] at hr
  case litStartAgg =>
    refine ⟨desigOK_lit fun k hk => ?_, fun lv b hb => ?_⟩
    · rcases List.mem_cons.1 hk with rfl | hk
      · trivial
      · simp only [litSlots, List.mem_map] at hk; obtain ⟨_, -, rfl⟩ := hk; exact desigOK_lit (by simp)
    · obtain ⟨r, hr, -⟩ := hb; cases lv <;> simp [rootL, rootP] at hr
  case litPick | litPickBF =>
    rename_i hsl _
    refine ⟨desigOK_lit fun k hk => ?_, fun lv b hb => absurd hb not_rootAt_lit⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · trivial
    · exact desigOK_slots hsl k hk
  case litEval =>
    exact ⟨desigOK_lit (fun k hk => by simp at hk; subst hk; trivial), fun lv b hb => absurd hb.1 (by rintro ⟨c, l, r, hr, -⟩; cases lv <;> simp [rootL, rootP] at hr)⟩
  case litHold =>
    rename_i hsl
    refine ⟨desigOK_lit fun k hk => ?_, fun lv b hb => absurd hb not_rootAt_lit⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · trivial
    · rcases mem_litHold hk with hk | rfl
      · exact desigOK_slots hsl k hk
      · trivial
  case litStore | litZero | litZeroAgg | litString | litStoreBF | litBFIndet | litZeroBF =>
    rename_i hsl
    refine ⟨desigOK_lit fun k hk => ?_, fun lv b hb => absurd hb not_rootAt_lit⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · trivial
    · exact desigOK_slots hsl k hk
  case bfLoad =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    have hk := hd.kid (i := 0) rfl rfl rfl
    cases lv <;> simp only [rootL, rootP, Bool.false_eq_true, ↓reduceIte] at hr
    · split at hr
      · obtain ⟨c', l', r', hr', -⟩ := hk false b ⟨r, by simpa using hr, hv⟩
        simp [rootP] at hr'
      · cases hr
    · cases hr
  case defer => rename_i ih; exact ih hd
  case compoundHeld =>
    rename_i ih
    have hd' := hd.prefix (ks := [_, _]) (extra := [_])
    exact ⟨trivial, fun lv b hb => (ih hd').2 lv b hb⟩
  case pendLift =>
    rename_i n ty kids i st k m _ hi
    refine ⟨hd.mono (fun es _ j _ k' hk' => ?_) (fun k' hk' => ?_), fun lv b hb => hb⟩
    · by_cases hij : j = i
      · subst hij
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1] at hk'
        cases hk'; exact ⟨_, hi, fun _ _ h => h⟩
      · rw [List.getElem?_set_ne (Ne.symm hij)] at hk'; exact ⟨k', hk', fun _ _ h => h⟩
    · rcases List.mem_or_eq_of_mem_set hk' with hk' | rfl
      · exact hd.mem hk'
      · have := hd.mem (List.mem_of_getElem? hi); exact this
  case compoundRead =>
    exact ⟨hd.append (ks := [_, _]) (extra := [_]) (fun es hes => compoundLhs_kids ‹_› es hes) (by simp [desigOK_val]),
      fun lv b hb => hb⟩
  case vmStride =>
    exact ⟨hd.append (ks := [_, _]) (extra := [_]) (fun es hes => vmStride_kids ‹_› es hes) (by simp [desigOK_src]),
      fun lv b hb => hb⟩
  case vmCompoundStride =>
    exact ⟨hd.append (ks := [_, _]) (extra := [_]) (fun es hes => by simp [kidsOf, vmKids] at hes; subst hes; simp) (by simp [desigOK_src]),
      fun lv b hb => hb⟩
  case vmCompoundStrideHeld =>
    exact ⟨hd.append (ks := [_, _, _]) (extra := [_]) (fun es hes => by simp [kidsOf, vmKids] at hes; subst hes; simp) (by simp [desigOK_src]),
      fun lv b hb => hb⟩
  case vmIncDecStride =>
    exact ⟨hd.append (ks := [_]) (extra := [_]) (fun es hes => by simp [kidsOf, vmKids] at hes; subst hes; simp) (by simp [desigOK_src]),
      fun lv b hb => hb⟩
  case compoundDrop => exact ⟨hd.prefix (ks := [_, _]) (extra := [_]), fun lv b hb => hb⟩
  case vmCompoundDrop =>
    refine ⟨hd.mono (fun es hes i hi k' hk' => ⟨k', ?_, fun _ _ h => h⟩) (fun k hk => hd.mem (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> simp)),
      fun lv b hb => hb⟩
    have : es.length = 2 := by simp [kidsOf, vmKids] at hes; subst hes; rfl
    match i, hk' with
    | 0, hk' => exact hk'
    | 1, hk' => exact hk'
    | _ + 2, hk' => omega
  case convEnumFlt =>
    rename_i ty _ _ _ _ _ _ _ _ _ hty _
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · rcases ‹_ ∨ _› with rfl | rfl | rfl <;> simp [rootP, enumFlt_not_ptr hty ty rfl] at hr
    · simp [rootL] at hr
  case allocaUnfold =>
    refine ⟨⟨fun es hes => ?_, ?_⟩, fun lv b hb => ⟨_, _, hb⟩⟩
    · rename_i hb; cases hb; simp [kidsOf, builtinKids, vmKids] at hes
      obtain ⟨-, rfl⟩ := hes
      intro i e k he hk; rw [List.getElem?_map, he] at hk; cases hk; exact fun lv b h => h
    · exact desigOKs_iff.2 (by simp [desigOK_src])
  all_goals first
    | (refine ⟨?_, fun lv b hb => ?_⟩ <;>
        simp_all [DesigOK, DesigOK.DesigOKs, RootAt, RootOf, rootL, rootP] <;> done)
    | (refine ⟨trivial, fun lv b hb => ?_⟩
       obtain ⟨c, l, r, hr, hv⟩ := hb
       have hk := hd.kid (i := 0) rfl rfl rfl
       cases lv <;> simp only [rootL, rootP, Bool.false_eq_true, ↓reduceIte] at hr <;> (try split at hr) <;>
         first | (cases hr; done) | (have := hk false b ⟨r, by simpa using hr, hv⟩; desig_close) | (have := hk true b ⟨r, by simpa using hr, hv⟩; desig_close))

/-- The operand `i` replaced by one at least as rooted, keeping `DesigOK`. -/
theorem DesigOK.set {L : C.Linked} {a : C.Act} {n ty kids i k k'} (hd : DesigOK L a (.op n ty kids))
    (hi : kids[i]? = some k) (hk' : DesigOK L a k') (hr : ∀ lv b, RootAt L a lv b k → RootAt L a lv b k') :
    DesigOK L a (.op n ty (kids.set i k')) := by
  refine hd.mono (fun es _ j _ k'' hk'' => ?_) (fun k'' hk'' => ?_)
  · by_cases hij : j = i
    · subst hij
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi).1] at hk''
      cases hk''; exact ⟨_, hi, hr⟩
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hk''; exact ⟨k'', hk'', fun _ _ h => h⟩
  · rcases List.mem_or_eq_of_mem_set hk'' with hk'' | rfl
    · exact hd.mem hk''
    · exact hk'

/-- `DesigOK` and the roots, kept by a step in a context (`Plug`). -/
theorem desig_plug {L : C.Linked} {a : C.Act} {e r r' e' : C.RExpr} (hp : Plug e r r' e')
    (hr : DesigOK L a r → DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r')
    (hd : DesigOK L a e) : DesigOK L a e' ∧ ∀ lv b, RootAt L a lv b e → RootAt L a lv b e' := by
  induction hp with
  | here => exact hr hd
  | kid hi _ ih =>
    have := ih hr (hd.mem (List.mem_of_getElem? hi))
    exact ⟨hd.set hi this.1 this.2, fun _ _ h => h⟩
  | seqd _ ih => exact ⟨(ih hr hd).1, fun lv b h => ⟨h.1, (ih hr hd).2 lv b h.2⟩⟩
  | pend _ ih => exact ih hr hd

/-- `desig_plug` for a returning call's or a builtin's position (`PlugRet`). -/
theorem desig_plugRet {L : C.Linked} {a : C.Act} {e r r' e' : C.RExpr} (hp : PlugRet e r r' e')
    (hr : DesigOK L a r → DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r')
    (hd : DesigOK L a e) : DesigOK L a e' ∧ ∀ lv b, RootAt L a lv b e → RootAt L a lv b e' := by
  induction hp with
  | here => exact hr hd
  | kid hi _ ih =>
    have := ih hr (hd.mem (List.mem_of_getElem? hi))
    exact ⟨hd.set hi this.1 this.2, fun _ _ h => h⟩
  | seqd _ ih => exact ⟨(ih hr hd).1, fun lv b h => ⟨h.1, (ih hr hd).2 lv b h.2⟩⟩
  | pend _ ih => exact ih hr hd

theorem desig_plugRed {L : C.Linked} {a : C.Act} {e r r' e' : C.RExpr} (hp : PlugRed e r r' e')
    (hr : DesigOK L a r → DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r')
    (hd : DesigOK L a e) : DesigOK L a e' ∧ ∀ lv b, RootAt L a lv b e → RootAt L a lv b e' := by
  unfold PlugRed at hp; split at hp
  · exact desig_plugRet hp hr hd
  · exact desig_plug hp hr hd

/-- `DesigOK`, kept by a redex step in a context (`RStepA`). -/
theorem desig_rstepA {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStepA L a x m x' m')
    (hd : DesigOK L a x) : DesigOK L a x' := by
  obtain ⟨r, r', hp, hr⟩ := h
  exact (desig_plugRed hp (desig_red hr) hd).1

/-- `DesigOK`, kept by redex steps (`RStar`). -/
theorem desig_rstar {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStar L a x m x' m')
    (hd : DesigOK L a x) : DesigOK L a x' := by
  induction h with
  | refl => exact hd
  | step hs _ ih => exact ih (desig_rstepA hs.toA hd)

/-- `DesigOK`, kept by the C steps of one step of the lowered code (`RStarB`). -/
theorem desig_rstarB {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStarB L a x m x' m')
    (hd : DesigOK L a x) : DesigOK L a x' := by
  obtain ⟨x₁, m₁, hs, ⟨rfl, rfl⟩ | ht⟩ := h
  · exact desig_rstar hs hd
  · exact desig_rstepA ht (desig_rstar hs hd)

/-- A redex in a context keeps the context's `DesigOK`. -/
theorem DesigOK.of_plug {L : C.Linked} {a : C.Act} {e r r' e' : C.RExpr} (hp : Plug e r r' e')
    (hd : DesigOK L a e) : DesigOK L a r := by
  induction hp with
  | here => exact hd
  | kid hi _ ih => exact ih (hd.mem (List.mem_of_getElem? hi))
  | seqd _ ih => exact ih hd
  | pend _ ih => exact ih hd

/-- **`DesigOK` at every redex C reaches** from an expression that has it
(the form `VolAccAt` quantifies over). -/
theorem desig_redex {L : C.Linked} {a : C.Act} {x : C.RExpr} {m : C.Mem} {K : C.RExpr → C.RExpr} {r m'}
    (hK : IsCtx K) (hs : RStar L a x m (K r) m') (hd : DesigOK L a x) : DesigOK L a r :=
  (desig_rstar hs hd).of_plug (hK r r)

end VerifiedCC.Proof.Lower
