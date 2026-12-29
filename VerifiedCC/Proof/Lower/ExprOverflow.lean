/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprIte
import VerifiedCC.Proof.Lower.ExprOwn
import VerifiedCC.Proof.Lower.CallCatchUp

/-!
# The own code of the overflow-checking builtins

`StepPartsAt.ovf`, at either flag, as `ovf_headsAt`.

* At the start (`OvfHeadAt.start`, the operands' code all run): C catches
  up on the operands (`MArgsAt.catchUp`). If they are not two integers and
  a pointer, `Red.overflow` has no rule and C goes wrong. Otherwise the
  node is at its tail with no `set` run, and steps as there.
* A `set` (`OvfHeadAt.tail`, fewer than `ovfLen o` run: eleven for an
  addition or subtraction, fifteen for a multiplication): it evaluates to
  its value (`ovf_eval`), C does not step, and the node is at its tail
  with one more run.
* The store (all `ovfLen o` run): it is C's `Red.overflow`, whose stored value
  is the lowered one (`ovfVal_store`) and whose result is the lowered
  flag (`ovfVal_flag`). Operands whose accesses conflict, or a store with
  no lowered step, make C go wrong.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-- The object of an overflow-checking builtin has an integer type other
than `_Bool`. -/
theorem ovfTarget_some {l : List Ast.Expr} {k : IntKind} {pq : QualType} (h : C.ovfTarget l = some (k, pq)) :
    pq.ty = .int k ∧ k ≠ .bool := by
  unfold C.ovfTarget at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  · cases h

/-- Evaluated operands are values. -/
theorem valsOf_eq : ∀ {ks : List C.RExpr} {ws : List C.Val} {fps : List C.Footprint},
    C.valsOf ks = some (ws, fps) → ks = List.zipWith C.RExpr.val ws fps ∧ ws.length = fps.length
  | [], ws, fps, h => by
    simp only [C.valsOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | k :: ks, ws, fps, h => by
    cases k with
    | val v fp =>
      simp only [C.valsOf] at h
      cases h' : C.valsOf ks with
      | none => rw [h'] at h; cases h
      | some p =>
        obtain ⟨ws', fps'⟩ := p
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := valsOf_eq h'
        simp [h1, h2]
    | _ => simp [C.valsOf] at h

theorem valsOf_three {ks : List C.RExpr} {w₁ w₂ w₃ : C.Val} {fps : List C.Footprint}
    (h : C.valsOf ks = some ([w₁, w₂, w₃], fps)) : ∃ g₁ g₂ g₃, ks = [.val w₁ g₁, .val w₂ g₂, .val w₃ g₃] := by
  obtain ⟨h1, h2⟩ := valsOf_eq h
  match fps, h2 with
  | [g₁, g₂, g₃], _ => exact ⟨g₁, g₂, g₃, by simpa using h1⟩

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {bf : Bool}

/-- The typing of an overflow-checking builtin, at either flag: no
floating node. -/
theorem ovf_node {am mem : Bool} {vo : Bool} {fl : Bool} {o : OverflowOp} {args : Array Ast.Expr} {nm : String} {fe : Bool} {ty : QualType}
    {ks : List C.RExpr} (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin (.overflow o) args nm fe) ty ks) bf) :
    Typed.node' Y ty (.builtin (.overflow o) args nm fe) fl false vo am bf = true := by
  obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op ht
  exact node'_builtin hs

/-- **The tail of an overflow-checking builtin**: a `set`, or the store. -/
theorem ovf_tail {am : Bool} {fl vo : Bool} {nm : String} {fe : Bool} {o : OverflowOp} {args : Array Ast.Expr} {ty : QualType} {x y : Int} {q : C.Ptr}
    {f₁ f₂ f₃ : C.Footprint} {n n₀ : Nat} {wa : Bits} {sa : Bool} {wb : Bits} {sb : Bool}
    {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} {ep : Expr .ptr} {k : IntKind} {pq : QualType}
    {wk : Bits} {sk : Bool} {al : Nat} {es : List AExpr} {i : Nat} {s : St} {rest : List St}
    (henv : NodeEnv X G L a (.op (.builtin (.overflow o) args nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃]) m)
    (hE : X.P.enums = Y.P.enums)
    (hnis : C.NodeInSlice L.target (L.enums a.unit) (.builtin (.overflow o) args nm fe) ty)
    (hty : Typed.node' Y ty (.builtin (.overflow o) args nm fe) fl false vo am bf = true)
    (hk : C.ovfTarget args.toList = some (k, pq)) (hs : styOf? X.P.enums X.T pq.ty fl = some (.int wk sk))
    (hal : C.alignOf X.T X.P.enums pq.ty = some al) (hot : OvfTail G ρ o x y q n n₀ ea eb ep wk sk es i)
    (hc : s :: rest = Overflow.setsFrom (n₀ + i) (es.drop i) ++
      [.instr (.store ep (.temp (⟨n₀ + Overflow.rkOff o⟩ : Temp (.int wk sk))) al)]) :
    (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.builtin (.overflow o) args nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃])
        m m' n (flatS s' ++ rest) (some ⟨.int .b8 false, .temp ⟨n₀ + es.length - 1⟩⟩) (n₀ + es.length)) ∧
    (CodeStuck G ρ m s →
      Wrongs L a (.op (.builtin (.overflow o) args nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃]) m) := by
  have hl : es.length = ovfLen o := ovfSets_length hot.sets
  rcases Nat.lt_or_ge i (ovfLen o) with hi | hi
  · -- A `set`: C does not step.
    obtain ⟨e, hd, he⟩ := ovf_eval hot.sets hot.va hot.vb hi hot.done
    rw [hd] at hc
    simp only [Overflow.setsFrom, List.cons_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun ρ' m' s' h => ?_, fun h => absurd ⟨_, _, .set he⟩ (h.2.of_not_va rfl)⟩
    cases h with
    | instr hi' =>
      cases hi' with
      | set he' =>
        rw [he] at he'; cases he'
        have hag : AgreeBelow n₀ ρ (ρ.set ⟨ovfTy o wk sk i, ⟨n₀ + i⟩⟩ (.int (ovfVal o x y wk sk i))) := by
          exact agree_set (by omega) _
        have hot' : OvfTail G
            (ρ.set ⟨ovfTy o wk sk i, ⟨n₀ + i⟩⟩ (.int (ovfVal o x y wk sk i))) o x y q n n₀ ea eb ep wk sk es (i + 1) :=
          { sets := hot.sets, le := hot.le, i_le := by omega, ra := hot.ra, rb := hot.rb, rp := hot.rp
            va := by rw [← eval_agree hag _ hot.ra]; exact hot.va
            vb := by rw [← eval_agree hag _ hot.rb]; exact hot.vb
            vp := by rw [← eval_agree hag _ hot.rp]; exact hot.vp
            fx := hot.fx, fy := hot.fy
            done := fun j hj => by
              by_cases hji : j = i
              · subst hji; simp [Cfg.Temps.set]
              · simp only [Cfg.Temps.set]
                rw [if_neg]
                · exact hot.done j (by omega)
                · intro h
                  have := congrArg (fun z : ATemp => z.2.idx) h
                  simp only at this
                  omega }
        have hm := MRAt.ovfTail (X := X) (m := m) (ty := ty) (nm := nm) (fe := fe) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) hk hs hal hot'
        rw [show n₀ + (i + 1) = n₀ + i + 1 by omega] at hm
        exact .inr ⟨_, RStar.toB .refl, by simpa [flatS] using hm⟩
  · -- The store: C's `Red.overflow`.
    have hi11 : i = ovfLen o := Nat.le_antisymm hot.i_le hi
    subst hi11
    have hdrop : es.drop (ovfLen o) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop] at hc
    simp only [Overflow.setsFrom, List.nil_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hA := henv.atom
    have hT : X.T = L.target := hA.T.trans henv.T.symm
    obtain ⟨k', pq', hk', hvol, hacc⟩ := hnis
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    obtain ⟨hpk, hkb⟩ := ovfTarget_some hk
    -- The typing: `*p` has a slice type.
    obtain ⟨al₀⟩ := args
    obtain ⟨τ, hτ⟩ : ∃ τ, Slice.QualType.slice? Y.P.enums pq = some τ := by
      match al₀, hk, hty with
      | [_, _, _], hk, hty =>
        simp only [Typed.node', Bool.and_eq_true, Typed.ovfTargetOk, hk, beq_iff_eq] at hty
        exact ⟨_, hty.1.2⟩
    rw [hE, styOf?_slice_fl fl hτ, ← hE, hT, ← henv.enums] at hs
    rw [hT, ← henv.enums] at hal
    obtain ⟨c, hacc', hcr⟩ := access_chunkR henv.T hs hal hacc
    have hsk : styOf? (L.enums a.unit) L.target (.int k) = some (.int wk sk) := by rw [← hpk]; exact hs
    have hv : ovfVal o x y wk sk (Overflow.rkOff o) = C.convInt L.target k (C.ovfOp o x y) := by
      rw [← convTo_convInt hsk hkb]; exact ovfVal_store o x y wk sk hot.fx hot.fy
    have h7 : (Expr.temp (⟨n₀ + Overflow.rkOff o⟩ : Temp (.int wk sk))).eval G ρ =
        some (.int (C.convInt L.target k (C.ovfOp o x y))) := by
      rw [← hv]
      exact congrArg some (hot.done.get (Overflow.rkOff o) (by unfold ovfLen; omega) _ (by simp [ovfTy]))
    have h10 : ρ ⟨.int .b8 false, ⟨n₀ + (Overflow.rkOff o + 3)⟩⟩ = .int (ovfVal o x y wk sk (Overflow.rkOff o + 3)) :=
      hot.done.get _ (by unfold ovfLen; omega) _ (by simp [ovfTy])
    rw [ovfVal_flag o x y wk sk hot.fx hot.fy] at h10
    have hin : C.RedInSlice L.target (L.enums a.unit)
        (.op (.builtin (.overflow o) ⟨al₀⟩ nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃]) :=
      ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> rfl,
        ⟨_, _, hk, hvol, hacc⟩⟩
    refine ⟨fun ρ' m' s' h => ?_, fun h => ?_⟩
    · cases h with
      | instr h' =>
        cases h' with
        | store hp he hst =>
          rw [hot.vp] at hp; cases hp
          rw [h7] at he; cases he
          simp only [flatS, List.nil_append]
          by_cases hnc : C.NoConflict [f₁, f₂, f₃]
          · have := hot.le
            have : 0 < ovfLen o := by unfold ovfLen; omega
            refine AdvAt.of_cum (CUm.red (.overflow hk hvol hacc' hnc (hcr.store_iff.2 hst)) ⟨?_, ?_⟩)
              (rb_temp (by omega)) (by omega)
            · show some (ρ ⟨.int .b8 false, ⟨n₀ + es.length - 1⟩⟩) = _
              rw [hl, show n₀ + ovfLen o - 1 = n₀ + (Overflow.rkOff o + 3) by unfold ovfLen; omega, h10]
              simp only [inRange_iff_intFits hsk hkb]
            · exact TyOK.int (by split <;> simp [Sty.IntFits, Bits.n])
          · refine .inl (Wrongs.of_nored hin ?_)
            rintro ⟨r', m'', hr⟩
            cases hr with
            | overflow _ _ _ hnc' _ => exact hnc hnc'
            | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
            | _ => simp_all
    · by_cases hu : C.RedUB ⟨L, a⟩
          (.op (.builtin (.overflow o) ⟨al₀⟩ nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr q) f₃]) m
      · exact Wrongs.of_ub hu
      refine Wrongs.of_nored hin ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | overflow hk₂ _ hacc'' _ hst' =>
        have hk₃ := hk.symm.trans hk₂
        simp only [Option.some.injEq, Prod.mk.injEq] at hk₃
        obtain ⟨rfl, rfl⟩ := hk₃
        have hacc₂ := hacc'.symm.trans hacc''
        simp only [Option.some.injEq, Prod.mk.injEq] at hacc₂
        obtain ⟨rfl, rfl⟩ := hacc₂
        exact h.2.of_not_va rfl ⟨_, _, .store hot.vp h7 (hcr.store_iff.1 hst')
          (hcr.size ▸ henv.volAcc.here (.scalar (e := al₀[2]?.bind C.addrObj) (by simp [C.accessed, hk]) hvol (by simp [C.EntryRead]) hacc'
            (resolve_of_store hst') hin) hu)⟩
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => simp_all

/-- **The start of an overflow-checking builtin**: C catches up on the
operands, then the tail with no `set` run. -/
theorem ovf_start {am mem : Bool} {fl : Bool} {vo : Bool} {nm : String} {fe : Bool} {o : OverflowOp} {a₁ a₂ a₃ : Ast.Expr} {ty : QualType} {ks : List C.RExpr} {n n₁ : Nat}
    {wa : Bits} {sa : Bool} {wb : Bits} {sb : Bool} {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)}
    {ep : Expr .ptr} {k : IntKind} {pq : QualType} {wk : Bits} {sk : Bool} {al : Nat} {es : List AExpr}
    {s : St} {rest : List St}
    (henv : NodeEnv X G L a (.op (.builtin (.overflow o) ⟨[a₁, a₂, a₃]⟩ nm fe) ty ks) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a bf (.op (.builtin (.overflow o) ⟨[a₁, a₂, a₃]⟩ nm fe) ty ks))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin (.overflow o) ⟨[a₁, a₂, a₃]⟩ nm fe) ty ks) bf)
    (hk : C.ovfTarget [a₁, a₂, a₃] = some (k, pq))
    (hargs : MArgsAt X G ρ m fl ks n [] [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁)
    (hs : styOf? X.P.enums X.T pq.ty fl = some (.int wk sk)) (hal : C.alignOf X.T X.P.enums pq.ty = some al)
    (hes : Overflow.sets o ea eb wk sk n₁ = some es)
    (hc : s :: rest = Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al) :
    (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.builtin (.overflow o) ⟨[a₁, a₂, a₃]⟩ nm fe) ty ks) m m' n (flatS s' ++ rest)
        (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)) ∧
    (CodeStuck G ρ m s → Wrongs L a (.op (.builtin (.overflow o) ⟨[a₁, a₂, a₃]⟩ nm fe) ty ks) m) := by
  have hA := henv.atom
  obtain ⟨hn₁, -, hrv⟩ := MArgsAt.bounds hargs
  rcases MArgsAt.catchUp hA hE hargs rfl (fun k hk => gr_kid hg hk) (fun k hk => tr_kid ht hk)
    (.builtin (.overflow o) ⟨[a₁, a₂, a₃]⟩ _ _) ty [] with hw | ⟨ks', ws, fps, hst, hvo, hpw, -⟩
  · simp only [List.nil_append] at hw
    exact ⟨fun _ _ _ _ => .inl hw, fun _ => hw⟩
  · simp only [List.nil_append] at hst
    obtain ⟨w₁, w₂, w₃, rfl, h₁, h₂, h₃⟩ : ∃ w₁ w₂ w₃, ws = [w₁, w₂, w₃] ∧ ValR G ρ w₁ (some ⟨_, ea⟩) ∧
        ValR G ρ w₂ (some ⟨_, eb⟩) ∧ ValR G ρ w₃ (some ⟨_, ep⟩) := by
      cases hpw with
      | cons h₁ hp => cases hp with
        | cons h₂ hp => cases hp with
          | cons h₃ hp => cases hp; exact ⟨_, _, _, rfl, h₁, h₂, h₃⟩
    obtain ⟨g₁, g₂, g₃, rfl⟩ := valsOf_three hvo
    have hnis := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    by_cases hint : ∃ x y q, w₁ = .int x ∧ w₂ = .int y ∧ w₃ = .ptr q
    · obtain ⟨x, y, q, rfl, rfl, rfl⟩ := hint
      have hot : OvfTail G ρ o x y q n n₁ ea eb ep wk sk es 0 :=
        { sets := hes, le := hn₁, i_le := by omega
          ra := hrv ⟨_, ea⟩ (by simp), rb := hrv ⟨_, eb⟩ (by simp), rp := hrv ⟨_, ep⟩ (by simp)
          va := h₁.1, vb := h₂.1, vp := h₃.1
          fx := in64_of_fits h₁.2.fits, fy := in64_of_fits h₂.2.fits
          done := fun j hj => absurd hj (Nat.not_lt_zero _) }
      obtain ⟨hS, hW⟩ := ovf_tail (henv.star hst) hE hnis (ovf_node ht) hk hs hal hot
        (by rw [Nat.add_zero, List.drop_zero]; exact hc)
      exact ⟨fun ρ' m' s' h => (hS ρ' m' s' h).pre hst, fun h => (hW h).pre hst⟩
    · have hw : Wrongs L a (.op (.builtin (.overflow o) ⟨[a₁, a₂, a₃]⟩ nm fe) ty
          [.val w₁ g₁, .val w₂ g₂, .val w₃ g₃]) m := by
        refine Wrongs.of_nored ⟨fun k hk => ?_, hnis⟩ ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> rfl
        · rintro ⟨r', m'', hr⟩
          cases hr with
          | overflow => exact hint ⟨_, _, _, rfl, rfl, rfl⟩
          | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
          | compoundDrop hl => simp [C.compoundLhs] at hl
          | _ => simp_all
      have := hw.pre hst
      exact ⟨fun _ _ _ _ => .inl this, fun _ => this⟩

end

/-- **The own code of the overflow-checking builtins**, at either flag. -/
theorem ovf_headsAt (fl : Bool) : HeadStepsAt fl (fun X G ρ m => OvfHeadAt X G ρ m fl) := by
  intro bf vo am mem L a X G Y ρ m k n s rest r n' henv hE hg ht hh
  generalize hc : s :: rest = code at hh
  cases hh with
  | start hk hargs hs hal hes => exact ovf_start henv hE hg ht hk hargs hs hal hes hc
  | tail hk hs hal hot =>
    exact ovf_tail henv hE (nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (ovf_node ht) hk hs hal hot hc

end VerifiedCC.Proof.Lower
