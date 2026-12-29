/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Seek
import VerifiedCC.Proof.Progress.VolEntry

/-!
# `goto` keeps the invariant

A `goto l` jumps along the path to its label from the top of the
statement the function runs (`entryS`: its body, or `C.volEntry`'s block
around it for a function with volatile parameters; `seek`), keeping the
part of the path whose blocks it is in (`keptPart`) on top of the
outermost frame of its continuation (`Cont.base`), the end of the body
with the parameters' blocks.

* The function body is `GoodSAt` at the units' flags with the
  parameters in scope (`body_good`, from `ActOK.defn` and the units'
  `Typed` and `Scoped`), and so is the statement it runs (`entry_good`,
  from `entryS_facts`), so the path is `PathGood` (`seek_good`); its
  label is one of the body's (`GoodSAt`'s last conjunct), so `seek` finds
  it (`seek_label`, `labelNames_entryS`).
* The outermost frame of a `GoodK` continuation is the end of the body,
  with the parameters' names in scope and blocks (`GoodKAt.base`).
* The kept part is a `GoodK` continuation, and the rest of the path is
  `PathGood` for its names (`keptPart_good`); its blocks are distinct
  (`ActOK.inj`, the names of the path being distinct) and among the
  blocks the jump is in (`keptPart_scopes`), so the memory invariant
  holds after the blocks left are freed (`MemOKAt.freeSub`).

Owner: lane B.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {P : Program} {a : Act} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool} {bf : Bool}

/-! ### `seek` finds a label of a statement -/

theorem seekList_isSome_of {J : JumpTo} {s : Stmt} {ss : List Stmt} (h : (seek J s).isSome) :
    (seekList J (s :: ss)).isSome := by
  simp only [seekList]; split <;> simp_all

theorem seekList_isSome_tail {J : JumpTo} {s : Stmt} {ss : List Stmt} (h : (seekList J ss).isSome) :
    (seekList J (s :: ss)).isSome := by
  simp only [seekList]; split <;> simp_all

mutual
/-- A label of a statement is found by a `goto`'s jump to it. -/
theorem seek_label : ∀ {x : String} (s : Stmt), x ∈ Typed.labelNames s → (seek (.label x) s).isSome
  | x, .label y t, h => by
    simp only [Typed.labelNames, List.mem_cons] at h
    show (if (JumpTo.label x).hits (.label y t) = true then some ([], Stmt.label y t)
      else seek (.label x) t).isSome = true
    cases hh : (JumpTo.label x).hits (.label y t)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases h with rfl | h
      · simp [JumpTo.hits] at hh
      · exact seek_label t h
    · rfl
  | x, .case lo hi t, h | x, .default t, h => by
    simp only [Typed.labelNames] at h
    simp only [seek, JumpTo.hits]
    exact seek_label t h
  | x, .block xs body, h => by
    simp only [Typed.labelNames] at h
    cases body with
    | mk ss =>
      simp only [seek, seekArr, Option.isSome_map]
      exact seekList_label ss h
  | x, .ite _ t e, h => by
    simp only [Typed.labelNames, List.mem_append] at h
    simp only [seek]
    rcases h with h | h
    · have := seek_label t h; cases hs : seek (.label x) t <;> simp_all
    · have := seek_label e h; cases hs : seek (.label x) t <;> simp_all
  | x, .while _ b, h | x, .doWhile b _, h | x, .for _ _ b _, h | x, .switch _ b, h => by
    simp only [Typed.labelNames] at h
    simp only [seek, Option.isSome_map]
    exact seek_label b h
  | _, .expr _, h | _, .init _ _, h | _, .goto _, h | _, .break, h | _, .continue, h | _, .ret _, h
  | _, .null, h => by
    simp [Typed.labelNames] at h

theorem seekList_label : ∀ {x : String} (ss : List Stmt), x ∈ Typed.labelNamesArr ⟨ss⟩ →
    (seekList (.label x) ss).isSome
  | _, [], h => by simp [Typed.labelNamesArr, Typed.labelNamesList] at h
  | x, s :: ss, h => by
    simp only [Typed.labelNamesArr, Typed.labelNamesList, List.mem_append] at h
    rcases h with h | h
    · exact seekList_isSome_of (seek_label s h)
    · exact seekList_isSome_tail (seekList_label ss (by simpa [Typed.labelNamesArr] using h))
end

/-! ### The function body -/

/-- **The function body** of an activation of the units: given that at
`va` the units' flags `vo` and `am` are `false` (`hvv`; `Typed.func` types a body
at `vol := false` and `atom := false` there, `UnitsAt.vlaVo`), it is `GoodSAt` with the
parameters in scope, its jumps are legal (`Typed.jumps false false`: a
`break` inside a loop or a `switch`, a `continue` inside a loop), and the
parameters' and its blocks' names are distinct (label uniqueness is
`func_labels`'). -/
theorem body_good (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {m : Mem}
    (hact : ActOK L a m) (hP : L.units[a.unit]? = some P) :
    GoodSAt ⟨fl, vo, va, am, mem⟩ P a (pnames a.body) a.body.body bf ∧ Typed.jumps false false a.body.body = true ∧
      (pnames a.body ++ Typed.blockVars a.body.body).Nodup := by
  obtain ⟨sym, hdef⟩ := hact.defn
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  cases va with
  | false =>
    have facts := defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd
    obtain ⟨-, -, hnd, hst⟩ := func_facts facts.func
    exact ⟨⟨hst, facts.scope, fun x hx hx' => (List.nodup_append.1 hnd).2.2 x hx' x hx rfl,
      (List.nodup_append.1 hnd).2.1, facts.refs, func_gotos facts.func⟩, func_jumps facts.func, hnd⟩
  | true =>
    -- At `vla := true` the body is typed at `vol := false` and
    -- `atom := false`.
    obtain ⟨rfl, rfl⟩ := hvv rfl
    have ht := hU.typed P hPm
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at ht
    have hf := checkAt_func ht.2 hd hbd
    obtain ⟨-, hnd, hst⟩ := func_factsV hf
    have hns : Stmt.hasVlaStore a.body.body = false := by
      have := ht.1 _ hd; rw [hbd] at this
      simp only [Option.all_some, bodyVaOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
      exact this.1
    obtain ⟨hsc, hrefs⟩ := defScoped (hU.scope P hPm) hd hbd
    exact ⟨⟨by simp only [hns, Bool.not_false, Bool.or_true, Bool.true_and]; rw [stmt_vla_mem _ _ _ _ _ _ _ rfl]; exact hst, hsc,
      fun x hx hx' => (List.nodup_append.1 hnd).2.2 x hx' x hx rfl,
      (List.nodup_append.1 hnd).2.1, hrefs, func_gotos hf⟩, func_jumps hf, hnd⟩

/-- A variably modified view of the slice is not `volatile`
(`QualType.vmSlice?` asks the slice's qualifiers, `sliceQuals`). -/
theorem vmSlice_notVolatile {es : Array EnumInfo} {t : QualType} (h : (Slice.QualType.vmSlice? es t).isSome = true) :
    t.quals.volatile = false := by
  obtain ⟨t, qs, w⟩ := t
  show qs.volatile = false
  unfold Slice.QualType.vmSlice? at h
  cases hq : Slice.sliceQuals qs
  · simp [hq] at h
  · simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact hq.1.1

/-- At `vla := true` no parameter of a definition `Typed.func` accepts is
`volatile`: each has a variably modified view (`vmSlice?`, which asks the
slice's qualifiers) or a floating type (`flt_notVolatile`). -/
theorem func_noVolParamV {fl vo am bf : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func Target.x86_64_linux P d body fl true vo am bf mem = true) : hasVolParam body = false := by
  have hs : ∀ q ∈ body.params.toList,
      ((Slice.QualType.vmSlice? P.enums q.var.type).isSome || fl && (Slice.QualType.flt? q.var.type).isSome) = true := by
    intro q hq
    cases fl <;>
    · simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
      exact (h.1.1.1.1.1.1.1.1.2 q hq)
  simp only [hasVolParam, List.any_eq_false]
  intro q hq hv
  rcases Bool.or_eq_true _ _ ▸ hs q hq with h1 | h1
  · rw [vmSlice_notVolatile h1] at hv; cases hv
  · rw [flt_notVolatile (Bool.and_eq_true _ _ ▸ h1).2] at hv; cases hv

/-- **The statement the function runs** (`entryS`) of an activation of
the units is `GoodSAt` at the units' flags with the parameters in
scope, as its body is
(`body_good`): `C.volEntry`'s block declares nothing, and its block
variables, references and `goto` targets are the body's
(`entryS_facts`). -/
theorem entry_good (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {m : Mem}
    (hact : ActOK L a m) (hP : L.units[a.unit]? = some P) :
    GoodSAt ⟨fl, vo, va, am, mem⟩ P a (pnames a.body) (entryS a.body) bf := by
  obtain ⟨sym, hdef⟩ := hact.defn
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  cases va with
  | false =>
    have facts := defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd
    obtain ⟨-, -, hnd, -⟩ := func_facts facts.func
    obtain ⟨hst, hsc, hbv, hrf, hgo, -, -⟩ := entryS_facts facts
    refine ⟨by unfold ctxOf; exact hst, hsc, fun x hx hx' => (List.nodup_append.1 hnd).2.2 x hx' x (by rwa [hbv] at hx) rfl,
      by rw [hbv]; exact (List.nodup_append.1 hnd).2.1, hrf, ?_⟩
    rw [hgo]; exact func_gotos facts.func
  | true =>
    -- At `vla := true` no parameter is `volatile` (`func_noVolParamV`): the
    -- statement the function runs is its body.
    have ht := hU.typed P hPm
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at ht
    rw [entryS_of_noVol (func_noVolParamV (checkAt_func ht.2 hd hbd))]
    exact (body_good hU hvv hact hP).1

/-- The labels of the statement the function runs are its body's
(`labelNames_volEntry`). -/
theorem labelNames_entryS (body : FunctionBody) : Typed.labelNames (entryS body) = Typed.labelNames body.body := by
  unfold entryS; split
  · exact labelNames_volEntry body
  · rfl

/-! ### The outermost frame -/

/-- The outermost frame of a `GoodK` continuation is the end of the
function body, its blocks those of the parameters or the variadic
areas (`vaBlocks`). -/
theorem GoodKAt.base : ∀ {B : List String} {k : Cont}, GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf →
    ∃ bs, k.base = .endBlock bs .stop ∧ GoodKAt ⟨fl, vo, va, am, mem⟩ P a (pnames a.body) (.endBlock bs .stop) bf ∧
      ∀ b ∈ bs, (∃ x ∈ pnames a.body, a.locals x = some b) ∨ b ∈ vaBlocks a
  | _, .stop, h => h.elim
  | _, .seq _ k, h => GoodKAt.base (k := k) h.2
  | _, .loopWhile _ _ k, h | _, .loopDo _ _ k, h | _, .loopFor _ _ _ _ k, h => GoodKAt.base (k := k) h.2
  | _, .initRest _ _ _ k, h | _, .initSlots _ _ _ k, h => GoodKAt.base (k := k) h.2.2
  | _, .endSwitch k, h => GoodKAt.base (k := k) h
  | _, .stmtExpr _ _ _ _ _ k, h => GoodKAt.base (k := k) h.2.2.2.2.2
  | _, .endBlock bs k, ⟨xs, B', rfl, hxs, hk⟩ => by
    rcases hk with ⟨rfl, rfl, rfl, hon⟩ | hk
    · exact ⟨bs, rfl, ⟨pnames a.body, [], by simp [pnames], hxs, .inl ⟨rfl, rfl, rfl, hon⟩⟩, hon⟩
    · cases k with
      | stop => exact hk.elim
      | _ => have h := GoodKAt.base hk; exact h

/-- The blocks of the outermost frame are the last of the scopes. -/
theorem Cont.base_scopes (k : Cont) : ∃ pre, k.scopes = pre ++ k.base.scopes := by
  induction k with
  | stop => exact ⟨[], rfl⟩
  | endBlock bs k ih =>
    cases k with
    | stop => exact ⟨[], by simp [Cont.base]⟩
    | _ =>
      obtain ⟨pre, h⟩ := ih
      exact ⟨bs ++ pre, by simp only [Cont.scopes, Cont.base] at h ⊢; rw [h, List.append_assoc]⟩
  | stmtExpr bs _ _ _ _ k ih =>
    obtain ⟨pre, h⟩ := ih
    exact ⟨bs ++ pre, by simp only [Cont.scopes, Cont.base] at h ⊢; rw [h, List.append_assoc]⟩
  | _ =>
    rename_i ih
    obtain ⟨pre, h⟩ := ih
    exact ⟨pre, by simpa only [Cont.scopes, Cont.base] using h⟩

/-! ### The kept part of the path -/

theorem mapM_spec {α β} {f : α → Option β} : ∀ {xs : List α} {bs : List β}, xs.mapM f = some bs →
    (∀ x ∈ xs, ∃ b ∈ bs, f x = some b) ∧ (∀ b ∈ bs, ∃ x ∈ xs, f x = some b) ∧
      ((∀ x y b, f x = some b → f y = some b → x = y) → xs.Nodup → bs.Nodup)
  | [], bs, h => by simp at h; subst h; simp
  | x :: xs, bs, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hs : xs.mapM f with
      | none => simp [hx, hs] at h
      | some bs' =>
        simp [hx, hs] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := mapM_spec hs
        refine ⟨fun y hy => ?_, fun c hc => ?_, fun hi hnd => ?_⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨b, List.mem_cons_self .., hx⟩
          · obtain ⟨c, hc, he⟩ := h1 y hy; exact ⟨c, List.mem_cons_of_mem _ hc, he⟩
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨x, List.mem_cons_self .., hx⟩
          · obtain ⟨y, hy, he⟩ := h2 c hc; exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
        · obtain ⟨hx', hnd'⟩ := List.nodup_cons.1 hnd
          refine List.nodup_cons.2 ⟨fun hb => ?_, h3 hi hnd'⟩
          obtain ⟨y, hy, he⟩ := h2 b hb
          exact hx' (hi x y b hx he ▸ hy)

/-- The kept blocks of a block's objects are their blocks, among
`keep`. -/
theorem keptOf_spec {keep : List BlockId} {xs : List String} {bs : List BlockId}
    (h : keptOf a keep xs = some bs) (hinj : ∀ x y b, a.locals x = some b → a.locals y = some b → x = y) :
    (∀ x ∈ xs, ∃ b ∈ bs, a.locals x = some b) ∧ (∀ b ∈ bs, b ∈ keep ∧ ∃ x ∈ xs, a.locals x = some b) ∧
      (xs.Nodup → bs.Nodup) := by
  have hf : ∀ x b, (match a.locals x with
      | some b => if b ∈ keep then some b else none
      | none => none) = some b → a.locals x = some b ∧ b ∈ keep := by
    intro x b hx
    split at hx
    · rename_i c hc
      split at hx
      · cases hx; exact ⟨hc, by assumption⟩
      · cases hx
    · cases hx
  obtain ⟨h1, h2, h3⟩ := mapM_spec h
  refine ⟨fun x hx => ?_, fun b hb => ?_, h3 fun x y b hx hy => hinj x y b (hf x b hx).1 (hf y b hy).1⟩
  · obtain ⟨b, hb, he⟩ := h1 x hx; exact ⟨b, hb, (hf x b he).1⟩
  · obtain ⟨x, hx, he⟩ := h2 b hb; exact ⟨(hf x b he).2, x, hx, (hf x b he).1⟩

/-- **The kept part of a good path** is a good continuation, with
distinct blocks among `keep` and those it starts from, and the rest of
the path is good for its names. -/
theorem keptPart_good {m : Mem} (hact : ActOK L a m) {keep : List BlockId} :
    ∀ {B : List String} {fs : List PathFrame} {k : Cont} {t : Stmt},
      PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B fs t bf → GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf → k.scopes.Nodup →
        (∀ b ∈ k.scopes, (∃ x ∈ B, a.locals x = some b) ∨ b ∈ vaBlocks a) →
      ∃ B', GoodKAt ⟨fl, vo, va, am, mem⟩ P a B' (keptPart a keep fs k).1 bf ∧ PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B' (keptPart a keep fs k).2 t bf ∧
        (keptPart a keep fs k).1.scopes.Nodup ∧
        ∀ b ∈ (keptPart a keep fs k).1.scopes, b ∈ keep ∨ b ∈ k.scopes
  | B, [], k, t, hp, hk, hnd, _ => ⟨B, hk, hp, hnd, fun _ h => .inr h⟩
  | B, .seq rest :: fs, k, t, hp, hk, hnd, hon => by
    obtain ⟨B', h1, h2, h3, h4⟩ := keptPart_good hact (keep := keep) (fs := fs) (k := .seq rest k) hp.2 ⟨hp.1, hk⟩ hnd hon
    exact ⟨B', h1, h2, h3, h4⟩
  | B, .loopWhile c b :: fs, k, t, hp, hk, hnd, hon => by
    obtain ⟨B', h1, h2, h3, h4⟩ := keptPart_good hact (keep := keep) (fs := fs) (k := .loopWhile c b k) hp.2 ⟨hp.1, hk⟩ hnd hon
    exact ⟨B', h1, h2, h3, h4⟩
  | B, .loopDo b c :: fs, k, t, hp, hk, hnd, hon => by
    obtain ⟨B', h1, h2, h3, h4⟩ := keptPart_good hact (keep := keep) (fs := fs) (k := .loopDo b c k) hp.2 ⟨hp.1, hk⟩ hnd hon
    exact ⟨B', h1, h2, h3, h4⟩
  | B, .loopFor c st b _ :: fs, k, t, hp, hk, hnd, hon => by
    obtain ⟨B', h1, h2, h3, h4⟩ := keptPart_good hact (keep := keep) (fs := fs) (k := .loopFor c st b _ k) hp.2 ⟨hp.1, hk⟩ hnd hon
    exact ⟨B', h1, h2, h3, h4⟩
  | B, .endSwitch :: fs, k, t, hp, hk, hnd, hon => by
    obtain ⟨B', h1, h2, h3, h4⟩ := keptPart_good hact (keep := keep) (fs := fs) (k := .endSwitch k) hp hk hnd hon
    exact ⟨B', h1, h2, h3, h4⟩
  | B, .block xs :: fs, k, t, hp, hk, hnd, hon => by
    simp only [keptPart]
    cases hkb : keptOf a keep xs with
    | none => exact ⟨B, hk, hp, hnd, fun _ h => .inr h⟩
    | some bs =>
      simp only
      obtain ⟨hb1, hb2, hb3⟩ := keptOf_spec hkb hact.inj
      obtain ⟨⟨hxnd, hfr⟩, -, hp'⟩ := hp
      have hnd' : (Cont.endBlock bs k).scopes.Nodup := by
        simp only [Cont.scopes]
        refine List.nodup_append.2 ⟨hb3 hxnd, hnd, fun b hb b' hb' => ?_⟩
        rintro rfl
        obtain ⟨-, x, hx, he⟩ := hb2 b hb
        rcases hon b hb' with ⟨y, hy, he'⟩ | hva
        · exact hfr x hx (hact.inj x y b he he' ▸ hy)
        · exact hact.vaLocal x b he hva
      have hon' : ∀ b ∈ (Cont.endBlock bs k).scopes, (∃ x ∈ xs ++ B, a.locals x = some b) ∨ b ∈ vaBlocks a := by
        intro b hb
        simp only [Cont.scopes] at hb
        rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨-, x, hx, he⟩ := hb2 b hb; exact .inl ⟨x, List.mem_append_left _ hx, he⟩
        · rcases hon b hb with ⟨x, hx, he⟩ | hva
          · exact .inl ⟨x, List.mem_append_right _ hx, he⟩
          · exact .inr hva
      obtain ⟨B', h1, h2, h3, h4⟩ :=
        keptPart_good hact (keep := keep) (fs := fs) (k := .endBlock bs k) hp' ⟨xs, B, rfl, hb1, .inr hk⟩ hnd' hon'
      refine ⟨B', h1, h2, h3, fun b hb => ?_⟩
      rcases h4 b hb with h | h
      · exact .inl h
      · simp only [Cont.scopes] at h
        rcases List.mem_append.1 h with h | h
        · exact .inl (hb2 b h).1
        · exact .inr h

/-! ### Memory -/

/-- `MemOK` depends on the order of the current scopes only up to a
permutation. -/
theorem MemOKAt.perm {m : Mem} {cur cur' : List BlockId} {stk : List Frame} (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf)
    (hp : cur.Perm cur') : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur' stk bf :=
  ⟨h.1, ⟨(hp.append_right _).nodup_iff.1 h.2.1.1, fun b hb => h.2.1.2 b ((hp.append_right _).mem_iff.2 hb)⟩,
    h.2.2⟩

/-- **Leaving the scopes** a `goto` does not keep: freeing those of
`cur` not in `cur'`. -/
theorem MemOKAt.freeSub {m : Mem} {cur cur' : List BlockId} {stk : List Frame} (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf)
    (hnd : cur'.Nodup) (hsub : ∀ b ∈ cur', b ∈ cur) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L (m.freeAll (cur.filter (· ∉ cur'))) cur' stk bf ∧ SizeKeep m (m.freeAll (cur.filter (· ∉ cur'))) := by
  have hnd₀ : cur.Nodup := (List.nodup_append.1 h.2.1.1).1
  have hp₁ : (cur.filter (· ∉ cur') ++ cur.filter fun b => !decide (b ∉ cur')).Perm cur :=
    List.filter_append_perm _ _
  have hp₂ : (cur.filter fun b => !decide (b ∉ cur')).Perm cur' := by
    refine (List.perm_ext_iff_of_nodup (hnd₀.filter _) hnd).2 fun b => ?_
    simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub b h, h⟩⟩
  exact MemOKAt.freeAll (h.perm (hp₁.symm.trans (hp₂.append_left _)))

/-! ### The jump -/

theorem GoodSAt.goto_any {B B' : List String} {l : String} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.goto l) bf) : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B' (.goto l) bf :=
  ⟨h.1, by simp [scS], by simp [Typed.blockVars], by simp [Typed.blockVars], h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem GoodSAt.goto_label {B : List String} {l : String} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.goto l) bf) :
    l ∈ Typed.labelNames a.body.body :=
  h.2.2.2.2.2 l (by simp [Typed.gotoNames])

/-- **The kept part of a `goto`'s path** from the top of the statement
the function runs (`entryS`) is a good continuation, with distinct blocks among those the jump
is in, and the rest of the path is good for its names. -/
theorem goto_kept (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {m : Mem} {k : Cont} {stk : List Frame} {B : List String} {l : String}
    {fs : List PathFrame} {t : Stmt} {k₁ : Cont} {rest : List PathFrame}
    (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m k.scopes stk bf) (hact : ActOK L a m) (hP : L.units[a.unit]? = some P)
    (hk : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf) (hs : seek (.label l) (entryS a.body) = some (fs, t))
    (hkp : keptPart a k.scopes fs k.base = (k₁, rest)) :
    ∃ B₁, GoodKAt ⟨fl, vo, va, am, mem⟩ P a B₁ k₁ bf ∧ PathGoodAt ⟨fl, vo, va, am, mem⟩ P a B₁ rest t bf ∧ k₁.scopes.Nodup ∧ ∀ b ∈ k₁.scopes, b ∈ k.scopes := by
  have hpg := seek_good _ (entry_good hU hvv hact hP) hs
  obtain ⟨bs, hbase, hgb, hon⟩ := GoodKAt.base hk
  obtain ⟨pre, hpre⟩ := Cont.base_scopes k
  have hnd : k.scopes.Nodup := (List.nodup_append.1 hm.2.1.1).1
  have hndb : k.base.scopes.Nodup := by rw [hpre] at hnd; exact (List.nodup_append.1 hnd).2.1
  rw [hbase] at hndb
  have honb : ∀ b ∈ (Cont.endBlock bs .stop).scopes, (∃ x ∈ pnames a.body, a.locals x = some b) ∨ b ∈ vaBlocks a := by
    intro b hb; simp only [Cont.scopes, List.append_nil] at hb; exact hon b hb
  obtain ⟨B₁, h1, h2, h3, h4⟩ := keptPart_good hact (keep := k.scopes) hpg hgb hndb honb
  rw [← hbase, hkp] at h1 h2 h3 h4
  refine ⟨B₁, h1, h2, h3, fun b hb => ?_⟩
  rcases h4 b hb with h | h
  · exact h
  · rw [hpre]; exact List.mem_append_right _ h

/-- A bottom-of-function continuation `endBlock bs .stop` is good at
either flags `vo` and `am` if at one (its statement part is empty). -/
theorem GoodKAt.endStop_vo {vo vo' am' : Bool} {B : List String} {bs : List BlockId}
    (h : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B (.endBlock bs .stop) bf) : GoodKAt ⟨fl, vo', va, am', mem⟩ P a B (.endBlock bs .stop) bf := by
  obtain ⟨xs, B', h1, h2, h3⟩ := h
  refine ⟨xs, B', h1, h2, ?_⟩
  rcases h3 with h3 | h3
  · exact .inl h3
  · exact h3.elim

/-- At `vla := true` the units' typing reads neither `vol` nor `atom`
(`Typed.func` checks the body at `vol := false` and `atom := false`,
`Typed.checkAt` the declarations at `vol && !vla`). -/
theorem UnitsAt.vlaVo {vo : Bool} (h : UnitsAt ⟨fl, vo, true, am, mem⟩ L bf) : UnitsAt ⟨fl, false, true, false, mem⟩ L bf where
  target := h.target
  typed P hP := by
    have ht := h.typed P hP
    have e : ∀ d b, Typed.func Target.x86_64_linux P d b fl true vo am bf mem = Typed.func Target.x86_64_linux P d b fl true false false bf mem := by
      intro d b; cases fl <;> rfl
    simp only [Typed.checkAt, e, Bool.not_true, Bool.and_false] at ht ⊢
    exact ht
  scope := h.scope
  incoming := h.incoming
  memRes := h.memRes
  incomingTy := h.incomingTy

/-- **The rest of a `goto`'s path is sized**, at either flag `vo` of the
state and `vo'` of the units: the path is the label's in the statement
the function runs (`entryS`), typed at `vo' && !va` (`Typed.func` types the body at
`vol := false` at `va`; a size fact, whatever the flag). -/
theorem goto_sized {vo' : Bool} (hU : UnitsAt ⟨fl, vo', va, am, mem⟩ L bf) {m : Mem} {k : Cont} {stk : List Frame} {B : List String} {l : String}
    {fs : List PathFrame} {t : Stmt} {k₁ : Cont} {rest : List PathFrame}
    (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m k.scopes stk bf) (hact : ActOK L a m) (hP : L.units[a.unit]? = some P)
    (hk : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf) (hs : seek (.label l) (entryS a.body) = some (fs, t))
    (hkp : keptPart a k.scopes fs k.base = (k₁, rest)) : PathSized L a rest := by
  have hU' : UnitsAt ⟨fl, vo' && !va, va, am && !va, mem⟩ L bf := by
    cases va
    · simpa only [Bool.not_false, Bool.and_true] using hU
    · simpa only [Bool.not_true, Bool.and_false] using hU.vlaVo
  have hpg := seek_good _ (entry_good hU' (by cases va <;> simp) hact hP) hs
  obtain ⟨bs, hbase, hgb, hon⟩ := GoodKAt.base hk
  obtain ⟨pre, hpre⟩ := Cont.base_scopes k
  have hnd : k.scopes.Nodup := (List.nodup_append.1 hm.2.1.1).1
  have hndb : k.base.scopes.Nodup := by rw [hpre] at hnd; exact (List.nodup_append.1 hnd).2.1
  rw [hbase] at hndb
  have honb : ∀ b ∈ (Cont.endBlock bs .stop).scopes, (∃ x ∈ pnames a.body, a.locals x = some b) ∨ b ∈ vaBlocks a := by
    intro b hb; simp only [Cont.scopes, List.append_nil] at hb; exact hon b hb
  obtain ⟨B₁, -, h2, -, -⟩ := keptPart_good hact (keep := k.scopes) hpg (GoodKAt.endStop_vo (vo' := vo' && !va) (am' := am && !va) hgb) hndb honb
  rw [← hbase, hkp] at h2
  exact pathGood_sized hact h2

end VerifiedCC.Proof.Progress
