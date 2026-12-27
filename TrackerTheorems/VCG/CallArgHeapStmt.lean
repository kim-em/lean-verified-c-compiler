/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallArgHeap

/-!
# `f(…);` with integer and pointer arguments read through the heap pointer cells

`CallRun.heap` (VCG/CallArgHeap.lean) fixes the arguments' values `vs`,
so it asks them to be integers. A pointer argument read through a cell
(naugraph.c:115, `permset(GRAPHROW(g,lab[i],M),workset,M,workperm);`)
has a real value related to the view's only by `LeafRel`: a load of
`g`'s stored ambiguous pointer gives the ambiguity itself, and `g`'s
pointer plus `0` stays the ambiguity (`Mem.PtrAdd.ambZero`) while it
still normalizes to it (its class has no choice yet and both blocks are
live), and is the upper block's start once it does not (`Mem.norm`), so
which one the call is given can depend on whether another evaluation
commits the same class before the addition.

Here the call's arguments are whatever the real run gives, `ws`, each
related to the view's (`VRels E ws vsv`), and the callee's contract is
asked for every such `ws` in every real memory of the run (`HInv`). The
callee is entered at a state whose operands are done, so `ws` is read off
that state (`CGH.call_posV`).

* `RRels.progressV`, `CGH.progressV`, `CGH.call_posV`: as their
  `CallRun.heap` counterparts, with `ws` in place of `vs`.
* `reach_enterGH`, `reach_callGH`: the call enters the callee and
  returns (`reach_enterG`, `reach_callG`).
* `reach_vcg_callGHStmt`: `f(…);` over the frame.
* `VRels.ptrTo`: a pointer argument related to a view literal points
  where the literal does (`leafRel_ptrTo`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- Real argument values against the view's, one by one. -/
inductive VRels (E : List HCell) : List Val → List Val → Prop
  | nil : VRels E [] []
  | cons {w v ws vs} : VRel E w v → VRels E ws vs → VRels E (w :: ws) (v :: vs)

theorem VRels.refl (E : List HCell) : ∀ vs : List Val, VRels E vs vs
  | [] => .nil
  | _ :: vs => .cons RRel.val' (VRels.refl E vs)

theorem ArgVals.unique : ∀ {kas : List RExpr} {ws ws' : List Val}, ArgVals kas ws → ArgVals kas ws' → ws = ws'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons _ h, .cons _ h' => by rw [ArgVals.unique h h']

theorem RRel.of_val {E : List HCell} {k : RExpr} {v : Val} {fp : Footprint} (h : RRel E k (.val v fp)) :
    ∃ w, k = .val w fp ∧ VRel E w v := by
  cases h with
  | val hnp => exact ⟨_, rfl, RRel.val hnp⟩
  | ptr hl => exact ⟨_, rfl, RRel.ptr hl⟩

/-- **A pointer argument related to a view literal** that is `b` at
`off`: the real argument is a pointer there in a real memory of the run
(`PtrTo`, `leafRel_ptrTo`). -/
theorem VRels.ptrTo {m₀ m : Mem} {E : List HCell} (hE : HCells m₀ E) (hI : HInv m₀ E m) :
    ∀ {ws vs : List Val}, VRels E ws vs → ∀ {i : Nat} {pv : Ptr} {b : BlockId} {off : Nat},
      vs[i]? = some (.ptr pv) → litC (hview m₀ E) pv = .blk b off .whole →
      ∃ p, ws[i]? = some (.ptr p) ∧ PtrTo m p b off
  | _, _, .nil, _, _, _, _, hv, _ => by simp at hv
  | _, _, .cons hw hws, i, _, _, _, hv, hlit => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      cases hw with
      | val hnp => exact absurd rfl (hnp _)
      | ptr hl => exact ⟨_, rfl, (leafRel_ptrTo hE hI hl hlit).1⟩
    | succ i => simpa using VRels.ptrTo hE hI hws (by simpa using hv) hlit

section
variable {L : Linked} {a : Act} {M M' : Mem} {E : List HCell} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType}
  {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId} {vsv : List Val}

/-- Arguments related to view twins, all done, are values related to the
view's. Not all done, one has a step. -/
theorem RRels.progressV (hE : HCells M E) (hI : HInv M E M') {es : List Ast.Expr} {kas kasv : List RExpr}
    {vs : List Val} (hrs : RRels E kas kasv) (hes : PEs ⟨L, a⟩ (hview M E) es kasv)
    (hv : argVals ⟨L, a⟩ (hview M E) es = some vs) :
    (∃ (i : Nat) (k r₀ x k' : RExpr) (M'' : Mem), kas[i]? = some k ∧ k.done = none ∧ Plug k r₀ x k' ∧
      r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M' x M'') ∨ ∃ ws, ArgVals kas ws ∧ VRels E ws vs := by
  induction hes generalizing kas vs with
  | nil => cases hrs; simp [argVals] at hv; subst hv; exact .inr ⟨[], .nil, .nil⟩
  | @cons e es kv ksv he hes ih =>
    cases hrs with
    | @cons k _ ks _ hr hrs =>
    simp only [argVals] at hv
    split at hv
    · rename_i v vs' hev hes'
      cases hv
      cases hdk : k.done with
      | none =>
        obtain ⟨r₀, x, k', M'', hp, hb, hred⟩ := hr.exists_red hE hI he hdk
        exact .inl ⟨0, k, r₀, x, k', M'', rfl, hdk, hp, hb, hred⟩
      | some fp₀ =>
        obtain ⟨fp, hfp, rfl⟩ := he.done_argVal (by rw [← hr.done_eq, hdk]; rfl) hev
        obtain ⟨w, rfl, hw⟩ := hr.of_val
        rcases ih hrs hes' with ⟨i, k₁, r₀, x, k', M'', hi, hd, hp, hb, hred⟩ | ⟨ws, hav, hws⟩
        · exact .inl ⟨i + 1, k₁, r₀, x, k', M'', by simpa using hi, hd, hp, hb, hred⟩
        · exact .inr ⟨w :: ws, .cons hfp hav, .cons hw hws⟩
    · cases hv

variable (hE : HCells M E) (hn : FnName f) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some vsv)
include hE hn hv

theorem CGH.progressV {k : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k) :
    (∃ r₀ x k' M'', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M' x M'') ∨
      ∃ fpf kas ws, Reads fpf ∧ ArgVals kas ws ∧ VRels E ws vsv ∧ k = readyG f es fty gen ty bg fpf kas := by
  cases h with
  | src => exact .inl ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | @op kf kas kasv hI hfg hrs hes =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := (hfg.name (m' := M') hn).progress hdf
      exact .inl ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, hrf⟩ := hfg.done hdf
      rcases RRels.progressV hE hI hrs hes hv with ⟨i, k₁, r₀, x, k', M'', hi, -, hp, hb, hr⟩ | ⟨ws, hav, hws⟩
      · exact .inl ⟨r₀, x, _, M'', .kid (i := i + 1) (by simpa using hi) hp, hb, hr⟩
      · exact .inr ⟨ff, kas, ws, hrf, hav, hws, rfl⟩

theorem CGH.call_posV {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CGH L a M E f es fty gen ty cat l bg M' k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ fpf kas ws, Reads fpf ∧ ArgVals kas ws ∧ VRels E ws vsv ∧ k = readyG f es fty gen ty bg fpf kas := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf kas kasv hI hfg hrs hes =>
    rcases plug_op hp with ⟨he, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
    · cases he
      have hdf := hd kf (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, hrf⟩ := hfg.done hff
      rcases RRels.progressV hE hI hrs hes hv with ⟨i, k₁, -, -, -, -, hi, hdk, -⟩ | ⟨ws, hav, hws⟩
      · have := hd k₁ (by simp [List.mem_of_getElem? hi])
        simp [hdk] at this
      · exact ⟨rfl, ff, kas, ws, hrf, hav, hws, rfl⟩
    · cases i with
      | zero => simp at hk; subst hk; exact ((hfg.name (m' := M') hn).not_plug_call hp₁).elim
      | succ i =>
        simp at hk
        obtain ⟨kv, hkv, hrel⟩ := hrs.get hk
        obtain ⟨e, -, hpe⟩ := hes.get hkv
        exact absurd rfl ((hrel.inert_at hE hI hpe hp₁).notCall _ _ _ _ _ _)

omit hv in
theorem CGH.redexes {k : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k) : Redexes L a M' k := by
  cases h with
  | src => exact .src (by intros; simp)
  | @op kf kas kasv hI hfg hrs hes =>
    have hfg' := hfg.name (m' := M') hn
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r' => ?_⟩) (fun k hk => ?_)
    · cases i with
      | zero => simpa using hfg'.not_pend
      | succ i =>
        simp only [List.getElem?_cons_succ]
        intro hk
        obtain ⟨_, -, hrel⟩ := hrs.get hk
        exact hrel.not_pend rfl
    · simp at hk; rcases hk with rfl | hk
      · exact hfg'.redexes
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
        obtain ⟨kv, hkv, hrel⟩ := hrs.get hi
        obtain ⟨e, -, hpe⟩ := hes.get hkv
        exact ⟨fun _ _ _ hp => .inl (hrel.inert_at hE hI hpe hp),
          fun _ _ _ hp => .inl (hrel.inert_ret hE hI hpe hp)⟩

omit hE hn hv in
theorem CGH.reads {k : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op _ hfg hrs hes => simpa [RExpr.touched, touchedList] using reads_append hfg.reads (hrs.reads hes)

omit hE hn hv in
theorem CGH.rmwOpen {k : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op _ hfg hrs _ => simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hfg.rmwOpen, hrs.rmwOpen]

omit hE hn hv in
/-- The ready call's only call node is itself. -/
theorem readyG_pos {fpf : Footprint} {kas : List RExpr} {ws : List Val} (hrf : Reads fpf) (hav : ArgVals kas ws) :
    ∀ fn args fty' gen' ty' kids x e', Plug (readyG f es fty gen ty bg fpf kas) (.op (.call fn args fty' gen') ty' kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen'' ty'' fpf' kas', Reads fpf' ∧ ArgVals kas' ws ∧
        RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf' :: kas') := by
  intro fn args fty' gen' ty' kids x e' hp _
  rcases readyG_plug hav hp with ⟨he, -⟩ | ⟨_, _, he⟩
  · exact ⟨_, _, _, fpf, kas, hrf, hav, he⟩
  · cases he

/-- **The values the call is given in a state of the run**: the state's
own when its operands are done, any related values (the view's)
otherwise, for which every ready call of the state is the state itself
with those values. -/
theorem CGH.argsAt {k : RExpr} (h : CGH L a M E f es fty gen ty cat l bg M' k) :
    ∃ ws, VRels E ws vsv ∧ ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen'' ty'' fpf' kas', Reads fpf' ∧ ArgVals kas' ws ∧
        RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf' :: kas') := by
  by_cases hr : ∃ fpf kas ws, Reads fpf ∧ ArgVals kas ws ∧ VRels E ws vsv ∧ k = readyG f es fty gen ty bg fpf kas
  · obtain ⟨fpf, kas, ws, hrf, hav, hws, rfl⟩ := hr
    exact ⟨ws, hws, readyG_pos hrf hav⟩
  · refine ⟨vsv, VRels.refl E vsv, fun fn args fty' gen' ty' kids x e' hp hd => ?_⟩
    exact (hr (h.call_posV hE hn hv hp hd).2).elim
end

/-! ### The call -/

section
variable {L : Linked} {E' : EnvSpec} {log : List Event} {a : Act} {M : Mem} {E : List HCell} {f : Ast.Expr}
  {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId}
  {vsv : List Val} {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}
  {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **The call enters the callee** with values `ws` related to the view's,
in a memory `M₁` with `HInv M E M₁` (`reach_enterG`). -/
theorem reach_enterGH {I W : State × List Event → Prop} {K : BlockId → Prop} (hc : NotAsm c)
    (hE : HCells M E) (hn : FnName f) (hfs : FnG ⟨L, a⟩ M bg f (.src f))
    (hf : ∀ e ∈ es.toList, HFrag e) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some vsv)
    (hk : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → CallOK L a u sym d b fty bg es ws M₁) (hIK : IKeep I K)
    (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log)) :
    Reach (openLTS L E') I W
      (fun c' => ∃ M₁ ws fp, HInv M E M₁ ∧ VRels E ws vsv ∧ Reads fp ∧
        c' = (entryState L u d b M₁ ws (.internal (.hole fp) c kk a :: stk), log))
      (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log) := by
  refine reach_calls (L := L) (E := E') (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => CGH L a M E f es fty gen ty cat l bg M' k) μ hc ?_ ?_ ?_ ?_ ?_ ?_ M _ (.src (.refl M E))
  · intro M' k h
    exact hIK _ _ log M M' rfl rfl (Kept.of_blocks h.hInv.blocks (Nat.le_of_eq h.hInv.next.symm)) hI
  · intro M' k h hd
    cases h <;> simp [RExpr.done] at hd
  · intro M' k h hd
    obtain ⟨ws, hws, hpos⟩ := h.argsAt hE hn hv
    have hrd := h.redexes hE hn
    refine ⟨preOK_of_pos (hk M' ws h.hInv hws).fn hpos, hrd.plug, hrd.plugRet, not_exprConflict_of_reads h.reads, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨-, fpf, kas, ws', hrf, hav, hws', rfl⟩ := h.call_posV hE hn hv hp hkd'
    have hkM := hk M' ws' h.hInv hws'
    obtain ⟨s, hs'⟩ := hkM.callee.callStep hkM.fit hkM.agree hkM.ok hkM.fn hkM.pass hrf (Plug.here (r' := .hole [])) hav
    exact ⟨none, s, hs'⟩
  · intro M' k h hd
    rcases h.progressV hE hn hv with ⟨r₀, y, r', M'', hp, hb, hred⟩ | ⟨fpf, kas, ws, hrf, hav, hws, rfl⟩
    · exact step_of_red (not_exprConflict_of_reads h.reads) hb hp hred
    · have hkM := hk M' ws h.hInv hws
      obtain ⟨s, hs'⟩ := hkM.callee.callStep hkM.fit hkM.agree hkM.ok hkM.fn hkM.pass hrf (Plug.here (r' := .hole [])) hav
      exact ⟨s, .call (not_exprConflict_of_reads h.reads) hs' h.rmwOpen⟩
  · intro M' k h hd r₀ y r' m' hp hin hred
    exact h.step hE hn hfs hf hv hp hin hred
  · intro M' k h hd l' s hcs'
    obtain ⟨ws, hws, hpos⟩ := h.argsAt hE hn hv
    have hkM := hk M' ws h.hInv hws
    obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ :=
      hkM.callee.enter hkM.fit hkM.fn hpos hcs'
    refine ⟨rfl, .done (.inl ⟨M', ws, f', h.hInv, hws, hfr, ?_⟩)⟩
    obtain ⟨-, fpf', kas', ws', -, hav', -, rfl⟩ := h.call_posV hE hn hv hp (fun kd hkd => by
      simp at hkd; rcases hkd with rfl | hkd
      · simp [RExpr.done]
      · exact hav.done kd hkd)
    rcases readyG_plug hav' hp with ⟨-, rfl⟩ | ⟨_, _, he⟩
    · rfl
    · cases he

/-- **The call `f(e₁, …, eₙ)` with arguments read through the heap
cells, of a callee with an open specification** (`reach_callG`): the
callee's contract is asked at every memory `M₁` with `HInv M E M₁` and
every `ws` related to the view's values; the continuation is given
those, the callee's postcondition and the value returned. -/
theorem reach_callGH {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hc : NotAsm c) (hstk : Internal stk) (hS : OpenSpec L E' I W u d b Pre Post)
    (hE : HCells M E) (hn : FnName f) (hfs : FnG ⟨L, a⟩ M bg f (.src f))
    (hf : ∀ e ∈ es.toList, HFrag e) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some vsv)
    (hk : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → CallOK L a u sym d b fty bg es ws M₁)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < M.next)
    (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log))
    (hpre : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → Pre log ws M₁)
    (hsc : ∀ M₁ ws w log' M', HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → ScalarVal w)
    (h : ∀ M₁ ws w log' M' fp, HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → MemOK M' → Reads fp →
      I (.expr (.val w fp) c kk a stk M', log') →
      Reach (openLTS L E') I W Q (.expr (.val w fp) c kk a stk M', log')) :
    Reach (openLTS L E') I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log) := by
  refine (reach_enterGH (E' := E') (W := W) (u := u) (sym := sym) (d := d) (b := b) hc hE hn hfs hf hv hk hIK hI).bind ?_
  rintro _ ⟨M₁, ws, fp, hI₁, hws, hfp, rfl⟩
  have hkM := hk M₁ ws hI₁ hws
  have hK₁ : ∀ b, K b → b < M₁.next := fun b hb => by
    obtain ⟨g, rfl⟩ := hI₁.eq; exact hK b hb
  have hIe : I (entryState L u d b M₁ ws (.internal (.hole fp) c kk a :: stk), log) :=
    hIK _ _ log M _ rfl rfl (Kept.trans (Kept.of_blocks hI₁.blocks (Nat.le_of_eq hI₁.next.symm)) (Kept.pushArgs hkM.fit hkM.ok.fresh hK₁)) hI
  refine hS log Q M₁ _ ws hstk hIe hkM.ok (hpre M₁ ws hI₁ hws) fun k' m₂ a' w log' hI' hfn hu hok₂ hpo => ?_
  refine reach_retInternal (by rw [hfn, hu]; exact hkM.callee.retMem) ((hsc _ _ _ _ _ hI₁ hws hpo).passable _)
    (by rw [hfn]; exact hkM.callee.noreturn) ⟨fp, _, .here⟩ hI' fun fp' e' hpr => ?_
  obtain ⟨he, rfl⟩ := plugRet_hole hpr
  cases he
  exact h M₁ ws w log' _ _ hI₁ hws hpo hok₂ (reads_settleCall hfp)
    (hIK _ _ log' m₂ _ rfl rfl (Kept.freeAll m₂ _) hI')

/-- **`f(…);` over the frame** with arguments read through the heap cells
(`reach_callGH`): the continuation is given the values `ws` the call
was made with, related to the view's (`VRels`), in a memory `M₁` with
`HInv M E M₁`, and the callee's postcondition. Two frames: at the call,
`FrB true L m₁ a S M₁` for the memory `M₁` after the arguments, with
the entry memory `m₁` moved from `m₀` by the same choice table `f` that
moved `M` to `M₁` (`FrB.heapInv`), each framed by its predecessor
(`HeapFrame m₀ m₁ []`, `HeapFrame M M₁ []`), and no raw choice of `M`
undone in `M₁` (`ChoiceMono M M₁`, `HInv.mono`); after the return,
`FrB true L (overlay m₁ M' bs cs) a (forget S bs) M'` for the memory
`M'` the callee returns. -/
theorem reach_vcg_callGHStmt {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    {m₀ : Mem} {S : List Scope} {k : Cont}
    (hF : FrB true L m₀ a S M) (hstk : Internal stk) (hS : OpenSpec L E' I W u d b Pre Post)
    (hE : HCells M E) (hn : FnName f) (hfs : FnG ⟨L, a⟩ M bg f (.src f))
    (hf : ∀ e ∈ es.toList, HFrag e) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some vsv)
    (hk : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → CallOK L a u sym d b fty bg es ws M₁)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k a stk M, log))
    (hpre : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → Pre log ws M₁)
    (hsc : ∀ M₁ ws w log' M', HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → ScalarVal w)
    (bs : List BlockId)
    (hPK : ∀ M₁ ws w log' M', HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → ∃ cs, KeepsOn M₁ M' bs cs)
    (h : ∀ M₁ m₁ ws w log' M' cs, HInv M E M₁ → VRels E ws vsv → FrB true L m₁ a S M₁ → m₁.next = m₀.next →
      HeapFrame m₀ m₁ [] → HeapFrame M M₁ [] →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₁ = { m₀ with ambChoice := f }) → ChoiceMono M M₁ →
      Post log ws M₁ w log' M' → KeepsOn M₁ M' bs cs → FrB true L (overlay m₁ M' bs cs) a (forget S bs) M' →
      I (.stmt .null k a stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k a stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k a stk M, log) :=
  Only.reachK only_exprS hI <| reach_callGH notAsm_discard hstk hS hE hn hfs hf hv hk hIK
    (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) (hIK.same rfl rfl hI) hpre hsc
    fun M₁ ws w log' M' _ hI₁ hws hpo hok _ hI' => by
      obtain ⟨m₁, hF₁, hm₁, hn₁, hq⟩ := hF.heapInv hI₁
      obtain ⟨cs, hC⟩ := hPK M₁ ws w log' M' hI₁ hws hpo
      exact Only.reachK only_discardV hI'
        (h M₁ m₁ ws w log' M' cs hI₁ hws hF₁ hn₁ hm₁ hI₁.frame hq hI₁.mono hpo hC (hF₁.overwrite hC hok) (hIK.same rfl rfl hI'))
end

end VerifiedCC.Logic.VCG
