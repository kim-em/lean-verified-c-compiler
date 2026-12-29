/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallArgHeapStmt
import TrackerTheorems.VCG.FreeFrame

/-!
# `free(e);` with `e` read through the heap pointer cells

`reach_vcg_freeStmt` (VCG/FreeFrame.lean) asks the argument's value of
the pure layer in the real memory (`argVals`). A member read through a
cell holding an ambiguous pointer (nauty.c:1240,
`FREES(tcp->tcellptr)`, `tcp` an ambiguous `malloc` result) has none:
`locVal` of the member passes the `.amb` base to `memberPtr`, which
takes only a literal block pointer. In the view
(`hview`, VCG/HeapView.lean) the cell holds its literal, and the
argument has a value there; the real run's is related to it by
`LeafRel`.

* `reach_extGH`: a call of the environment's function, as `reach_extG`
  (VCG/CallExt.lean), its arguments read through the cells: the
  contract's premises are asked at every real memory `M₁` of the run
  (`HInv`) and every argument list `ws` related to the view's
  (`VRels`), as `reach_enterGH` asks the callee's.
* `reach_freeGH`: the call `free(e)` (`reach_freeG`), its argument
  related to the view's pointer `pv`.
* `HCells.freeRet`: the cells after the call, but those in the freed
  block or pointing into it.
* `reach_vcg_freeHStmt`: `free(e);` over the frame
  (`reach_vcg_freeStmt`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- A single argument related to a pointer of the view is a pointer
related to it. -/
theorem VRels.single_ptr {E : List HCell} {ws : List Val} {pv : Ptr} (h : VRels E ws [.ptr pv]) :
    ∃ q, ws = [.ptr q] ∧ LeafRel E q pv := by
  cases h with
  | cons hw hws =>
    cases hws
    cases hw with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl => exact ⟨_, rfl, hl⟩

/-- **The cells after `free(p)`** (`FreeRet`) but those in the freed
block `b` or pointing into it: their blocks, contents and choices are as
they were. -/
theorem HCells.freeRet {m : Mem} {E : List HCell} (h : HCells m E) {hh : Nat} {c : ExtCall} {x : BitVec 64}
    {b : BlockId} {m' : Mem} (hr : FreeRet m hh c x b m') :
    HCells m' (E.filter fun c => c.sb ≠ b ∧ c.b ≠ b) := by
  intro e he
  simp only [List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨he, hsb, heb⟩ := he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h e he
  have hold : ∀ b', b' ≠ b → m'.blocks b' = m.blocks b' := by
    rcases hr with ⟨-, hbl, -⟩ | ⟨-, -, -, -, hold, -⟩
    · exact fun b' _ => by rw [hbl]
    · exact hold
  have hdead : ∀ y, m.aliveB y = false → m'.aliveB y = false := by
    intro y hy
    by_cases e : y = b
    · subst e
      rcases hr with ⟨-, hbl, -⟩ | ⟨-, blk, hb, hfb, -, -⟩
      · simpa [Mem.aliveB, hbl] using hy
      · simp [Mem.aliveB, hfb]
    · simpa [Mem.aliveB, hold y e] using hy
  have hch : m'.choiceOf = m.choiceOf := by
    rcases hr with ⟨-, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ <;> rfl
  refine ⟨by rw [ptrCellAt_eqB (hold _ hsb)]; exact h₁, ?_, by simpa [Mem.aliveB, hold _ heb] using h₃,
    by simpa [Mem.blockSize, hold _ heb] using h₄⟩
  refine h₂.mono (fun _ _ _ _ _ => by rw [hch]) (fun ha => by simpa [Mem.aliveB, hold _ heb] using ha)
    (by simp [Mem.blockSize, hold _ heb]) fun _ _ _ _ _ => ⟨hdead _, hdead _⟩

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {M : Mem} {E : List HCell} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId} {vsv : List Val} {sym : String}
  {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **A call of the environment's function `sym` with arguments read
through the heap cells** (`reach_extG`): the call is made at a real
memory `M₁` of the run from `M` (`HInv M E M₁`) with values `ws` related
to the view's (`VRels E ws vsv`), and every premise `reach_extG` asks at
the call's memory is asked at each such `M₁` and `ws`. `hpo` gives the
ready calls' preconditions at a state whose every ready call is the call
with `ws`. -/
theorem reach_extGH {C : Contract} (hc : NotAsm c) (hEc : E'.contract sym = C) (hro : RetOnly C)
    (hE : HCells M E) (hn : FnName f) (hfs : FnG ⟨L, a⟩ M bg f (.src f))
    (hf : ∀ e ∈ es.toList, HFrag e) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some vsv)
    (hpl : ∀ M₁ ws hh, HInv M E M₁ → VRels E ws vsv → RetPlacesAt C (callMem L a M₁ sym hh fty es ws))
    (hk : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → ExtOK L E' a sym fty bg es ws M₁)
    (hpo : ∀ M₁ ws r, HInv M E M₁ → VRels E ws vsv →
      (∀ fn args fty' gen' ty' kids x e', Plug r (.op (.call fn args fty' gen') ty' kids) x e' →
        (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas ws ∧
          RExpr.op (.call fn args fty' gen') ty' kids =
            .op (.call fn' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)) →
      PreOK L E' log r a M₁)
    (hpre : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv →
      C.pre (L.profile a.unit).std (Event.eraseLog (M₁.histView log))
        (M₁.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) ws) M₁.sharedView)
    (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log))
    (hIw : ∀ M₁ ws hh abis sp fp, HInv M E M₁ → VRels E ws vsv →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M₁ ((argTys es).zip ws) M₁ abis →
      I (.wait (.pending sym abis [] fty.ret (.hole fp) c kk a :: stk) (callMem L a M₁ sym hh fty es ws),
        log ++ [.extCall sym abis sp]))
    {P : List AbiVal → QualType → Mem → Prop}
    (hP : ∀ M₁ ws hh abis, HInv M E M₁ → VRels E ws vsv →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M₁ ((argTys es).zip ws) M₁ abis →
      P abis fty.ret (callMem L a M₁ sym hh fty es ws))
    (hW : ∀ c', LibWait sym P c' → W c')
    (h : ∀ M₁ ws hh abis sp r ops m₁ m₂ v fp, HInv M E M₁ → VRels E ws vsv → Reads fp →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M₁ ((argTys es).zip ws) M₁ abis →
      (∃ t knr, ExtCallOK L E' M₁ a.unit sym fty (argTys es) ws hh t knr) →
      C.allowed (L.profile a.unit).std (Event.eraseLog ((callMem L a M₁ sym hh fty es ws).histView
          (log ++ [.extCall sym abis sp]))) abis [] (callMem L a M₁ sym hh fty es ws).lastView
        (callMem L a M₁ sym hh fty es ws).sharedView (.extRet r ops) →
      (callMem L a M₁ sym hh fty es ws).EnvOps (E'.area (log ++ [.extCall sym abis sp])) ops m₁ →
      OfAbiRet L (L.comps a.unit) (L.enums a.unit) m₁ fty.ret.ty.nonAtomic r m₂ v →
      I (.wait (.pending sym abis [] fty.ret (.hole fp) c kk a :: stk) (callMem L a M₁ sym hh fty es ws),
        log ++ [.extCall sym abis sp]) →
      Reach (openLTS L E') I W Q (.expr (.val v fp.settleCall) c kk a stk m₂.popView,
        log ++ [.extCall sym abis sp, .extRet r ops])) :
    Reach (openLTS L E') I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log) := by
  refine reach_callsE (L := L) (E := E') (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => CGH L a M E f es fty gen ty cat l bg M' k) μ hc ?_ ?_ ?_ ?_ ?_ ?_ M _ (.src (.refl M E))
  · intro M' k h'
    exact hIK _ _ log M M' rfl rfl (Kept.of_blocks h'.hInv.blocks (Nat.le_of_eq h'.hInv.next.symm)) hI
  · intro M' k h' hd
    cases h' <;> simp [RExpr.done] at hd
  · intro M' k h' hd
    obtain ⟨ws, hws, hpos⟩ := h'.argsAt hE hn hv
    have hrd := h'.redexes hE hn
    refine ⟨hpo M' ws _ h'.hInv hws hpos, hrd.plug, hrd.plugRet, not_exprConflict_of_reads h'.reads, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨-, fpf, kas, ws', hrf, hav, hws', rfl⟩ := h'.call_posV hE hn hv hp hkd'
    have hkM := hk M' ws' h'.hInv hws'
    obtain ⟨blk, hb, hal, hkd⟩ := hkM.blk
    obtain ⟨_, _, _, hx₀, hva₀⟩ := hkM.call
    exact callStep_readyG_ext_exists hrf hav hb hal hkd hx₀ hkM.noAbi hva₀
      (by rw [hEc]; exact hpre M' ws' h'.hInv hws') hkM.retMem hkM.handoff
  · intro M' k h' hd
    rcases h'.progressV hE hn hv with ⟨r₀, y, r', M'', hp, hb', hred⟩ | ⟨fpf, kas, ws, hrf, hav, hws, rfl⟩
    · obtain ⟨s, hs⟩ := step_of_red (not_exprConflict_of_reads h'.reads) hb' hp hred
      exact ⟨none, s, hs⟩
    · have hkM := hk M' ws h'.hInv hws
      obtain ⟨blk, hb, hal, hkd⟩ := hkM.blk
      obtain ⟨_, _, _, hx₀, hva₀⟩ := hkM.call
      obtain ⟨l', s, hs'⟩ := callStep_readyG_ext_exists (c := c) (kk := kk) (stk := stk) (log := log) (f := f)
        (gen := gen) (ty := ty) hrf hav hb hal hkd hx₀ hkM.noAbi hva₀
        (by rw [hEc]; exact hpre M' ws h'.hInv hws) hkM.retMem hkM.handoff
      exact ⟨l', s, .call (not_exprConflict_of_reads h'.reads) hs' h'.rmwOpen⟩
  · intro M' k h' hd r₀ y r' m' hp hin hred
    exact h'.step hE hn hfs hf hv hp hin hred
  · intro M' k h' hd l' s hcs
    obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, hkd'⟩ := callStep_call hcs
    obtain ⟨-, fpf, kas, ws, hrf, hav, hws, rfl⟩ := h'.call_posV hE hn hv hp hkd'
    have hI₁ := h'.hInv
    have hkM := hk M' ws hI₁ hws
    obtain ⟨blk, hb, -, hkd⟩ := hkM.blk
    obtain ⟨abis, hh, t, knr, sp, fps, hv₀, hx, hta, -, rfl, rfl⟩ :=
      callStep_readyG_ext hav hb hkd hkM.retMem hkM.handoff hcs
    obtain ⟨fps', hv₁, hr₁⟩ := hav.valsOf
    rw [hv₀] at hv₁; cases hv₁
    have hrd : Reads (fpf :: fps).flatten := by
      intro x hx'
      simp only [List.mem_flatten, List.mem_cons] at hx'
      obtain ⟨g, hg | hg, hxg⟩ := hx'
      · subst hg; exact hrf x hxg
      · exact hr₁ g hg x hxg
    have hIw' := hIw M' ws hh abis sp (fpf :: fps).flatten hI₁ hws hta
    refine .wait (hW _ ⟨⟨_, _, _, _, _, _, _, _, _, _, rfl, fun _ => ⟨_, .here⟩, hP M' ws hh abis hI₁ hws hta⟩,
      log, _, sp, rfl⟩) hIw' (by simp [openLTS]) fun l₂ c₂ hs₂ hnl hbad => ?_
    obtain ⟨hs₂, hc₂⟩ := hs₂
    rcases c₂ with ⟨t₂, lg₂⟩
    simp only at hc₂ hs₂; subst hc₂
    rcases step_extWait hEc hro (hpl M' ws hh hI₁ hws) hkM.outDest hkM.noret hs₂ with ⟨rfl, rfl⟩ | ⟨ev, rfl, rfl⟩ |
        ⟨r, ops, m₁, m₂, v, fp, e₂, rfl, hal', hops, hof, hpr, rfl⟩
    · exact absurd ⟨by simp, rfl⟩ hnl
    · exact absurd (by simp [openLTS]) hbad
    · obtain ⟨he, rfl⟩ := plugRet_hole hpr
      cases he
      simpa using h M' ws hh abis sp r ops m₁ m₂ v _ hI₁ hws hrd hta ⟨t, knr, hx⟩ hal' hops hof hIw'

/-- **`free(e)`, the call, `e` read through the heap cells**
(`reach_freeG`, for `e`'s value to the start of a live block `b` of the
environment's heap, of address `x`, a live block of a `malloc` response
in the trace, `mallocLive`): the view gives `e` the pointer
`pv`, and the real run calls `free` with a pointer `q` related to it
(`LeafRel E q pv`) at a real memory `M₁` of the run (`HInv M E M₁`);
the call's premises are asked at each such `M₁` and `q`. On a
successful return the contract allows, it goes on with `void` at the
memory `FreeRet` gives from `M₁`. -/
theorem reach_freeGH {x : BitVec 64} {b : BlockId} {nb : Nat} {pv : Ptr} (hc : NotAsm c)
    (hEf : E'.contract "free" = Libc.free) (hE : HCells M E) (hn : FnName f) (hfs : FnG ⟨L, a⟩ M bg f (.src f))
    (hf : ∀ e ∈ es.toList, HFrag e) (hv : argVals ⟨L, a⟩ (hview M E) es.toList = some [.ptr pv])
    (hrt : fty.ret.ty.nonAtomic = .void)
    (hk : ∀ M₁ q, HInv M E M₁ → LeafRel E q pv → ExtOK L E' a "free" fty bg es [.ptr q] M₁)
    (hab : ∀ M₁ q abis, HInv M E M₁ → LeafRel E q pv →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M₁ ((argTys es).zip [.ptr q]) M₁ abis → abis = [.mk 64 x])
    (hq : ∀ M₁ q, HInv M E M₁ → LeafRel E q pv → HeapPtr M₁ q b)
    (hl : HeapLive M b nb x.toNat) (hml : Libc.mallocLive log x.toNat = true)
    (hok : MemOK M) (hne : HeapNonEmpty M)
    (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (h : ∀ sp hh M₁ q M' fp, HInv M E M₁ → LeafRel E q pv → Reads fp →
      FreeRet M₁ hh ⟨a.unit, fty, argTys es, [.ptr q]⟩ x b M' → MemOK M' → Kept K M M' →
      I (.expr (.val .void fp) c kk a stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E') I W Q (.expr (.val .void fp) c kk a stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E') I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk M, log) := by
  obtain ⟨t, ts, hts⟩ : ∃ t ts, argTys es = t :: ts := by
    obtain ⟨abis₀, hta₀, -⟩ := (hk M pv (.refl M E) (.refl E pv)).handoff.1
    have := hab M pv _ (.refl M E) (.refl E pv) hta₀
    subst this
    revert hta₀
    cases argTys es with
    | nil => intro hta₀; cases hta₀
    | cons t ts => intro _; exact ⟨t, ts, rfl⟩
  have hviews : ∀ (m : Mem) q, m.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) [.ptr q] =
      [.ptr (m.ptrView q)] := by
    intro m q; rw [hts]; simp [Mem.argViewsAt, Mem.argViewAt, Mem.argView]
  have hfill : ∀ (m : Mem) q d, m.argViewsFill L.target (L.comps a.unit) (L.enums a.unit) d (argTys es) [.ptr q] =
      [.ptr (m.ptrView q)] := by
    intro m q d; rw [hts]; simp [Mem.argViewsFill, Mem.argViewFill, Mem.argView, List.zipIdx]
  -- What the premises need at a real memory of the run.
  have hpq : ∀ M₁ q, HInv M E M₁ → LeafRel E q pv →
      ∃ n, HeapPtr M₁ q b ∧ HeapLive M₁ b n x.toNat ∧ Libc.mallocLive log x.toNat = true := by
    intro M₁ q hI₁ hlq
    obtain ⟨g, rfl⟩ := hI₁.eq
    exact ⟨nb, hq _ q hI₁ hlq, hl, hml⟩
  have hheld : ∀ M₁ q, HInv M E M₁ → LeafRel E q pv → PtrHeld M₁ q := by
    intro M₁ q hI₁ hlq
    obtain ⟨g, rfl⟩ := hI₁.eq
    rcases hlq with rfl | ⟨c, hc, rfl, -⟩
    · exact fun b₁ b₂ j s he => hview_ambAt (m := M)
        (argVals_held hv b₁ b₂ j ⟨_, List.mem_singleton_self _, ⟨s, he⟩⟩)
    · exact fun b₁ b₂ j s he => ptrCellAt_held (m := M) (hE c hc).1 b₁ b₂ j s he
  refine reach_extGH (C := Libc.free) hc hEf free_retOnly hE hn hfs hf hv (fun _ _ _ _ _ => free_retPlaces.at _)
    (fun M₁ ws hI₁ hws => by obtain ⟨q, rfl, hlq⟩ := hws.single_ptr; exact hk M₁ q hI₁ hlq) ?_ ?_ hIK hI ?_ ?_ hW ?_
  · intro M₁ ws r hI₁ hws hpos
    obtain ⟨q, rfl, hlq⟩ := hws.single_ptr
    have hkM := hk M₁ q hI₁ hlq
    obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hkM.blk
    have hok₁ : MemOK M₁ := by obtain ⟨g, rfl⟩ := hI₁.eq; exact hok.setChoice g
    exact preOK_handoff hb₀ hkd₀ hkM.handoff hok₁.minv
      (fun V => by rw [hEf, hviews]; exact free_pre (.inr (hpq M₁ q hI₁ hlq)))
      (fun d V => by rw [hEf, hfill]; exact free_pre (.inr (hpq M₁ q hI₁ hlq))) hpos
  · intro M₁ ws hI₁ hws
    obtain ⟨q, rfl, hlq⟩ := hws.single_ptr
    rw [hviews]; exact free_pre (.inr (hpq M₁ q hI₁ hlq))
  · intro M₁ ws hh abis sp fp hI₁ hws hta
    obtain ⟨q, rfl, hlq⟩ := hws.single_ptr
    obtain rfl := hab M₁ q abis hI₁ hlq hta
    exact hIc _ sp (hIK _ _ log M _ rfl rfl (Kept.of_blocks hI₁.blocks (Nat.le_of_eq hI₁.next.symm)) hI)
  · intro M₁ ws hh abis hI₁ hws hta
    obtain ⟨q, rfl, hlq⟩ := hws.single_ptr
    refine ⟨x, hab M₁ q abis hI₁ hlq hta, hrt, ?_⟩
    obtain ⟨n, -, ⟨blk, hb, hal, -, -, ho, ha, -⟩, -⟩ := hpq M₁ q hI₁ hlq
    exact .inr ⟨b, blk, hb, hal, ho, ha⟩
  · intro M₁ ws hh abis sp r ops m₁ m₂ v fp hI₁ hws hfp hta hx hal hops hof hIw
    obtain ⟨q, rfl, hlq⟩ := hws.single_ptr
    obtain rfl := hab M₁ q abis hI₁ hlq hta
    have hKM : Kept K M M₁ := Kept.of_blocks hI₁.blocks (Nat.le_of_eq hI₁.next.symm)
    have hok₁ : MemOK M₁ := by obtain ⟨g, rfl⟩ := hI₁.eq; exact hok.setChoice g
    have hne₁ : HeapNonEmpty M₁ := by obtain ⟨g, rfl⟩ := hI₁.eq; exact hne
    obtain ⟨x', hx', ops', he, hcase⟩ := hal
    simp only [List.cons.injEq, AbiVal.mk.injEq, and_true, true_and] at hx'
    subst hx'
    cases he
    rw [hrt] at hof
    cases hof
    have hj : AmbJoin M₁ (ValsAmb [.ptr q]) := hok₁.ambJoin_held fun b₁ b₂ j hw => by
      obtain ⟨w, hw, hwa⟩ := hw
      simp only [List.mem_singleton] at hw
      subst hw
      obtain ⟨s, hs⟩ := hwa
      exact hheld M₁ q hI₁ hlq b₁ b₂ j s hs
    have hok₂ := memOK_callMem (L := L) (a := a) (sym := "free") (h := hh) (fty := fty) (es := es)
      (vs := [.ptr q]) hok₁ hj
    obtain ⟨n, -, ⟨blk, hb, hal, -, -, ho, ha, -⟩, -⟩ := hpq M₁ q hI₁ hlq
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hx0, rfl⟩
    · cases hops
      have hbl : ((callMem L a M₁ "free" hh fty es [.ptr q]).popView).blocks = M₁.blocks := rfl
      have hKt : Kept K M (callMem L a M₁ "free" hh fty es [.ptr q]).popView :=
        Kept.of_blocks (hbl.trans hI₁.blocks) (Nat.le_of_eq hI₁.next.symm)
      have hevs : log ++ [.extCall "free" [.mk 64 0] sp, .extRet none []] = log ++ freeEvs 0 sp := by
        simp [freeEvs]
      rw [hevs]
      exact h sp hh M₁ q _ _ hI₁ hlq (reads_settleCall hfp) (.inl ⟨rfl, hbl, rfl⟩) (memOK_popView hok₂) hKt
        (hIr _ sp (hIK _ _ log M _ rfl rfl hKt hI))
    · obtain ⟨b', blk', hb', hal', ho', ha', rfl⟩ := envOps_free_one hops
      change M₁.blocks b' = some blk' at hb'
      obtain rfl : b = b' := Classical.byContradiction fun hbb => by
        obtain ⟨pl, hpl⟩ := hok₁.minv.consistent
        have e₁ := (hpl.1 b blk hb).2.2.2 _ ha
        have e₂ := (hpl.1 b' blk' hb').2.2.2 _ ha'
        have hd := hpl.2.1 b' b blk' blk (Ne.symm hbb) hb' hb
          (by simp [lifetimesOverlap, hok₁.minv.died _ _ hb hal])
          (by simp [lifetimesOverlap, hok₁.minv.died _ _ hb' hal'])
        have s₁ := hne₁ _ _ hb hal ho
        have s₂ := hne₁ _ _ hb' hal' ho'
        omega
      rw [hb] at hb'; cases hb'
      have hevs : log ++ [.extCall "free" [.mk 64 x] sp, .extRet none [.free x.toNat]] = log ++ freeEvs x sp := by
        simp only [freeEvs, ite_eq_right hx0]
      rw [hevs]
      have hfb : (((callMem L a M₁ "free" hh fty es [.ptr q]).free b blk).popView).blocks b =
          some { blk with alive := false, died := some M₁.clock } := by
        simp [Mem.free, Mem.update]; rfl
      have hold : ∀ b', b' ≠ b → (((callMem L a M₁ "free" hh fty es [.ptr q]).free b blk).popView).blocks b' =
          M₁.blocks b' := by
        intro b' hne'; simp [Mem.free, Mem.update, hne']; rfl
      have hKt : Kept K M₁ ((callMem L a M₁ "free" hh fty es [.ptr q]).free b blk).popView := by
        refine ⟨fun b'' blk'' hb'' => ?_, fun b'' blk'' hb'' => ?_, Nat.le_refl _⟩
        · by_cases e : b'' = b
          · subst e; rw [hfb] at hb''; cases hb''
            exact .inr ⟨blk, hb, rfl, fun _ => rfl⟩
          · exact .inr ⟨blk'', by rw [← hold _ e]; exact hb'', rfl, fun _ => rfl⟩
        · by_cases e : b'' = b
          · subst e; exact ⟨_, hfb⟩
          · exact ⟨blk'', by rw [hold _ e]; exact hb''⟩
      have hKt' := Kept.trans hKM hKt
      exact h sp hh M₁ q _ _ hI₁ hlq (reads_settleCall hfp) (.inr ⟨hx0, blk, hb, hfb, hold, rfl⟩)
        (memOK_popView (hok₂.free hb hal)) hKt' (hIr _ sp (hIK _ _ log M _ rfl rfl hKt' hI))
end

/-! ### The statement `free(e);` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId}
  {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos}

/-- **`free(e);` with `e` read through the heap cells `Ec`**
(`reach_vcg_freeStmt`, `reach_freeGH`): the view gives `e` the pointer
`pv`; every real pointer `q` related to it (`LeafRel`) at a real memory
`M₁` of the run (`HInv`) is to the start of the live block `b` of the
environment's heap at address `x`, not null, a live block of a
`malloc` response in the trace (`mallocLive`), `b` below the frame's
entry memory's `next`. On a successful return the contract allows,
execution goes on after the statement in a memory `M'` that `FreeRet` gives from `M₁`, the frame
holding at the entry memory `m₀'` moved with the choices
(`FrB.heapInv`) with `b` dead too (`FrB.freeRet`), and the cells of
`Ec` outside `b` and not pointing into it still cells
(`HCells.freeRet`). -/
theorem reach_vcg_freeHStmt (hF : FrB true L m₀ A S M) (hEf : E.contract "free" = Libc.free)
    {Ec : List HCell} (hE : HCells M Ec) (hn : FnName f) (hfs : FnG ⟨L, A⟩ M bg f (.src f))
    (hf : ∀ e ∈ es.toList, HFrag e) {pv : Ptr} (hv : argVals ⟨L, A⟩ (hview M Ec) es.toList = some [.ptr pv])
    (hrt : fty.ret.ty.nonAtomic = .void) {x : BitVec 64} {b : BlockId} {nb : Nat}
    (hk : ∀ M₁ q, HInv M Ec M₁ → LeafRel Ec q pv → ExtOK L E A "free" fty bg es [.ptr q] M₁)
    (hab : ∀ M₁ q abis, HInv M Ec M₁ → LeafRel Ec q pv →
      ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M₁ ((argTys es).zip [.ptr q]) M₁ abis → abis = [.mk 64 x])
    (hq : ∀ M₁ q, HInv M Ec M₁ → LeafRel Ec q pv → HeapPtr M₁ q b)
    (hl : HeapLive M b nb x.toNat) (hml : Libc.mallocLive log x.toNat = true) (hx : x ≠ 0)
    (hb : b < m₀.next) (hne : HeapNonEmpty M)
    (hIK : IKeep I K)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (h : ∀ sp hh m₀' M₁ q M', FrB true L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next →
      HInv M Ec M₁ → LeafRel Ec q pv → FreeRet M₁ hh ⟨A.unit, fty, argTys es, [.ptr q]⟩ x b M' → MemOK M' →
      FrB true L (freeEntry m₀' M₁ b) A S M' → HCells M' (Ec.filter fun c => c.sb ≠ b ∧ c.b ≠ b) →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_freeGH notAsm_discard hEf hE hn hfs hf hv hrt hk hab hq hl hml hF.base.ok hne hIK hI₀ hIc hIr hW
      fun sp hh M₁ q M' _ hI₁ hlq _ hret hokM _ hI₁' => by
        obtain ⟨m₀', hF', hm, hn', -⟩ := hF.heapInv hI₁
        exact Only.reachSame hIK only_discardV rfl rfl hI₁'
          (h sp hh m₀' M₁ q M' hF' hm hn' hI₁ hlq hret hokM (hF'.freeRet hret hx (hn' ▸ hb) hokM)
            ((hI₁.cells hE).freeRet hret))

end

end VerifiedCC.Logic.VCG
