/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CompoundCall

/-!
# A compound assignment whose right operand is a call

`x op= g(e₁, …, eₙ)` (C17 6.5.16.2) for a non-volatile integer variable
`x`, its right operand the call itself of a function of the units with
pure arguments (`CallN`), with no conversion between the call and the
operator: `exec_cpdCastR`'s rule (`CompoundCall.lean`) without the cast
(`exec_cpdCallR`). The forms before the call (`CNPre`) are `CCPre`'s
with the call in place of the cast; after it (`CNPost`), the right
operand is the call's value itself. The node's lemmas (`CpdV`, `RV`) and
the measure (`μcc`) are `CompoundCall.lean`'s.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

section
variable {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {vs : List Val}

theorem CallN.not_pend {k : RExpr} (h : CallN X m r t lv pT lf es fty gen ty cat l bf k) :
    ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

/-- `CallN.call_pos`, with the call node named. -/
theorem CallN.call_pos' {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CallN X m r t lv pT lf es fty gen ty cat l bf k) (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas ∧ k' = x ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyN r t lv pT lf es fty gen ty bf kas := by
  obtain ⟨rfl, kas, hav, rfl⟩ := h.call_pos hv hp hd
  refine ⟨kas, hav, rfl, rfl, ?_⟩
  rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨_, _, he⟩
  · exact he
  · cases he

/-- A call ready to be made is ready in itself. -/
theorem callReadyIn_readyN {kas : List RExpr} (hav : ArgVals kas vs) :
    CallReadyIn (readyN r t lv pT lf es fty gen ty bf kas) := by
  refine .inl ⟨_, _, _, _, _, _, .hole [], _, .here, fun kd hkd => ?_⟩
  simp at hkd; rcases hkd with rfl | hkd
  · simp [RExpr.done]
  · exact hav.done kd hkd
end

/-- A value is a right operand of that value. -/
theorem rv_val {w : Int} {fp : Footprint} (hf : Reads fp) : RV (.val (.int w) fp) w where
  done _ hd := by simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩
  notPend := by simp
  notReady := by
    rintro (⟨_, _, _, _, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, _, _, _, -, hp, -⟩) <;> cases (plug_val hp).1

section
variable (X : Ctx) (m : Mem) (nd : ExprNode) (lhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
  (b n : Nat) (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId)

/-- **`x op= g(e₁, …, eₙ)` before the call**, in the memory of the
call: its source, the node over `x` as it is evaluated and the call
(`CallN`), or the node with the read of `x` held. -/
inductive CNPre : RExpr → Prop
  | src : CNPre (.src (.mk nd ty cat loc))
  | node {kl kr} : PE X m lhs kl → CallN X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg kr →
      CNPre (.op nd ty [kl, kr])
  | held {kr blk} : CallN X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg kr → m.blocks b = some blk →
      CNPre (.op nd ty [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []])
end

section
variable (X : Ctx) (m : Mem) (nd : ExprNode) (lhs : Ast.Expr) (ty : QualType) (b n : Nat) (w z' : Int)

/-- **`x op= g(e₁, …, eₙ)` after the call**, in the memory `m` the call
returned in, the call's value `w`: the node over `x` and `w`, the node
with the read of `x` held, the store of `z'` deferred, or the value, in
the memory with the store. -/
inductive CNPost : RExpr → Mem → Prop
  | node {kl fp} : PE X m lhs kl → Reads fp → CNPost (.op nd ty [kl, .val (.int w) fp]) m
  | held {fp blk} : Reads fp → m.blocks b = some blk →
      CNPost (.op nd ty [.loc (.blk b 0 .whole) [], .val (.int w) fp, .val (.agg (Mem.getBytes blk 0 n)) []]) m
  | pend {fp} : CNPost (.pend (incPend b n z') (.val (.int z') fp)) m
  | done {fp} : CNPost (.val (.int z') fp) (storeMem m b n z')
end

/-- **`x op= g(e₁, …, eₙ)`** (module documentation): `exec_cpdCastR`
for the call itself as the right operand, `y` the call's value `w`:
every execution makes the call and evaluates silently to the value it
stores, `z` converted back to `x`'s type, in a sound memory `M` that `R`
relates to `m₀`, with the store. -/
theorem exec_cpdCallR {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {R : Mem → Mem → Prop} {lhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {s : Bool} {al : Nat} {x z : Int}
    {kl : IntKind} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId}
    {w : Int} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int w)) (hI : I m₀) (hok₀ : MemOK m₀)
    (hcpd : CpdV ⟨L, a⟩ m₀ lhs o k ct tc fc b n s al x w z kl)
    (hRb : ∀ M, R m₀ M → M.blocks b = m₀.blocks b)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun st => ∃ M fp, R m₀ M ∧ MemOK M ∧
        st = .expr (.val (.int (convInt L.target kl z)) fp) c kk a stk (storeMem M b n (convInt L.target kl z)))
      (.expr (.src (.mk (.compoundAssign o k lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)
        ct tc fc fe) ty cat loc)) c kk a stk m₀) := by
  have hcpdM : ∀ {M}, R m₀ M → CpdV ⟨L, a⟩ M lhs o k ct tc fc b n s al x w z kl :=
    fun hR => hcpd.of_blocks (hRb _ hR)
  have hvar := hcpd.var
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := hvar
  refine exec_calls_stop (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k' => (M' = m₀ ∧ CNPre ⟨L, a⟩ m₀ (.compoundAssign o k (.mk (.var rr) t .lvalue l)
        (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (.mk (.var rr) t .lvalue l) ty
        cat loc b n rg tg lvg pTg lfg es ftyg geng tyg catg lg bg k') ∨
      (∃ M, R m₀ M ∧ MemOK M ∧ CNPost ⟨L, a⟩ M (.compoundAssign o k (.mk (.var rr) t .lvalue l)
        (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (.mk (.var rr) t .lvalue l) ty
        b n w (convInt L.target kl z) k' M'))
    (fun _ _ => False) μcc hc ?_ ?_ ?_ ?_ ?_ m₀ _ (.inl ⟨rfl, .src⟩)
  -- Done.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) (hd | hS)
    · cases hf <;> simp [RExpr.done] at hd
    · exact hS.elim
    · cases hf with
      | done => exact .done ⟨M, _, hR, hok, rfl⟩
      | _ => simp [RExpr.done] at hd
    · exact hS.elim
  -- The shape: redexes, no conflict, and a call step from every ready call.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd -
    · cases hf with
      | src =>
        refine ⟨(Redexes.src (by intros; simp)).plug, (Redexes.src (by intros; simp)).plugRet, not_exprConflict_src, ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug; cases (plug_src hplug).1
      | @node kl' kr hl hr =>
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty [kl', kr]) :=
          .op (.inl (hcpd.inert_pre hl hr.done)) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl
            · exact .pe hl
            · exact hr.redexes
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd _
        rcases plug_pair hplug with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
        · obtain ⟨kas, hav, rfl, rfl, he⟩ := hr.call_pos' hv hp₁ hkd
          rw [he] at hplug
          obtain ⟨s', hs'⟩ := hs.step hok₀ hI hplug hav
          exact ⟨none, s', hs'⟩
      | @held kr blk hr hblk =>
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          .op (.inl (inert_held_pre hr.done)) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl | rfl
            · exact .pe hcpd.lhs_PE
            · exact hr.redexes
            · exact .val
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using hr.reads), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd hrmw
        simp [RExpr.rmwOpen, heldRead, compoundLhs] at hrmw
    · cases hf with
      | @node kl' fp hl hf =>
        have hc' := hcpdM hR
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty [kl', .val (.int w) fp]) :=
          .op (.inl (hc'.inert_node hl (rv_val hf))) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl
            · exact .pe hl
            · exact .val
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using reads_append hl.reads hf), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd _
        rcases plug_pair hplug with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
        · cases (plug_val hp₁).1
      | @held fp blk hf hblk =>
        have hc' := hcpdM hR
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], .val (.int w) fp, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          .op (.inl (hc'.inert_held (rv_val hf) hblk)) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl | rfl
            · exact .pe hc'.lhs_PE
            · exact .val
            · exact .val
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using hf), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd hrmw
        simp [RExpr.rmwOpen, heldRead, compoundLhs] at hrmw
      | @pend fp =>
        have hc' := hcpdM hR
        refine ⟨fun r₀ x₀ r' hp => ?_, fun r₀ x₀ r' hp => ?_, not_exprConflict_pend, ?_⟩
        · cases hp with
          | here => exact .inl hc'.inert_pend
          | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
        · cases hp with
          | here => exact .inl hc'.inert_pend
          | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
        · intro fn args fty' gen' ty' kids xx e' hplug
          cases hplug with
          | pend hp' => cases (plug_val hp').1
      | done => simp [RExpr.done] at hd
  -- Progress.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd -
    · cases hf with
      | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
      | @node kl' kr hl hr =>
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty [kl', kr]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)
        cases hdl : kl'.done with
        | none =>
          obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
          exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
        | some _ =>
          rcases hr.progress hv with ⟨r₀, x', r', hp, hb', hred⟩ | ⟨kas, hav, rfl⟩
          · exact step_of_red hnc hb' (.kid (i := 1) rfl hp) hred
          · obtain ⟨s', hs'⟩ := hs.step (c := c) (k := kk) (stk := stk)
              (r := .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
                [kl', readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas]) (x := .hole []) hok₀ hI
              (.kid (i := 1) rfl .here) hav
            exact ⟨s', .call hnc hs' (by
              simp [RExpr.rmwOpen, heldRead, rmwOpenList, hl.rmwOpen, hav.rmwOpen])⟩
      | @held kr blk hr hblk =>
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using hr.reads)
        rcases hr.progress hv with ⟨r₀, x', r', hp, hb', hred⟩ | ⟨kas, hav, rfl⟩
        · exact step_of_red hnc hb' (.kid (i := 1) rfl hp) hred
        · exact step_of_red hnc rfl .here (.compoundDrop rfl (callReadyIn_readyN hav))
    · cases hf with
      | @node kl' fp hl hf =>
        have hc' := hcpdM hR
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty [kl', .val (.int w) fp]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hf)
        cases hdl : kl'.done with
        | none =>
          obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
          exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
        | some _ =>
          obtain ⟨_, _, _, hred⟩ := hc'.red_exists (fe := fe) (ty := ty)
            (rhs := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) hl (rv_val hf) (by simp [hdl])
            (by simp [RExpr.done]) hc'.cell
          exact step_of_red hnc rfl .here hred
      | @held fp blk hf hblk =>
        have hc' := hcpdM hR
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], .val (.int w) fp, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using hf)
        obtain ⟨blk₀, ints, hb₀, hok', hi, hx⟩ := cellVal_some hc'.cell
        rw [hblk] at hb₀; cases hb₀
        obtain ⟨_, _, hred⟩ := hc'.red_exists_held (fe := fe) (ty := ty)
          (rhs := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) (bs := Mem.getBytes blk 0 n) (rv_val hf)
          (by simp [RExpr.done]) (by simp [Mem.getBytes]) (by simp [hi, hx]) ⟨_, hblk, hok'⟩
        exact step_of_red hnc rfl .here hred
      | pend =>
        obtain ⟨blk, hblk, hok'⟩ := cellAt_of_cellVal (hcpdM hR).cell
        exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [incPend] using hblk) hok'.2.1)
      | done => simp [RExpr.done] at hd
  -- The steps.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd - r₀ x' r' m' hp₀ hin hred
    · cases hf with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src hp₀
        cases hred with
        | unfold hk =>
          simp [kidsOf] at hk; subst hk
          refine ⟨.inl ⟨rfl, .node (.src (.inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩))) .src⟩, ?_⟩
          simp only [List.map_cons, List.map_nil, μcc, μ]; split <;> omega
        | vmUnfold hk => simp [vmKids] at hk
      | @node kl' kr hl hr =>
        rcases plug_pair hp₀ with ⟨rfl, rfl⟩ | ⟨kl'', hp', rfl⟩ | ⟨kr', hp', rfl⟩
        · obtain ⟨hnr, blk, hblk, rfl, rfl⟩ := hcpd.red_pre hl hr.done hr.not_pend hred
          refine ⟨.inl ⟨rfl, .held hr hblk⟩, ?_⟩
          rw [μcc_node_notReady hnr, μcc_held_notReady hnr]; omega
        · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
          refine ⟨.inl ⟨rfl, .node hl' hr⟩, ?_⟩
          by_cases hrd : CallReadyIn kr
          · rw [μcc_node_ready hrd, μcc_node_ready hrd]; omega
          · rw [μcc_node_notReady hrd, μcc_node_notReady hrd]; omega
        · obtain ⟨rfl, hr', hlt⟩ := hr.step hbg hv hp' hin hred
          refine ⟨.inl ⟨rfl, .node hl hr'⟩, ?_⟩
          have h1 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := kr')).2
          have h2 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := kr)).1
          omega
      | @held kr blk hr hblk =>
        rcases plug_triple hp₀ with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
        · obtain ⟨hrd, rfl, rfl⟩ := red_held_pre hr.done hr.not_pend hred
          refine ⟨.inl ⟨rfl, .node hcpd.lhs_PE hr⟩, ?_⟩
          rw [μcc_held_ready hrd, μcc_node_ready hrd]; simp only [μ]; omega
        · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
        · obtain ⟨rfl, hr', hlt⟩ := hr.step hbg hv hp' hin hred
          refine ⟨.inl ⟨rfl, .held hr' hblk⟩, ?_⟩
          have h1 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty)
            (k₀ := .loc (.blk b 0 .whole) []) (kr := kr') (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).2
          have h2 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty)
            (k₀ := .loc (.blk b 0 .whole) []) (kr := kr) (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).1
          omega
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · have hc' := hcpdM hR
      cases hf with
      | @node kl' fp hl hf =>
        have hnr := (rv_val (w := w) hf).notReady
        rcases plug_pair hp₀ with ⟨rfl, rfl⟩ | ⟨kl'', hp', rfl⟩ | ⟨kr', hp', rfl⟩
        · have h1 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := .val (.int w) fp)).1
          rcases hc'.red_node hl (rv_val hf) hred with ⟨fp', rfl, rfl⟩ | ⟨fp', rfl, rfl⟩ | ⟨blk, hblk, rfl, rfl⟩
          · exact ⟨.inr ⟨_, hR, hok, .done⟩, by simp [μcc] <;> omega⟩
          · exact ⟨.inr ⟨_, hR, hok, .pend⟩, by simp [μcc] <;> omega⟩
          · refine ⟨.inr ⟨_, hR, hok, .held hf hblk⟩, ?_⟩
            rw [μcc_node_notReady hnr, μcc_held_notReady hnr]; omega
        · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
          refine ⟨.inr ⟨_, hR, hok, .node hl' hf⟩, ?_⟩
          rw [μcc_node_notReady hnr, μcc_node_notReady hnr]; omega
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | @held fp blk hf hblk =>
        rcases plug_triple hp₀ with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
        · have h1 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty)
            (k₀ := .loc (.blk b 0 .whole) []) (kr := .val (.int w) fp) (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).1
          rcases hc'.red_held (rv_val hf) hblk hred with ⟨fp', rfl, rfl⟩ | ⟨fp', rfl, rfl⟩
          · exact ⟨.inr ⟨_, hR, hok, .done⟩, by simp [μcc] <;> omega⟩
          · exact ⟨.inr ⟨_, hR, hok, .pend⟩, by simp [μcc] <;> omega⟩
        · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | @pend fp =>
        cases hp₀ with
        | here =>
          obtain ⟨rfl, rfl⟩ := hc'.red_pend hred
          exact ⟨.inr ⟨_, hR, hok, .done⟩, by simp [μcc]⟩
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | done => simp [RExpr.done] at hd
  -- The call of `g`.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd - l' s' hcs'
    · -- The calls ready in the expression are those of `g`, the right operand.
      have hpos : ∀ fn args fty' gen' ty' kids xx e', Plug k' (.op (.call fn args fty' gen') ty' kids) xx e' →
          (∀ kd ∈ kids, kd.done.isSome) → ∃ kas, ArgVals kas vs ∧
            RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas ∧
            ((∃ kl', PE ⟨L, a⟩ M' (.mk (.var rr) t .lvalue l) kl' ∧
              k' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
                [kl', readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas] ∧
              e' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty [kl', xx]) ∨
            (∃ blk, M'.blocks b = some blk ∧
              k' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
                [.loc (.blk b 0 .whole) [], readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas,
                  .val (.agg (Mem.getBytes blk 0 n)) []] ∧
              e' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) ty
                [.loc (.blk b 0 .whole) [], xx, .val (.agg (Mem.getBytes blk 0 n)) []])) := by
        intro fn args fty' gen' ty' kids xx e' hplug hkd
        cases hf with
        | src => cases (plug_src hplug).1
        | @node kl' kr hl hr =>
          rcases plug_pair hplug with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, rfl⟩
          · cases he
          · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
          · obtain ⟨kas, hav, rfl, rfl, he⟩ := hr.call_pos' hv hp₁ hkd
            exact ⟨kas, hav, he, .inl ⟨kl', hl, rfl, rfl⟩⟩
        | @held kr blk hr hblk =>
          rcases plug_triple hplug with ⟨he, -⟩ | ⟨_, hp₁, -⟩ | ⟨k₁', hp₁, rfl⟩ | ⟨_, hp₁, -⟩
          · cases he
          · cases (plug_loc hp₁).1
          · obtain ⟨kas, hav, rfl, rfl, he⟩ := hr.call_pos' hv hp₁ hkd
            exact ⟨kas, hav, he, .inr ⟨blk, hblk, rfl, rfl⟩⟩
          · cases (plug_val hp₁).1
      refine hs.exec hok₀ hI (fun fn args fty' gen' ty' kids xx e' hp hkd => ?_)
        (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
      · obtain ⟨kas, hav, he, -⟩ := hpos _ _ _ _ _ _ _ _ hp hkd
        exact ⟨_, _, _, kas, hav, he⟩
      · have hkd : ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
          intro kd hkd; simp at hkd; rcases hkd with rfl | hkd
          · simp [RExpr.done]
          · exact hav.done kd hkd
        obtain ⟨kas', hav', he, hsh⟩ := hpos _ _ _ _ _ _ _ _ hp hkd
        cases he
        rcases hsh with ⟨kl', hl, rfl, rfl⟩ | ⟨blk, hblk, rfl, rfl⟩
        · refine ⟨⟨f, _, .kid (i := 1) rfl .here⟩, fun M fp e'' hR hok hpr => ?_⟩
          rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, rfl⟩
          · cases he
          · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₁ hl; cases he₀
          obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
          cases he
          refine .done (.inr ⟨M, _, rfl, .inr ⟨M, hR, hok, .node hl.var_mem (reads_settleCall hfr)⟩, ?_⟩)
          have h1 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := .val (.int w) (Footprint.settleCall f))).2
          have h2 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas)).1
          simp only [μ, μl] at h1 h2
          omega
        · refine ⟨⟨f, _, .kid (i := 1) rfl .here⟩, fun M fp e'' hR hok hpr => ?_⟩
          rcases plugRet_triple_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, rfl⟩ | ⟨k₂, hpr₂, rfl⟩
          · cases he
          · cases (plugRet_loc hpr₁).1
          · obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
            cases he
            refine .done (.inr ⟨M, _, rfl, .inr ⟨M, hR, hok, .held (reads_settleCall hfr)
              (by rw [hRb M hR]; exact hblk)⟩, ?_⟩)
            have h1 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
              (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty)
              (k₀ := .loc (.blk b 0 .whole) []) (kr := .val (.int w) (Footprint.settleCall f))
              (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).2
            have h2 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
              (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) ct tc fc fe) (ty := ty)
              (k₀ := .loc (.blk b 0 .whole) []) (kr := readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas)
              (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).1
            simp only [μ, μl] at h1 h2
            omega
          · cases (plugRet_val hpr₂).1
    · obtain ⟨fn, args, fty', gen', ty', kids, xx, e', hp, -, -⟩ := callStep_plug hcs'
      exfalso
      cases hf with
      | @node kl' fp hl hf =>
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
        · cases (plug_val hp₁).1
      | @held fp blk hf hblk =>
        rcases plug_triple hp with ⟨he, -⟩ | ⟨_, hp₁, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨_, hp₁, -⟩
        · cases he
        · cases (plug_loc hp₁).1
        · cases (plug_val hp₁).1
        · cases (plug_val hp₁).1
      | pend => cases hp with | pend hp' => cases (plug_val hp').1
      | done => cases (plug_val hp).1

end VerifiedCC.Logic
