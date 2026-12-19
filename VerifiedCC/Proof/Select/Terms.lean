/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Calls

/-!
# The backward simulation of selection: terminators

`ItemOK` of a jump, a branch (its edges' arguments temporaries,
`termExtra`) and a return (into a caller of the units, or to the
environment). An edge assigns the target's parameters simultaneously:
`Mx.takeEdge` assigns in reverse order, which is `seqSet` in order
(`assignParams_rev`), as `FTemps.setAll`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase FrameMem)

section

variable {gs : List Cfg.Unit} {O : Nat → List Rules.Rule} {opt : List Rules.Rule} {FL : FlatLayout}

theorem ArgsHold.length {ρ : Regs} : ∀ {rs : List Mx.Arg} {vs : List FVal}, ArgsHold ρ rs vs → rs.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, _, h⟩ => by simp [ArgsHold.length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Taking an edge whose arguments are in registers. -/
theorem edge_ok {fa fa' : Cfg.FAct} {a : Act} {e : Cfg.Edge} {blk : Cfg.Block} {vs : List FVal}
    {rs : List Mx.Arg} (hA : ARel gs opt FL fa a) (he : fa.edge FL e = some (fa', blk))
    (hvs : fa.evalList FL e.args = some vs) (hh : ArgsHold a.regs rs vs) :
    ∃ ρ', takeEdge a ⟨e.target, rs.map (·.reg)⟩ = some (ρ', (selBlock opt blk (blockK opt fa.fn.blocks 0 e.target)).1) ∧ ARel gs opt FL fa' { a with regs := ρ' } ∧
      fa'.fn = fa.fn ∧ fa'.callerSp = fa.callerSp ∧ (e.target, blk) ∈ fa.fn.blocks := by
  simp only [Cfg.FAct.edge, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at he
  obtain ⟨blk', hl, vs', hvs', temps, hset, rfl, rfl⟩ := he
  rw [hvs] at hvs'; cases hvs'
  have hlen := setAll_length hset
  have hrl := hh.length
  have hblk : a.fn.block e.target = some (selBlock opt blk' (blockK opt fa.fn.blocks 0 e.target)).1 := by
    rw [hA.fn]; exact selFunc_block_of_lookup (by rw [lookup_eq_block]; exact hl)
  refine ⟨seqSet a.regs (blk'.params.map fun p => tempReg p.2) (rs.map (a.regs ·.reg)), ?_, ?_, rfl, rfl,
    lookup_pair hl⟩
  · simp only [takeEdge, hblk, Option.bind_some, selBlock, List.length_map, hlen, ← hrl, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq, and_true]
    rw [List.map_map]
    exact assignParams_rev _ _ _ (by simp [hlen, hrl])
  · exact hA.update (RegsOn.setAllRegs blk'.params hA.on.regs hh.vals hset)

theorem Bnd.edge {k k' : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : FMem}
    {fa fa' : Cfg.FAct} {fterm : Cfg.Term} {fstk : List Cfg.FFrame} {blk : Cfg.Block} {l : IR.Label} {ρ' : Regs}
    (hB : Bnd gs opt FL k a code term stk m fa [] fterm fstk) (hA : ARel gs opt FL fa' { a with regs := ρ' })
    (hfn : fa'.fn = fa.fn) (hcs : fa'.callerSp = fa.callerSp) (hl : (l, blk) ∈ fa.fn.blocks) :
    Bnd gs opt FL k' { a with regs := ρ' } (selBlock opt blk k').1.body (selBlock opt blk k').1.term stk m fa' blk.body
      blk.term fstk :=
  { code := rfl
    term := rfl
    act := hA
    body := ⟨l, blk, [], hfn ▸ hl, rfl, rfl⟩
    srel := hB.srel
    sinv := hB.sinv
    ainv := hB.ainv
    out := fun h => hcs ▸ hB.out h
    mem := hB.mem }

/-- A jump. -/
theorem item_jump (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : FMem}
    {fa : Cfg.FAct} {e : Cfg.Edge} {fstk : List Cfg.FFrame} (hB : Bnd gs opt FL k a code term stk m fa [] (.jump e) fstk) :
    ItemOK gs O opt FL k a code term stk m fa [] (.jump e) fstk := by
  cases hed : fa.edge FL e with
  | none => exact .inl (silentBad_wrong (Cfg.FStep.jumpWrong hed))
  | some p =>
  obtain ⟨fa', blk⟩ := p
  have hvs : ∃ vs, fa.evalList FL e.args = some vs := by
    simp only [Cfg.FAct.edge, Option.bind_eq_bind, Option.bind_eq_some_iff] at hed
    obtain ⟨_, _, vs, hvs, _⟩ := hed; exact ⟨vs, hvs⟩
  obtain ⟨vs, hvs⟩ := hvs
  obtain ⟨lb, bb, hlb, hbt⟩ := hB.body.term_mem
  have hT : ∀ p ∈ e.args.flatMap (·.2.temps), p ∈ funcTemps fa.fn := fun p hp =>
    mem_funcTemps hlb (by
      simp only [blockTemps, List.mem_append, hbt, termTemps]; exact .inr hp)
  have hF := (fn_facts hgs hB.act.mem).2.term_fltFree hlb
  simp only [hbt, termFltFree, edgeFltFree] at hF
  obtain ⟨⟨ia, rs, k₁⟩, hsa⟩ : ∃ x, selArgs (ET opt) e.args k = x := ⟨_, rfl⟩
  obtain ⟨ρs, he, hf, -, hh, -⟩ :=
    selArgs_ok (P := selUnits O gs) (R := rsv a stk) (m := m) e.args k hB.act.on hT hF hvs
  rw [hsa] at he hf hh
  have hA : ARel gs opt FL fa { a with regs := ρs } := hB.act.withRegs (hB.act.on.regs.frame hf)
  obtain ⟨ρ', htk, hA', hfn, hcs, hl⟩ := edge_ok hA hed hvs hh
  have hsel : selTerm opt (.jump e) k = (ia, .jmp ⟨e.target, rs.map (·.reg)⟩) := by
    rw [selTerm_jump]; simp only [selEdge, hsa]
  have hterm : term = .jmp ⟨e.target, rs.map (·.reg)⟩ := by rw [hB.term, selEnd_nil, hsel]
  subst hterm
  refine .inr ⟨ρs, m, [], ?_, ?_, ⟨_, _, Step.jmp htk⟩, ?_⟩
  · rw [hB.code]; simp [stut, selRest_nil, hsel]
  · simpa [stut, hsel] using he
  · intro l' t' hs
    cases hs with
    | jmp htk' =>
      rw [htk] at htk'; cases htk'
      exact ⟨_, _, Plus.single' (l := none) (Cfg.FStep.jump hed), (R.bnd (hB.edge hA' hfn hcs hl)).rs⟩

theorem execs_nil_inv {P : List Mx.Unit} {R : Nat → Bool} {a : Act} {m : FMem} {ρ : Regs} {m' : FMem}
    (h : execs P FL R a m [] = .ok (ρ, m')) : ρ = a.regs ∧ m' = m := by
  simp only [execs] at h; cases h; exact ⟨rfl, rfl⟩

/-- A branch: its condition's tile, then `Mx.br` on the condition's
register; the edges' arguments are temporaries' registers. -/
theorem item_branch (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : FMem} {fa : Cfg.FAct} {w : Bits} {sg : Bool} {c : Expr (.int w sg)}
    {t f : Cfg.Edge} {fstk : List Cfg.FFrame} (hB : Bnd gs opt FL k a code term stk m fa [] (.branch c t f) fstk) :
    ItemOK gs O opt FL k a code term stk m fa [] (.branch c t f) fstk := by
  cases hv : fa.eval FL c with
  | none => exact .inl (silentBad_wrong (Cfg.FStep.branchWrong (.inl hv)))
  | some v =>
  cases hed : fa.edge FL (if v ≠ 0 then t else f) with
  | none => exact .inl (silentBad_wrong (Cfg.FStep.branchWrong (.inr ⟨v, hv, hed⟩)))
  | some p =>
  obtain ⟨fa', blk⟩ := p
  obtain ⟨lb, bb, hlb, hbt⟩ := hB.body.term_mem
  have hx := (fn_facts hgs hB.act.mem).2.terms _ hlb
  simp only [hbt, termExtra, Bool.and_eq_true] at hx
  have hmem : ∀ p ∈ termTemps (.branch c t f), p ∈ funcTemps fa.fn := fun p hp =>
    mem_funcTemps hlb (by simp only [blockTemps, List.mem_append, hbt]; exact .inr hp)
  have hcT : ∀ p ∈ c.temps, p ∈ funcTemps fa.fn := fun p hp =>
    hmem p (by simp only [termTemps, List.mem_append]; exact .inl (.inl hp))
  have hF := (fn_facts hgs hB.act.mem).2.term_fltFree hlb
  simp only [hbt, termFltFree, edgeFltFree, Bool.and_eq_true] at hF
  have ht0 := toReg_ok (exprTile_on (opt := opt) (P := selUnits O gs) (R := rsv a stk) (m := m) hB.act.on hcT hv k)
  obtain ⟨⟨ic, rc, k₁⟩, ht⟩ : ∃ x, toReg (ET opt _ c k) = x := ⟨_, rfl⟩
  simp only [toRegT, ht] at ht0
  obtain ⟨ρs, he, hval, hf, -, -⟩ := ht0
  have hA : ARel gs opt FL fa { a with regs := ρs } := hB.act.withRegs (hB.act.on.regs.frame hf)
  have htT := selArgs_temps opt t.args k₁ hx.1
  have hfT := selArgs_temps opt f.args k₁ hx.2
  let sel : Cfg.Edge → Mx.Edge := fun e => ⟨e.target, (selArgs (ET opt) e.args k₁).2.1.map (·.reg)⟩
  have hsel : selTerm opt (.branch c t f) k = (ic, .br w .ne rc (.imm 0) (sel t) (sel f)) := by
    rw [selTerm_branch]; simp only [selEdge, ht]
    obtain ⟨⟨it, rt, kt⟩, hst⟩ : ∃ x, selArgs (ET opt) t.args k₁ = x := ⟨_, rfl⟩
    obtain ⟨⟨iF, rf, kf⟩, hsf⟩ : ∃ x, selArgs (ET opt) f.args k₁ = x := ⟨_, rfl⟩
    rw [hst] at htT; obtain ⟨rfl, rfl⟩ := htT
    rw [hsf] at hfT; obtain ⟨rfl, rfl⟩ := hfT
    simp only [hst, hsf, sel, List.append_nil]
  have hterm : term = .br w .ne rc (.imm 0) (sel t) (sel f) := by rw [hB.term, selEnd_nil, hsel]
  subst hterm
  -- The edge taken.
  have hchoose : (if Cond.ne.eval (low w (({ a with regs := ρs } : Act).regs rc)) (low w 0) then sel t else sel f) =
      sel (if v ≠ 0 then t else f) := by
    have : low w (ρs rc) = v := hval
    simp only [this]
    by_cases h0 : v = 0
    · subst h0; simp [Cond.eval, low]
    · have : (v != low w 0) = true := by
        have h00 : BitVec.setWidth w.n (0 : BitVec 64) = 0 := by simp
        simp only [low, h00, bne_iff_ne, ne_eq]; exact h0
      simp only [Cond.eval, this, ↓reduceIte, ne_eq, h0, not_false_eq_true]
  have hvs : ∃ vs, fa.evalList FL (if v ≠ 0 then t else f).args = some vs := by
    simp only [Cfg.FAct.edge, Option.bind_eq_bind, Option.bind_eq_some_iff] at hed
    obtain ⟨_, _, vs, hvs, _⟩ := hed; exact ⟨vs, hvs⟩
  obtain ⟨vs, hvs⟩ := hvs
  have heT : ∀ p ∈ (if v ≠ 0 then t else f).args.flatMap (·.2.temps), p ∈ funcTemps fa.fn := by
    intro p hp
    apply hmem
    simp only [termTemps, List.mem_append]
    split at hp
    · exact .inl (.inr hp)
    · exact .inr hp
  have hsT : (selArgs (ET opt) (if v ≠ 0 then t else f).args k₁).1 = [] := by split <;> simp [htT, hfT]
  obtain ⟨ρ'', he'', -, -, hh, -⟩ := selArgs_ok (P := selUnits O gs) (R := rsv a stk) (m := m)
    (if v ≠ 0 then t else f).args (a := { a with regs := ρs }) k₁ hA.on (heT)
    (by split; exact hF.1.2; exact hF.2) hvs
  rw [hsT] at he''
  rw [(execs_nil_inv he'').1] at hh
  obtain ⟨ρ', htk, hA', hfn, hcs, hl⟩ := edge_ok hA hed hvs hh
  have hread : readOp FL (fun z => ({ a with regs := ρs } : Act).reserved z || stkReserved stk z)
      { a with regs := ρs } m w (.imm 0) = .ok 0 := rfl
  have htk' : takeEdge { a with regs := ρs }
      (if Cond.ne.eval (low w (({ a with regs := ρs } : Act).regs rc)) (low w 0) then sel t else sel f) =
      some (ρ', (selBlock opt blk (blockK opt fa.fn.blocks 0 (if v ≠ 0 then t else f).target)).1) := by
      rw [hchoose]; exact htk
  refine .inr ⟨ρs, m, [], ?_, ?_, ⟨_, _, Step.br hread htk'⟩, ?_⟩
  · rw [hB.code]; simp [stut, selRest_nil, hsel]
  · simpa [stut, hsel] using he
  · intro l' t' hs
    cases hs with
    | br hr htk'' =>
      rw [hread] at hr; cases hr
      rw [htk'] at htk''; cases htk''
      exact ⟨_, _, Plus.single' (l := none) (Cfg.FStep.branch hv hed), (R.bnd (hB.edge hA' hfn hcs hl)).rs⟩
    | brWrong hr => rw [hread] at hr; cases hr

theorem low_setWidth (w : Bits) (x : BitVec w.n) : low w (x.setWidth 64) = x := by
  have : w.n ≤ 64 := by cases w <;> decide
  simp only [low]; rw [BitVec.setWidth_setWidth_of_le x this, BitVec.setWidth_eq]

theorem resultIn_exists (ρ0 : Regs) :
    ∀ (ret : Option (Bits × Bool × Option VReg)) (v : Option C.AbiVal), ∃ ρ, ResultIn ρ0 ρ ret v
  | none, _ => ⟨ρ0, rfl⟩
  | some (_, _, none), _ => ⟨ρ0, rfl⟩
  | some (w, fl, some r), v => by
      by_cases h : ∃ x : BitVec w.n, v = some (Mx.abiOf fl w x)
      · obtain ⟨x, rfl⟩ := h
        refine ⟨ρ0.set r (x.setWidth 64), _, rfl, fun x' h' => ?_⟩
        have hx : x = x' := by cases fl <;> simpa [Mx.abiOf] using h'
        subst hx; exact low_setWidth w x
      · exact ⟨ρ0.set r 0, 0, rfl, fun x' h' => (h ⟨x', h'⟩).elim⟩

/-- A return value in registers. -/
def RetHold (ρ : Regs) : Option (Bits × VReg) → Option FVal → Prop
  | none, none => True
  | some (w, r), some ⟨t, x⟩ => w = width t ∧ t.isFlt = false ∧ low (width t) (ρ r) = toW x
  | _, _ => False

theorem RetHold.abi {ρ : Regs} : ∀ {mv : Option (Bits × VReg)} {r : Option FVal}, RetHold ρ mv r →
    mv.map (fun (w, r) => C.AbiVal.mk w.n (low w (ρ r))) = r.map Cfg.FVal.abi
  | none, none, _ => rfl
  | some (w, rr), some ⟨t, x⟩, ⟨h1, h0, h2⟩ => by
      subst h1; simp only [Option.map_some, Option.some.injEq]; exact abi_eq h0 _ _ h2
  | none, some _, h | some _, none, h => h.elim

theorem ret_regs {S : List (Nat × Sty)} {ρs ρc ρ : Regs} {mv : Option (Bits × VReg)} {r : Option FVal}
    {env temps : FTemps} {dst : Option ATemp} {fret : Option Sty} (hfd : ∀ d, dst = some d → fret = some d.1)
    (hret : RetHold ρs mv r) (hset : Cfg.setDst env dst r = some temps)
    (hres : ResultIn ρc ρ (selDst fret dst) (mv.map fun (w, r) => C.AbiVal.mk w.n (low w (ρs r))))
    (hon : RegsOn S (ofFTemps env) ρc) : RegsOn S (ofFTemps temps) ρ := by
  cases dst with
  | none =>
    simp only [Cfg.setDst, Option.some.injEq] at hset; subst hset
    cases fret <;> (simp only [selDst, Option.map, ResultIn] at hres; subst hres; exact hon)
  | some d =>
    obtain ⟨t', x'⟩ := d
    rw [hfd _ rfl] at hres
    cases r with
    | none => simp [Cfg.setDst] at hset
    | some rv =>
      obtain ⟨t, x⟩ := rv
      simp only [Cfg.setDst] at hset
      split at hset
      · rename_i h; subst h
        simp only [Option.some.injEq] at hset; subst hset
        cases mv with
        | none => exact hret.elim
        | some p =>
          obtain ⟨w, rr⟩ := p
          obtain ⟨h1, h0, h2⟩ := hret
          subst h1
          obtain ⟨y, rfl, hy⟩ := hres
          exact hon.setFull x' x y ((hy _ (by simp [Mx.abiOf, h0])).trans h2)
      · cases hset

theorem ret_code (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : FMem}
    {fa : Cfg.FAct} {v : Option AExpr} {fstk : List Cfg.FFrame}
    (hB : Bnd gs opt FL k a code term stk m fa [] (.ret v) fstk) {r : Option FVal}
    (hr : (v.map fun e => (fa.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> r) :
    ∃ ρs mv, (selTerm opt (.ret v) k).2 = .ret mv ∧
      execs (selUnits O gs) FL (rsv a stk) a m (selTerm opt (.ret v) k).1 = .ok (ρs, m) ∧
      RegsOn (funcTemps fa.fn) (ofFTemps fa.temps) ρs ∧ RetHold ρs mv r := by
  cases v with
  | none =>
    cases r with
    | none => exact ⟨a.regs, none, rfl, rfl, hB.act.on.regs, trivial⟩
    | some _ => simp at hr
  | some e =>
    obtain ⟨t, e⟩ := e
    obtain ⟨lb, bb, hlb, hbt⟩ := hB.body.term_mem
    have heT : ∀ p ∈ e.temps, p ∈ funcTemps fa.fn := fun p hp =>
      mem_funcTemps hlb (by simp only [blockTemps, List.mem_append, hbt, termTemps]; exact .inr hp)
    cases he : fa.eval FL e with
    | none => cases r <;> simp [he] at hr
    | some x =>
      cases r with
      | none => simp [he] at hr
      | some rv =>
        simp only [he, Option.map_some, Option.map_eq_map, Option.map_some, Option.some.injEq] at hr
        subst hr
        have hF := (fn_facts hgs hB.act.mem).2.term_fltFree hlb
        simp only [hbt, termFltFree, Option.all_some, aexprFltFree, Bool.and_eq_true, Bool.not_eq_true'] at hF
        have ht0 := toReg_ok (exprTile_on (opt := opt) (P := selUnits O gs) (R := rsv a stk) (m := m) hB.act.on heT he k)
        obtain ⟨⟨ie, rr, k₁⟩, ht⟩ : ∃ x, toReg (ET opt _ e k) = x := ⟨_, rfl⟩
        simp only [toRegT, ht] at ht0
        obtain ⟨ρs, hex, hval, hf, -, -⟩ := ht0
        refine ⟨ρs, some (width t, rr), by simp [selTerm_ret, ht],
          by simpa [selTerm_ret, ht] using hex, hB.act.on.regs.frame hf, rfl, hF.1, hval⟩

/-- The destination of a `ret none` of a non-`void` function: any bits
of the return type, as `Mx` leaves them in the register. -/
theorem missing_regs {S : List (Nat × Sty)} {ρc ρ : Regs} {env : FTemps} {dst : Option ATemp} {t : Sty}
    {x0 : BitVec t.width} {fret : Option Sty} (hfd : ∀ d, dst = some d → fret = some d.1)
    (hs : (Cfg.setDst env dst (some ⟨t, x0⟩)).isSome)
    (hres : ResultIn ρc ρ (selDst fret dst) none) (hon : RegsOn S (ofFTemps env) ρc) :
    ∃ x temps, Cfg.setDst env dst (some ⟨t, x⟩) = some temps ∧ RegsOn S (ofFTemps temps) ρ := by
  cases dst with
  | none =>
    cases fret <;> (simp only [selDst, Option.map, ResultIn] at hres; subst hres; exact ⟨x0, env, rfl, hon⟩)
  | some d =>
    obtain ⟨t', z⟩ := d
    rw [hfd _ rfl] at hres
    simp only [Cfg.setDst] at hs
    split at hs
    · rename_i h; subst h
      obtain ⟨y, rfl, -⟩ := hres
      exact ⟨ofW (low (width t) y), _, by simp [Cfg.setDst], hon.setFull z _ y (toW_ofW _).symm⟩
    · cases hs

theorem missing_abi (t : Sty) (hf : t.isFlt = false) (y : BitVec (width t).n) :
    C.AbiVal.mk (width t).n y = Cfg.FVal.abi ⟨t, ofW y⟩ := by
  have h := abi_eq (t := t) hf (y.setWidth 64) (ofW y) (by rw [low_setWidth, toW_ofW])
  rwa [low_setWidth] at h

/-- A `ret none` of a non-`void` function. -/
theorem item_ret_missing (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : FMem}
    {fa : Cfg.FAct} {fstk : List Cfg.FFrame} {t : Sty} (ht : fa.fn.sig.ret = some t)
    (hB : Bnd gs opt FL k a code term stk m fa [] (.ret none) fstk) :
    ItemOK gs O opt FL k a code term stk m fa [] (.ret none) fstk := by
  have hat : a.fn.sig.ret = some t := by rw [hB.act.fn]; exact ht
  by_cases hgood : ¬ ∃ t x, (none : Option AExpr) = none ∧ fa.fn.sig.ret = some t ∧
      ∀ c dst rest term stk', fstk = .internal c dst rest term :: stk' →
        (Cfg.setDst c.temps dst (some ⟨t, x⟩)).isSome
  · refine .inl (silentBad_wrong (Cfg.FStep.retWrong ?_ hgood))
    rintro ⟨r, hr, hsig, -⟩
    cases r with
    | none => rw [ht] at hsig; cases hsig
    | some _ => simp at hr
  obtain ⟨t₁, x0, -, ht₁, hset⟩ := Classical.not_not.mp hgood
  rw [ht] at ht₁; cases ht₁
  have hterm : term = .ret none := by rw [hB.term]; rfl
  subst hterm
  have hfm : ∀ {m'}, FrameMem a.sp a.base m m' → FrameMem fa.sp fa.base m m' := fun h => by
    rw [← hB.act.sp, ← hB.act.on.base]; exact h
  refine .inr ⟨a.regs, m, [], by rw [hB.code]; simp [stut, selRest_nil, selTerm_retNone], by simp [stut, selTerm_retNone]; rfl, ?_, ?_⟩
  · cases stk with
    | nil => exact ⟨_, _, Step.retOutMissing (y := 0) (m' := m) (fun _ _ _ _ _ h => by cases h) hat
        (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)⟩
    | cons fr stk' =>
      cases fr with
      | internal c ret is t =>
        obtain ⟨ρ, hρ⟩ := resultIn_exists c.regs ret none
        exact ⟨_, _, Step.retInt (m' := m) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) hρ⟩
      | pending c ret is t =>
        exact ⟨_, _, Step.retOutMissing (y := 0) (m' := m) (fun _ _ _ _ _ h => by cases h) hat
          (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)⟩
  · intro l' t' hs
    cases hs with
    | @retInt _ _ _ _ cc _ _ _ _ _ hfm' hρ =>
      have hsr := hB.srel
      have hsi := hB.sinv
      cases hsr with
      | cons hfr hrest hout =>
        cases hfr with
        | @internal optc kc c' fc dst _ rest fterm' hc hbody hfd =>
          obtain ⟨x, temps, htemps, hregs⟩ := missing_regs hfd (hset fc dst rest fterm' _ rfl) hρ hc.on.regs
          refine ⟨_, _, Plus.single' (l := none) (Cfg.FStep.retInternalMissing ht (hfm hfm') htemps),
            R.rs <| R.bnd (opt := optc) (k := kc) (a := { cc with regs := _, heap := a.heap }) ?_⟩
          exact { code := rfl, term := rfl, act := hc.updateH hregs hB.act.heap, body := hbody, srel := hrest,
                  sinv := hsi.2, ainv := hsi.1, out := hout, mem := hB.mem.dom (frameMem_dom hfm') }
    | retOut _ hv _ => rw [hv rfl] at hat; cases hat
    | @retOutMissing _ t₂ y _ _ m2 _ hni ht₂ hfm' hsn =>
      rw [hat] at ht₂; cases ht₂
      have hnot : Cfg.NotInternal fstk := hB.srel.notInt.mp hni
      have hcs : a.outSP = fa.callerSp := hB.out hnot
      obtain ⟨hnest, htop⟩ := hB.ainv.2 hni
      refine ⟨0, .wait fstk m2 fa.callerSp fa.heap, ?_, ?_⟩
      · have hfl := (fn_facts hgs hB.act.mem).2.ret_fltFree ht
        simp only [Mx.abiOf, hfl, Bool.false_eq_true, ↓reduceIte]
        rw [missing_abi _ hfl]
        exact Plus.single' (l := some _) (Cfg.FStep.retOutMissing hnot ht (hfm hfm')
          (by rw [Cfg.SnapAt, ← hB.srel.reserved, ← hcs]; exact hsn))
      · rw [← hcs]
        exact R.rs <| R.wait hB.srel hB.sinv hnot hnest htop (hB.mem.dom (frameMem_dom hfm')) hB.act.heap

/-- A return. -/
theorem item_ret (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : FMem}
    {fa : Cfg.FAct} {v : Option AExpr} {fstk : List Cfg.FFrame}
    (hB : Bnd gs opt FL k a code term stk m fa [] (.ret v) fstk) :
    ItemOK gs O opt FL k a code term stk m fa [] (.ret v) fstk := by
  by_cases hmiss : v = none ∧ ∃ t, fa.fn.sig.ret = some t
  · obtain ⟨rfl, t, ht⟩ := hmiss
    exact item_ret_missing hgs ht hB
  by_cases hgood : ¬ ∃ r, (v.map fun e => (fa.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> r ∧
      (r.map (·.1)) = fa.fn.sig.ret ∧ ∀ c dst rest term stk', fstk = .internal c dst rest term :: stk' →
        (Cfg.setDst c.temps dst r).isSome
  · exact .inl (silentBad_wrong (Cfg.FStep.retWrong hgood fun ⟨t, _, hv, ht, _⟩ => hmiss ⟨hv, t, ht⟩))
  obtain ⟨r, hr, hsig, hset⟩ := Classical.not_not.mp hgood
  obtain ⟨ρs, mv, hmv, he, hon, hret⟩ := ret_code hgs hB hr
  have hA := hB.act.withRegs hon
  have hterm : term = .ret mv := by rw [hB.term, selEnd_nil, hmv]
  subst hterm
  have hrf : ({ a with regs := ρs } : Act).fn.rflt = false := by
    show a.fn.rflt = false
    rw [hB.act.fn]
    cases hr' : fa.fn.sig.ret with
    | none => simp [Mx.Func.rflt, selFunc, hr']
    | some t => simp [Mx.Func.rflt, selFunc, hr', (fn_facts hgs hB.act.mem).2.ret_fltFree hr']
  have hmk : (mv.map fun (w, r) => Mx.abiOf ({ a with regs := ρs } : Act).fn.rflt w (low w (ρs r))) =
      mv.map fun (w, r) => C.AbiVal.mk w.n (low w (ρs r)) := by rw [hrf]; rfl
  have hab := hret.abi
  have hfm : ∀ {m'}, FrameMem ({ a with regs := ρs } : Act).sp ({ a with regs := ρs } : Act).base m m' →
      FrameMem fa.sp fa.base m m' := fun h => by rw [← hA.sp, ← hA.on.base]; exact h
  have hvoid : mv = none → ({ a with regs := ρs } : Act).fn.sig.ret = none := by
    rintro rfl
    cases r with
    | none => show a.fn.sig.ret = none; rw [hB.act.fn]; exact hsig.symm
    | some _ => exact hret.elim
  refine .inr ⟨ρs, m, [], by rw [hB.code]; simp [stut, selRest_nil], by simpa [stut] using he, ?_, ?_⟩
  · cases stk with
    | nil => exact ⟨_, _, Step.retOut (m' := m) (fun _ _ _ _ _ h => by cases h) hvoid
        (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)⟩
    | cons fr stk' =>
      cases fr with
      | internal c ret is t =>
        exact ⟨_, _, Step.retInt (m' := m) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
          (resultIn_exists c.regs ret _).choose_spec⟩
      | pending c ret is t =>
        exact ⟨_, _, Step.retOut (m' := m) (fun _ _ _ _ _ h => by cases h) hvoid
          (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)⟩
  · intro l' t' hs
    cases hs with
    | @retInt _ _ _ _ cc _ _ _ _ _ hfm' hρ =>
      have hsr := hB.srel
      have hsi := hB.sinv
      cases hsr with
      | cons hfr hrest hout =>
        cases hfr with
        | @internal optc kc c' fc dst _ rest fterm' hc hbody hfd =>
          have hs' := hset fc dst rest fterm' _ rfl
          obtain ⟨temps, htemps⟩ := Option.isSome_iff_exists.mp hs'
          rw [hmk] at hρ
          have hregs := ret_regs hfd hret htemps hρ hc.on.regs
          refine ⟨_, _, Plus.single' (l := none) (Cfg.FStep.retInternal hr hsig (hfm hfm') htemps),
            R.rs <| R.bnd (opt := optc) (k := kc) (a := { cc with regs := _, heap := a.heap }) ?_⟩
          exact { code := rfl, term := rfl, act := hc.updateH hregs hA.heap, body := hbody, srel := hrest,
                  sinv := hsi.2, ainv := hsi.1, out := hout, mem := hB.mem.dom (frameMem_dom hfm') }
    | retOutMissing _ ht _ => rw [hvoid rfl] at ht; cases ht
    | @retOut _ _ _ _ m2 _ hni _ hfm' hsn =>
      have hnot : Cfg.NotInternal fstk := hB.srel.notInt.mp hni
      have hcs : a.outSP = fa.callerSp := hB.out hnot
      obtain ⟨hnest, htop⟩ := hB.ainv.2 hni
      refine ⟨0, .wait fstk m2 fa.callerSp fa.heap, ?_, ?_⟩
      · rw [hmk, hab]; exact Plus.single' (l := some _) (Cfg.FStep.retOut hnot hr hsig (hfm hfm')
          (by rw [Cfg.SnapAt, ← hB.srel.reserved, ← hcs]; exact hsn))
      · rw [← hcs]
        exact R.rs <| R.wait hB.srel hB.sinv hnot hnest htop (hB.mem.dom (frameMem_dom hfm')) hA.heap


/-- A trap. -/
theorem item_trap {k : Nat} {a : Act} {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : FMem}
    {fa : Cfg.FAct} {fstk : List Cfg.FFrame} (hB : Bnd gs opt FL k a code term stk m fa [] .trap fstk) :
    ItemOK gs O opt FL k a code term stk m fa [] .trap fstk := by
  have hterm : term = .trap := by rw [hB.term]; rfl
  subst hterm
  refine .inr ⟨a.regs, m, [], by rw [hB.code]; simp [stut, selRest_nil, selTerm_trap], by simp [stut, selTerm_trap]; rfl,
    ⟨_, _, Step.trap⟩, ?_⟩
  intro l' t' hs
  cases hs
  exact ⟨0, _, Plus.single' (l := none) Cfg.FStep.trap, R.trapped.rs⟩

end

end VerifiedCC.Backend.X64.Select
