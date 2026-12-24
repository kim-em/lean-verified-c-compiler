/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.Gcd
import TrackerTheorems.Logic.CallOp
import TrackerTheorems.Logic.Internal

/-!
# The calls of `gcd` and `lcm`

* A call of `gcd` with two `unsigned long` arguments below `2 ^ 64`
  meets the generic callee interface, returning `Nat.gcd x y`
  (`gcdCallee`, from `gcdSpecOK`). Both functions are defined without a
  prototype (C17 6.9.1p13, an identifier list); the call converts each
  argument by the default argument promotions (6.5.2.2p6), which leave
  an `unsigned long` as it is, and its type is the parameter's.
* `lcm`'s `return a / gcd(a, b) * b;` returns `Nat.lcm x y` for `x ≥ 1`
  and `Nat.lcm x y < 2 ^ 64` (`lcmSpec`): the division is exact
  (`Nat.gcd_dvd_left`, 6.5.5p6) and the product is the least common
  multiple, below `2 ^ 64`, so the multiplication does not wrap
  (6.2.5p9). A call of `lcm` meets the callee interface too
  (`lcmCallee`).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- What the proofs of the calls use of the link, for the unit `u` and
the blocks `bg` and `bl` of `gcd` and `lcm`. -/
structure GLink (L : Linked) (u : Nat) (bg bl : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  gDefn : L.funDefIn u "gcd" = some (gDecl, gBody)
  lDefn : L.funDefIn u "lcm" = some (lDecl, lBody)
  compat : L.CompatTy u u (.function gFty) (.function gFty)
  argCompat : L.CompatTy u u (.int .ulong) (.int .ulong)
  gResolve : L.resolve u "gcd" = some bg
  lResolve : L.resolve u "lcm" = some bl

/-- The blocks of `gcd` and `lcm`, live, in `m`. -/
abbrev GBlocks (u : Nat) (bg bl : BlockId) (m : Mem) : Prop :=
  (∃ blk, m.blocks bg = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "gcd") ∧
    ∃ blk, m.blocks bl = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "lcm"

theorem GBlocks.keeps {u : Nat} {bg bl : BlockId} {m M : Mem} (h : GBlocks u bg bl m) (hf : Mem.Fresh m)
    (hk : Keeps m M) : GBlocks u bg bl M := by
  obtain ⟨⟨blk, hb, ha, hkd⟩, ⟨blk', hb', ha', hkd'⟩⟩ := h
  exact ⟨⟨blk, hk.blocks_of hf hb, ha, hkd⟩, ⟨blk', hk.blocks_of hf hb', ha', hkd'⟩⟩

theorem GBlocks.pushed {u : Nat} {bg bl : BlockId} {m M : Mem} {k : Nat} (h : GBlocks u bg bl m) (hf : Mem.Fresh m)
    (hp : Pushed m M k) : GBlocks u bg bl M := by
  have hlt : ∀ {b blk}, m.blocks b = some blk → b < m.next := fun {b _} hb =>
    Nat.lt_of_not_le fun h' => by rw [hf b h'] at hb; cases hb
  obtain ⟨⟨blk, hb, ha, hkd⟩, ⟨blk', hb', ha', hkd'⟩⟩ := h
  exact ⟨⟨blk, by rw [hp.old _ (hlt hb), hb], ha, hkd⟩, ⟨blk', by rw [hp.old _ (hlt hb'), hb'], ha', hkd'⟩⟩

section
variable {L : Linked} {u bg bl : Nat}

/-- A call step of an expression with a ready call of `gcd` or `lcm`
(`d`, `body`) with two `unsigned long` arguments below `2 ^ 64`. -/
theorem callStep_gl (hL : GLink L u bg bl) {E : EnvSpec} {log : List Event} {a : Act} (ha : a.unit = u)
    {m : Mem} {b : BlockId} {sym : String} {d : FunctionDecl} {body : FunctionBody} {blk : Block}
    (hblk : m.blocks b = some blk) (hal : blk.alive = true) (hkd : blk.kind = .function (some u) sym)
    (hdef : L.funDefIn u sym = some (d, body)) (hdv : d.type.variadic = false) (hdt : d.type = gFty)
    (hknr : body.knr = true) (hvp : hasVolParam body = false)
    (hinc : body.params.toList.map (·.incoming.ty.nonAtomic) = [.int .ulong, .int .ulong])
    {a' : Act} {m' : Mem} {bs : List BlockId} {x y : Nat}
    (hbind : BindParams L (Act.start u d body) m body.params.toList [.int (x : Int), .int (y : Int)] a' m' bs)
    {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr} {gen : Bool}
    {ty : QualType} {kids : List RExpr} {xx e' : RExpr} {fps : List Footprint}
    (hplug : Plug r (.op (.call fn args gFty gen) ty kids) xx e')
    (hv : valsOf kids = some (.ptr (.blk b 0 .whole) :: [.int (x : Int), .int (y : Int)], fps))
    (hfps : ∀ f ∈ fps, Reads f) (hty : args.toList.map (·.ty.ty) = [.int .ulong, .int .ulong]) :
    ∃ s, CallStep L E log r c k a stk m none s := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  have hc : L.CompatTy a.unit u (.int .ulong) (.int .ulong) := by rw [ha]; exact hL.argCompat
  refine ⟨_, .internal hp' hv (noConflict_reads hfps) rfl hblk hal hkd hdef hdv
    (by rw [ha, hdt]; exact hL.compat) ?_ ?_ hvp (by rw [hdt]; rfl) hbind⟩
  · rw [hty, hinc, hknr]
    exact .cons (.inl hc) (.cons (.inl hc) .nil)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [Passable, Val.Indet]

/-- **A call of `gcd` returns `Nat.gcd x y`**, as the generic callee
interface says (`CalleeSpec`), from an activation of unit `u`, with two
argument expressions of type `unsigned long` of values `x` and `y`
below `2 ^ 64`, `gcd`'s block live. -/
theorem gcdCallee (hL : GLink L u bg bl) (E : EnvSpec) (log : List Event) {a : Act} (ha : a.unit = u)
    {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) {es : Array Ast.Expr}
    (hty : es.toList.map (·.ty.ty) = [.int .ulong, .int .ulong]) :
    CalleeSpec L E log a (GBlocks u bg bl) bg es gFty [.int (x : Int), .int (y : Int)]
      (.int ((Nat.gcd x y : Nat) : Int)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "gcd", gDecl, gBody, hkd, hL.gDefn, gDecl_variadic, gBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    obtain ⟨⟨blk, hblk, hal, hkd⟩, -⟩ := hI
    refine callStep_gl hL ha hblk hal hkd hL.gDefn gDecl_variadic gDecl_type gBody_knr gBody_hasVolParam
      gBody_incoming (bindParams_g hL.target hx hy hs) hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.gDefn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_g_inv hL.target hx hy hbind
    refine gcdSpecOK (u := u) hL.target x y hx hy _ log _ hok fun k m₂ a' hfn hK hokF => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact gDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hK hokF hpr
end

/-! ### `lcm` -/

theorem lcm_eq {x y : Nat} : x / Nat.gcd x y * y = Nat.lcm x y := by
  rw [Nat.lcm, Nat.div_mul_right_comm (Nat.gcd_dvd_left x y)]

section
variable {L : Linked} {E : EnvSpec} {u bg bl : Nat}

/-- **`lcm(x, y)` returns `Nat.lcm x y`** (module documentation): from
`lcm`'s entry, its parameters bound on the caller's sound `m` with
`gcd`'s and `lcm`'s blocks live to `x ≥ 1` and `y` below `2 ^ 64` with
`Nat.lcm x y < 2 ^ 64`, a silent segment to its return of the value, in
a memory that, once the frame's blocks die, keeps `m` and is sound. -/
theorem lcmSpec [E.PreTrue] (hL : GLink L u bg bl) {Q : State → Prop} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hx1 : 0 < x) (hl : Nat.lcm x y < 2 ^ 64) (m : Mem) (log : List Event) (stk : List Frame) (hok : MemOK m)
    (hgb : GBlocks u bg bl m)
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = lDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (Nat.lcm x y : Nat)) k a' stk m₂)) :
    Exec L E log Q (.stmt lBody.body (.endBlock (List.range' m.next 2) .stop) (lAct u m.next) stk
      (lEntry L u m x y)) := by
  have hT := hL.target
  obtain ⟨hE, hEn, hca, hcb⟩ := lEntry_facts (u := u) hT hx hy m
  have hokE : MemOK (lEntry L u m x y) := MemOK.pushArgs (lArgs_fit hT hx hy) hok
  obtain ⟨fT, pT, lv, lf, la, lg, l, hbody⟩ := lBody_body
  rw [hbody]
  refine exec_block_nil (exec_nullSeq (only_retSome.exec ?_))
  have hgb' : GBlocks u bg bl (lEntry L u m x y) := hgb.pushed hok.fresh hE
  have hda : declVol ⟨L, lAct u m.next⟩ (.local "a") = false := lAct_declVol (.inl rfl)
  have hdb : declVol ⟨L, lAct u m.next⟩ (.local "b") = false := lAct_declVol (.inr rfl)
  have hg0 : Nat.gcd x y ≠ 0 := by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
  have hdvd : (x : Int) / (Nat.gcd x y : Int) = ((x / Nat.gcd x y : Nat) : Int) := by push_cast; rfl
  have hcs := gcdCallee hL E log (a := lAct u m.next) (by simp [Act.bind, bindFrom, Act.start]) hx hy
    (es := #[rdU "a" la[0]! la[1]!, rdU "b" la[2]! la[3]!]) rfl
  refine Exec.bind (exec_opCallQ (z := ((x / Nat.gcd x y : Nat) : Int)) (z₂ := (Nat.lcm x y : Int)) notAsm_ret hcs
    (fun M hK _ => hgb'.keeps hokE.fresh hK) hokE (show L.resolve u "gcd" = some bg from by
      simpa [refBlock, Act.bind, bindFrom, Act.start] using hL.gResolve) ?_ rfl
    (pv_rdU hT lAct_a hda hca l[0]! l[1]!) ?_ rfl (pv_rdU hT lAct_b hdb hcb l[3]! l[4]!) ?_) ?_
  · simp only [argVals, argVal, pv_rdU hT lAct_a hda hca, pv_rdU hT lAct_b hdb hcb]
  · show (if ((Nat.gcd x y : Nat) : Int) = 0 then none else if false then _ else some ((x : Int) / (Nat.gcd x y : Int))) = _
    have hg0' : ((Nat.gcd x y : Nat) : Int) ≠ 0 := by exact_mod_cast hg0
    simp only [hg0', ite_false, Bool.false_eq_true, hdvd]
  · show some (wrapU 64 (((x / Nat.gcd x y : Nat) : Int) * (y : Int))) = _
    rw [← Int.natCast_mul, lcm_eq, wrapU_of_lt (by omega) (by exact_mod_cast hl)]
  · rintro _ ⟨M, fp, hK, hokM, rfl⟩
    refine only_retV.exec (hk _ M _ (by simp [Act.bind, bindFrom, Act.start]) ?_ ?_)
    · have hsc : M.freeAll (Cont.seq [] (.endBlock [] (.endBlock (List.range' m.next 2) .stop))).scopes =
          M.freeAll (List.range' m.next 2) := by simp [Cont.scopes]
      rw [hsc]; exact Keeps.callN hok.fresh hE hK
    · have hsc : M.freeAll (Cont.seq [] (.endBlock [] (.endBlock (List.range' m.next 2) .stop))).scopes =
          M.freeAll (List.range' m.next 2) := by simp [Cont.scopes]
      rw [hsc]
      have hca' : cellVal M m.next 8 false 8 = some (x : Int) := by
        rw [hK.cellVal (b := m.next) (Nat.lt_of_lt_of_eq (by simp : m.next < m.next + 2) hEn.symm) 8 false 8]; exact hca
      have hcb' : cellVal M (m.next + 1) 8 false 8 = some (y : Int) := by
        rw [hK.cellVal (b := m.next + 1) (Nat.lt_of_lt_of_eq (by simp : m.next + 1 < m.next + 2) hEn.symm) 8 false 8]; exact hcb
      obtain ⟨blk, hb, hc⟩ := cellAt_of_cellVal hca'
      obtain ⟨blk', hb', hc'⟩ := cellAt_of_cellVal hcb'
      have e : List.range' m.next 2 = [m.next, m.next + 1] := by simp [List.range']
      rw [e]
      exact hokM.freeAll_two hb hc.2.1 hb' hc'.2.1 (by bomega)
/-- **A call of `lcm` returns `Nat.lcm x y`**, as the generic callee
interface says (`CalleeSpec`), from an activation of unit `u`, with two
argument expressions of type `unsigned long` of values `x ≥ 1` and `y`
below `2 ^ 64` with `Nat.lcm x y < 2 ^ 64`, the blocks of `gcd` and
`lcm` live. -/
theorem lcmCallee [E.PreTrue] (hL : GLink L u bg bl) (log : List Event) {a : Act} (ha : a.unit = u)
    {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hx1 : 0 < x) (hl : Nat.lcm x y < 2 ^ 64)
    {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = [.int .ulong, .int .ulong]) :
    CalleeSpec L E log a (GBlocks u bg bl) bl es gFty [.int (x : Int), .int (y : Int)]
      (.int ((Nat.lcm x y : Nat) : Int)) where
  internal hok hI hb := by
    obtain ⟨-, ⟨blk', hb', -, hkd⟩⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "lcm", lDecl, lBody, hkd, hL.lDefn, lDecl_variadic, lBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    obtain ⟨-, ⟨blk, hblk, hal, hkd⟩⟩ := hI
    refine callStep_gl hL ha hblk hal hkd hL.lDefn lDecl_variadic lDecl_type lBody_knr lBody_hasVolParam
      lBody_incoming (bindParams_l hL.target hx hy hs) hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    have hgb := hI
    obtain ⟨-, ⟨blk', hb', -, hkd'⟩⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.lDefn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_l_inv hL.target hx hy hbind
    refine lcmSpec hL hx hy hx1 hl _ log _ hok hgb fun k m₂ a' hfn hK hokF => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact lDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hK hokF hpr
end

end TrackerTheorems.Gcdkr
