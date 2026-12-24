/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Blend
import TrackerTheorems.Rgb.PrintSpec
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Internal

/-!
# `main`'s calls of `blend` and `print_rgb`

What `main`'s proof uses of its two internal callees.

* A call of `blend` with seven `unsigned` arguments below `2 ^ 32`
  meets the generic callee interface, returning `blend`'s value
  (`blendCallee`).
* A ready call `print_rgb(x)` makes a silent step into its body, with
  the frame `PrintSpec` starts from (`pr_callStep`). That step is its
  only one (`pr_callStep_inv`).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### `blend` -/

/-- **A call of `blend` returns `blend r1 g1 b1 r2 g2 b2 alpha`**, as
the generic callee interface says (`CalleeSpec`). The call is made from
an activation of unit `u`, with seven argument expressions of type
`unsigned` whose values are below `2 ^ 32`, and `blend`'s block is
live (`BlendBlock`). -/
theorem blendCallee {L : Linked} {u bb N : Nat} (hL : Link L u bb N) (E : EnvSpec) (log : List Event) {a : Act}
    (ha : a.unit = u) {r1 g1 b1 r2 g2 b2 alpha : Nat} (hlt : ∀ x ∈ [r1, g1, b1, r2, g2, b2, alpha], x < 2 ^ 32)
    {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = List.replicate 7 (.int .uint)) :
    CalleeSpec L E log a (BlendBlock u bb) bb es blendFty ((bArgs r1 g1 b1 r2 g2 b2 alpha).map .int)
      (.int (blend r1 g1 b1 r2 g2 b2 alpha)) where
  internal hok hI hb := BlendBlock.internal hL hI hb
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    refine callStep_blend hL ha hs hI hlt hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨blk', hb', -, hkd'⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defn] at hdef; cases hdef
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    refine exec_blendRet hL hlt hs hbind hex fun M fp e' hk' hpl hpr => ?_
    obtain ⟨pl₂, hc₂, -⟩ := hpl
    exact hk M fp e' hk' (hok.keeps hk' ⟨pl₂, hc₂⟩) hpr

/-! ### `print_rgb` -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh : Nat} {log : List Event} {a : Act} {m : Mem} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {x : Nat} {fpa : Footprint} {c : ExprCont}
  {kk : Cont} {stk : List Frame}

/-- The ready call of `print_rgb`. -/
abbrev prReady (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (bp : BlockId) (x : Int)
    (fpa : Footprint) : RExpr :=
  ready1 (.global "print_rgb" none) t lv pT lf e prFty false tVoid bp x fpa

theorem prArgs_fit (hT : L.target = Target.x86_64_linux) (hx : x < 2 ^ 32) :
    ArgsFit L.target prBody.params.toList [.int (x : Int)] := by
  rw [prBody_params]
  exact .int (prParam_int hT) (fits_unsigned hx) .nil

theorem bindParams_pr (hT : L.target = Target.x86_64_linux) (hx : x < 2 ^ 32) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) :
    BindParams L (Act.start u prDecl prBody) m prBody.params.toList [Val.int (x : Int)] (prAct u m.next)
      (prEntry L u m x) (List.range' m.next 1) := by
  have := bindParams_args (prArgs_fit hT hx) (a := Act.start u prDecl prBody) hs
  rwa [prBody_names] at this

theorem pr_callsInternal (hL : PrLink L E u bp bc bh) (hb : PrBlocks u bp bc bh m) {y : Int} :
    CallsInternal L m (prReady t lv pT lf e bp y fpa) := by
  intro fn args fty gen ty kids x' e' p vs fps b blk hplug hv hn hb'
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  rw [hb₀] at hb'; cases hb'
  exact ⟨u, "print_rgb", prDecl, prBody, hk₀, hL.defn, prDecl_variadic, prBody_hasVolParam, rfl⟩

/-- **The call of `print_rgb`** enters its body, in the frame
`PrintSpec` starts from: its parameter in a cell at `m.next`
(`prEntry`), in the activation `prAct u m.next`. -/
theorem pr_callStep (hL : PrLink L E u bp bc bh) (hu : a.unit = u) (hok : MemOK m) (hb : PrBlocks u bp bc bh m)
    (he : e.ty.ty = .int .uint) (hx : x < 2 ^ 32) (hfa : Reads fpa) :
    CallStep L E log (prReady t lv pT lf e bp x fpa) c kk a stk m none
      (.stmt prBody.body (.endBlock (List.range' m.next 1) .stop) (prAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (prEntry L u m x)) := by
  obtain ⟨⟨blk, hblk, hal, hkd⟩, -⟩ := hb
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  refine .internal .here rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defn
    prDecl_variadic (by rw [hu, ← prDecl_type]; exact hL.compat) ?_
    (fun v hv => by simp at hv; subst hv; simp [Passable, Val.Indet]) prBody_hasVolParam rfl
    (bindParams_pr hL.target hx hs)
  rw [hu, prBody_incoming]
  simp only [List.map, he]
  exact .cons (.inl hL.argCompat) .nil

/-- The call step of `print_rgb` is the one `pr_callStep` makes. -/
theorem pr_callStep_inv (hL : PrLink L E u bp bc bh) (hb : PrBlocks u bp bc bh m) (hx : x < 2 ^ 32)
    {s : State} (hs : CallStep L E log (prReady t lv pT lf e bp x fpa) c kk a stk m none s) :
    s = .stmt prBody.body (.endBlock (List.range' m.next 1) .stop) (prAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (prEntry L u m x) := by
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv,
    hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal (pr_callsInternal hL hb) hs
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hb₀] at hb'; cases hb'
  rw [hk₀] at hkd; cases hkd
  rw [hL.defn] at hdef; cases hdef
  have := bindParams_args_inv (prArgs_fit hL.target hx) hbind
  rw [prBody_names] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl
end

end TrackerTheorems.Rgb
