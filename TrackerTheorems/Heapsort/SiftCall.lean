/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftSpec
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Heapsort.Math

/-!
# A call of `sift`

What `main`'s proof uses of its call statements `sift(e₁, e₂);`.

* `sift`'s parameters, bound to `i` and `n` (two `int`s), are
  `siftEntry`'s cells (`bindParams_sift`), and only those
  (`bindParams_sift_inv`).
* A call statement of `sift` (`exec_siftCall`), its designator `sift`
  decayed to a pointer (C17 6.3.2.1p4) and its two arguments pure
  `int`s of the values `i < n ≤ 5000` (`argVals`), made from an
  activation of unit `u` in a sound memory (`MemOK`) with `sift`'s block
  live (`SiftBlock`) and `heap`'s block holding records `a` whose keys
  and serials are `unsigned`s (`HeapHolds`, `Fits`): given `sift`'s
  specification (`SiftSpec`), every execution enters the body silently
  (the arguments are integers in their parameters' ranges, so passable,
  C17 6.5.2.2p4; their footprints only read, 6.5.2.2p10), and on its
  return of no value goes on to the caller's continuation after the call
  (`.stmt .null K`), in a sound memory that keeps the caller's with the
  heap holding `siftL a i n`, but for placement constraints the
  evaluation in `sift` may add (`KeepsP`).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Records that fit -/

theorem Fits.siftL {a : Arr} (h : Fits a) (i : Nat) {n : Nat} (hn : n ≤ 5000) : Fits (siftL a i n) :=
  siftL_within (P := fun r => r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32) i hn h

theorem Fits.swapA {a : Arr} (h : Fits a) {i j : Nat} (hi : i < 5000) (hj : j < 5000) : Fits (swapA a i j) :=
  swapA_within (P := fun r => r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32) hi hj h

section
variable {L : Linked} {u : Nat} {m : Mem}

/-- `sift`'s arguments, two `int`s `i < n ≤ 5000`, fit its parameters. -/
theorem siftArgs_fit (hT : L.target = Target.x86_64_linux) {i n : Nat} (hi : i < n) (hn : n ≤ 5000) :
    ArgsFit L.target siftBody.params.toList [.int (i : Int), .int (n : Int)] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := siftBody_params
  rw [he, hT]
  exact .int h₁ (by simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega)
    (.int h₂ (by simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega) .nil)

/-- **`sift`'s parameters bound**: two `int` cells, at the next blocks. -/
theorem bindParams_sift (hT : L.target = Target.x86_64_linux) {i n : Nat} (hi : i < n) (hn : n ≤ 5000)
    {pl : BlockId → Nat} {X : Nat} (hsl : CallSlot m pl X) :
    BindParams L (Act.start u siftDecl siftBody) m siftBody.params.toList [.int (i : Int), .int (n : Int)]
      (siftAct u m.next) (siftEntry L u m i n) (List.range' m.next 2) := by
  have := bindParams_args (siftArgs_fit hT hi hn) (a := Act.start u siftDecl siftBody) hsl
  rwa [siftBody_names] at this

/-- The only binding of `sift`'s parameters is `bindParams_sift`'s. -/
theorem bindParams_sift_inv (hT : L.target = Target.x86_64_linux) {i n : Nat} (hi : i < n) (hn : n ≤ 5000)
    {a' : Act} {m' : Mem} {bs' : List BlockId}
    (h : BindParams L (Act.start u siftDecl siftBody) m siftBody.params.toList [.int (i : Int), .int (n : Int)]
      a' m' bs') :
    bs' = List.range' m.next 2 ∧ a' = siftAct u m.next ∧ m' = siftEntry L u m i n := by
  have := bindParams_args_inv (siftArgs_fit hT hi hn) h
  rwa [siftBody_names] at this
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bs bh : Nat}

/-- **A call statement `sift(e₁, e₂);`** (module documentation): from an
activation of unit `u`, with `SiftLink`, `sift`'s block live and its
specification, the arguments `int` expressions of the pure values
`i < n ≤ 5000`, from a sound memory whose heap holds `a` (`Fits`):
every execution goes on to the caller's continuation after the call
(`.stmt .null K`), in every sound memory that keeps the caller's with the
heap holding `siftL a i n`, but for placement constraints (`KeepsP`). -/
theorem exec_siftCall (hL : SiftLink L u bs bh) [E.PreTrue] (hs : SiftSpec L E u bh) {Q : State → Prop}
    {a : Arr} {i n : Nat} (hi : i < n) (hn : n ≤ 5000) (hfa : Fits a) {act : Act} (hu : act.unit = u) {m : Mem}
    (hok : MemOK m) (hb : SiftBlock u bs m) (hh : HeapHolds bh m a) {es : Array Ast.Expr}
    (hes : argVals ⟨L, act⟩ m es.toList = some [.int (i : Int), .int (n : Int)])
    (hty : es.toList.map (·.ty.ty) = [.int .int, .int .int])
    {fnT pT : QualType} {lv lf l : SrcPos} {K : Cont} {stk : List Frame}
    (hk : ∀ M, KeepsP (heapSet m bh (siftL a i n)) M → MemOK M → Exec L E log Q (.stmt .null K act stk M)) :
    Exec L E log Q
      (.stmt (.expr (callNE (.global "sift" none) fnT lv pT lf es siftFty false tVoid .rvalue l)) K act stk m) := by
  have hT := hL.target
  refine only_exprS.exec ((exec_callN notAsm_discard (by simp only [refBlock, hu]; exact hL.resolve) hes _
    .src).bind ?_)
  rintro _ ⟨kas, hav, rfl⟩
  obtain ⟨blk, hblk, hal, hkd⟩ := hb
  obtain ⟨fps, hvk, hfps⟩ := hav.valsOf
  obtain ⟨pl, X, hsl, -⟩ := CallSlot.of_memOK hok
  have hint : CallsInternal L m (readyN (.global "sift" none) fnT lv pT lf es siftFty false tVoid bs kas) := by
    intro fn args fty gen ty kids x e' p vs fps' b' blk' hplug hv' hnorm hb'
    rcases readyN_plug hav hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp only [VerifiedCC.C.valsOf, hvk, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
      Val.ptr.injEq] at hv'
    obtain ⟨⟨rfl, -⟩, -⟩ := hv'
    simp [Mem.norm] at hnorm; subst hnorm
    rw [hblk] at hb'; cases hb'
    exact ⟨u, "sift", siftDecl, siftBody, hkd, hL.defn, siftDecl_variadic, siftBody_hasVolParam, rfl⟩
  have hvk' : VerifiedCC.C.valsOf (.val (.ptr (.blk bs 0 .whole)) [] :: kas) =
      some (.ptr (.blk bs 0 .whole) :: [.int (i : Int), .int (n : Int)], [] :: fps) := by
    simp [VerifiedCC.C.valsOf, hvk]
  have hc : L.CompatTy act.unit u (.int .int) (.int .int) := by rw [hu]; exact hL.argCompat
  have hargs : ArgsOK L.target (L.CompatTy act.unit u) (!siftFty.prototyped && siftBody.knr) siftDecl.type.variadic
      (es.toList.map (·.ty.ty)) (siftBody.params.toList.map (·.incoming.ty.nonAtomic))
      [.int (i : Int), .int (n : Int)] := by
    rw [hty, siftBody_incoming]; exact .cons (.inl hc) (.cons (.inl hc) .nil)
  have hpass : ∀ w ∈ [Val.int (i : Int), .int (n : Int)], Passable m w := by
    intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [Passable, Val.Indet]
  refine exec_readyN_internal notAsm_discard hav hint ⟨_, .internal .here hvk'
    (noConflict_reads (by simpa using ⟨reads_nil, hfps⟩)) (by simp [Mem.norm]; rfl) hblk hal hkd hL.defn siftDecl_variadic
    (by rw [hu, siftDecl_type]; exact hL.compat) hargs hpass siftBody_hasVolParam rfl
    (bindParams_sift (u := u) hT hi hn hsl)⟩ ?_
  intro st hst
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps', b', blk', u', sym, dd, body, a', m'', bs', hplug, hv',
    hnorm, hb', hkd', hdef, hbind, rfl⟩ := callStep_internal hint hst
  rcases readyN_plug hav hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  rw [hvk'] at hv'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hblk] at hb'; cases hb'
  rw [hkd] at hkd'; cases hkd'
  rw [hL.defn] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_sift_inv hT hi hn hbind
  refine hs a i n hi hn hfa m log _ hok hh fun k m₂ a' hfn hK hokF => ?_
  have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact siftDecl_noreturn L
  exact exec_retVoid (by rw [hfn]; rfl) hnr (hk _ hK hokF)
end

end TrackerTheorems.Heapsort
