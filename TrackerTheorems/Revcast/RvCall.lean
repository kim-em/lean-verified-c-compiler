/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Rv

/-!
# The call statement `reverse(text + start, i - start);`

`exec_rvCall`: a call statement of `reverse` whose arguments are pure,
with the values the pointer to byte `o` of `text` and `n` (C17
6.5.2.2p4: the parameters are assigned the values), `2 ≤ n` and `o + n
≤ 31`, from an activation of unit `u`, a sound memory in which
`reverse`'s block is live and `text`'s holds the `char`s of `f`, goes on
to the caller's continuation after the statement in a sound memory
`RvRet` relates to the caller's: `rvSpecOK` runs the body, its value
(none) discarded (6.8.3p2).
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `reverse`'s block `br`, live, of unit `u`. -/
abbrev RvBlock (u : Nat) (br : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks br = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "reverse"

/-- **`reverse`'s parameters bound**: a pointer cell and an `int` cell,
at the next two blocks. -/
theorem bindParams_rv {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux) {m : Mem} {pl : BlockId → Nat}
    {X : Nat} (hs : CallSlot m pl X) (o : Nat) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    BindParams L (Act.start u rvDecl rvBody) m rvBody.params.toList [.ptr (.blk 0 o .whole), .int n] (rvAct u m.next)
      (rvEntry L u m o n) (List.range' m.next 2) := by
  have := bindParams_args (rvArgs_fit hT o h0 h1) (a := Act.start u rvDecl rvBody) hs
  rwa [rvBody_names] at this

/-- The only binding of `reverse`'s parameters to those values is
`bindParams_rv`'s. -/
theorem bindParams_rv_inv {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux) {m : Mem} (o : Nat) {n : Int}
    (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L (Act.start u rvDecl rvBody) m rvBody.params.toList [.ptr (.blk 0 o .whole), .int n] a' m' bs) :
    bs = List.range' m.next 2 ∧ a' = rvAct u m.next ∧ m' = rvEntry L u m o n := by
  have := bindParams_args_inv (rvArgs_fit hT o h0 h1) h
  rwa [rvBody_names] at this

/-- **A call statement of `reverse`** (module documentation). -/
theorem exec_rvCall {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {u br : Nat} (hL : RvLink L u)
    (hres : L.resolve u "reverse" = some br) {Q : State → Prop} {o n : Nat} {f : Nat → Int} (hn : 2 ≤ n)
    (h31 : o + n ≤ 31) (hf : Chars f) {a : Act} (ha : a.unit = u) {m : Mem} (hok : MemOK m) (hbr : RvBlock u br m)
    (htx : TxBlk m) (hhas : TxHas m f) {es : Array Ast.Expr}
    (hes : argVals ⟨L, a⟩ m es.toList = some [.ptr (.blk 0 o .whole), .int (n : Int)])
    (hty : es.toList.map (·.ty.ty) = [tPC.ty, .int .int])
    {fnT pT : QualType} {lv lf l : SrcPos} {K : Cont} {stk : List Frame}
    (hk : ∀ M, RvRet m o n f M → MemOK M → Exec L E log Q (.stmt .null K a stk M)) :
    Exec L E log Q
      (.stmt (.expr (callNE (.global "reverse" none) fnT lv pT lf es rvFty false tVoid .rvalue l)) K a stk m) := by
  have hT := hL.target
  have h0 : -2 ^ 31 ≤ (n : Int) := by omega
  have h1 : (n : Int) < 2 ^ 31 := by omega
  refine only_exprS.exec ((exec_callN notAsm_discard (by simp only [refBlock, ha]; exact hres) hes _ .src).bind ?_)
  rintro _ ⟨kas, hav, rfl⟩
  obtain ⟨blk, hblk, hal, hkd⟩ := hbr
  obtain ⟨blkT, hbT, haT, -⟩ := id htx
  obtain ⟨fps, hvk, hfps⟩ := hav.valsOf
  have hint : CallsInternal L m (readyN (.global "reverse" none) fnT lv pT lf es rvFty false tVoid br kas) := by
    intro fn args fty gen ty kids x e' p vs fps' b' blk' hplug hv' hnorm hb'
    rcases readyN_plug hav hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp only [VerifiedCC.C.valsOf, hvk, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
      Val.ptr.injEq] at hv'
    obtain ⟨⟨rfl, -⟩, -⟩ := hv'
    simp [Mem.norm] at hnorm; subst hnorm
    rw [hblk] at hb'; cases hb'
    exact ⟨u, "reverse", rvDecl, rvBody, hkd, hL.defn, rvDecl_variadic, rvBody_hasVolParam, rfl⟩
  have hvk' : VerifiedCC.C.valsOf (.val (.ptr (.blk br 0 .whole)) [] :: kas) =
      some (.ptr (.blk br 0 .whole) :: [.ptr (.blk 0 o .whole), .int (n : Int)], [] :: fps) := by
    simp [VerifiedCC.C.valsOf, hvk]
  have hc₁ : L.CompatTy a.unit u tPC.ty tPC.ty := by rw [ha]; exact hL.argCompatP
  have hc₂ : L.CompatTy a.unit u (.int .int) (.int .int) := by rw [ha]; exact hL.argCompatI
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  refine exec_readyN_internal notAsm_discard hav hint ⟨_, .internal .here hvk'
    (noConflict_reads (by simpa using ⟨reads_nil, hfps⟩)) (by simp [Mem.norm]; rfl) hblk hal hkd hL.defn rvDecl_variadic
    (by rw [ha, rvDecl_type]; exact hL.compat) (by rw [hty, rvBody_incoming]; exact .cons (.inl hc₁) (.cons (.inl hc₂) .nil))
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simpa [Passable, Val.Indet, Mem.norm, LivePtr, Mem.isAlive, hbT] using haT
      · simp [Passable, Val.Indet])
    rvBody_hasVolParam rfl (bindParams_rv hT hs o h0 h1)⟩ ?_
  intro st hst
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps', b', blk', u', sym, dd, body, a', m'', bs, hplug, hv',
    hnorm, hb', hkd', hdef, hbind, rfl⟩ := callStep_internal hint hst
  rcases readyN_plug hav hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  rw [hvk'] at hv'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hblk] at hb'; cases hb'
  rw [hkd] at hkd'; cases hkd'
  rw [hL.defn] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_rv_inv hT o h0 h1 hbind
  refine rvSpecOK hL o n f hn h31 hf m log _ hok htx hhas fun k m₂ a' hfn hR hok₂ => ?_
  exact exec_retVoid (by rw [hfn]; rfl) (by rw [hfn]; exact rvDecl_noreturn L) (hk _ hR hok₂)

end TrackerTheorems.Revcast
