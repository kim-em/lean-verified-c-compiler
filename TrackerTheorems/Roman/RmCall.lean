/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Rm
import TrackerTheorems.Logic.CallEff
import TrackerTheorems.Logic.Internal

/-!
# A call of `roman`

What `main`'s proof uses of its calls `roman(n, buf)`.

* `roman`'s parameters, bound to `n` and the start of `buf`, are
  `rmEntry`'s cells (`bindParams_rm`), and only those
  (`bindParams_rm_inv`).
* A ready call of `roman`'s block `rb`, under `RmLink`, from an
  activation of unit `u` and a memory with a stack slot and `roman`'s
  block live, has a silent step into the body (`callStep_rm`): the
  designator and arguments already evaluated with read-only footprints
  (C17 6.5p2, 6.5.2.2p10), an `int` in range and a pointer, so passable
  (C17 6.5.2.2p4).
* With `RmSpec` (which `rmSpecOK` proves), the call meets the generic
  interface for a callee that changes the caller's memory (`rmCallee`,
  `CalleeSpecR`): from every sound memory with `roman`'s block live,
  `letters` holding the letters and `buf` writable and private
  (`RmInv`), it returns the length of `numeral n` in a memory `RmRet`
  relates to the caller's.
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `roman`'s block `rb`, live, in `m`. -/
abbrev RmBlock (u : Nat) (rb : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks rb = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "roman"

/-- **What a call of `roman` needs of the memory**: its block live,
`letters` holding the letters, `buf` writable and private. -/
def RmInv (u bl rb : Nat) (bd : BlockId) (m : Mem) : Prop := RmBlock u rb m ∧ LetBlock bl m ∧ BufBlk bd m

section
variable {L : Linked} {E : EnvSpec} {u bl rb : Nat} {log : List Event} {a : Act} {m : Mem}

/-- **`roman`'s parameters bound**: an `int` and a pointer cell, at the
next blocks. -/
theorem bindParams_rm (hT : L.target = Target.x86_64_linux) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31)
    {bd : BlockId} {pl : BlockId → Nat} {X : Nat} (hsl : CallSlot m pl X) :
    BindParams L (Act.start u rmDecl rmBody) m rmBody.params.toList [.int n, .ptr (.blk bd 0 .whole)] (rmAct u m.next)
      (rmEntry L u m n bd) (List.range' m.next 2) := by
  have := bindParams_args (rmArgs_fit hT h0 h1 bd) (a := Act.start u rmDecl rmBody) hsl
  rwa [rmBody_names] at this

/-- The only binding of `roman`'s parameters is `bindParams_rm`'s. -/
theorem bindParams_rm_inv (hT : L.target = Target.x86_64_linux) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31)
    {bd : BlockId} {a' : Act} {m' : Mem} {bs' : List BlockId}
    (h : BindParams L (Act.start u rmDecl rmBody) m rmBody.params.toList [.int n, .ptr (.blk bd 0 .whole)] a' m' bs') :
    bs' = List.range' m.next 2 ∧ a' = rmAct u m.next ∧ m' = rmEntry L u m n bd := by
  have := bindParams_args_inv (rmArgs_fit hT h0 h1 bd) h
  rwa [rmBody_names] at this

/-- **A ready call of `roman` has a step** into the body (module
documentation). -/
theorem callStep_rm (hL : RmLink L u bl) (ha : a.unit = u) {pl : BlockId → Nat} {X : Nat} (hsl : CallSlot m pl X)
    (hb : RmBlock u rb m) {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) {bd : BlockId} (hbuf : BufBlk bd m) {e : RExpr} {c : ExprCont}
    {k : Cont} {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr} {gen : Bool} {ty : QualType}
    {kids : List RExpr} {x e' : RExpr} {fps : List Footprint}
    (hplug : Plug e (.op (.call fn args rmFty gen) ty kids) x e')
    (hv : valsOf kids = some (.ptr (.blk rb 0 .whole) :: [.int n, .ptr (.blk bd 0 .whole)], fps))
    (hfps : ∀ f ∈ fps, Reads f) (hty : args.toList.map (·.ty.ty) = [.int .int, tPC.ty]) :
    ∃ st, CallStep L E log e c k a stk m none st := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  obtain ⟨blk, hblk, hal, hkd⟩ := hb
  have hc₁ : L.CompatTy a.unit u (.int .int) (.int .int) := by rw [ha]; exact hL.argCompatI
  have hc₂ : L.CompatTy a.unit u tPC.ty tPC.ty := by rw [ha]; exact hL.argCompatP
  refine ⟨_, .internal hp' hv (noConflict_reads hfps) rfl hblk hal hkd hL.defn rmDecl_variadic
    (by rw [ha, rmDecl_type]; exact hL.compat) ?_ ?_ rmBody_hasVolParam rfl (bindParams_rm hL.target h0 h1 hsl)⟩
  · rw [hty, rmBody_incoming]
    exact .cons (.inl hc₁) (.cons (.inl hc₂) .nil)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp [Passable, Val.Indet]
    · obtain ⟨blk', hb', ha', -⟩ := hbuf
      simpa [Passable, Val.Indet, Mem.norm, LivePtr, Mem.isAlive, hb'] using ha'

/-- **A call `roman(n, buf)` writes the numeral and returns its length**
(module documentation), given `RmLink` and `RmSpec`. -/
theorem rmCallee (hL : RmLink L u bl) (hrs : RmSpec L E u bl) (log : List Event) (ha : a.unit = u) {n : Nat}
    (hn : n < 4000) {bd : BlockId} {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = [.int .int, tPC.ty]) :
    CalleeSpecR L E log a (RmInv u bl rb bd) (RmRet bd n) rb es rmFty [.int (n : Int), .ptr (.blk bd 0 .whole)]
      (.int ((numeral n).length : Int)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "roman", rmDecl, rmBody, hkd, hL.defn, rmDecl_variadic, rmBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hsl, -⟩ := CallSlot.of_memOK hok
    refine callStep_rm hL ha hsl hI.1 (n := (n : Int)) (by omega) (by omega) hI.2.2 hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hlet, hbuf⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_rm_inv hL.target (by omega) (by omega) hbind
    refine hrs n hn _ _ _ bd hok hlet hbuf fun k m₂ a' hfn hR hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact rmDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hR hok₂ hpr
end

end TrackerTheorems.Roman
