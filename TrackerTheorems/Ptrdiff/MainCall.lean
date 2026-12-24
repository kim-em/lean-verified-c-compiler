/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.FindCall
import TrackerTheorems.Logic.CallDiff

/-!
# `main`'s call of `find`

A call `find(table, table + 12, v)`, for an `int` `v`, meets the
interface of a callee that may compare pointers (`CalleeSpecP`), given
`find`'s specification: it returns the pointer `4 * scan v` bytes into
`table`'s block (`findCallee`), in a memory kept but for placement
constraints.
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The precondition of `main`'s call of `find`: `find`'s block live,
and `table`'s block holding the table. -/
abbrev FdPre (u bf bt : Nat) (m : Mem) : Prop := FindBlock u bf m ∧ TableBlock bt m

/-- **A call of `find(table, table + 12, v)` returns `table + scan v`**,
as the interface of a callee that may compare pointers says
(`CalleeSpecP`), given `find`'s specification (`FindSpec`): the call is
made from an activation of unit `u`, with three argument expressions of
types `int *`, `int *` and `int` whose values are the start of `table`'s
block `bt`, the pointer 48 bytes on and `v`, an `int`. -/
theorem findCallee {L : Linked} {E : EnvSpec} {u bf bt : Nat} (hL : FdLink L u bf) (hf : FindSpec L E u bt)
    (log : List Event) {a : Act} (ha : a.unit = u) {v : Int} (hv : Fits true 4 v) {es : Array Ast.Expr}
    (hty : es.toList.map (·.ty.ty) = [.pointer tI, .pointer tI, .int .int]) :
    CalleeSpecP L E log a (FdPre u bf bt) bf es fdFty [.ptr (.blk bt 0 .whole), .ptr (.blk bt 48 .whole), .int v]
      (.ptr (.blk bt (4 * scan v) .whole)) where
  internal hok hI hb := by
    obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hI
    rw [hb] at hb₀; cases hb₀
    exact ⟨u, "find", fdDecl, fdBody, hk₀, hL.defn, fdDecl_variadic, fdBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hvs, hfps⟩ := hargs.valsOf
    obtain ⟨blkT, hbT, hinT, -⟩ := hI.2
    have hlive : ∀ o, ∀ m' : Mem, m'.blocks bt = some blkT → m'.LivePtr (m'.norm (.blk bt o .whole)) :=
      fun o m' hb' => by simp only [Mem.norm, Mem.LivePtr]; exact ⟨blkT, hb', hinT.alive⟩
    obtain ⟨e'', -, hcs⟩ := fd_callStep (log := log) hL ha hok hI.1 (fps := [] :: fps) hp
      (by simp [C.valsOf, hvs]) (by
        intro f hf'
        simp only [List.mem_cons] at hf'
        rcases hf' with rfl | hf'
        · exact reads_nil
        · exact hfps f hf') hty hv (hlive 0 _ hbT) (hlive 48 _ hbT)
    exact ⟨_, hcs⟩
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, hT⟩ := hI
    rw [hb] at hb₀; cases hb₀
    rw [hk₀] at hkd; cases hkd
    rw [hL.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_fd_inv hL.target hv hbind
    refine hf v _ log _ hok hv hT fun k m₂ a' hfn hpass hkp hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact fdDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) hpass hnr hex fun fp e' hpr => hk _ fp e' hkp hok₂ hpr

end TrackerTheorems.Ptrdiff
