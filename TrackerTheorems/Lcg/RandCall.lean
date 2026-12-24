/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Rand
import TrackerTheorems.Logic.CallEff
import TrackerTheorems.Logic.Internal

/-!
# A call of `rand_seeded`

What `main`'s proof uses of its calls `rand_seeded(r, s)`.

* `rand_seeded`'s parameters, bound to `r` and `s`, are `rEntry`'s cells
  (`bindParams_rand`), and only those (`bindParams_rand_inv`).
* A ready call of `rand_seeded`'s block, under `RandLink`, from an
  activation of unit `u` and a sound memory with `rand_seeded`'s block
  live, has a silent step into the body (`callStep_rand`): the
  designator and arguments already evaluated with read-only footprints
  (no conflicting write, C17 6.5p2, 6.5.2.2p10), the arguments integers
  in their parameters' ranges, so passable (C17 6.5.2.2p4).
* With `RandSpec`, the call meets the generic interface for a callee
  that changes the caller's memory (`randCallee`, `CalleeSpecR`): from
  every sound memory with `rand_seeded`'s block live and `next` holding
  `x` (`RandInv`), it returns `value (step x')`, `x' = seedOf r s x`, in
  a memory that keeps the caller's with `step x'` stored into `next`
  (`RandRet`).
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **What a call of `rand_seeded` needs of the memory**: its block `br`
live, and `next`'s block `bn` holding `x` (`NextCell`). -/
def RandInv (u br bn x : Nat) (m : Mem) : Prop := RandBlock u br m ∧ NextCell bn m x

/-- **The memory a call of `rand_seeded` returns in**, from `m`: one that
keeps `m` with `v` stored into `next`'s block `bn`. -/
def RandRet (bn v : Nat) (m M : Mem) : Prop := Keeps (storeMem m bn 8 (v : Int)) M

section
variable {L : Linked} {E : EnvSpec} {u br bn : Nat} {log : List Event} {a : Act} {m : Mem}

/-- **`rand_seeded`'s parameters bound**: two `int`-sized cells, at the
next blocks. -/
theorem bindParams_rand (hT : L.target = Target.x86_64_linux) {r : Int} {s : Nat} (hr₀ : -2 ^ 31 ≤ r)
    (hr₁ : r < 2 ^ 31) (hs : s < 2 ^ 32) {pl : BlockId → Nat} {X : Nat} (hsl : CallSlot m pl X) :
    BindParams L (Act.start u rDecl rBody) m rBody.params.toList [.int r, .int (s : Int)] (rAct u m.next)
      (rEntry L u m r s) (List.range' m.next 2) := by
  have := bindParams_args (rArgs_fit hT hr₀ hr₁ hs) (a := Act.start u rDecl rBody) hsl
  rwa [rBody_names] at this

/-- The only binding of `rand_seeded`'s parameters is `bindParams_rand`'s. -/
theorem bindParams_rand_inv (hT : L.target = Target.x86_64_linux) {r : Int} {s : Nat} (hr₀ : -2 ^ 31 ≤ r)
    (hr₁ : r < 2 ^ 31) (hs : s < 2 ^ 32) {a' : Act} {m' : Mem} {bs' : List BlockId}
    (h : BindParams L (Act.start u rDecl rBody) m rBody.params.toList [.int r, .int (s : Int)] a' m' bs') :
    bs' = List.range' m.next 2 ∧ a' = rAct u m.next ∧ m' = rEntry L u m r s := by
  have := bindParams_args_inv (rArgs_fit hT hr₀ hr₁ hs) h
  rwa [rBody_names] at this

/-- **A ready call of `rand_seeded` has a step**: into the body, from an
activation of unit `u` and a memory with a stack slot (`CallSlot`) and
`rand_seeded`'s block live, its designator and arguments already
evaluated with read-only footprints, the arguments an `int` and an
`unsigned int` in range. -/
theorem callStep_rand (hL : RandLink L u br bn) (ha : a.unit = u) {pl : BlockId → Nat} {X : Nat}
    (hsl : CallSlot m pl X) (hb : RandBlock u br m) {r : Int} {s : Nat} (hr₀ : -2 ^ 31 ≤ r) (hr₁ : r < 2 ^ 31)
    (hs : s < 2 ^ 32) {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr}
    {gen : Bool} {ty : QualType} {kids : List RExpr} {x e' : RExpr} {fps : List Footprint}
    (hplug : Plug e (.op (.call fn args rFty gen) ty kids) x e')
    (hv : valsOf kids = some (.ptr (.blk br 0 .whole) :: [.int r, .int (s : Int)], fps))
    (hfps : ∀ f ∈ fps, Reads f) (hty : args.toList.map (·.ty.ty) = [.int .int, .int .uint]) :
    ∃ st, CallStep L E log e c k a stk m none st := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  obtain ⟨blk, hblk, hal, hkd⟩ := hb
  have hc₁ : L.CompatTy a.unit u (.int .int) (.int .int) := by rw [ha]; exact hL.argCompat₁
  have hc₂ : L.CompatTy a.unit u (.int .uint) (.int .uint) := by rw [ha]; exact hL.argCompat₂
  refine ⟨_, .internal hp' hv (noConflict_reads hfps) rfl hblk hal hkd hL.defn rDecl_variadic
    (by rw [ha, rDecl_type]; exact hL.compat) ?_ ?_ rBody_hasVolParam rfl
    (bindParams_rand hL.target hr₀ hr₁ hs hsl)⟩
  · rw [hty, rBody_incoming]
    exact .cons (.inl hc₁) (.cons (.inl hc₂) .nil)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [Passable, Val.Indet]

/-- **A call `rand_seeded(r, s)` returns the next value**, as the
generic interface for a callee that changes the caller's memory says
(`CalleeSpecR`), given `RandLink` and `rand_seeded`'s specification
(`RandSpec`, which `randSpecOK` proves): the call is made from an activation
of unit `u`, with argument expressions of types `int` and `unsigned
int` whose values are `r` and `s`, in range, from a sound memory
(`MemOK`) with `RandInv` for the state `x < 2 ^ 64`; it returns
`value (step x')`, `x' = seedOf r s x`, in a memory `RandRet` relates
to the caller's. -/
theorem randCallee (hL : RandLink L u br bn) (hrs : RandSpec L E u bn) (log : List Event) (ha : a.unit = u)
    {r : Int} {s x : Nat} (hr₀ : -2 ^ 31 ≤ r) (hr₁ : r < 2 ^ 31) (hs : s < 2 ^ 32) (hx : x < 2 ^ 64) {es : Array Ast.Expr}
    (hty : es.toList.map (·.ty.ty) = [.int .int, .int .uint]) :
    CalleeSpecR L E log a (RandInv u br bn x) (RandRet bn (step (seedOf r s x))) br es rFty [.int r, .int (s : Int)]
      (.int (value (step (seedOf r s x)))) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "rand_seeded", rDecl, rBody, hkd, hL.defn, rDecl_variadic, rBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hsl, -⟩ := CallSlot.of_memOK hok
    refine callStep_rand hL ha hsl hI.1 hr₀ hr₁ hs hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hnc⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_rand_inv hL.target hr₀ hr₁ hs hbind
    refine hrs r s x hr₀ hr₁ hs hx _ _ _ hok hnc fun k m₂ a' hfn hk₂ hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact rDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hk₂ hok₂ hpr
end

end TrackerTheorems.Lcg
