/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.Checksum

/-!
# A call of `checksum`

What `main`'s proof uses of its call `s = checksum(recs, 6);`.

* `checksum`'s two parameters, bound to the pointer to the start of
  `recs` and to `6`, are `ckEntry`'s cells (`bindParams_ck`), and only
  those (`bindParams_ck_inv`).
* A ready call of `checksum`'s block with those values, under `CkLink`,
  from an activation of unit `u` and a memory with a stack slot
  (`CallSlot`) and `CkInv`, has a silent step into the body
  (`callStep_ck`): the designator and arguments are
  evaluated with read-only footprints (C17 6.5p2, 6.5.2.2p10), and the
  pointer is to a live block, so the arguments are passable (C17 6.5.2.2p4, 6.2.4p2).
* With `ckSpec`, the call meets the generic callee interface
  (`ckCallee`), returning `sumTo 6`, from every sound memory (`MemOK`)
  satisfying `CkInv`: `checksum`'s
  and `bytes_of`'s blocks live and `recs`'s block meeting the whole of
  `RecBlock` (a live, writable object with no volatile range, aligned
  to 16 by its recorded alignment or its fixed address (`BlkAligned`), holding the 6 records; a read-only or
  4-aligned block with the same values does not meet it, though the
  reads would be defined) (`CalleeSpec` asks `MemOK` beside it); `Keeps` keeps all three, below the caller's `m.next`.
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `checksum`'s block, live, of unit `u`. -/
abbrev CkBlock (u : Nat) (bc : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "checksum"

/-- **What a call of `checksum` needs of the memory**: `checksum`'s block
`bc` and `bytes_of`'s `bb` live, and `recs`'s block `bd` meeting
`RecBlock`: a live, writable object with no volatile range, recorded
alignment a multiple of 16, holding the 6 records. -/
def CkInv (u bc bb bd : Nat) (m : Mem) : Prop := CkBlock u bc m ∧ BoBlock u bb m ∧ RecBlock bd m

/-- `CkInv` holds of every memory that keeps one it holds of, when the
two function blocks and the data block are below `m.next` (the part
`Keeps` preserves). -/
theorem CkInv.keeps {u bc bb bd : Nat} {m M : Mem} (h : CkInv u bc bb bd m) (hbc : bc < m.next) (hbb : bb < m.next)
    (hbd : bd < m.next) (hk : Keeps m M) : CkInv u bc bb bd M := by
  obtain ⟨⟨blk, hb, hal, hkd⟩, ⟨blk', hb', hal', hkd'⟩, hD⟩ := h
  exact ⟨⟨blk, (hk.old bc hbc).trans hb, hal, hkd⟩, ⟨blk', (hk.old bb hbb).trans hb', hal', hkd'⟩,
    hD.of_blocks (hk.old bd hbd)⟩

section
variable {L : Linked} {E : EnvSpec} {u bc bb bd : Nat} {log : List Event} {a : Act} {m : Mem}

/-- **`checksum`'s parameters bound**: a pointer cell and an `int` cell,
at the next two blocks. -/
theorem bindParams_ck (hT : L.target = Target.x86_64_linux) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) :
    BindParams L (Act.start u ckDecl ckBody) m ckBody.params.toList [.ptr (.blk bd 0 .whole), .int 6] (ckAct u m.next)
      (ckEntry L u m bd) (List.range' m.next 2) := by
  have := bindParams_args (ckArgs_fit hT bd) (a := Act.start u ckDecl ckBody) hs
  rwa [ckBody_names] at this

/-- For the call `checksum(recs, 6)` (the arguments `.blk bd 0 .whole` and `6`), the
only binding of `checksum`'s parameters is `bindParams_ck`'s. -/
theorem bindParams_ck_inv (hT : L.target = Target.x86_64_linux) {a' : Act} {m' : Mem} {bs' : List BlockId}
    (h : BindParams L (Act.start u ckDecl ckBody) m ckBody.params.toList [.ptr (.blk bd 0 .whole), .int 6] a' m' bs') :
    bs' = List.range' m.next 2 ∧ a' = ckAct u m.next ∧ m' = ckEntry L u m bd := by
  have := bindParams_args_inv (ckArgs_fit hT bd) h
  rwa [ckBody_names] at this

/-- **A ready call of `checksum` has a step**: into the body, from an
activation of unit `u` (`a.unit = u`) and a memory with a stack slot
(`CallSlot`) and the whole call invariant `CkInv` (`checksum`'s block
live among it), its
designator and arguments already evaluated with read-only footprints
(`Reads`, so with no conflicting write, C17 6.5p2), the arguments the
pointer to the start of `recs`'s live block and `6`, of types `const struct rec *` and `int`. -/
theorem callStep_ck (hL : CkLink L u bb) (ha : a.unit = u) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) (hI : CkInv u bc bb bd m) {r : RExpr} {c : ExprCont} {k : Cont}
    {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr} {gen : Bool} {ty : QualType} {kids : List RExpr}
    {x e' : RExpr} {fps : List Footprint} (hplug : Plug r (.op (.call fn args ckFty gen) ty kids) x e')
    (hv : valsOf kids = some (.ptr (.blk bc 0 .whole) :: [.ptr (.blk bd 0 .whole), .int 6], fps))
    (hfps : ∀ f ∈ fps, Reads f) (hty : args.toList.map (·.ty.ty) = [tPcR.ty, .int .int]) :
    ∃ s, CallStep L E log r c k a stk m none s := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  obtain ⟨⟨blk, hblk, hal, hkd⟩, -, ⟨blkD, hbD, hokD⟩, -⟩ := hI
  have hc₁ : L.CompatTy a.unit u tPcR.ty tPcR.ty := by rw [ha]; exact hL.argCompatP
  have hc₂ : L.CompatTy a.unit u (.int .int) (.int .int) := by rw [ha]; exact hL.argCompatI
  refine ⟨_, .internal hp' hv (noConflict_reads hfps) rfl hblk hal hkd hL.defnCk ckDecl_variadic
    (by rw [ha, ckDecl_type]; exact hL.compatCk) ?_ ?_ ckBody_hasVolParam rfl (bindParams_ck hL.target hs)⟩
  · rw [hty, ckBody_incoming]
    exact .cons (.inl hc₁) (.cons (.inl hc₂) .nil)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simpa [Passable, Val.Indet, Mem.norm, LivePtr, Mem.isAlive, hbD] using hokD.2.1
    · simp [Passable, Val.Indet]

variable [E.PreTrue]

/-- **A call of `checksum(recs, 6)` returns `sumTo 6`**, as the generic
callee interface says (`CalleeSpec`): the call is made from an
activation of unit `u`, with argument expressions of types `const
struct rec *` and `int` whose values are the pointer to the start of
`recs`'s block and `6`, from a memory with `CkInv`. -/
theorem ckCallee (hL : CkLink L u bb) (log : List Event) (ha : a.unit = u) {es : Array Ast.Expr}
    (hty : es.toList.map (·.ty.ty) = [tPcR.ty, .int .int]) :
    CalleeSpec L E log a (CkInv u bc bb bd) bc es ckFty [.ptr (.blk bd 0 .whole), .int 6] (.int ((sumTo 6 : Nat) : Int)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "checksum", ckDecl, ckBody, hkd, hL.defnCk, ckDecl_variadic, ckBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    refine callStep_ck hL ha hs hI hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hbo, hD⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defnCk] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_ck_inv hL.target hbind
    refine ckSpec hL hok hbo hD fun k m₂ a' hfn hk₂ hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact ckDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hk₂ hok₂ hpr
end

end TrackerTheorems.Records
