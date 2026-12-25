/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsRetMemFixtures

/-!
# Tests: a call out whose result is returned in memory, on the fixture alone

`SemTestsCallOutMem`'s tests of `CallStep.placeMemRefused` (`call_mem_refused`,
`refused_needs_pre`) and of `Step.extRet`'s reset of `Act.outDest`
(`extRet_outDest`), in a module that imports only the semantics and
`SemTestsRetMemFixtures`, so that the mutants named against them
(scripts/mutation_check.py) are not hidden by a proof in another test
module that they also break. `q5-placemem-refused`, which makes the
refusal `.wrong`, breaks `SemTestsVarargs.vaCallOut_no_ub`'s proof,
which `SemTestsCallOutMem` imports through `SemTestsRetMem`;
`q5-extret-reset` can break `Progress/Pres.lean`'s rewrite of the reset,
which it imports through `Proof.Lower.DesigMem`. `q5-placemem-noplace`
shares `call_mem_refused`, and `q5-placemem-pre` breaks
`call_mem_refused`'s proof too, so its test is beside it here, not in a
module that imports this one. `q5-envops-write-mark` (the environment's
write ignores `Block.envNoWrite`) breaks `Proof.CStep.envOps_widen`, so
its test `no_env_write_marked` is here too.
-/
namespace VerifiedCC.C.SemTestsCallOutMem

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTestsRetMem

variable (log : List Event)

/-! ### The resumed activation -/

/-- **A return from the environment into an expression resumes with
`Act.outDest` cleared** (`Step.extRet`); the temporary itself is still
among the full expression's temporaries (`ret_then_end`). -/
theorem extRet_outDest {E : EnvSpec} {f : String} {args : List AbiVal} {hist : List Event} {rt : QualType} {e : RExpr}
    {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {e' : RExpr} {c' : ExprCont}
    {k' : Cont} {a' : Act} {stk' : List Frame} {m' : Mem}
    (hs : Step LS E log (.wait (.pending f args hist rt e c k a :: stk) m) l (.expr e' c' k' a' stk' m')) :
    a'.outDest = none := by
  cases hs with
  | extRet => rfl

/-! ### A temporary that cannot be placed -/

/-- `wall`: live, neither exposed nor shared, at address 16, filling the
rest of the address space; `[1, 16)` is left for the function blocks
(the callee's among them). -/
def wallBlk : Block :=
  { size := Mem.addrBound - 16, align := 1, contents := fun _ => .undef, alive := true, addr := some 16,
    exposed := false, born := 0, died := none, shared := false, kind := .object true, owner := .unit,
    ty := .unknown }

/-- **No address fits a temporary beside `wall`**: a fresh block of at
least 16 bytes at any positive address whose end is at or below
`Mem.addrBound` overlaps it, and `Mem.ValidAddr` allows no other, so its
block cannot be placed (`Mem.Reveal`). -/
theorem temp_unplaceable {m : Mem} {w : BlockId} (hw : m.blocks w = some wallBlk) (hne : w ≠ m.next)
    {n : Nat} (hn : 16 ≤ n) (al : Nat) (t : DeclTy) :
    ¬ ∃ m₄ a₀, (m.alloc n al t (.object true) .unit false).1.Reveal (m.alloc n al t (.object true) .unit false).2 m₄ a₀ := by
  rintro ⟨m₄, a₀, hr⟩
  cases hr with
  | known hb' _ ha => simp [Mem.alloc, Mem.update] at hb'; subst hb'; simp at ha
  | fresh hb' _ _ hv =>
    simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
    subst hb'
    obtain ⟨-, hpos, hle, hdis, -⟩ := hv
    have hw' : (m.alloc n al t (.object true) .unit false).1.blocks w = some wallBlk := by
      simp [Mem.alloc, Mem.update, hne, hw]
    have hab : Mem.addrBound = 140737488355328 := rfl
    rcases hdis w wallBlk 16 hne hw' rfl trivial with h | h <;> simp [wallBlk, hab] at h hle <;> omega

/-- **A call out whose temporary cannot be placed is refused**
(`CallStep.placeMemRefused`): a call from unit 0 with a `struct t`
result, its arguments shared and resolved to a memory with `wall`. -/
theorem call_mem_refused {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {fn args fty gen ty kids e' p vs fps b s blk sym h t knr m₁ abis m₂} {m₃ : Mem} {w : BlockId}
    (ha : a.unit = 0) (hrt : fty.ret.ty = .composite 0)
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 s) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK LS E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr)
    (hva : ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)))
    (hpre : (E.contract sym).pre (LS.profile a.unit).std (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt LS.target (LS.comps a.unit) (LS.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView)
    (hta : ToAbiList LS.target (LS.comps a.unit) (LS.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis)
    (hl : abis.length = vs.length) (hcl : m₁.ExposeClosure vs m₂) (hrs : m₂.RevealShared m₃)
    (hw : m₃.blocks w = some wallBlk) (hne : w ≠ m₃.next) :
    CallStep LS E log e c k a stk m none .refused :=
  .placeMemRefused (n := 24) (al := 8) hp hv hnc hn hb hal hk hx (by rw [hrt]; rfl) hva hpre hta hl hcl hrs
    (by rw [ha, hrt]; rfl) (by rw [ha, hrt]; rfl) (by rw [ha, hrt]; rfl) rfl
    (temp_unplaceable hw hne (by decide) _ _)

/-! ### The precondition is judged first -/

/-- **Where the precondition fails, no call is refused**: with a
contract whose precondition never holds, neither refusal
(`CallStep.placeRefused`, `CallStep.placeMemRefused`) applies, whether
or not the temporary can be placed. -/
theorem refused_needs_pre {L : Linked} {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hE : ∀ f std h args sv, ¬ (E.contract f).pre std h args sv) :
    ¬ CallStep L E log e c k a stk m none .refused := by
  intro hs
  cases hs with
  | placeRefused _ _ _ _ _ _ _ _ _ _ hps => obtain ⟨_, _, _, _, _, _, -, -, -, -, hp⟩ := hps; exact hE _ _ _ _ _ hp
  | placeMemRefused _ _ _ _ _ _ _ _ _ _ hpre => exact hE _ _ _ _ _ hpre

/-! ### The mark of a returned call's buffer (Quake Q5 PR C2, F2) -/

/-- **The environment's write operation needs the byte unmarked**: where
every shared block at `a` is marked (`Block.envNoWrite`, as `Step.extRet`
marks a returned call out's result buffer), a write of `a` is no
operation of the environment (`Mem.EnvOps.write` needs
`Block.EnvWritable`). Here, not in `SemTestsCallOutMem`, so that the
mutant `q5-envops-write-mark` is not hidden by a proof it also breaks
(`Proof.CStep.envOps_widen`). -/
theorem no_env_write_marked {A : Nat → Prop} {m m' : Mem} {a : Nat} {v : BitVec 8}
    (hmark : ∀ b blk base, Mem.SharedAt m a b blk base → blk.envNoWrite = true) :
    ¬ m.EnvOps A [.write a v] m' := by
  intro h
  cases h with
  | write hs hw _ => simp [Block.EnvWritable, hmark _ _ _ hs] at hw

/-- A one-byte object at 16, shared, marked as a returned call out's result
buffer (`Block.envNoWrite`). -/
def markedBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 0, alive := true, addr := some 16, exposed := true,
    born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := .unknown,
    envNoWrite := true }

def markedMem : Mem :=
  { blocks := fun b => if b = 0 then some markedBlk else none, next := 1, clock := 1, retMasks := [],
    handoffViews := [], ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **A write of a marked buffer is not the placement fallback**
(`Step.envPlaceUB` judges that no execution completes with the marks
erased, `Mem.eraseEnvMarks`): the write has an outcome in the erased
memory. Here, in a module that imports only the semantics, so that the
mutant `q5-envplace-erase` (the clause judged on the marked memory) is
not hidden by the proofs elsewhere that it also breaks;
`SemTestsCallSpec.envPlace_marked_write_not_fallback` is the case of a
read with a placement failure before the write. -/
theorem marked_write_no_fallback :
    ¬ Step LS EnvSpec.any [] (.wait [] markedMem) (some (.envStep [.write 16 1])) .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ _ hn =>
    simp only [envRespOps, Option.some.injEq] at he; subst he
    exact hn ⟨_, .write (b := 0) (blk := { markedBlk with envNoWrite := false }) (base := 16)
      ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩ (by env_writable) .nil⟩

end VerifiedCC.C.SemTestsCallOutMem
